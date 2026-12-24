// We launch an isolated, resource-bounded native provider worker and install
// compiler-published foreign adapter images from a fixed roster.
//
// Each session creates a private temporary directory (`0o700` on Unix) and a
// private duplex channel (`transport::prepare`), spawns the worker under
// `BoundedProcessLimits` with null stdio, and hands the channel and roster to
// `PublishedAdapterSession`. When the runtime asks to install an adapter, we
// match its `PublishedForeignAdapterIdentity` (image digest, application,
// locator, and bridge ABI) against the roster before transmitting the image
// bytes and digest over the channel.
//
// We only sponsor pre-compiled adapter images and never invoke the compiler or
// admit semantic ownership, borrow lifetimes, or completion obligations; those
// remain with Terminal Psi and `native_provider_runtime`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use bounded_process::{BoundedProcessChild, BoundedProcessLimits, BoundedProcessPrepared};
use calling_conventions::PublishedForeignAdapterIdentity;
use image_emission::NativeForeignAdapterImage;
use native_provider_runtime::{
    NativeAdapterStorage, NativeProviderCommand, NativeProviderError, NativeProviderOperation,
    NativeProviderProcess, NativeProviderSession, transport,
};
use std::{
    io,
    process::Command,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};
use transport::{Packet, SponsorChannel};

pub fn for_adapters<'a>(
    command: Command,
    adapters: impl IntoIterator<Item = &'a Arc<NativeForeignAdapterImage>>,
) -> NativeProviderCommand {
    let roster = adapters.into_iter().cloned().collect();
    NativeProviderCommand::new(command, move |command, timeout| {
        launch(command, timeout, roster)
    })
}

// @Volatile: must match the install request tag dispatched in `native_worker.rs`.
const INSTALL_COMMAND_TAG: u8 = 1;
const MAX_SPONSOR_TIMEOUT: Duration = Duration::from_secs(3600);
const WORKER_CPU_SECONDS: u64 = 120;
const WORKER_ADDRESS_SPACE_BYTES: u64 = 8 * 1024 * 1024 * 1024;
const WORKER_FILE_SIZE_BYTES: u64 = 64 * 1024 * 1024;
const WORKER_OPEN_FILES: u64 = 128;
const WORKER_PROCESS_LIMIT: u64 = 16;
const WORKER_DATA_BYTES: u64 = 1024 * 1024 * 1024;
const WORKER_VIRTUAL_MEMORY_BYTES: u64 = 2 * 1024 * 1024 * 1024;

fn invalid(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason)
}

struct PublishedAdapterSession {
    directory: Arc<std::path::Path>, // Private worker home directory; removed on release or launch failure.
    channel: SponsorChannel,         // Authenticated duplex IPC stream to the spawned worker.
    roster: Vec<Arc<NativeForeignAdapterImage>>, // Pre-compiled adapters this sponsor is allowed to install.
}

impl NativeProviderSession for PublishedAdapterSession {
    fn home_directory(&self) -> &std::path::Path {
        &self.directory
    }
    fn release_home_directory(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }

    fn install(
        &mut self,
        adapter: &PublishedForeignAdapterIdentity,
        ordinal: u64,
        storage: NativeAdapterStorage<'_>,
    ) -> io::Result<Vec<u8>> {
        let image = lookup_adapter(&self.roster, adapter)?;
        install_image(&mut self.channel, image, ordinal, storage.as_bytes())
    }

    fn exchange(&mut self, operation: NativeProviderOperation<'_>) -> io::Result<Vec<u8>> {
        transport::exchange(&mut self.channel, operation.as_bytes())
    }
}

fn lookup_adapter<'roster>(
    roster: &'roster [Arc<NativeForeignAdapterImage>],
    requested: &PublishedForeignAdapterIdentity,
) -> io::Result<&'roster NativeForeignAdapterImage> {
    roster
        .iter()
        .find(|candidate| candidate.matches_runtime_identity(requested))
        .map(AsRef::as_ref)
        .ok_or_else(|| invalid("native adapter does not belong to this sponsor's published roster"))
}

fn install_image(
    mut channel: impl io::Read + io::Write,
    image: &NativeForeignAdapterImage,
    ordinal: u64,
    storage: &[u8],
) -> io::Result<Vec<u8>> {
    let payload_capacity = 32usize
        .saturating_add(image.export().len())
        .saturating_add(image.contents().len())
        .saturating_add(image.image_digest().len())
        .saturating_add(storage.len());
    let mut packet = Packet::with_capacity(INSTALL_COMMAND_TAG, payload_capacity);
    packet.number(ordinal);
    packet.text(image.export())?;
    packet.bytes(image.contents())?;
    packet.bytes(image.image_digest())?;
    packet.append(storage);
    transport::exchange(&mut channel, packet.as_bytes())
}

fn launch(
    command: Command,
    timeout: Duration,
    roster: Vec<Arc<NativeForeignAdapterImage>>,
) -> Result<NativeProviderProcess, NativeProviderError> {
    let (child, socket, directory) = spawn_worker(command, timeout)?;
    let session = PublishedAdapterSession {
        directory: Arc::from(directory),
        channel: socket,
        roster,
    };
    NativeProviderProcess::from_sponsor(child, Box::new(session), timeout)
}

fn spawn_worker(
    command: Command,
    timeout: Duration,
) -> Result<(BoundedProcessChild, SponsorChannel, std::path::PathBuf), io::Error> {
    if timeout.is_zero() || timeout > MAX_SPONSOR_TIMEOUT {
        return Err(invalid("native sponsor deadline is out of range"));
    }
    static NEXT_ERA: AtomicU64 = AtomicU64::new(1);
    let era = NEXT_ERA
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |era| {
            era.checked_add(1)
        })
        .map_err(|_| invalid("native provider occurrence identities exhausted"))?;
    let instant = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(io::Error::other)?
        .as_nanos();
    let parent_process_id = std::process::id();
    let directory = std::env::temp_dir().join(format!(
        "omega-native-provider-{parent_process_id}-{instant}-{era}"
    ));
    let builder = std::fs::DirBuilder::new();
    #[cfg(unix)]
    let builder = {
        use std::os::unix::fs::DirBuilderExt;
        let mut builder = builder;
        builder.mode(0o700);
        builder
    };
    builder.create(&directory)?;
    let launched = (|| {
        let private = transport::prepare(timeout)?;
        let mut prepared = BoundedProcessPrepared::new(
            command,
            BoundedProcessLimits::new(
                WORKER_CPU_SECONDS,
                WORKER_ADDRESS_SPACE_BYTES,
                WORKER_FILE_SIZE_BYTES,
                WORKER_OPEN_FILES,
                WORKER_PROCESS_LIMIT,
                WORKER_DATA_BYTES,
                WORKER_VIRTUAL_MEMORY_BYTES,
            ),
            "isolated native provider",
        )?;
        prepared.stdin_null().stdout_null().stderr_null();
        prepared
            .env(transport::ROOT_ENV, &directory)
            .env(transport::PARENT_ENV, parent_process_id.to_string())
            .env(
                transport::TIMEOUT_ENV,
                timeout.as_millis().max(1).to_string(),
            );
        #[cfg(unix)]
        let stream = {
            let descriptor = prepared.retain_descriptor(private.child)?;
            prepared.env(transport::CHANNEL_ENV, descriptor.to_string());
            private.parent
        };
        #[cfg(windows)]
        prepared.env(transport::CHANNEL_ENV, &*private.name);
        let mut child = BoundedProcessChild::spawn(prepared)?;
        #[cfg(windows)]
        let stream = private.accept(child.id())?;
        #[cfg(unix)]
        let _ = &mut child;
        Ok::<_, io::Error>((child, stream))
    })();
    match launched {
        Ok((child, channel)) => Ok((child, channel, directory)),
        Err(error) => {
            let _ = std::fs::remove_dir_all(directory);
            Err(error)
        }
    }
}

#[cfg(feature = "test-support")]
pub mod test_support {
    use super::*;

    use calling_conventions::{
        CallSignature, CallingPolicy, NativeForeignBridgeRequest, ValueShape,
        evaluate_ordinary_boundary_entry_plan,
    };
    use std::path::Path;
    use target::{ForeignLocatorCandidate, TargetProfile, normalize_foreign_locator};

    /// Compile a real adapter for a test worker's versioned ELF pointer-returning symbol.
    pub fn pointer_result_worker(
        command: Command,
        library: &Path,
        symbol: &[u8],
        version: &[u8],
    ) -> (NativeProviderCommand, PublishedForeignAdapterIdentity) {
        let profile = TargetProfile::host();
        let target = profile.native_target();
        let foreign = evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![],
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();
        let locator = normalize_foreign_locator(
            ForeignLocatorCandidate::ElfVersioned {
                object: library.to_str().unwrap().as_bytes().to_vec(),
                symbol: symbol.to_vec(),
                version: version.to_vec(),
            },
            profile,
        )
        .unwrap();
        let object = native_compiler::test_support::compile_runtime_foreign_adapter(
            NativeForeignBridgeRequest {
                target,
                foreign,
                scalar_parameters: vec![],
            },
            locator,
            [37; 32],
        )
        .unwrap();
        let adapter = Arc::new(image_emission::emit_native_foreign_adapter(object).unwrap());
        let identity = adapter.runtime_identity();
        (super::for_adapters(command, [&adapter]), identity)
    }

    pub struct FixtureWorker {
        channel: SponsorChannel,
        directory: Arc<std::path::Path>,
    }

    /// Launch a fresh worker for the physical protocol tests. The fixture
    /// never gains the channel. Even malformed control probes cannot install
    /// anything; installations still require a compiler-produced image.
    pub fn spawn(
        command: Command,
        timeout: Duration,
    ) -> io::Result<(BoundedProcessChild, FixtureWorker)> {
        let (child, channel, directory) = spawn_worker(command, timeout)?;
        Ok((
            child,
            FixtureWorker {
                channel,
                directory: Arc::from(directory),
            },
        ))
    }

    impl FixtureWorker {
        pub fn home_directory(&self) -> &std::path::Path {
            &self.directory
        }
        pub fn release_home_directory(&self) {
            let _ = std::fs::remove_dir_all(&self.directory);
        }

        pub fn exchange(&mut self, operation: &[u8]) -> io::Result<Vec<u8>> {
            if !operation
                .first()
                .is_some_and(|tag| *tag != INSTALL_COMMAND_TAG)
            {
                return Err(invalid("worker installation requires a published adapter"));
            }
            transport::exchange(&mut self.channel, operation)
        }

        pub fn install(
            &mut self,
            product: &NativeForeignAdapterImage,
            ordinal: u64,
            storage: &[u8],
        ) -> io::Result<Vec<u8>> {
            install_image(&mut self.channel, product, ordinal, storage)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{
        CallSignature, CallingPolicy, NativeForeignBridgeRequest, ValueShape,
        evaluate_ordinary_boundary_entry_plan,
    };
    use target::{ForeignLocatorCandidate, TargetProfile, normalize_foreign_locator};

    #[test]
    fn sponsor_lookup_requires_the_actual_product_and_complete_abi() {
        let profile = TargetProfile::LinuxX64;
        let target = profile.native_target();
        let locate = |symbol: &[u8]| {
            normalize_foreign_locator(
                ForeignLocatorCandidate::ElfVersioned {
                    object: b"libc.so.6".to_vec(),
                    symbol: symbol.to_vec(),
                    version: b"GLIBC_2.2.5".to_vec(),
                },
                profile,
            )
            .unwrap()
        };
        let plan = |parameters| {
            evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(target),
                &CallSignature {
                    parameters,
                    result: Some(ValueShape::integer(4, 4)),
                },
            )
            .unwrap()
        };
        let request = NativeForeignBridgeRequest {
            target,
            foreign: plan(Vec::new()),
            scalar_parameters: Vec::new(),
        };
        let locator = locate(b"getpid");
        let image = image_emission::emit_native_foreign_adapter(
            native_compiler::test_support::compile_runtime_foreign_adapter(
                request, locator, [1; 32],
            )
            .unwrap(),
        )
        .unwrap();
        let roster = [Arc::new(image)];
        let exact = roster[0].runtime_identity();
        assert!(std::ptr::eq(
            lookup_adapter(&roster, &exact).unwrap(),
            roster[0].as_ref()
        ));
        assert!(lookup_adapter(&[], &exact).is_err());
        let mut differing = exact.clone();
        differing.image_digest[3] ^= 1;
        assert!(lookup_adapter(&roster, &differing).is_err());
        differing = exact.clone();
        differing.application[3] ^= 1;
        assert!(lookup_adapter(&roster, &differing).is_err());
        differing = exact.clone();
        differing.locator = locate(b"getuid");
        assert!(lookup_adapter(&roster, &differing).is_err());
        differing = exact.clone();
        differing.bridge.target = TargetProfile::MacosX64.native_target();
        assert!(lookup_adapter(&roster, &differing).is_err());
        differing = exact.clone();
        differing.bridge.foreign = plan(vec![ValueShape::integer(8, 8)]);
        assert!(lookup_adapter(&roster, &differing).is_err());
        differing = exact;
        differing.bridge.scalar_parameters.push(None);
        assert!(lookup_adapter(&roster, &differing).is_err());
    }
}
