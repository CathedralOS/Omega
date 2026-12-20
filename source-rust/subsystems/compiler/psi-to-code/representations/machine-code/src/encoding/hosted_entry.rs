// Hosted entry stub bytes, fixups, and Windows receiver import declarations used by object placement.

use calling_conventions::StateEffectsEvidence;
use target::NativeTarget;

// @Volatile: Must stay in sync with the hosted test runner's pipe env var and Win32 API constants.
pub const WINDOWS_OBSERVATION_PIPE_ENV: &[u8] = b"OMEGA_PRIVATE_OBSERVATION_PIPE\0";
pub const WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES: u32 = 128;
pub const WINDOWS_OBSERVATION_GENERIC_WRITE: u32 = 0x4000_0000;
pub const WINDOWS_OBSERVATION_OPEN_EXISTING: u32 = 3;
pub const HOSTED_OBSERVATION_FAILURE_EXIT_CODE: u32 = 200;

/// Ordered `kernel32.dll` imports shared by Windows x86-64 and Windows ARM64
/// hosted receiver entries to write private entry RAM observations.
// @Volatile: `EntrySymbol::Import(index)` addresses this table by position; do not reorder without updating the entry encoders.
pub const WINDOWS_RECEIVER_IMPORTS: [&str; 5] = [
    "GetEnvironmentVariableA",
    "CreateFileA",
    "WriteFile",
    "FlushFileBuffers",
    "CloseHandle",
];

pub fn windows_receiver_import_locators(
    target: NativeTarget,
) -> Result<[target::NormalizedForeignLocator; WINDOWS_RECEIVER_IMPORTS.len()], &'static str> {
    let profile = if target == NativeTarget::windows_x64() {
        target::TargetProfile::WindowsX64
    } else if target == NativeTarget::windows_arm64() {
        target::TargetProfile::WindowsArm64
    } else {
        return Err("Windows receiver imports require a Windows PE target");
    };
    let mut locators = Vec::with_capacity(WINDOWS_RECEIVER_IMPORTS.len());
    for export in WINDOWS_RECEIVER_IMPORTS {
        locators.push(
            target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: export.as_bytes().to_vec(),
                },
                profile,
            )
            .map_err(|_| "private entry observer import is invalid")?,
        );
    }
    locators
        .try_into()
        .map_err(|_| "private entry observer import table changed length")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedEntryMode {
    LoaderStack,
    LinuxArguments,
    OwnedStack,
    Receiver,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntrySymbol {
    Scratch,
    StackTop,
    PrivateRam(usize),
    ObservationHeader(usize),
    Body,
    Import(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryFixupKind {
    X86Relative32,
    Aarch64Branch26,
    Aarch64Page21,
    Aarch64PageOffset12,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryFixup {
    pub offset: usize, // Byte offset within `EncodedHostedEntry::bytes` to patch.
    pub destination: EntrySymbol,
    pub addend: i64,
    pub kind: EntryFixupKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedHostedEntry {
    pub target: NativeTarget,
    pub mode: HostedEntryMode,
    pub bytes: Vec<u8>,
    pub fixups: Vec<EntryFixup>,
    pub imports: Vec<target::NormalizedForeignLocator>,
    pub effects: StateEffectsEvidence,
}

/// Linux process entry either inherits the initial stack or maps a guarded
/// replacement. The mapping includes the inaccessible low 64 KiB (a whole
/// number of pages on both x86-64 and AArch64, including 64 KiB kernels).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinuxStack {
    Initial,
    Mapped { mapping_bytes: u64 },
}

impl LinuxStack {
    pub const GUARD: u64 = 65536;

    /// The foreign contribution remains a hosted obligation. Give it at
    /// least the original loader budget even at peak Omega frame occupancy.
    pub fn plan(target: NativeTarget, frames: u64, adapter: u64, hosted: bool) -> Option<Self> {
        if target != NativeTarget::linux_x64() && target != NativeTarget::linux_arm64() {
            return None;
        }
        let needed = frames.checked_add(adapter)?;
        let supply = target.loader_stack_supply_bytes(needed)?;
        let minimum = needed.checked_add(target::LOADER_STACK_HEADROOM_BYTES)?;
        if minimum <= supply {
            return Some(Self::Initial);
        }
        let usable = if hosted {
            needed.checked_add(supply)?
        } else {
            minimum
        };
        let mapping_bytes = usable
            .checked_add(Self::GUARD)?
            .checked_next_multiple_of(Self::GUARD)?;
        (mapping_bytes <= i64::MAX as u64).then_some(Self::Mapped { mapping_bytes })
    }
}
