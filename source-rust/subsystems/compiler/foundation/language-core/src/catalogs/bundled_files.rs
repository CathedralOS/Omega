// We define package-relative identities for bundled `core` library files
// (`BundledFile`), Build-host companion library files (`BuildCompanionFile`),
// and the build-time source revision digests (`core_revision`). The exported
// `bundled_library_files!` macro lets downstream crates expand the same closed
// list (for example, to embed file bytes) without duplicating paths. Both
// `from_core_relative_path` and `from_package_path` first match normalized
// UTF-8 strings directly and only fall back to `Path` comparison when the input
// contains non-normalized separators (`\`, `//`, `./`, `/.`, or trailing `/`).

// Scope boundary: this module owns only file identities, path matching, and
// compile-time revision digests from `build.rs`. Only the source producer
// embeds the actual `.omg` bytes and compares them.

#[macro_export]
macro_rules! bundled_library_files {
    ($catalog:ident) => {
        $catalog! {
            CoreAccess => "core/memory/access.omg",
            CoreAarch64 => "core/hardware/aarch64.omg",
            CoreActivation => "core/concurrency/activation.omg",
            CoreAlphaPrimitives => "core/alpha_primitives.omg",
            CoreAssembly => "core/hardware/assembly.omg",
            CoreAssemblyModel => "core/hardware/assembly_model.omg",
            CoreAssemblyPackedInteger => "core/hardware/assembly_packed_integer.omg",
            CoreAtomic => "core/concurrency/atomic.omg",
            CoreBacking => "core/memory/backing.omg",
            CoreByteObservation => "core/collections/byte_observation.omg",
            CoreCacheMemory => "core/hardware/cache_memory.omg",
            CoreCodeLayout => "core/hardware/code_layout.omg",
            CoreCodeSegment => "core/hardware/code_segment.omg",
            CoreMeasure => "core/memory/measure.omg",
            CoreDataSegment => "core/hardware/data_segment.omg",
            CoreEach => "core/memory/each.omg",
            CoreEquality => "core/proof/equality.omg",
            CoreExternalBinding => "core/process/external_binding.omg",
            CoreFilesystemAuthority => "core/authority/filesystem_authority.omg",
            CoreFloatFormat => "core/float/float_format.omg",
            CoreFloatMeaning => "core/float/float_meaning.omg",
            CoreFloatOperations => "core/float/float_operations.omg",
            CoreFoundation => "core/proof/foundation.omg",
            CoreIndexing => "core/collections/indexing.omg",
            CoreInteger => "core/numeric/integer.omg",
            CoreInterrupt => "core/hardware/interrupt.omg",
            CoreLayout => "core/memory/layout.omg",
            CoreNat => "core/math/nat.omg",
            CoreNaturalProjection => "core/math/natural_projection.omg",
            CoreNativeExecutionAuthority => "core/authority/native_execution_authority.omg",
            CoreNetworkAuthority => "core/authority/network_authority.omg",
            CoreNever => "core/types/never.omg",
            CoreNumericPolicy => "core/numeric/numeric_policy.omg",
            CorePresentationAuthority => "core/authority/presentation_authority.omg",
            CoreProcessAuthority => "core/authority/process_authority.omg",
            CoreProcessExit => "core/process/process_exit.omg",
            CoreProcessExitNative => "core/process/process_exit_native.omg",
            CoreProgramImage => "core/process/program_image.omg",
            CoreProgramLaunch => "core/process/program_launch.omg",
            CoreProvider => "core/types/provider.omg",
            CoreReflect => "core/types/reflect.omg",
            CoreRegion => "core/memory/region.omg",
            CoreRelation => "core/proof/relation.omg",
            CoreReply => "core/concurrency/reply.omg",
            CoreRepresentation => "core/memory/representation.omg",
            CoreResident => "core/memory/resident.omg",
            CoreSecret => "core/secret.omg",
            CoreStaticInterrupt => "core/hardware/static_interrupt.omg",
            CoreSynchronization => "core/concurrency/synchronization.omg",
            CoreTask => "core/concurrency/task.omg",
            CoreTaskRegister => "core/hardware/task_register.omg",
            CoreTimeAuthority => "core/authority/time_authority.omg",
            CoreUefiHandoffTermination => "core/process/uefi_handoff_termination.omg",
            CoreUnsafe => "core/memory/unsafe.omg",
            CoreWaitWake => "core/concurrency/wait_wake.omg",
            CoreWasmPrimitives => "core/wasm_primitives.omg",
            CoreX86_64 => "core/hardware/x86_64.omg",
        }
    };
}

const fn strip_core_prefix(path: &'static str) -> &'static str {
    let bytes = path.as_bytes();
    assert!(
        bytes.len() > 5
            && bytes[0] == b'c'
            && bytes[1] == b'o'
            && bytes[2] == b'r'
            && bytes[3] == b'e'
            && bytes[4] == b'/',
        "bundled core library file path must start with `core/`"
    );
    path.split_at(5).1
}

macro_rules! define_files {
    ($($variant:ident => $path:literal,)+) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, record_storage::Record)]
        pub enum BundledFile { $($variant,)+ }

        impl BundledFile {
            pub const ALL: &'static [Self] = &[$(Self::$variant,)+];

            /// Path relative to the bundled `core` package root.
            pub const fn core_relative_path(self) -> &'static str {
                match self {
                    $(Self::$variant => strip_core_prefix($path),)+
                }
            }

            /// Match a package-relative path under the bundled `core` root.
            pub fn from_core_relative_path(path: &std::path::Path) -> Option<Self> {
                if let Some(text) = path.to_str() {
                    #[allow(non_upper_case_globals)]
                    {
                        $(const $variant: &str = strip_core_prefix($path);)+
                        match text {
                            $($variant => return Some(Self::$variant),)+
                            _ => {
                                if !text.contains('\\')
                                    && !text.contains("//")
                                    && !text.starts_with("./")
                                    && !text.contains("/.")
                                    && !text.ends_with('/')
                                {
                                    return None;
                                }
                            }
                        }
                    }
                }
                Self::ALL
                    .iter()
                    .copied()
                    .find(|file| path == std::path::Path::new(file.core_relative_path()))
            }

            /// Match an `omega::language::core::...` module component path to its bundled file.
            pub fn from_core_module_components(components: &[&str]) -> Option<Self> {
                let relative = components.strip_prefix(&["language", "core"])?;
                if relative.is_empty() {
                    return None;
                }
                let mut relative_path = String::new();
                for (index, component) in relative.iter().enumerate() {
                    if index > 0 {
                        relative_path.push('/');
                    }
                    relative_path.push_str(component);
                }
                relative_path.push_str(".omg");
                Self::from_core_relative_path(std::path::Path::new(&relative_path))
            }

            // @Volatile: keep the `Some(...)` arms in sync with the file table
            // in `build.rs`, which generates `core_revisions.rs`.
            /// Exact toolchain-source identity digest for files pinned by `build.rs`.
            pub const fn core_revision_digest(self) -> Option<&'static [u8; 32]> {
                match self {
                    Self::CoreActivation => Some(&core_revision::ACTIVATION),
                    Self::CoreAlphaPrimitives => Some(&core_revision::ALPHA_PRIMITIVES),
                    Self::CoreBacking => Some(&core_revision::BACKING),
                    Self::CoreEach => Some(&core_revision::EACH),
                    Self::CoreFilesystemAuthority => Some(&core_revision::FILESYSTEM_AUTHORITY),
                    Self::CoreFloatOperations => Some(&core_revision::FLOAT_OPERATIONS),
                    Self::CoreLayout => Some(&core_revision::LAYOUT),
                    Self::CoreNativeExecutionAuthority => {
                        Some(&core_revision::NATIVE_EXECUTION_AUTHORITY)
                    }
                    Self::CoreNetworkAuthority => Some(&core_revision::NETWORK_AUTHORITY),
                    Self::CoreNumericPolicy => Some(&core_revision::NUMERIC_POLICY),
                    Self::CorePresentationAuthority => Some(&core_revision::PRESENTATION_AUTHORITY),
                    Self::CoreProcessAuthority => Some(&core_revision::PROCESS_AUTHORITY),
                    Self::CoreProcessExit => Some(&core_revision::PROCESS_EXIT),
                    Self::CoreProcessExitNative => Some(&core_revision::PROCESS_EXIT_NATIVE),
                    Self::CoreProgramImage => Some(&core_revision::PROGRAM_IMAGE),
                    Self::CoreProgramLaunch => Some(&core_revision::PROGRAM_LAUNCH),
                    Self::CoreProvider => Some(&core_revision::PROVIDER),
                    Self::CoreRegion => Some(&core_revision::REGION),
                    Self::CoreReply => Some(&core_revision::REPLY),
                    Self::CoreResident => Some(&core_revision::RESIDENT),
                    Self::CoreSecret => Some(&core_revision::SECRET),
                    Self::CoreSynchronization => Some(&core_revision::SYNCHRONIZATION),
                    Self::CoreTask => Some(&core_revision::TASK),
                    Self::CoreTimeAuthority => Some(&core_revision::TIME_AUTHORITY),
                    Self::CoreUefiHandoffTermination => Some(&core_revision::UEFI_HANDOFF_TERMINATION),
                    Self::CoreUnsafe => Some(&core_revision::UNSAFE),
                    Self::CoreWaitWake => Some(&core_revision::WAIT_WAKE),
                    Self::CoreWasmPrimitives => Some(&core_revision::WASM_PRIMITIVES),
                    _ => None,
                }
            }
        }
    };
}
bundled_library_files!(define_files);

/// Installed library files whose declarations may ask the Build host for a
/// service. Source admission recognizes each one once, by its supplier,
/// package directory, package-relative path and complete bytes, so the Build
/// companion publisher reads that recognition instead of comparing the file.
#[derive(Clone, Copy, Debug, Eq, PartialEq, record_storage::Record)]
pub enum BuildCompanionFile {
    /// `SandboxOutput::write` acquires the Build's standard output stream.
    SandboxStreams,
    /// `Launcher::run` asks the host to launch a checked program.
    BuildProgram,
    /// Stock Build sandbox filesystem and delegated memory-view operations.
    BuildFilesystem,
    /// `Datagram::send` uses the invocation's fixed network peer.
    SandboxDatagram,
    /// The installed system package's public filesystem operations.
    SystemFilesystem,
}

impl BuildCompanionFile {
    pub const ALL: [Self; 5] = [
        Self::SandboxStreams,
        Self::BuildProgram,
        Self::BuildFilesystem,
        Self::SandboxDatagram,
        Self::SystemFilesystem,
    ];

    /// The library package directory that supplies this file.
    pub const fn package_directory(self) -> &'static str {
        match self {
            Self::SandboxStreams | Self::SandboxDatagram => "core",
            Self::BuildProgram | Self::BuildFilesystem => "build",
            Self::SystemFilesystem => "system",
        }
    }

    /// Path relative to the supplying package's root.
    pub const fn package_relative_path(self) -> &'static str {
        match self {
            Self::SandboxStreams => "sandbox/streams.omg",
            Self::BuildProgram => "program.omg",
            Self::BuildFilesystem => "filesystem.omg",
            Self::SandboxDatagram => "sandbox/datagram.omg",
            Self::SystemFilesystem => "filesystem/filesystem.omg",
        }
    }

    /// Match a package directory name and package-relative path.
    pub fn from_package_path(directory: &std::ffi::OsStr, path: &std::path::Path) -> Option<Self> {
        if let (Some(dir), Some(rel)) = (directory.to_str(), path.to_str()) {
            match (dir, rel) {
                ("core", "sandbox/streams.omg") => return Some(Self::SandboxStreams),
                ("build", "program.omg") => return Some(Self::BuildProgram),
                ("build", "filesystem.omg") => return Some(Self::BuildFilesystem),
                ("core", "sandbox/datagram.omg") => return Some(Self::SandboxDatagram),
                ("system", "filesystem/filesystem.omg") => return Some(Self::SystemFilesystem),
                _ => {
                    if !rel.contains('\\')
                        && !rel.contains("//")
                        && !rel.starts_with("./")
                        && !rel.contains("/.")
                        && !rel.ends_with('/')
                    {
                        return None;
                    }
                }
            }
        }
        Self::ALL.into_iter().find(|file| {
            directory == file.package_directory()
                && path == std::path::Path::new(file.package_relative_path())
        })
    }
}

/// Installed compiler library files supplied offline under `{omega}/compiler/`.
/// Source admission recognizes each file once by its toolchain origin, package
/// absence, `compiler` directory, package-relative path, and complete bytes so
/// a project-local `compiler/chi.omg` cannot spoof `{omega}/compiler/chi.omg`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, record_storage::Record)]
pub enum CompilerLibraryFile {
    /// `{omega}/compiler/chi.omg` — pure offline Chi builder and wire framing.
    Chi,
    /// `{omega}/compiler/psi.omg` — portable Psi artifact inspection and exchange.
    Psi,
    /// `{omega}/compiler/compiler.omg` — explicit toolchain compiler invocation interface.
    Compiler,
}

impl CompilerLibraryFile {
    pub const ALL: [Self; 3] = [Self::Chi, Self::Psi, Self::Compiler];

    /// The library package directory that supplies this file.
    pub const fn package_directory(self) -> &'static str {
        match self {
            Self::Chi | Self::Psi | Self::Compiler => "compiler",
        }
    }

    /// Path relative to the supplying `compiler/` root.
    pub const fn package_relative_path(self) -> &'static str {
        match self {
            Self::Chi => "chi.omg",
            Self::Psi => "psi.omg",
            Self::Compiler => "compiler.omg",
        }
    }

    /// Exact toolchain-source identity digest for `{omega}/compiler/*` files
    /// pinned by `build.rs`.
    pub const fn revision_digest(self) -> &'static [u8; 32] {
        match self {
            Self::Chi => &compiler_revision::CHI,
            Self::Psi => &compiler_revision::PSI,
            Self::Compiler => &compiler_revision::COMPILER,
        }
    }

    /// Match a package directory name and package-relative path.
    pub fn from_package_path(directory: &std::ffi::OsStr, path: &std::path::Path) -> Option<Self> {
        if let (Some(dir), Some(rel)) = (directory.to_str(), path.to_str()) {
            match (dir, rel) {
                ("compiler", "chi.omg") => return Some(Self::Chi),
                ("compiler", "psi.omg") => return Some(Self::Psi),
                ("compiler", "compiler.omg") => return Some(Self::Compiler),
                _ => {
                    if !rel.contains('\\')
                        && !rel.contains("//")
                        && !rel.starts_with("./")
                        && !rel.contains("/.")
                        && !rel.ends_with('/')
                    {
                        return None;
                    }
                }
            }
        }
        Self::ALL.into_iter().find(|file| {
            directory == file.package_directory()
                && path == std::path::Path::new(file.package_relative_path())
        })
    }
}

/// Expected source revisions for the core owners retained in saved programs.
pub mod core_revision {
    include!(concat!(env!("OUT_DIR"), "/core_revisions.rs"));
}

/// Expected source revisions for `{omega}/compiler/*` toolchain libraries
/// retained in saved programs.
pub mod compiler_revision {
    include!(concat!(env!("OUT_DIR"), "/compiler_revisions.rs"));
}
