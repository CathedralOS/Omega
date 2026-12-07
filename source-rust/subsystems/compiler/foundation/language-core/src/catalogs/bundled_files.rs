//! Package-relative identities used by the declaration catalogs. Only the source
//! producer embeds the files and compares their complete bytes.

#[macro_export]
macro_rules! bundled_library_files {
    ($catalog:ident) => {
        $catalog! {
            CoreAccess => "core/access/access.omg",
            CoreActivation => "core/activation.omg",
            CoreAssembly => "core/assembly.omg",
            CoreAssemblyModel => "core/assembly_model.omg",
            CoreAssemblyPackedInteger => "core/assembly_packed_integer.omg",
            CoreAtomic => "core/Atomic/atomic.omg",
            CoreByteObservation => "core/byte_observation/byte_observation.omg",
            CoreCodeLayout => "core/code_layout.omg",
            CoreCodeSegment => "core/code_segment.omg",
            CoreContent => "core/content.omg",
            CoreDataSegment => "core/data_segment.omg",
            CoreEquality => "core/equality.omg",
            CoreExtent => "core/extent.omg",
            CoreExternalBinding => "core/external_binding.omg",
            CoreFilesystemAuthority => "core/filesystem_authority.omg",
            CoreFixedVec => "core/fixed_vec.omg",
            CoreFloatFormat => "core/float_format.omg",
            CoreFloatMeaning => "core/float_meaning.omg",
            CoreFloatOperations => "core/float_operations.omg",
            CoreFoundation => "core/foundation.omg",
            CoreIndexing => "core/indexing/indexing.omg",
            CoreInteger => "core/integer/integer.omg",
            CoreInterrupt => "core/interrupt.omg",
            CoreLayout => "core/layout.omg",
            CoreNat => "core/nat.omg",
            CoreNativeExecutionAuthority => "core/native_execution_authority.omg",
            CoreNetworkAuthority => "core/network_authority.omg",
            CoreNever => "core/never.omg",
            CoreNumericPolicy => "core/numeric_policy/numeric_policy.omg",
            CoreProcessAuthority => "core/process_authority.omg",
            CoreProcessExit => "core/process_exit.omg",
            CoreProcessExitNative => "core/process_exit_native.omg",
            CoreProgramImage => "core/program_image.omg",
            CoreProgramLaunch => "core/program_launch.omg",
            CoreProvider => "core/provider.omg",
            CoreReflect => "core/reflect/reflect.omg",
            CoreRelation => "core/relation.omg",
            CoreReply => "core/reply.omg",
            CoreRepresentation => "core/representation.omg",
            CoreRun => "core/run.omg",
            CoreStaticInterrupt => "core/static_interrupt.omg",
            CoreTask => "core/task.omg",
            CoreTaskRegister => "core/task_register.omg",
            CoreUefiHandoffTermination => "core/uefi_handoff_termination.omg",
            CoreUnsafe => "core/unsafe.omg",
            CoreWaitWake => "core/wait_wake.omg",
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
        #[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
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
                Self::ALL
                    .iter()
                    .copied()
                    .find(|file| path == std::path::Path::new(file.core_relative_path()))
            }

            /// Exact toolchain-source identity digest for files pinned by `build.rs`.
            pub const fn core_revision_digest(self) -> Option<&'static [u8; 32]> {
                match self {
                    Self::CoreActivation => Some(&core_revision::ACTIVATION),
                    Self::CoreExtent => Some(&core_revision::EXTENT),
                    Self::CoreFilesystemAuthority => Some(&core_revision::FILESYSTEM_AUTHORITY),
                    Self::CoreFloatOperations => Some(&core_revision::FLOAT_OPERATIONS),
                    Self::CoreLayout => Some(&core_revision::LAYOUT),
                    Self::CoreNumericPolicy => Some(&core_revision::NUMERIC_POLICY),
                    Self::CoreProcessAuthority => Some(&core_revision::PROCESS_AUTHORITY),
                    Self::CoreProcessExit => Some(&core_revision::PROCESS_EXIT),
                    Self::CoreProcessExitNative => Some(&core_revision::PROCESS_EXIT_NATIVE),
                    Self::CoreProgramImage => Some(&core_revision::PROGRAM_IMAGE),
                    Self::CoreProgramLaunch => Some(&core_revision::PROGRAM_LAUNCH),
                    Self::CoreReply => Some(&core_revision::REPLY),
                    Self::CoreUefiHandoffTermination => Some(&core_revision::UEFI_HANDOFF_TERMINATION),
                    Self::CoreUnsafe => Some(&core_revision::UNSAFE),
                    Self::CoreWaitWake => Some(&core_revision::WAIT_WAKE),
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
            Self::SystemFilesystem => "filesystem.omg",
        }
    }

    /// Match a package directory name and package-relative path.
    pub fn from_package_path(directory: &std::ffi::OsStr, path: &std::path::Path) -> Option<Self> {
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
