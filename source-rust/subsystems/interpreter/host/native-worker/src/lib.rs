// We execute admitted fixed-frame native adapters inside a dedicated private
// provider process and supply host-level clock, filesystem, process, GUI, and
// network bridges for the interpreter.
//
// Our host integration owns real native shared libraries, shared physical
// homes, and process-level containment. We consume source-free compilation
// products and never invoke the compiler.
//
// Terminal Psi retains semantic ownership, loan, and completion admission; an
// IPC reply from our worker process alone establishes none of those
// obligations.
//
// Q: Why isolate native providers in a private process with shared physical
// homes instead of calling foreign libraries in-process?
// A: Foreign C libraries can trap, corrupt process state, register atexit/TLS
// callbacks, or retain raw pointers across calls. Launching a bounded worker
// process (`NativeProviderProcess`) over an authenticated private channel
// (`channel`) with file-backed shared memory mappings (`shared_backing`)
// contains any foreign trap to that worker incarnation without corrupting the
// host interpreter or replaying side effects.

#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::wildcard_enum_match_arm)]

// Fixed buffers crossing the safe native wrappers. Variable-length slices
// use the admitted Psi storage layout instead.
pub mod host_storage {
    pub const WINDOWS_MESSAGE: usize = size_of::<[u64; 6]>();
    pub const WINDOWS_RECT: usize = size_of::<[i32; 4]>();
    pub const COCOA_RECT: usize = size_of::<[f64; 4]>();
    pub const BITMAP_HEADER: usize = 40;
    pub const WINSOCK_STARTUP: usize = 512;
    pub const SOCKET_ADDRESS: usize = 28;
    pub const SOCKET_INTEGER: usize = size_of::<i32>();
}

mod host_clock;
#[path = "host_filesystem/host_filesystem.rs"]
mod host_filesystem;
mod host_macos_gui;
pub use host_macos_gui::MacosGuiSymbol;
mod host_process;
// Each provider declares its linked functions and import coordinates together.
// The portable matcher remains available for admission on non-Windows hosts.
macro_rules! windows_provider {
    ($operation:ident { $($library:literal { $($variant:ident => fn $name:ident $arguments:tt -> $result:ty;)+ })+ }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $operation { $($($variant,)+)+ }

        impl $operation {
            pub fn resolve(library: &[u8], export: &[u8]) -> Option<Self> {
                $(
                    if library == concat!($library, ".dll").as_bytes() {
                        $(if export == stringify!($name).as_bytes() { return Some(Self::$variant); })+
                    }
                )+
                None
            }
        }

        $(
            #[cfg(windows)]
            #[link(name = $library)]
            unsafe extern "system" {
                $(pub(super) fn $name $arguments -> $result;)+
            }
        )+
    };
}

mod host_windows_gui;
mod host_windows_network;
pub use host_windows_gui::WindowsGuiOp;
pub use host_windows_network::WindowsNetworkOp;
mod ipc;
#[path = "private_filesystem/private_filesystem.rs"]
mod private_filesystem;
mod runtime;
#[path = "../native_worker.rs"]
mod worker;

pub(crate) use ipc::{channel, shared_backing, wire};
pub use runtime::{code_placement, native_image};
pub(crate) use runtime::{
    native_code, native_provider_runtime, pointer_links, provider_references,
};

pub use code_placement::{
    EntryPinGuard, OsCodePlacement, OsCodePlacementError, OsCodePlacementPhase,
    OsWriteXorExecuteMode, StagedPlacementAccounting, StagedPlacementLedger,
    host_write_xor_execute_mode,
};
pub use host_clock::{read_host_clock_nanoseconds, read_host_monotonic_nanoseconds};
#[cfg(target_os = "macos")]
pub use host_filesystem::DarwinFilesystem;
#[cfg(windows)]
pub use host_filesystem::WindowsFilesystem;
pub use host_filesystem::{KernelOperand, KernelResult, LINUX_AT_FDCWD, LinuxFilesystem};
#[cfg(target_os = "macos")]
pub use host_macos_gui::macos_gui;
#[cfg(target_os = "linux")]
pub use host_process::linux_online_processors;
pub use host_process::{linux_getpgid, linux_getpid, windows_logical_processor_information};
#[cfg(windows)]
pub use host_windows_gui::windows_gui;
#[cfg(windows)]
pub use host_windows_network::windows_network;
pub use native_image::{
    DecodedNativeExport, DecodedNativeProviderImage, InstalledNativeImage, NativeExportArg,
    NativeImageContainerFormat, NativeImageDecodeError, NativeImageInstallError,
    decode_self_contained_native_image,
};
#[cfg(test)]
pub use native_provider_runtime::native_provider_quarantine;
pub use native_provider_runtime::{
    NativeAdapterId, NativeAdapterStorage, NativeArgument, NativeHomeId, NativeParameterStorage,
    NativeProviderCommand, NativeProviderError, NativeProviderOperation, NativeProviderProcess,
    NativeProviderQuarantine, NativeProviderSession, settle_native_provider_quarantine,
};
pub use pointer_links::{NativePointerSlot, NativePointerTarget};
pub use private_filesystem::PrivateLinuxFilesystem;
pub use provider_references::{NativeProviderReference, NativeResultStorage};
pub use target::LinuxFilesystemOperation;
pub use worker::run_worker_if_requested;

#[cfg(test)]
mod physical_tests;

/// Host IPC primitives for the sponsor that launches its own private worker.
pub mod transport {
    pub use crate::ipc::channel::{SponsorChannel, prepare};
    pub use crate::ipc::wire::{Duplex, Packet, exchange};
    pub use crate::worker::{CHANNEL_ENV, PARENT_ENV, ROOT_ENV, TIMEOUT_ENV};
}
