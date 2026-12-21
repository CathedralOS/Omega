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

mod host_clock;
#[path = "host_filesystem/host_filesystem.rs"]
mod host_filesystem;
#[cfg(any(target_os = "macos", test))]
mod host_macos_gui;
mod host_process;
#[cfg(any(windows, test))]
mod host_windows_gui;
#[cfg(any(windows, test))]
mod host_windows_network;
mod ipc;
#[path = "private_filesystem/private_filesystem.rs"]
mod private_filesystem;
mod runtime;
#[path = "../native_worker.rs"]
mod worker;

pub(crate) use ipc::{channel, shared_backing, wire};
pub(crate) use runtime::{
    native_code, native_provider_runtime, pointer_links, provider_references,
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
    pub use crate::ipc::channel::prepare;
    pub use crate::ipc::wire::{Duplex, Packet, exchange};
    pub use crate::worker::{CHANNEL_ENV, PARENT_ENV, ROOT_ENV, TIMEOUT_ENV};
}
