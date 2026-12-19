// Resource-bounded native child execution with owned process-tree cleanup.
//
// We wrap native child processes so every invocation runs inside an OS process
// container before any child instruction executes (a Unix process group via
// `CommandExt::process_group` and `libc::killpg`, a low-RSS `memfd` trampoline
// on Linux, or a suspended-start Windows Job Object). Across that boundary we
// close unretained ambient descriptors across `exec`, enforce CPU/memory/file/
// process ceilings, and terminate and reap the entire descendant container
// before returning or on drop.
//
// We split the crate into three linear layers plus one Linux isolation helper:
// - `preparation` (`BoundedProcessPrepared`, `BoundedProcessLimits`) validates
//   command argument/environment ceilings (4,096 args, 1,024 env entries,
//   4 MiB total configuration bytes), resource-limit consistency, and explicit
//   `Null` or `Piped` disposition on all three standard streams before spawn.
// - `process_child` (`BoundedProcessChild`, `BoundedProcessCompletion`) owns
//   container creation, descriptor hygiene, optional kernel resource-usage
//   collection (`wait4` on Unix, `GetProcessTimes` / `GetProcessMemoryInfo` /
//   `QueryProcessCycleTime` on Windows), and container termination/reaping.
//   `ToolCommandChild` reuses this same native container owner for trusted
//   build tools with caller-configured file streams and resource policy,
//   exposing primary exit separately before closing remaining workers.
// - `bounded_process` (`run_bounded_process`, `run_bounded_process_truncating`,
//   `BoundedCaptureBudget`) drives concurrent stdin transfer and bounded
//   stdout/stderr capture under a single wall-clock deadline with reserved
//   cleanup time.

// Scope boundary: these controls bound concrete host resources and descendant
// cleanup; they do not provide general filesystem, executable, credential, or
// network sandboxing. The one filesystem exception is `private_root`, which on
// Linux runs an executable inside an empty private tmpfs user/mount namespace
// so the guest cannot reach host paths at all.

#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "bounded_process/bounded_process.rs"]
mod bounded_process;
mod preparation;
#[path = "private_root/private_root.rs"]
mod private_root;
#[path = "process_child/process_child.rs"]
mod process_child;

pub use bounded_process::{
    BoundedCaptureBudget, BoundedCaptureLimits, BoundedProcessInput, BoundedProcessOutput,
    BoundedProcessRunError, BoundedProcessTruncatedOutput, run_bounded_process,
    run_bounded_process_truncating,
};
pub use preparation::{BoundedProcessLimits, BoundedProcessPrepared};
pub use private_root::{
    PrivateFilesystemFiles, PrivateFilesystemOutputs, PrivateFilesystemPurpose,
};
pub use process_child::{
    BoundedProcessChild, BoundedProcessCompletion, BoundedProcessExitStatus, ProcessLimit,
    ProcessResourceUsage, ToolCommandChild,
};

pub use bounded_process::capture_child as capture_bounded_child;
#[cfg(unix)]
pub use process_child::descriptors::mark_ambient_close_on_exec;
