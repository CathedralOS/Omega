/*
We drive hosted reference execution of an already-produced Terminal Psi
artifact (`execute`, `execute_sliced`).

Start at `execution/execution.rs`: we admit the exact retained provisions from the native
producer without rebuilding source or re-running Build, establish a private
isolated host root, install host bindings and component providers, and invoke
the Psi interpreter (`terminal_interpreter`). We supply target-aware host
integration only; we neither compile source nor implement language execution or
native lowering.
*/

/*
Why separate hosted Terminal runtime integration from `terminal-interpreter` and
`compiler`?

The engine under `source-rust/subsystems/interpreter/` executes Psi using
target-neutral semantics. The compiler produces the provisions that this
host integration crate consumes. We bridge target-specific retained
provisions (`TerminalRuntimeProvisions`),
isolated native provider processes (`native-provider-runtime`), and explicit
host capability delegations (`TerminalDomainExitDelegation`,
`TerminalFilesystemDelegation`, `TerminalNativeServiceDelegation`) into the
target-neutral interpreter.
*/

#![forbid(unsafe_code)]

#[path = "execution/execution.rs"]
mod execution;
mod linux_arguments;
mod owned_provider;

#[cfg(test)]
mod runtime_boundary;

/// Low-level host bindings and entry storage for embedders of the PSI interpreter.
pub mod embedding {
    pub use crate::execution::{
        EstablishedEntry, HostContext, HostedTerminalProgram, bind_numeric_import_slot,
        establish_host_entry, establish_private_entry_ram, execute_with_image_installation,
    };
    pub use crate::linux_arguments::LinuxStaticElfArguments;
    pub use crate::owned_provider::{
        OwnedPsiProvider, OwnedPsiProviderRetirement, PsiProviderMember, PsiProviderRecord,
    };
}
pub use execution::{
    ObservedFiles, TerminalClockEnvironment, TerminalClockSnapshot, TerminalDomainExitDelegation,
    TerminalFilesystemDelegation, TerminalNativeServiceDelegation, TerminalOutputLimits,
    TerminalRuntimeContainment, TerminalRuntimeError, TerminalRuntimeObservation,
    TerminalRuntimeRequest, capture_host_x86_flags, execute, execute_sliced,
};
pub use native_provider_runtime::run_worker_if_requested as run_native_provider_worker_if_requested;
pub use terminal_interpreter::TerminalMemoryOrderingEnvironment;
pub use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus};
