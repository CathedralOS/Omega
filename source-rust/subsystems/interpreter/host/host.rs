/*
We drive hosted reference execution of an already-produced Terminal Psi
artifact (`execute`, `execute_sliced`).

We admit the exact retained provisions from the native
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

#[path = "src/execution/execution.rs"]
mod execution;
#[path = "src/linux_arguments.rs"]
mod linux_arguments;
#[path = "src/owned_provider.rs"]
mod owned_provider;
#[path = "retained-image/retained_image.rs"]
pub mod retained_image;

#[cfg(test)]
#[path = "src/runtime_boundary.rs"]
mod runtime_boundary;

/// Low-level host bindings and entry storage for embedders of the PSI interpreter.
pub mod embedding {
    pub use crate::execution::{
        EstablishedEntry, HostContext, HostedTerminalProgram, bind_numeric_import_slot,
        establish_host_entry, establish_private_entry_ram, execute_installed,
        execute_installed_strict_serial, execute_with_image_installation,
    };
    pub use crate::linux_arguments::LinuxStaticElfArguments;
    pub use crate::owned_provider::{
        OwnedPsiProvider, OwnedPsiProviderRetirement, PsiProviderMember, PsiProviderRecord,
    };
}
pub use execution::{
    CohortTestEntry, DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS, MAX_RUNTIME_PROGRAM_TIMEOUT_MS,
    ObservedFiles, RuntimeProgramGrant, RuntimeProgramLaunchTable, TerminalClockEnvironment,
    TerminalClockSnapshot, TerminalDomainExitDelegation, TerminalFilesystemDelegation,
    TerminalNativeServiceDelegation, TerminalOutputLimits, TerminalProgramLaunchDelegation,
    TerminalRuntimeContainment, TerminalRuntimeError, TerminalRuntimeObservation,
    TerminalRuntimeRequest, capture_host_cpu_features, capture_host_x86_flags,
};
pub use native_provider_runtime::run_worker_if_requested as run_native_provider_worker_if_requested;
pub use terminal_interpreter::TerminalMemoryOrderingEnvironment;
pub use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus};

pub fn execute(
    request: TerminalRuntimeRequest<'_>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_sliced(request, std::num::NonZeroU64::MAX)
}

pub fn execute_streaming(
    request: TerminalRuntimeRequest<'_>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = execution::HostedTerminalProgram::prepare(request)?;
    let installation = host.admit_runtime_supplies(None)?;
    execution::execute_installed_streaming(host, installation, std::num::NonZeroU64::MAX)
}

pub fn execute_sliced(
    request: TerminalRuntimeRequest<'_>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = execution::HostedTerminalProgram::prepare(request)?;
    let installation = host.admit_runtime_supplies(None)?;
    execution::execute_installed(host, installation, quantum)
}

pub fn execute_strict_serial(
    request: TerminalRuntimeRequest<'_>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_sliced_strict_serial(request, std::num::NonZeroU64::MAX)
}

pub fn execute_sliced_strict_serial(
    request: TerminalRuntimeRequest<'_>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = execution::HostedTerminalProgram::prepare(request)?;
    let installation = host.admit_runtime_supplies(None)?;
    execution::execute_installed_strict_serial(host, installation, quantum)
}
