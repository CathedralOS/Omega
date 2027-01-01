// Hosted reference execution driver for already-produced Terminal Psi artifacts
// (`execute`, `execute_streaming`, `execute_sliced`).
//
// We admit the exact retained provisions from the native producer without
// rebuilding source or re-running Build, establish a private isolated host
// root, install host bindings and component providers, and invoke
// `terminal_interpreter`. `retained_vm_control` reconstructs a static VM
// control witness from an already-admitted image without instantiating the
// guest or consuming execution authority.
//
// We supply target-aware host integration only: we neither compile source nor
// implement language execution or native lowering.
//
// Why separate hosted Terminal runtime integration from `terminal-interpreter`
// and `compiler`? The engine under `source-rust/subsystems/interpreter/`
// executes Psi using target-neutral semantics, while the compiler produces the
// provisions this crate consumes. Keeping host integration here bridges
// target-specific retained provisions (`TerminalRuntimeProvisions`), isolated
// native provider processes (`native-provider-runtime`), and explicit host
// capability delegations (`TerminalDomainExitDelegation`,
// `TerminalFilesystemDelegation`, `TerminalNativeServiceDelegation`) into the
// target-neutral interpreter without pulling OS or process dependencies into
// the core engine.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "src/executable_installation.rs"]
pub mod executable_installation;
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
    pub use crate::executable_installation::{
        HostExecutableInstallationError, HostExecutableInstallationRequest,
        HostExecutableReceiverGate, NativeCodePlacementGate, admit_host_executable_artifact,
        wx_mode_from_os_mode, wx_mode_from_policy_tag, wx_mode_to_policy_tag,
    };
    pub use crate::execution::{
        EstablishedEntry, HostContext, HostedTerminalProgram, establish_host_entry,
        establish_private_entry_ram, execute_installed,
    };
    pub use crate::linux_arguments::LinuxStaticElfArguments;
    pub use crate::owned_provider::{
        OwnedProviderCandidate, OwnedProviderCarrierCheck, OwnedProviderCustodyState,
        OwnedProviderSlot, OwnedPsiProvider, OwnedPsiProviderRetirement, ProviderLoadPolicyInput,
        ProviderLoadRequest, ProviderLoaderImport, ProviderLoaderRegistry, ProviderReplaceOutcome,
        PsiProviderMember, PsiProviderRecord, compute_provider_bytes_digest,
        policy as owned_provider_policy, validate_load_provider_admission,
        validate_load_provider_policy, validate_owned_provider_carrier,
        validate_owned_provider_custody_op,
    };
    pub use native_provider_runtime::{
        DecodedNativeExport, DecodedNativeProviderImage, EntryPinGuard, InstalledNativeImage,
        NativeExportArg, NativeImageContainerFormat, NativeImageDecodeError,
        NativeImageInstallError, OsCodePlacement, OsCodePlacementError, OsCodePlacementPhase,
        OsWriteXorExecuteMode, StagedPlacementAccounting, StagedPlacementLedger,
        decode_self_contained_native_image, host_write_xor_execute_mode,
    };
}
pub use execution::{
    CohortTestEntry, CompilerChiInput, CompilerChiOrigin, CompilerDiagnosticRecord,
    CompilerDiagnosticSeverity, CompilerInMemoryChiExpr, CompilerInMemoryChiExprNode,
    CompilerInMemoryChiMachine, CompilerInMemoryChiModule, CompilerInMemoryChiOverflowPolicy,
    CompilerInMemoryChiScalarType, CompilerInMemoryChiSecrecy, CompilerInMemoryChiStmt,
    CompilerInMemoryChiStmtNode, CompilerInMemoryChiType, CompilerInvocationHost,
    CompilerInvocationOutcome, CompilerProviderOutcome, CompilerStatusCode,
    CompilerTargetArchitecture, CompilerTargetEnvironment, CompilerTargetOperatingSystem,
    DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS, InitialFiles, LoadedHostProvider,
    MAX_RUNTIME_PROGRAM_TIMEOUT_MS, ObservedFiles, ProviderInvokeError, ProviderLoadHostError,
    ProviderLoadHostRequest, ProviderLoaderHost, ProviderOperationContract,
    ProviderRetirementReport, ProviderStructuralParameter, RuntimeCallableByteSliceArgument,
    RuntimeProgramGrant, RuntimeProgramLaunchTable, TerminalClockEnvironment,
    TerminalClockSnapshot, TerminalCompilerInvocationDelegation, TerminalDomainExitDelegation,
    TerminalFilesystemDelegation, TerminalNativeServiceDelegation, TerminalOutputLimits,
    TerminalProgramLaunchDelegation, TerminalProviderLoaderDelegation, TerminalRuntimeContainment,
    TerminalRuntimeError, TerminalRuntimeObservation, TerminalRuntimeRequest,
    TerminalStandardInput, capture_host_cpu_features, capture_host_x86_flags,
    invoke_verified_psi_export, invoke_verified_psi_scalar_export,
    native_provider_realization_identity,
};
pub use native_provider_runtime::run_worker_if_requested as run_native_provider_worker_if_requested;
pub use terminal_interpreter::TerminalMemoryOrderingEnvironment;
pub use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus};

/// Reconstruct a static VM control witness for an already admitted image.
/// This neither instantiates the guest nor consumes execution authority.
pub fn retained_vm_control(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
) -> Result<String, TerminalRuntimeError> {
    let program =
        terminal_interpreter::TerminalProgram::borrow_admitted(artifact.view()).map_err(|_| {
            TerminalRuntimeError::InvalidProvision(
                "cannot retain VM control for an unadmitted image",
            )
        })?;
    program
        .synchronization_vm()
        .map_err(TerminalRuntimeError::Requirements)
}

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
    execution::execute_installed_mode(
        host,
        installation,
        std::num::NonZeroU64::MAX,
        execution::ObservationMode::Stream,
    )
}

pub fn execute_sliced(
    request: TerminalRuntimeRequest<'_>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = execution::HostedTerminalProgram::prepare(request)?;
    let installation = host.admit_runtime_supplies(None)?;
    execution::execute_installed(host, installation, quantum)
}
