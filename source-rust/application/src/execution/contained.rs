// Support submodule for `execution`: runs untrusted saved `.psi` artifacts on the contained interpretation route with bounded output, storage, and live-wait ceilings.

use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity, TerminalStorageScheduleIdentity,
};
use terminal_runtime::{
    TerminalClockEnvironment, TerminalDomainExitDelegation, TerminalFilesystemDelegation,
    TerminalNativeServiceDelegation, TerminalOutputLimits, TerminalRuntimeContainment,
    TerminalRuntimeError, TerminalRuntimeObservation, TerminalRuntimeRequest,
};

/// Output a contained guest may produce before it is stopped.
pub(crate) const CONTAINED_OUTPUT_LIMITS: TerminalOutputLimits = TerminalOutputLimits {
    stdout_bytes: 16 << 20,
    stderr_bytes: 16 << 20,
    combined_bytes: 32 << 20,
};
/// Live interpreter storage a contained guest may hold at once.
pub(crate) const CONTAINED_LIVE_STORAGE_CELLS: u64 = 1 << 22;
pub(crate) const CONTAINED_LIVE_PAYLOAD_BYTES: u64 = 256 << 20;
/// Total time a contained guest may spend in live clock waits.
pub(crate) const CONTAINED_LIVE_WAIT_NANOSECONDS: u64 = 60_000_000_000;

/// The standalone Product grant (`wiki/spec/build/command_line.md#runtime-directory-mappings`):
/// the caller's working directory read/write at `/`, unless explicit run
/// directory mappings replace it. Mapped directories confine every path
/// beneath their retained handles across every supported host.
pub(super) fn standalone_filesystem(
    mut directories: platform_custody::directory_mappings::DirectoryMappings,
) -> Result<TerminalFilesystemDelegation, TerminalRuntimeError> {
    if directories.is_empty() {
        let unavailable = |error: std::io::Error| TerminalRuntimeError::MissingProvision {
            capability: "working directory mount",
            reason: error.to_string().into(),
        };
        let working_directory = std::env::current_dir().map_err(unavailable)?;
        directories
            .grant(
                &working_directory,
                "/",
                platform_custody::directory_mappings::DirectoryAccess::ReadWrite,
            )
            .map_err(unavailable)?;
    }
    Ok(TerminalFilesystemDelegation::Mapped(directories))
}

// Contained saved `.psi` runs are never given a native provider, native
// services, or host components; all resource limits flow through
// `BuildEvaluationSponsor` + `TerminalRuntimeContainment`.
pub(super) fn execute(
    contained: &psi_authorization::ContainedTerminalArtifact,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    target: &str,
    provisions: Option<&published_runtime_input::RuntimeExecutionProvisions>,
    input: Option<terminal_runtime::TerminalStandardInput<'static>>,
    psi_work_budget: u64,
    filesystem: TerminalFilesystemDelegation,
    program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    guest_arguments: Vec<String>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let refused =
        |_| TerminalRuntimeError::InvalidProvision("contained run limits are not admissible");
    let measurement = EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
    };
    let limits = BuildEvaluationSponsorLimits::new(
        psi_work_budget,
        1,
        1,
        1,
        CONTAINED_LIVE_STORAGE_CELLS,
        CONTAINED_LIVE_PAYLOAD_BYTES,
        CONTAINED_LIVE_STORAGE_CELLS,
        CONTAINED_LIVE_PAYLOAD_BYTES,
    )
    .ok_or(TerminalRuntimeError::InvalidProvision(
        "contained run limits are not admissible",
    ))?;
    let sponsor =
        BuildEvaluationSponsor::new_with_measurement(limits, measurement).map_err(refused)?;
    let account = sponsor
        .begin_invocation(sponsor.measurement(), psi_work_budget)
        .map_err(refused)?;
    terminal_runtime::execute(TerminalRuntimeRequest {
        entry: None,
        native_provider: None,
        native_services: TerminalNativeServiceDelegation::Unprovided,
        filesystem,
        x86_flags: None,
        cpu_features: None,
        memory_ordering: terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(
            target,
        ),
        artifact,
        target: Some(target),
        provisions,
        provider_proposal: None,
        work_budget: psi_work_budget,
        domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
        output_limits: Some(CONTAINED_OUTPUT_LIMITS),
        standard_input: input,
        clock: Some(TerminalClockEnvironment::HostWithin {
            remaining_wait_nanoseconds: CONTAINED_LIVE_WAIT_NANOSECONDS,
        }),
        program_launch,
        compiler_invocation: terminal_runtime::TerminalCompilerInvocationDelegation::Unprovided,
        provider_loader: terminal_runtime::TerminalProviderLoaderDelegation::Unprovided,
        guest_arguments: guest_arguments.into_iter().map(Into::into).collect(),
        containment: Some(TerminalRuntimeContainment {
            artifact: contained,
            account: &account,
        }),
    })
}
