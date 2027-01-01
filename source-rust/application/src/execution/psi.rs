// Executes a retained Psi artifact against its target's admitted provisions in streaming, captured, or profiled mode.
use super::compilation::RunProduct;
use terminal_runtime::{
    TerminalDomainExitDelegation, TerminalNativeServiceDelegation, TerminalRuntimeError,
    TerminalRuntimeObservation, TerminalRuntimeRequest,
};

pub(super) enum Output {
    Stream,
    CaptureStreams,
    Capture,
}

pub(super) fn execute(
    report: &RunProduct,
    input: Option<terminal_runtime::TerminalStandardInput<'static>>,
    psi_work_budget: u64,
    directories: platform_custody::directory_mappings::DirectoryMappings,
    program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    allow_compiler_invocation: bool,
    allow_provider_loader: bool,
    guest_arguments: Vec<String>,
    output: Output,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let target = report.target.target_name();
    let program = report
        .artifact()
        .ok_or(TerminalRuntimeError::InvalidProvision(
            "run lost its produced Psi artifact before execution",
        ))?;
    let runtime = report.runtime();
    // Every standalone run (source, contained saved Psi, and trusted saved Psi)
    // shares one directory-grant resolution with no fallback to the raw host
    // filesystem or an unconfinable native sponsor, so any required provider
    // that cannot honor these grants is refused before guest effects.
    let filesystem = super::contained::standalone_filesystem(directories)?;
    if let Some(contained) = report.contained() {
        return super::contained::execute(
            contained,
            program.artifact,
            target,
            runtime.map(|provisions| provisions.execution()),
            input,
            psi_work_budget,
            filesystem,
            program_launch,
            guest_arguments,
        );
    }
    let compiler_host = allow_compiler_invocation
        .then(super::compiler_invocation::ToolchainCompilerInvocationHost::new);
    let compiler_invocation = match compiler_host.as_ref() {
        Some(host) => terminal_runtime::TerminalCompilerInvocationDelegation::Granted(host),
        None => terminal_runtime::TerminalCompilerInvocationDelegation::Unprovided,
    };
    let provider_loader = if allow_provider_loader {
        terminal_runtime::TerminalProviderLoaderDelegation::Granted(std::rc::Rc::new(
            super::provider_loader::ToolchainProviderLoaderHost::new(),
        ))
    } else {
        terminal_runtime::TerminalProviderLoaderDelegation::Unprovided
    };
    let request = TerminalRuntimeRequest {
        entry: None,
        filesystem,
        native_services: TerminalNativeServiceDelegation::Unprovided,
        native_provider: None,
        x86_flags: terminal_runtime::capture_host_x86_flags(target)?,
        cpu_features: terminal_runtime::capture_host_cpu_features(target),
        memory_ordering: terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(
            target,
        ),
        provider_proposal: None,
        artifact: program.artifact,
        target: Some(target),
        provisions: runtime.map(|provisions| provisions.execution()),
        work_budget: psi_work_budget,
        domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
        output_limits: None,
        standard_input: input,
        clock: Some(terminal_runtime::TerminalClockEnvironment::Host),
        program_launch,
        compiler_invocation,
        provider_loader,
        guest_arguments: guest_arguments.into_iter().map(Into::into).collect(),
        containment: None,
    };
    match output {
        Output::Stream => {
            terminal_runtime::retained_image::execute_streaming(request, program.image)
        }
        Output::CaptureStreams => {
            terminal_runtime::retained_image::execute_outputs(request, program.image)
        }
        Output::Capture => terminal_runtime::retained_image::execute(request, program.image),
    }
}
