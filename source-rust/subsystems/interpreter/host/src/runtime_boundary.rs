// Boundary test verifying that `terminal-runtime` borrows produced Terminal
// storage directly without re-decoding via `TerminalProgram::load`.
// Cargo dependency boundaries between `compiler`, `omega`, `terminal-runtime`,
// and `terminal-interpreter` are enforced by `mbx xtask check-boundary`.

use crate::embedding::HostedTerminalProgram;
use crate::{
    TerminalDomainExitDelegation, TerminalFilesystemDelegation, TerminalNativeServiceDelegation,
    TerminalProgramLaunchDelegation, TerminalRuntimeError, TerminalRuntimeRequest,
};

fn bare_request(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
) -> TerminalRuntimeRequest<'_> {
    TerminalRuntimeRequest {
        entry: None,
        native_provider: None,
        native_services: TerminalNativeServiceDelegation::Unprovided,
        filesystem: TerminalFilesystemDelegation::Unprovided,
        x86_flags: None,
        cpu_features: None,
        memory_ordering: None,
        artifact,
        target: None,
        provisions: None,
        provider_proposal: None,
        work_budget: 0,
        domain_exit: TerminalDomainExitDelegation::Unprovided,
        output_limits: None,
        standard_input: None,
        clock: None,
        program_launch: TerminalProgramLaunchDelegation::Unprovided,
        guest_arguments: Vec::new(),
        containment: None,
    }
}

#[test]
fn runtime_borrows_the_produced_terminal_storage() {
    let module = terminal_psi::TerminalModule::declarations();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let produced =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let reopened =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap();

    // `TerminalProgram::borrow` refuses reopened bytes that lack host producer
    // trust; a re-decoding `TerminalProgram::load` path would bypass this check.
    let refused = HostedTerminalProgram::prepare(bare_request(&reopened));
    assert!(matches!(
        refused,
        Err(TerminalRuntimeError::InvalidProvision(message))
            if message.contains("host's authorization")
    ));

    let prepared = HostedTerminalProgram::prepare(bare_request(&produced)).unwrap();
    assert_eq!(
        prepared.program().terminal_psi(),
        produced.view().identity()
    );
}
