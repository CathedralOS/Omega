//! Screen the immutable input before native lowering. A lowered call still
//! needs provider admission. This check cannot authorize a binding or attest
//! to the generated instructions.

use diagnostics::{Diagnostic, NativeRefusalKind};
use semantic_vocabulary::MachineId;
use terminal_psi::{TargetMachineCallable, TerminalModule};

pub(super) fn admit(module: &TerminalModule, reached: &[MachineId]) -> Result<(), Vec<Diagnostic>> {
    // A cohort or exported component may have no default entry. The
    // execution scope has already selected its roots. Any member suffices
    // for the module membership check because we scan *every* body. This
    // never selects or changes the actual entry.
    let root = module
        .entry
        .or_else(|| reached.first().copied().map(TargetMachineCallable::Machine));
    if let Some((machine, tag)) = terminal_codec::first_disallowed_ordinary_row(module, root) {
        return Err(vec![
            Diagnostic::error(format!(
                "native synchronization admission refused machine {machine}, tag {tag}"
            ))
            .with_refusal_kind(NativeRefusalKind::NativeInputAdmissionFailed),
        ]);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_empty_component_has_no_authorized_root() {
        assert!(admit(&TerminalModule::declarations(), &[]).is_err());
    }

    #[test]
    fn ordinary_features_are_admitted_while_malformed_bodies_are_refused() {
        let fixture_bytes = include_bytes!(
            "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(fixture_bytes)
            .expect("decode scalar fixture");
        let mut module = artifact.semantic_module().clone();
        module.execution.suspension_call_plan_count = 1;
        assert!(admit(&module, &[]).is_ok());

        module.machines[0].blocks.clear();
        assert!(admit(&module, &[]).is_err());
    }
}
