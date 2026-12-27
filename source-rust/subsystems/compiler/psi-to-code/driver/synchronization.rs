//! Screen the immutable input before native lowering. A lowered call still
//! needs provider admission. This check cannot authorize a binding or attest
//! to the generated instructions.
// Support module for `driver`: rejects unreviewed Psi rows across every body
// before component binding or target lowering begins.

use diagnostics::{Diagnostic, NativeRefusalKind};
use provider_admission::ExecutionEngine;
use semantic_vocabulary::MachineId;
use terminal_psi::{TargetMachineCallable, TerminalModule};

pub(super) fn admit_artifact(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    reached: &[MachineId],
    engine: ExecutionEngine,
) -> Result<(), Vec<Diagnostic>> {
    let module = artifact.semantic_module();
    let root = module
        .entry
        .or_else(|| reached.first().copied().map(TargetMachineCallable::Machine));
    let rejected = match engine {
        ExecutionEngine::Native => {
            let native_result = artifact.first_unreviewed_publication_row(root);
            if native_result.is_none() {
                // Warm the in-memory preparation admission cache while `TerminalModule`
                // is hot in memory so native publication avoids re-scanning later.
                let _ = artifact.admit_psi_preparation();
            }
            native_result
        }
        ExecutionEngine::Psi => terminal_codec::first_unreviewed_row(module, root),
    };
    if let Some((machine, tag)) = rejected {
        return Err(vec![
            Diagnostic::error(format!(
                "native synchronization admission refused machine {machine}, tag {tag}"
            ))
            .with_refusal_kind(NativeRefusalKind::NativeInputAdmissionFailed),
        ]);
    }
    Ok(())
}

pub(super) fn admit(
    module: &TerminalModule,
    reached: &[MachineId],
    engine: ExecutionEngine,
) -> Result<(), Vec<Diagnostic>> {
    // A cohort or exported component may have no default entry. The
    // execution scope has already selected its roots. Any member suffices
    // for the module membership check because we scan *every* body. This
    // never selects or changes the actual entry.
    let root = module
        .entry
        .or_else(|| reached.first().copied().map(TargetMachineCallable::Machine));
    let rejected = match engine {
        ExecutionEngine::Native => terminal_codec::first_unreviewed_publication_row(module, root),
        ExecutionEngine::Psi => terminal_codec::first_unreviewed_row(module, root),
    };
    if let Some((machine, tag)) = rejected {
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
        assert!(
            admit(
                &TerminalModule::declarations(),
                &[],
                ExecutionEngine::Native
            )
            .is_err()
        );
        assert!(admit(&TerminalModule::declarations(), &[], ExecutionEngine::Psi).is_err());
    }

    #[test]
    fn synchronization_screen_checks_default_and_component_roots() {
        let fixture_bytes = include_bytes!(
            "../tests/fixtures/physical_publication/positive/scalar_contract_route_exit/checked.psi"
        );
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(fixture_bytes)
            .expect("decode scalar fixture");
        let mut module = artifact.semantic_module().clone();
        assert!(admit(&module, &[], ExecutionEngine::Native).is_ok());
        assert!(admit(&module, &[], ExecutionEngine::Psi).is_ok());
        module.execution.suspension_call_plan_count = 1;
        assert!(admit(&module, &[], ExecutionEngine::Native).is_err());
        assert!(admit(&module, &[], ExecutionEngine::Psi).is_err());

        // Exports and cohorts can have an authorized root without a
        // default entry. Losing the default must never drop obligations.
        let root = module.machines[0].id;
        module.entry = None;
        assert!(admit(&module, &[root], ExecutionEngine::Native).is_err());
        module.execution.suspension_call_plan_count = 0;
        assert!(admit(&module, &[root], ExecutionEngine::Native).is_ok());
        assert!(admit(&module, &[], ExecutionEngine::Native).is_err());
        module.machines[0].blocks.clear();
        assert!(admit(&module, &[root], ExecutionEngine::Native).is_err());
    }

    #[test]
    fn checked_assembly_is_admitted_for_native_lowering_and_refused_for_psi() {
        let fixture_bytes = include_bytes!(
            "../tests/fixtures/physical_publication/positive/scalar_contract_route_exit/checked.psi"
        );
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(fixture_bytes)
            .expect("decode scalar fixture");
        let mut module = artifact.semantic_module().clone();
        module.machines[0].blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::RegisterAccess {
                    service: None,
                    event: terminal_psi::RegisterAccessEvent::CpuPause,
                },
            ));
        assert!(admit(&module, &[], ExecutionEngine::Native).is_ok());
        let psi_err = admit(&module, &[], ExecutionEngine::Psi).unwrap_err();
        assert!(
            psi_err[0].message.contains("tag 141"),
            "{}",
            psi_err[0].message
        );
    }
}
