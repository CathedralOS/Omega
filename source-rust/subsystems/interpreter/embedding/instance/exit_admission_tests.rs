// Unit tests verifying that `ProcessExit` admission rechecks program, domain, and demand before executing work.

use super::*;
use crate::engine::calls::frames::tests::{empty_program, publish_fixture};
use semantic_vocabulary::{
    EdgeId, ExternalCompletionKind, IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId,
};
use std::sync::Arc;
use terminal_psi::{BoundaryCompletion, BoundaryParameterKind, Terminator, ValueDeclaration};

#[test]
fn process_exit_rechecks_program_domain_and_requirement_before_work() {
    let mut fixture = empty_program();
    let previous = fixture.identity.semantic();
    let body = Arc::get_mut(&mut fixture).unwrap();
    let module = body.fixture_module_mut();
    let mut ids = std::mem::take(&mut module.identities).into_builder();
    let identity = ids.intern("core::ProcessExit::exit_process");
    module.identities = ids.snapshot();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let kind = ExternalCompletionKind::ProcessExit;
    let int = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let status = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::Integer(int),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    module
        .interfaces
        .boundary_machines
        .push(terminal_psi::BoundaryMachineDeclaration {
            id: boundary,
            identity,
            owner: terminal_psi::NominalDeclarationIdentity::new(identity),
            completion: BoundaryCompletion::External(kind),
            scalar_parameters: vec![status.scalar_type],
            scalar_secret_parameters: Vec::new(),
            parameter_order: vec![BoundaryParameterKind::Scalar],
            ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
        });
    let machine = &mut module.machines[0];
    machine.contract.parameters.push(status);
    machine
        .contract
        .parameter_order
        .push(BoundaryParameterKind::Scalar);
    machine.blocks[0].terminator = Terminator::ExternalCompletion {
        edge: EdgeId::new(1).unwrap(),
        boundary,
        kind,
        arguments: vec![status.id].into(),
        structural_arguments: vec![].into(),
        requirement_obligations: vec![].into(),
        frontier_lower_bound: vec![].into(),
    };
    let program = publish_fixture(body);
    let arguments = [TerminalScalarValue::Integer {
        scalar_type: int,
        value: IntegerValue::Signed(7),
    }];
    let instance = || {
        program
            .instantiate(crate::TerminalInstantiation {
                float_evaluation: Default::default(),
                scalar_arguments: &arguments,
                structural_inputs: Default::default(),
                installation: None,
                account: None,
                entry_results: None,
                scalar_application: None,
                scalar_admission: None,
            })
            .unwrap()
    };
    let first = instance();
    let mut second = instance();
    let grant = |owner: &TerminalInstance<'_, '_>| {
        TerminalProcessExitAdmission::admit_isolated_simulated_domain(owner, boundary).unwrap()
    };
    assert_eq!(
        second.bind_external_completion(boundary, grant(&first)),
        Err(TerminalBindingRejection::ExternalCompletionDomainMismatch { boundary })
    );
    let demand = crate::TerminalExternalCompletionDemand { boundary, kind };
    let valid = grant(&second);
    second.bind_external_completion(boundary, valid).unwrap();
    assert!(second.unbound_external_completions().next().is_none());

    // Simulate stale retained evidence without changing its map key.
    let mut stale = grant(&second);
    stale.program = previous;
    let mut swapped = grant(&second);
    swapped.demand.boundary = BoundaryMachineId::new(2).unwrap();
    let mut meter = terminal_work::WorkMeter::unbounded();
    for invalid in [grant(&first), stale, swapped] {
        let execution = second.execution.as_mut().unwrap();
        let original = execution
            .external_bindings
            .insert(boundary, invalid)
            .unwrap();
        assert_eq!(
            second.unbound_external_completions().collect::<Vec<_>>(),
            [demand]
        );
        assert_eq!(
            second.invoke(&mut meter),
            Err(TerminalInstanceError::UnboundExternalCompletions {
                missing: vec![demand]
            })
        );
        assert_eq!(meter.usage().total_units(), 0);
        assert!(!second.invoked);
        let _ = second
            .execution
            .as_mut()
            .unwrap()
            .external_bindings
            .insert(boundary, original);
    }
    assert!(matches!(
        second.invoke(&mut meter),
        Ok(TerminalExecutionStatus::ExternalCompletion(exit))
            if exit.boundary == boundary && exit.kind == kind && exit.return_code == 7
    ));
}
