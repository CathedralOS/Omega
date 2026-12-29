// Unit tests and shared minimal program fixtures for call frame suspension, retired homes, and storage-budget refusal.

use super::*;
use crate::boundary::results::{TerminalExecutionResult, TerminalStructuralResult};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::engine::execution::{CleanupContinuation, CompletedReturn};
use crate::storage::byte_sequences::{
    ByteSequenceView, binding::ByteSequenceBinding, storage::ByteSequenceStorage,
};
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationAccountingError, EvaluationMeasurementIdentity,
    EvaluationResource, TerminalStorageScheduleIdentity,
};
use semantic_vocabulary::{BlockId, ClaimId, ContractId, EdgeId, StructuralTypeId};
use std::sync::Arc;
use terminal_psi::{
    Block, MachineContract, RegisterTargetApplicability, StructuralResultClaimBinding,
    TerminalMachine, TerminalModule, Terminator,
};

pub(crate) fn publish_fixture(
    program: &AdmittedTerminalProgram<'_>,
) -> crate::TerminalProgram<'static> {
    let module = (**program.catalogs).clone();
    let optimization =
        terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    crate::TerminalProgram::retain(artifact.retain_code()).unwrap()
}

pub(crate) fn empty_program() -> Arc<AdmittedTerminalProgram<'static>> {
    let machine = MachineId::new(1).unwrap();
    let entry = BlockId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: machine,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry,
        blocks: vec![Block {
            assembly_exit: None,
            id: entry,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: Default::default(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: terminal_psi::MachineContract {
            selected_application: Default::default(),
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Unit,
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    });
    Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ))
}

#[test]
fn repeated_literals_keep_their_home_but_nested_calls_get_distinct_storage() {
    use semantic_vocabulary::{OperationId, StructuralPlaceKind};
    use terminal_psi::{Operation, OperationKind, OperationResult, StructuralPlaceDeclaration};

    let mut program = empty_program();
    let machine = &mut Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut()
        .machines[0];
    let literal = PlaceId::new(3).unwrap();
    let local = PlaceId::new(4).unwrap();
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    machine.structural_places = vec![
        StructuralPlaceDeclaration {
            id: literal,
            kind: StructuralPlaceKind::ByteSequenceLiteral {
                declaration_ordinal: 0,
                structural_type: structural_type_id,
            },
        },
        StructuralPlaceDeclaration {
            id: local,
            kind: StructuralPlaceKind::TrivialAffineLocal {
                declaration_ordinal: 1,
                structural_type: structural_type_id,
                construction: None,
            },
        },
    ]
    .into();
    let bytes = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::EstablishByteSequenceLiteral {
            destination: literal,
            bytes: vec![72],
            qualifications: Vec::new(),
        },
    );
    let trivial = Operation::unsuspended(
        OperationId::new(2).unwrap(),
        OperationResult::Unit,
        OperationKind::EstablishTrivialAffineLocal { destination: local },
    );
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let establish = |execution: &mut TerminalExecution<'_>| {
        execution
            .execute_establish_byte_sequence_literal(&bytes)
            .unwrap();
        execution
            .execute_establish_trivial_affine_local(&trivial)
            .unwrap();
        let ids = [literal, local].map(|place| {
            execution
                .structural_values
                .get(&place)
                .unwrap()
                .opaque_identity
        });
        execution
            .execute_establish_byte_sequence_literal(&bytes)
            .unwrap();
        assert_eq!(
            execution
                .structural_values
                .get(&literal)
                .unwrap()
                .opaque_identity,
            ids[0]
        );
        ids
    };
    let outer = establish(&mut execution);
    execution
        .suspend_with(SuspendedCallResult::Unit, Vec::new())
        .unwrap();
    let inner = establish(&mut execution);
    assert_ne!(outer[0], outer[1]);
    assert_ne!(inner[0], inner[1]);
    assert!(inner.iter().all(|id| !outer.contains(id)));
    for (place, id) in [literal, local].into_iter().zip(outer) {
        assert_eq!(
            execution
                .call_stack
                .get(0)
                .unwrap()
                .structural_values
                .get(&place)
                .unwrap()
                .opaque_identity,
            id
        );
    }
}

#[test]
fn retired_producers_belong_to_the_call_that_created_them() {
    let mut execution = TerminalExecution::start_with_program(
        empty_program(),
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let place = PlaceId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let outer = TerminalStructuralValue::minted(50, structural_type_id, Vec::new());
    let inner = TerminalStructuralValue::minted(51, structural_type_id, Vec::new());
    execution
        .retired_structural_homes
        .push((place, outer.clone(), None));
    execution
        .suspend_with(SuspendedCallResult::Unit, Vec::new())
        .unwrap();
    assert!(execution.retired_structural_homes.is_empty());
    execution
        .retired_structural_homes
        .push((place, inner, None));
    execution
        .finish_return(CompletedReturn::plain(TerminalExecutionResult::Unit))
        .unwrap();
    assert_eq!(execution.retired_structural_homes.len(), 1);
    assert_eq!(execution.retired_structural_homes[0].1, outer);
}

#[test]
fn refused_cleanup_frame_retains_outgoing_backing_and_claims() {
    let sponsor = BuildEvaluationSponsor::new_with_measurement(
        BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 1, 100, 100, 100).unwrap(),
        EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        },
    )
    .unwrap();
    let account = sponsor
        .begin_invocation(sponsor.measurement(), 100)
        .unwrap();
    let mut execution = TerminalExecution::start_with_program(
        empty_program(),
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        Some(account.clone()),
    )
    .unwrap();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let value = TerminalStructuralValue::minted(42, structural_type, Vec::new());
    let claim = ClaimId::new(1).unwrap();
    let mut outgoing = CompletedReturn::plain(TerminalExecutionResult::Structural(
        TerminalStructuralResult {
            value: value.clone(),
            claims: vec![claim],
            observation_home: None,
        },
    ));
    outgoing.returned_claims = vec![StructuralResultClaimBinding {
        claim,
        path: [].into(),
    }];
    outgoing.byte_sequence = Some(ByteSequenceBinding::Immutable(ByteSequenceView::new(
        ByteSequenceStorage::copy(b"retained", Some(&account)).unwrap(),
    )));
    assert_eq!(sponsor.live_payload_bytes(), 8);
    assert!(matches!(
        execution.suspend_with(
            SuspendedCallResult::OwnedCleanups {
                remaining: Vec::new().into_iter(),
                continuation: CleanupContinuation::Return(outgoing),
            },
            Vec::new(),
        ),
        Err(TerminalInterpretError::Storage(
            EvaluationAccountingError::BudgetExhausted(EvaluationResource::LiveStorage)
        ))
    ));
    assert_eq!(
        sponsor.live_payload_bytes(),
        8,
        "failed activation retains outgoing storage"
    );
    assert_eq!(sponsor.live_storage_cells(), 1);
    assert!(execution.call_stack.is_empty());
    assert_eq!(execution.next_operation, 0);
    let Some(SuspendedCallResult::OwnedCleanups {
        continuation: CleanupContinuation::Return(retained),
        ..
    }) = &execution.failed_call_result
    else {
        panic!("refused capture must retain the exact cleanup continuation");
    };
    assert_eq!(
        retained.returned_claims,
        [StructuralResultClaimBinding {
            claim,
            path: [].into()
        }]
    );
    let TerminalExecutionResult::Structural(result) = &retained.value else {
        panic!("outgoing structural result was lost");
    };
    assert_eq!(result.claims, [claim]);
    assert_eq!(result.value.opaque_identity, 42);
    let Some(ByteSequenceBinding::Immutable(bytes)) = &retained.byte_sequence else {
        panic!("outgoing bytes were lost");
    };
    assert_eq!(bytes.bytes(), b"retained");
    drop(execution);
    assert_eq!(sponsor.live_payload_bytes(), 0);
    assert_eq!(sponsor.live_storage_cells(), 0);
}
