use super::*;
use crate::engine::calls::frames::tests::empty_program;
use crate::storage::byte_sequences::{
    ByteSequenceView, binding::ByteSequenceBinding, storage::ByteSequenceStorage,
};

#[test]
fn cleanup_preflight_reserves_only_changes_and_releases_them_on_yield_or_failure() {
    use crate::engine::execution::TerminatorFlow;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use terminal_psi::{TerminalAffineCleanupAction::RetireHome, Terminator};
    use terminal_work::WorkMeter;

    // The frame and its three homes leave room for exactly one staged retirement.
    let measurement = EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
    };
    let sponsor = BuildEvaluationSponsor::new_with_measurement(
        BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 5, 100, 100, 100).unwrap(),
        measurement,
    )
    .unwrap();
    let account = sponsor.begin_invocation(measurement, 100).unwrap();
    let mut execution = TerminalExecution::start_with_program(
        empty_program(),
        &[],
        Default::default(),
        None,
        Some(account),
    )
    .unwrap();
    let first = PlaceId::new(1).unwrap();
    let second = PlaceId::new(2).unwrap();
    let linear = PlaceId::new(3).unwrap();
    let value = TerminalStructuralValue::minted(42, StructuralTypeId::new(1).unwrap(), Vec::new());
    execution
        .structural_values
        .insert(first, value.clone())
        .unwrap();
    execution
        .structural_values
        .insert(second, value.clone())
        .unwrap();
    execution
        .linear_homes
        .insert(linear, value.clone())
        .unwrap();
    let target = execution.current;
    let jump = |cleanup_actions| Terminator::Jump {
        edge: EdgeId::new(1).unwrap(),
        target,
        arguments: vec![],
        erased_arguments: vec![],
        erased_proof_arguments: vec![],
        structural_arguments: vec![],
        cleanup_actions,
    };
    let mut meter = WorkMeter::with_budget(0);
    assert!(matches!(
        execution.settle_jump(
            &jump(vec![RetireHome(first), RetireHome(second)]),
            &mut meter
        ),
        Err(TerminalInterpretError::Storage(_))
    ));
    assert!(matches!(
        execution.settle_jump(&jump(vec![RetireHome(first), RetireHome(first)]), &mut meter),
        Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(place)) if place == first
    ));
    let edge = jump(vec![RetireHome(linear)]);
    assert!(matches!(
        execution.settle_jump(&edge, &mut meter).unwrap(),
        TerminatorFlow::Yield(crate::TerminalExecutionStatus::SponsorExhausted(_))
    ));
    assert_eq!(execution.structural_values.get(&first), Some(&value));
    assert_eq!(execution.structural_values.get(&second), Some(&value));
    assert_eq!(execution.linear_homes.get(&linear), Some(&value));
    assert_eq!(sponsor.live_storage_cells(), 4);

    // A duplicate outside an empty schedule must still refuse the edge.
    execution.linear_homes.insert(first, value).unwrap();
    assert!(matches!(
        execution.settle_jump(&jump(vec![]), &mut meter),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
    execution.linear_homes.remove(&first);
    meter.replenish(100).unwrap();
    assert!(matches!(
        execution.settle_jump(&edge, &mut meter).unwrap(),
        TerminatorFlow::Continue
    ));
    assert!(!execution.linear_homes.contains_key(&linear));
    assert_eq!(sponsor.live_storage_cells(), 3);
}

fn byte_arrival(
    bytes: &[u8],
    erase: bool,
) -> (
    TerminalExecution<'static>,
    StructuralParameterDeclaration,
    StructuralArgument,
    TerminalStructuralValue,
    EdgeId,
) {
    use semantic_vocabulary::{DomainSemanticId, StructuralDomainId};
    use terminal_psi::{
        Block, ByteSequenceCarrier, ByteSequencePredicate, StructuralDomainDeclaration,
        StructuralPlaceDeclaration, StructuralQualificationChange, StructuralTypeDeclaration,
        TerminalIdentityIndex, Terminator,
    };
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let domain = StructuralDomainId::new(1).unwrap();
    let source = PlaceId::new(1).unwrap();
    let destination = PlaceId::new(2).unwrap();
    let target = BlockId::new(2).unwrap();
    let edge = EdgeId::new(1).unwrap();
    let parameter = StructuralParameterDeclaration {
        place: destination,
        position: 0,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::Owned,
        qualifications: if erase { Vec::new() } else { vec![domain] },
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    };
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: structural_type,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
            scalar_restriction: None,
            requires: Vec::new(),
        });
    module
        .types
        .structural_domains
        .push(StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(0),
            carrier: structural_type,
            subject_identity: TerminalIdentityIndex(0),
            content_projection: None,
            byte_predicate: Some(ByteSequencePredicate::NoNul),
            establishment_routes: None,
            access_policy: None,
        });
    let machine = &mut module.machines[0];
    machine.structural_places.extend([
        StructuralPlaceDeclaration {
            id: source,
            kind: StructuralPlaceKind::ByteSequenceLiteral {
                declaration_ordinal: 0,
                structural_type,
            },
        },
        StructuralPlaceDeclaration {
            id: destination,
            kind: StructuralPlaceKind::BlockParameter {
                block: target,
                position: 0,
            },
        },
    ]);
    let argument = StructuralArgument::whole(source, StructuralAccess::Owned);
    machine.blocks[0].terminator = Terminator::Jump {
        edge,
        target,
        arguments: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: vec![argument.clone()],
        cleanup_actions: Vec::new(),
    };
    let mut block = Block::plain(
        target,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(2).unwrap(),
            cleanup_actions: Vec::new(),
        },
    );
    block.structural_parameters.push(parameter.clone());
    machine.blocks.push(block);
    module
        .types
        .structural_qualification_changes
        .push(StructuralQualificationChange {
            machine: machine.id,
            edge,
            argument_ordinal: 0,
            source,
            destination,
            establishments: Vec::new(),
        });
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let source_value = TerminalStructuralValue::minted(
        37,
        structural_type,
        if erase { vec![domain] } else { Vec::new() },
    );
    execution
        .structural_values
        .insert(source, source_value.clone())
        .unwrap();
    execution
        .byte_sequence_values
        .insert(
            source,
            ByteSequenceBinding::Immutable(
                ByteSequenceView::new(ByteSequenceStorage::copy(bytes, None).unwrap())
                    .with_descriptor_home(source_value.clone()),
            ),
        )
        .unwrap();
    let arrived = execution
        .present_arrival_memberships(edge, &parameter, &argument, source_value)
        .unwrap();
    (execution, parameter, argument, arrived, edge)
}

#[test]
fn byte_descriptor_arrivals_present_exact_cast_memberships_before_comparison() {
    for erase in [false, true] {
        let (execution, parameter, argument, arrived, edge) = byte_arrival(b"foo/bar", erase);
        let (value, binding) = execution
            .prepare_owned_byte_descriptor_argument(&parameter, &argument, &arrived, Some(edge))
            .unwrap()
            .unwrap();
        assert_eq!(value, arrived);
        assert_eq!(value.opaque_identity, 37);
        assert_eq!(value.qualifications, parameter.qualifications);
        assert_eq!(binding.snapshot(&execution).unwrap().bytes(), b"foo/bar");
        assert!(
            execution
                .prepare_owned_byte_descriptor_argument(&parameter, &argument, &arrived, None,)
                .is_err(),
            "ordinary calls do not apply another edge's cast"
        );
        assert!(
            execution
                .prepare_owned_byte_descriptor_argument(
                    &parameter,
                    &argument,
                    &arrived,
                    Some(EdgeId::new(2).unwrap()),
                )
                .is_err(),
            "another edge cannot donate its membership change"
        );
    }
}

#[test]
fn byte_descriptors_carry_ordinary_domains_only_from_checked_arrivals() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm};
    let (mut execution, parameter, argument, arrived, edge) = byte_arrival(b"room", false);
    let module = std::sync::Arc::get_mut(&mut execution.program)
        .unwrap()
        .fixture_module_mut();
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let domain = &mut module.types.structural_domains[0];
    domain.byte_predicate = None;
    domain.predicate = Some(terminal_psi::StructuralDomainPredicate {
        subject: PlaceId::new(1).unwrap(),
        proposition: Proposition::Equal(
            ScalarTerm::ViewExtent {
                root: PlaceId::new(1).unwrap(),
                path: Vec::new(),
                scalar_type: count,
            },
            ScalarTerm::integer(count, IntegerValue::Unsigned(4)).unwrap(),
        ),
    });
    let mut borrowed = parameter.clone();
    borrowed.access = StructuralAccess::SharedBorrow;
    let source = StructuralArgument::whole(argument.place, StructuralAccess::SharedBorrow);
    let refused = match execution.prepare_byte_descriptor_argument(&borrowed, &source) {
        Err(refused) => refused,
        Ok(_) => panic!("four bytes alone cannot add a named domain at a call"),
    };
    assert!(
        format!("{refused:?}").contains("byte descriptor lacks its declared qualifications"),
        "{refused:?}"
    );
    let (value, binding) = execution
        .prepare_owned_byte_descriptor_argument(&parameter, &argument, &arrived, Some(edge))
        .unwrap()
        .unwrap();
    assert_eq!(value.qualifications, parameter.qualifications);
    execution
        .structural_values
        .insert(parameter.place, value.clone())
        .unwrap();
    execution
        .byte_sequence_values
        .insert(parameter.place, binding)
        .unwrap();
    let source = StructuralArgument::whole(parameter.place, StructuralAccess::SharedBorrow);
    let (passed, binding) = execution
        .prepare_byte_descriptor_argument(&borrowed, &source)
        .unwrap()
        .unwrap();
    assert_eq!(passed.qualifications, value.qualifications);
    assert_eq!(passed.opaque_identity, value.opaque_identity);
    assert_eq!(binding.snapshot(&execution).unwrap().bytes(), b"room");
}

#[test]
fn byte_descriptor_arrival_checks_actual_bytes_identity_and_access() {
    for invalid in 0..6 {
        let bytes: &[u8] = if invalid == 0 {
            b"foo\0bar"
        } else {
            b"foo/bar"
        };
        let (mut execution, mut parameter, mut argument, mut arrived, edge) =
            byte_arrival(bytes, false);
        match invalid {
            0 => {}
            1 => arrived.opaque_identity += 1,
            2 => arrived.structural_type = StructuralTypeId::new(2).unwrap(),
            3 => argument.access = StructuralAccess::SharedBorrow,
            4 => {
                execution.byte_sequence_values.remove(&argument.place);
            }
            5 => parameter.multiplicity = StructuralMultiplicity::Affine,
            _ => unreachable!(),
        }
        assert!(
            execution
                .prepare_owned_byte_descriptor_argument(
                    &parameter,
                    &argument,
                    &arrived,
                    Some(edge),
                )
                .is_err(),
            "malformed case {invalid} must retain its independent check"
        );
    }
}

#[test]
fn byte_descriptor_arrival_requires_the_exact_unique_change_row() {
    for invalid in 0..4 {
        let (mut execution, parameter, argument, arrived, edge) = byte_arrival(b"foo/bar", false);
        let module = std::sync::Arc::get_mut(&mut execution.program)
            .unwrap()
            .fixture_module_mut();
        let changes = &mut module.types.structural_qualification_changes;
        match invalid {
            0 => changes[0].argument_ordinal = 1,
            1 => changes[0].source = PlaceId::new(3).unwrap(),
            2 => changes[0].destination = PlaceId::new(3).unwrap(),
            3 => changes.push(changes[0].clone()),
            _ => unreachable!(),
        }
        assert!(
            execution
                .prepare_owned_byte_descriptor_argument(
                    &parameter,
                    &argument,
                    &arrived,
                    Some(edge),
                )
                .is_err(),
            "incorrect change row {invalid} cannot authorize presentation"
        );
    }
}
