// Unit tests for block-entry claim binding, owned-source retirement, cleanup preflight accounting, arrival casts, and loop-header borrow retirement.

use super::*;
use crate::engine::calls::frames::tests::empty_program;
use crate::storage::byte_sequences::{
    ByteSequenceView, binding::ByteSequenceBinding, storage::ByteSequenceStorage,
};

#[test]
fn entry_claims_follow_active_paths_and_preserve_unbound_identities() {
    use terminal_psi::{EntryClaim, StructuralPathSegment::FixedIndex};

    let parameter = |raw| StructuralParameterDeclaration {
        place: PlaceId::new(raw).unwrap(),
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let parameters = [parameter(1), parameter(2), parameter(3)];
    let id = |raw| ClaimId::new(raw).unwrap();
    let binding = |raw, index| EntryClaim {
        claim: id(raw),
        input: parameters[0].place,
        path: vec![FixedIndex(index)].into(),
    };
    let first = binding(4, 1);
    let second = binding(5, 2);
    let arrived = |owner, index| {
        LiveClaim::at(
            PlaceId::new(owner).unwrap(),
            vec![FixedIndex(index)],
            StructuralMultiplicity::Affine,
        )
    };
    let claims = crate::SortedIdMap::from([
        (id(1), arrived(1, 2)),
        (id(2), arrived(2, 1)),
        (id(3), arrived(1, 1)),
    ]);
    let mut inactive = binding(6, 3);
    inactive.input = parameters[2].place;
    let bound = bind_block_entry_claims(
        claims,
        &parameters,
        &[first.clone(), inactive, second.clone()],
        |row| Ok(row.claim != id(6)),
    )
    .unwrap();
    assert_eq!(bound[&id(4)], arrived(1, 1));
    assert_eq!(bound[&id(5)], arrived(1, 2));
    assert_eq!(bound[&id(2)], arrived(2, 1));
    assert_eq!(
        bind_block_entry_claims(bound.clone(), &parameters, &[], |_| unreachable!()).unwrap(),
        bound
    );

    let reject = |claim, bindings: &[EntryClaim], active| {
        let claims = crate::SortedIdMap::from([(id(1), claim)]);
        assert_eq!(
            bind_block_entry_claims(claims, &parameters, bindings, |_| Ok(active)),
            Err(TerminalInterpretError::ClaimTransferMismatch)
        );
    };
    reject(arrived(1, 1), std::slice::from_ref(&first), false);
    reject(arrived(1, 1), &[first.clone(), second.clone()], true);
    reject(arrived(4, 1), &[], true);
    let mut wrong = arrived(1, 1);
    wrong.multiplicity = Some(StructuralMultiplicity::Affine);
    reject(wrong, std::slice::from_ref(&first), true);

    let duplicates = crate::SortedIdMap::from([(id(1), arrived(1, 1)), (id(2), arrived(1, 1))]);
    assert_eq!(
        bind_block_entry_claims(duplicates, &parameters, &[first, second], |_| Ok(true)),
        Err(TerminalInterpretError::ClaimTransferMismatch)
    );
}

#[test]
fn block_commit_retires_only_owned_sources_before_rebinding() {
    use terminal_psi::StructuralPathSegment::FixedIndex;

    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let target = execution.current;
    let place = |raw| PlaceId::new(raw).unwrap();
    let id = |raw| ClaimId::new(raw).unwrap();
    let claim = |owner| LiveClaim {
        place: owner,
        path: vec![],
        multiplicity: Some(StructuralMultiplicity::Linear),
    };
    let row = |owner, path| StructuralAffineDiscard {
        place: place(owner),
        path,
        structural_type: StructuralTypeId::new(1).unwrap(),
    };
    let retained = row(5, vec![FixedIndex(1)]);
    let next = row(2, vec![FixedIndex(9)]);
    execution.live_affine_frontier = SortedIdSet::from([
        row(1, vec![]),
        row(2, vec![FixedIndex(0)]),
        row(2, vec![FixedIndex(1)]),
        retained.clone(),
        row(7, vec![]),
        row(9, vec![]),
    ]);
    // Claim IDs run in a different order from their owners.
    execution.live_claims.insert(id(1), claim(Some(place(7))));
    execution.live_claims.insert(id(2), claim(None));
    execution.live_claims.insert(id(3), claim(Some(place(5))));
    execution.live_claims.insert(id(4), claim(Some(place(2))));
    let mut bindings = BlockBindings {
        owned_sources: SortedIdSet::from([place(2), place(4), place(7)]),
        affine_destinations: SortedIdSet::from([next.clone()]),
        ..Default::default()
    };
    bindings.claims.insert(id(1), claim(Some(place(8))));
    bindings.commit(&mut execution, target).unwrap();
    assert_eq!(execution.live_claims.len(), 3);
    assert_eq!(
        execution.live_claims.get(&id(1)).unwrap().place,
        Some(place(8))
    );
    assert_eq!(execution.live_claims.get(&id(2)).unwrap().place, None);
    assert_eq!(
        execution.live_claims.get(&id(3)).unwrap().place,
        Some(place(5))
    );
    assert_eq!(
        execution.live_affine_frontier.as_slice(),
        &[row(1, vec![]), next, retained, row(9, vec![])]
    );
    assert!(!frontier_has_projected_place(
        &execution.live_affine_frontier,
        place(1)
    ));
    assert!(frontier_has_projected_place(
        &execution.live_affine_frontier,
        place(2)
    ));

    let single = BlockBindings {
        owned_sources: SortedIdSet::from([place(5)]),
        ..Default::default()
    };
    single.commit(&mut execution, target).unwrap();
    assert!(!execution.live_claims.contains_key(&id(3)));
    assert!(!frontier_has_place(
        &execution.live_affine_frontier,
        place(5)
    ));
    assert_eq!(execution.live_affine_frontier.len(), 3);
}

fn funded_execution(
    cells: u64,
) -> (
    build_model::accounting::BuildEvaluationSponsor,
    TerminalExecution<'static>,
) {
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };

    let measurement = EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
    };
    let sponsor = BuildEvaluationSponsor::new_with_measurement(
        BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cells, 100, 100, 100).unwrap(),
        measurement,
    )
    .unwrap();
    let account = sponsor.begin_invocation(measurement, 100).unwrap();
    let execution = TerminalExecution::start_with_program(
        empty_program(),
        &[],
        Default::default(),
        None,
        Some(account),
    )
    .unwrap();
    (sponsor, execution)
}

#[test]
fn packed_arrival_without_descriptor_arguments_uses_the_invocation_account() {
    use crate::boundary::values::StructuralRuntimePlace;
    use crate::storage::runtime_rows::DensePlaceRows;

    let (sponsor, mut execution) = funded_execution(32);
    let before = sponsor.live_storage_cells();
    let mut descriptors = DensePlaceRows::new(execution.account.as_ref());
    let mut staged = execution
        .stage_owned_value_arguments(&[], &mut descriptors, &mut None)
        .unwrap();
    assert_eq!(sponsor.live_storage_cells(), before);

    let structural_type_id = StructuralTypeId::new(1).unwrap();
    let home = StructuralRuntimePlace::from(&TerminalStructuralValue::minted(
        42,
        structural_type_id,
        Vec::new(),
    ));
    let bytes = ByteSequenceStorage::copy(b"owned", execution.account.as_ref()).unwrap();
    staged
        .stage_byte_array(home.clone(), structural_type_id, bytes)
        .unwrap();
    staged.publish(&mut execution).unwrap();
    assert!(execution.structural_byte_storage.contains_key(&home));
    assert!(sponsor.live_storage_cells() > before);
    drop(execution);
    assert_eq!(sponsor.live_storage_cells(), 0);
}

#[test]
fn cleanup_preflight_reserves_only_changes_and_releases_them_on_yield_or_failure() {
    use crate::engine::execution::TerminatorFlow;
    use terminal_psi::{TerminalAffineCleanupAction::RetireHome, Terminator};
    use terminal_work::WorkMeter;

    // The frame and its three homes leave room for exactly one staged retirement.
    let (sponsor, mut execution) = funded_execution(5);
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
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions,
    };
    let mut meter = WorkMeter::with_budget(0);
    assert!(matches!(
        execution.settle_jump(
            &jump(vec![RetireHome(first), RetireHome(second)].into()),
            &mut meter
        ),
        Err(TerminalInterpretError::Storage(_))
    ));
    assert!(matches!(
        execution.settle_jump(&jump(vec![RetireHome(first), RetireHome(first)].into()), &mut meter),
        Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(place)) if place == first
    ));
    let edge = jump(vec![RetireHome(linear)].into());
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
        execution.settle_jump(&jump(vec![].into()), &mut meter),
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
        qualifications: if erase {
            Vec::new().into()
        } else {
            vec![domain].into()
        },
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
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
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: vec![argument.clone()].into(),
        cleanup_actions: Vec::new().into(),
    };
    let mut block = Block::plain(
        target,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(2).unwrap(),
            cleanup_actions: Vec::new().into(),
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
fn arrival_changes_require_one_exact_edge_argument() {
    use semantic_vocabulary::MachineId;
    let machine = MachineId::new(1).unwrap();
    let edge = EdgeId::new(2).unwrap();
    let row = |argument_ordinal| terminal_psi::StructuralQualificationChange {
        machine,
        edge,
        argument_ordinal,
        source: PlaceId::new(1).unwrap(),
        destination: PlaceId::new(2).unwrap(),
        establishments: vec![],
    };
    let rows = [row(1), row(3), row(5)];
    for position in 0..=6 {
        assert_eq!(
            arrival_change(&rows, (machine, edge, position)).unwrap(),
            rows.iter()
                .find(|change| change.argument_ordinal == position)
        );
    }
    for index in 0..rows.len() {
        let mut duplicate = rows.to_vec();
        duplicate.insert(index, rows[index].clone());
        assert!(arrival_change(&duplicate, (machine, edge, rows[index].argument_ordinal)).is_err());
    }
    assert!(arrival_change(&[], (machine, edge, 1)).unwrap().is_none());
    assert!(
        arrival_change(&rows, (MachineId::new(2).unwrap(), edge, 1))
            .unwrap()
            .is_none()
    );
}

#[test]
fn arrival_cast_preserves_storage_and_presents_the_parameter_domains() {
    use semantic_vocabulary::StructuralDomainId;
    use terminal_psi::{StructuralPathQualification, StructuralPathSegment::FixedIndex};
    let (execution, mut parameter, mut argument, mut value, edge) = byte_arrival(b"path", true);
    value.path.push(FixedIndex(3));
    value
        .qualifications
        .push(StructuralDomainId::new(1).unwrap());
    value
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [FixedIndex(1)].into(),
            domain: StructuralDomainId::new(2).unwrap(),
        });
    parameter.projected_qualifications = value.projected_qualifications.clone().into();
    let present = |parameter: &StructuralParameterDeclaration, argument: &StructuralArgument| {
        execution.present_arrival_memberships(edge, parameter, argument, value.clone())
    };
    let mut erased = value.clone();
    erased.qualifications.clear();
    assert_eq!(present(&parameter, &argument).unwrap(), erased);
    parameter.projected_qualifications.clear();
    erased.projected_qualifications.clear();
    assert_eq!(present(&parameter, &argument).unwrap(), erased);
    assert_eq!(
        execution
            .present_arrival_memberships(
                EdgeId::new(2).unwrap(),
                &parameter,
                &argument,
                value.clone()
            )
            .unwrap(),
        value
    );
    let mut wrong_destination = parameter.clone();
    wrong_destination.place = PlaceId::new(3).unwrap();
    assert!(present(&wrong_destination, &argument).is_err());
    argument.path.push(FixedIndex(0));
    assert!(present(&parameter, &argument).is_err());
    argument.path.clear();
    argument.place = PlaceId::new(3).unwrap();
    assert!(present(&parameter, &argument).is_err());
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

#[test]
fn reentering_loop_header_retires_non_dominating_borrow_of_scalar_array() {
    use crate::boundary::values::TerminalScalarValue;
    use crate::engine::execution::TerminatorFlow;
    use crate::storage::primitive_storage::{
        PrimitiveLoan, PrimitiveStorage, PrimitiveStorageEndpoint, PrimitiveStorageHome,
    };
    use crate::storage::scalar_array::TerminalScalarArrayValue;
    use semantic_vocabulary::OperationId;
    use terminal_psi::{
        Block, Operation, OperationKind, OperationResult, StructuralOperationResult, Terminator,
    };
    use terminal_work::WorkMeter;

    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let array_place = PlaceId::new(2).unwrap();
    let borrow_place = PlaceId::new(3).unwrap();
    let array_type = StructuralTypeId::new(1).unwrap();
    let header_block = BlockId::new(2).unwrap();
    let body_block = BlockId::new(3).unwrap();
    let machine = &mut module.machines[0];
    machine.blocks[0].terminator = Terminator::Jump {
        edge: EdgeId::new(1).unwrap(),
        target: header_block,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    machine.blocks.push(Block {
        id: header_block,
        parameters: vec![].into(),
        erased_scalar_formals: vec![].into(),
        erased_proof_formals: vec![].into(),
        structural_parameters: vec![].into(),
        operations: vec![Operation {
            id: OperationId::new(1).unwrap(),
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            kind: OperationKind::EstablishScalarArray { elements: vec![] },
            result: OperationResult::Structural(terminal_psi::SlabItem::new(
                StructuralOperationResult {
                    place: array_place,
                    structural_type: array_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: vec![].into(),
                    projected_qualifications: vec![].into(),
                    additional_input_qualifications: vec![].into(),
                    qualification_establishments: vec![].into(),
                    claims: vec![].into(),
                },
            )),
        }]
        .into(),
        terminator: Terminator::Jump {
            edge: EdgeId::new(2).unwrap(),
            target: body_block,
            arguments: vec![].into(),
            erased_arguments: vec![].into(),
            erased_proof_arguments: vec![].into(),
            structural_arguments: vec![].into(),
            cleanup_actions: vec![].into(),
        },
        assembly_exit: None,
    });
    let back_edge = Terminator::Jump {
        edge: EdgeId::new(3).unwrap(),
        target: header_block,
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    machine.blocks.push(Block {
        id: body_block,
        parameters: vec![].into(),
        erased_scalar_formals: vec![].into(),
        erased_proof_formals: vec![].into(),
        structural_parameters: vec![StructuralParameterDeclaration {
            place: borrow_place,
            position: 0,
            structural_type: array_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
        }]
        .into(),
        operations: vec![].into(),
        terminator: back_edge.clone(),
        assembly_exit: None,
    });

    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let payload = || {
        TerminalScalarArrayValue::collect(
            array_type,
            Vec::new(),
            1,
            [Ok(TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE,
            ))],
            None,
        )
        .unwrap()
    };
    let borrow_value = TerminalStructuralValue::minted(77, array_type, Vec::new());
    execution
        .scalar_array_values
        .publish(array_place, payload())
        .unwrap();
    execution
        .structural_values
        .insert(borrow_place, borrow_value.clone())
        .unwrap();
    execution
        .primitive_loan_values
        .insert(
            borrow_place,
            PrimitiveLoan {
                storage: PrimitiveStorage {
                    endpoint: PrimitiveStorageEndpoint::OwnedArrayElement {
                        home: PrimitiveStorageHome::captured_frame(
                            0,
                            execution.current_machine,
                            array_place,
                            array_type,
                        ),
                        index: 0,
                    },
                    encoding: None,
                },
                scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                shared_view: false,
                access: StructuralAccess::SharedBorrow,
                referent: borrow_value,
            },
        )
        .unwrap();
    execution.current = body_block;

    let mut meter = WorkMeter::with_budget(100);
    assert!(matches!(
        execution.settle_jump(&back_edge, &mut meter).unwrap(),
        TerminatorFlow::Continue
    ));
    assert!(!execution.structural_values.contains_key(&borrow_place));
    assert!(
        execution
            .scalar_array_values
            .backing(&array_place)
            .is_none()
    );
    execution
        .scalar_array_values
        .publish(array_place, payload())
        .unwrap();
}
