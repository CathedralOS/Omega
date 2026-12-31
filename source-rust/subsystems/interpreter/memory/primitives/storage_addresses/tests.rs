// Unit tests for storage-address identity stability across views, subslices, component loans, and UTF-8 primitive store planning.

use super::*;

use crate::boundary::structural_inputs::byte_arrays::storage::{
    ArrayStorage, StructuralByteArrayStorage,
};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::calls::frames::tests::empty_program;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::byte_sequences::{ByteSequenceView, OriginalByteArrayWindow};
use semantic_vocabulary::{IntegerSign, IntegerType, StructuralTypeId};
use std::sync::Arc;
use terminal_psi::{
    ArrayExtent, ByteSequenceCarrier, StructuralAccess, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex,
};

fn execution() -> TerminalExecution<'static> {
    let declaration = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        shape,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    };
    let mut program = empty_program();
    Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut()
        .types
        .structural_types
        .extend([
            declaration(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                )),
            ),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(1).unwrap(),
                    length: ArrayExtent::Literal(4),
                },
            ),
            declaration(
                3,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
            ),
            declaration(
                4,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(2).unwrap(),
                    length: ArrayExtent::Literal(2),
                },
            ),
            declaration(
                5,
                StructuralTypeShape::Reference {
                    referent: StructuralTypeId::new(2).unwrap(),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            declaration(
                6,
                StructuralTypeShape::Record {
                    fields: vec![terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(19),
                        inline_carrier: None,
                        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(19),
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Structural(
                            StructuralTypeId::new(5).unwrap(),
                        ),
                        storage: None,
                    }],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
            ),
        ]);
    TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap()
}

fn array(execution: &mut TerminalExecution<'_>, identity: u64) -> ArrayStorage {
    let referent = StructuralRuntimePlace {
        opaque_identity: identity,
        path: Vec::new(),
    };
    let bytes = ByteSequenceView::new(ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap());
    execution
        .structural_byte_storage
        .insert(
            referent.clone(),
            StructuralByteArrayStorage::new(StructuralTypeId::new(2).unwrap(), bytes, None),
        )
        .unwrap();
    ArrayStorage::from(referent)
}

#[test]
fn primitive_utf8_store_validates_the_resulting_bytes_before_writing() {
    use semantic_vocabulary::{OperationId, PlaceId, StructuralDomainId, ValueId};
    use terminal_psi::{Operation, OperationKind, OperationResult, StructuralPathSegment};

    let mut execution = execution();
    let destination = PlaceId::new(1).unwrap();
    let value = ValueId::new(1).unwrap();
    let root = StructuralTypeId::new(2).unwrap();
    let domain = StructuralDomainId::new(1).unwrap();
    let module = Arc::get_mut(&mut execution.program)
        .unwrap()
        .fixture_module_mut();
    module
        .types
        .structural_domains
        .push(terminal_psi::StructuralDomainDeclaration {
            subject_identity: Default::default(),
            access_policy: None,
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: domain,
            semantic_domain: semantic_vocabulary::DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(4),
            carrier: root,
            content_projection: None,
            byte_predicate: Some(terminal_psi::ByteSequencePredicate::ValidUtf8),
            establishment_routes: None,
        });
    module.machines[0]
        .structural_parameters
        .push(terminal_psi::StructuralParameterDeclaration {
            place: destination,
            position: 0,
            structural_type: root,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: vec![domain].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        });
    let storage = array(&mut execution, 17);
    execution
        .structural_values
        .insert(
            destination,
            TerminalStructuralValue::minted(17, root, vec![domain]),
        )
        .unwrap();
    let byte_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    for (bytes, index, replacement) in [
        (*b"ABCD", 1, b'x'),
        (*b"ABCD", 1, 0x80),
        (*b"ABCD", 3, 0xc3),
        ([0xc3, 0xa9, b'C', b'D'], 2, b'x'),
        ([0xc3, 0xa9, b'C', b'D'], 1, 0xa8),
        ([0xc3, 0xa9, b'C', b'D'], 0, b'x'),
        ([0xf0, 0x9f, 0x98, 0x80], 3, 0x81),
        ([0xe0, 0xa0, 0x80, b'A'], 1, 0x80),
    ] {
        for (offset, byte) in bytes.iter().copied().enumerate() {
            execution
                .stored_byte_array_write(&storage, offset, byte)
                .unwrap();
        }
        execution
            .values
            .insert(
                value,
                crate::TerminalScalarValue::Integer {
                    scalar_type: byte_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(replacement.into()),
                },
            )
            .unwrap();
        let path = [StructuralPathSegment::FixedIndex(index as u64)];
        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                value,
                path: path.to_vec(),
                range_obligation: None,
            },
        );
        let status = execution.execute_primitive_store(&operation, destination, value, &path);
        let mut candidate = bytes;
        candidate[index] = replacement;
        let valid = std::str::from_utf8(&candidate).is_ok();
        assert_eq!(
            status.is_ok(),
            valid,
            "{bytes:x?} at {index} with {replacement:x}: {status:?}"
        );
        let expected = if valid { candidate } else { bytes };
        for (offset, byte) in expected.iter().copied().enumerate() {
            assert_eq!(
                execution.stored_byte_array_read(&storage, offset).unwrap(),
                byte
            );
        }
    }
}

#[test]
fn produced_programs_plan_each_primitive_store_once() {
    use semantic_vocabulary::{OperationId, PlaceId, StructuralDomainId, ValueId};
    use std::borrow::Cow;
    use terminal_psi::{Operation, OperationKind, OperationResult, StructuralPathSegment};

    let mut execution = execution();
    let destination = PlaceId::new(1).unwrap();
    let root = StructuralTypeId::new(2).unwrap();
    let domain = StructuralDomainId::new(1).unwrap();
    let path = vec![StructuralPathSegment::FixedIndex(1)];
    let operation = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::WriteOnlyPrimitiveStore {
            destination,
            value: ValueId::new(1).unwrap(),
            path: path.clone(),
            range_obligation: None,
        },
    );
    let module = Arc::get_mut(&mut execution.program)
        .unwrap()
        .fixture_module_mut();
    module
        .types
        .structural_domains
        .push(terminal_psi::StructuralDomainDeclaration {
            subject_identity: Default::default(),
            access_policy: None,
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: domain,
            semantic_domain: semantic_vocabulary::DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(4),
            carrier: root,
            content_projection: None,
            byte_predicate: Some(terminal_psi::ByteSequencePredicate::ValidUtf8),
            establishment_routes: None,
        });
    module.machines[0]
        .structural_parameters
        .push(terminal_psi::StructuralParameterDeclaration {
            place: destination,
            position: 0,
            structural_type: root,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: vec![domain].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        });
    module.machines[0].blocks[0]
        .operations
        .push(operation.clone());
    let machine = module.machines[0].id;
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let identity = closed.identity();
    let record =
        terminal_codec::PsiOptimizationExecutionRecord::new(Default::default(), identity, identity)
            .unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
    let program = crate::TerminalProgram::borrow(artifact.view()).unwrap();
    let admitted = &program.program;

    let Cow::Borrowed(first) = admitted
        .primitive_store_plan(machine, &operation, destination, &path)
        .unwrap()
    else {
        panic!("a declared store uses the plan its program prepared");
    };
    let Cow::Borrowed(second) = admitted
        .primitive_store_plan(machine, &operation, destination, &path)
        .unwrap()
    else {
        panic!("a declared store uses the plan its program prepared");
    };
    assert!(std::ptr::eq(first, second));
    assert_eq!(
        first,
        &crate::storage::primitive_storage::primitive_store_plan(
            admitted,
            admitted.machine(machine).unwrap(),
            destination,
            &path
        )
        .unwrap()
    );
    assert_eq!(first.root, root);
    assert!(first.validates_utf8);
    assert_eq!(first.restriction, None);

    // A store at a path the program does not declare is planned on
    // request by the same rules, never from another store's plan.
    let other = [StructuralPathSegment::FixedIndex(2)];
    assert!(matches!(
        admitted.primitive_store_plan(machine, &operation, destination, &other),
        Ok(Cow::Owned(_))
    ));
    let absent = PlaceId::new(9).unwrap();
    assert!(
        admitted
            .primitive_store_plan(machine, &operation, absent, &path)
            .is_err()
    );
}

fn shared(execution: &TerminalExecution<'_>, array: &ArrayStorage) -> ByteSequenceView {
    execution
        .stored_byte_array_snapshot(array, 0, 4)
        .unwrap()
        .with_original_array(OriginalByteArrayWindow {
            array: array.clone(),
            array_type: StructuralTypeId::new(2).unwrap(),
            offset: 0,
            length: 4,
        })
}

fn view_addr(
    execution: &mut TerminalExecution<'_>,
    bytes: ByteSequenceView,
    index: usize,
) -> (Option<u64>, u64, Vec<(u64, u64)>) {
    execution
        .endpoint_identity(PrimitiveStorageEndpoint::ViewByte { bytes, index })
        .unwrap()
}

fn array_addr(
    execution: &mut TerminalExecution<'_>,
    array: &ArrayStorage,
    index: usize,
) -> (Option<u64>, u64, Vec<(u64, u64)>) {
    execution
        .endpoint_identity(PrimitiveStorageEndpoint::ArrayElement {
            array: array.clone(),
            index,
        })
        .unwrap()
}

fn publish_packed(
    execution: &mut TerminalExecution<'_>,
    place: semantic_vocabulary::PlaceId,
    structural_type: StructuralTypeId,
    bytes: &[u8],
) {
    let value = crate::storage::scalar_array::PackedScalarArrayValue::from_bytes(
        structural_type,
        bytes,
        None,
    )
    .unwrap()
    .snapshot()
    .unwrap();
    execution.scalar_array_values.publish(place, value).unwrap();
}

fn frame_array(
    place: semantic_vocabulary::PlaceId,
    structural_type: StructuralTypeId,
    path: Vec<terminal_psi::StructuralPathSegment>,
) -> ArrayStorage {
    ArrayStorage {
        referent: StructuralRuntimePlace {
            opaque_identity: 17,
            path,
        },
        home: ArrayStorageHome::Frame {
            depth: 0,
            place,
            structural_type,
        },
    }
}

#[test]
fn publication_identity_follows_the_loan_not_its_handle() {
    use crate::storage::reference::ReferenceReferent;
    use semantic_vocabulary::PlaceId;
    let mut execution = execution();
    let slot_type = StructuralTypeId::new(2).unwrap();
    let handle_ty = StructuralTypeId::new(6).unwrap();
    let anchor = TerminalIdentityIndex(19);
    let module = Arc::get_mut(&mut execution.program)
        .unwrap()
        .fixture_module_mut();
    let handle_type = module
        .types
        .structural_types
        .iter_mut()
        .find(|ty| ty.id == handle_ty)
        .unwrap();
    handle_type.multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    handle_type.owns_linear_claim = true;
    for id in 1..=3 {
        module.machines[0].structural_parameters.push(
            terminal_psi::StructuralParameterDeclaration {
                place: PlaceId::new(id).unwrap(),
                position: (id - 1) as u32,
                structural_type: handle_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
        );
    }
    // Two different reference values borrow the same slot. A third
    // borrows another slot containing exactly the same bytes.
    for (id, slot) in [(1, 11), (2, 11), (3, 12)] {
        let handle = TerminalStructuralValue::minted(id, handle_ty, Vec::new());
        let referent = TerminalStructuralValue::minted(slot, slot_type, Vec::new());
        let mut stored = StructuralRuntimePlace::from(&handle);
        stored.path.push(StructuralPathSegment::Field(anchor));
        execution
            .reference_referents
            .insert(stored, ReferenceReferent::from_view(referent))
            .unwrap();
        let place = PlaceId::new(id).unwrap();
        execution.structural_values.insert(place, handle).unwrap();
        execution.live_claims.insert(
            semantic_vocabulary::ClaimId::new(id).unwrap(),
            crate::engine::execution::LiveClaim::at(
                place,
                Vec::new(),
                terminal_psi::StructuralMultiplicity::Linear,
            ),
        );
    }
    let source = |id| StructuralArgument {
        place: PlaceId::new(id).unwrap(),
        path: Vec::new().into(),
        access: StructuralAccess::Owned,
    };
    let request = crate::activation::publication_slot(&mut execution, &source(1), anchor).unwrap();
    let permit = crate::activation::publication_slot(&mut execution, &source(2), anchor).unwrap();
    let other = crate::activation::publication_slot(&mut execution, &source(3), anchor).unwrap();
    assert_eq!(request, permit);
    assert_ne!(request, other);

    use crate::activation::{StepControl, TransferredReply};
    use crate::engine::execution::CompletedReturn;
    use crate::suspension::ParkOccurrence;
    use semantic_vocabulary::{BoundaryMachineId, OperationId, ValueId};
    let site = crate::TerminalEffectWait {
        program: execution.program.identity.clone(),
        machine: execution.current_machine,
        block: execution.current,
        operation: OperationId::new(1).unwrap(),
        boundary: BoundaryMachineId::new(1).unwrap(),
    };
    let mut serial = 0;
    let mut visit = || crate::TerminalSuspension {
        site: site.clone(),
        occurrence: ParkOccurrence::fresh(Some(7), &mut serial).unwrap(),
    };
    let stale = visit();
    let current = visit();
    let mut control = StepControl::default();
    control
        .park(current.clone(), request, "bool".into())
        .unwrap();
    let destination = ValueId::new(1).unwrap();
    let take_stop = |sender: &mut TerminalExecution<'_>| {
        let input = source(2);
        let receipt = terminal_psi::CompletionReceipt {
            claim: semantic_vocabulary::ClaimId::new(2).unwrap(),
            argument_index: 0,
            path: Vec::new().into(),
        };
        let remaining = crate::engine::custody::complete_claims(
            &sender.live_claims,
            std::slice::from_ref(&input),
            &[receipt],
        )?;
        let mut frontier = sender.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        assert!(sender.stage_constructor_operand(&input, &mut frontier, &mut consumed)?);
        sender.commit_constructor_operands(frontier, &consumed, remaining)?;
        Ok(TransferredReply {
            source_claims: None,
            completed: CompletedReturn::plain(crate::TerminalExecutionResult::Scalar(
                TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
            )),
        })
    };
    assert!(
        !control
            .answer_from(&stale, &permit, "bool", &mut execution, take_stop)
            .unwrap()
    );
    assert!(
        !control
            .answer_from(&current, &other, "bool", &mut execution, take_stop)
            .unwrap()
    );
    assert!(
        !control
            .answer_from(&current, &permit, "u8", &mut execution, take_stop)
            .unwrap()
    );
    assert!(execution.structural_values.contains_key(&source(2).place));
    assert!(
        control
            .answer_from(&current, &permit, "bool", &mut execution, take_stop)
            .unwrap()
    );
    assert!(
        !control
            .answer_from(&current, &permit, "bool", &mut execution, take_stop)
            .unwrap()
    );
    assert!(!execution.structural_values.contains_key(&source(2).place));
    assert!(
        !execution
            .live_claims
            .contains_key(&semantic_vocabulary::ClaimId::new(2).unwrap())
    );
    let StepControl::Answered(ready) = control else {
        panic!("answer did not make the parked call ready")
    };
    assert_eq!(
        ready.1.completed.value,
        crate::TerminalExecutionResult::Scalar(TerminalScalarValue::BooleanBits(
            false,
            semantic_vocabulary::BooleanWidth::BYTE
        ))
    );
    let input = source(1);
    let receipt = terminal_psi::CompletionReceipt {
        claim: semantic_vocabulary::ClaimId::new(1).unwrap(),
        argument_index: 0,
        path: Vec::new().into(),
    };
    let operation = terminal_psi::Operation::unsuspended(
        site.operation,
        terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: destination,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }),
        terminal_psi::OperationKind::BoundaryCall {
            boundary: site.boundary,
            arguments: Vec::new().into(),
            structural_arguments: vec![input.clone()].into(),
            completion_receipts: vec![receipt.clone()].into(),
            requirement_obligations: Vec::new().into(),
        },
    );
    execution
        .finish_owned_park(&operation, &input, &[receipt], ready.1)
        .unwrap();
    assert_eq!(
        execution.values.get(&destination),
        Some(&TerminalScalarValue::BooleanBits(
            false,
            semantic_vocabulary::BooleanWidth::BYTE
        ))
    );
    assert!(!execution.structural_values.contains_key(&input.place));
    assert!(
        !execution
            .live_claims
            .contains_key(&semantic_vocabulary::ClaimId::new(1).unwrap())
    );
    assert!(
        execution
            .live_claims
            .contains_key(&semantic_vocabulary::ClaimId::new(3).unwrap())
    );
}

#[test]
fn two_identical_publication_slots_do_not_identify_the_same_borrow() {
    use semantic_vocabulary::PlaceId;
    let slot = PlaceId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let borrowed = |index| StructuralArgument {
        place: slot,
        path: vec![StructuralPathSegment::FixedIndex(index)].into(),
        access: StructuralAccess::SharedBorrow,
    };
    let mut first = execution();
    let mut second = execution();
    for owner in [&mut first, &mut second] {
        Arc::get_mut(&mut owner.program)
            .unwrap()
            .fixture_module_mut()
            .machines[0]
            .structural_parameters
            .push(terminal_psi::StructuralParameterDeclaration {
                place: slot,
                position: 0,
                structural_type: structural_type_id,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        publish_packed(owner, slot, structural_type_id, &[0; 4]);
    }
    let identity = first.borrowed_storage_identity(&borrowed(0)).unwrap();
    assert_eq!(
        identity,
        first.borrowed_storage_identity(&borrowed(0)).unwrap()
    );
    assert_ne!(
        identity,
        first.borrowed_storage_identity(&borrowed(1)).unwrap()
    );
    assert_ne!(
        identity,
        second.borrowed_storage_identity(&borrowed(0)).unwrap()
    );
}

#[test]
fn shared_array_views_and_nested_subslices_expose_the_original_element() {
    let mut execution = execution();
    let original = array(&mut execution, 17);
    let view = shared(&execution, &original);
    let nested = view.subslice(1, 4).unwrap().subslice(1, 2).unwrap();
    let original_address = array_addr(&mut execution, &original, 2);
    assert_eq!(view_addr(&mut execution, view.clone(), 2), original_address);
    assert_eq!(view_addr(&mut execution, nested, 0), original_address);
    assert_ne!(array_addr(&mut execution, &original, 1), original_address);
    let other = array(&mut execution, 18);
    let other_view = shared(&execution, &other);
    assert_ne!(view_addr(&mut execution, other_view, 2), original_address);
    let snapshot = view.owned_snapshot();
    let snapshot_address = view_addr(&mut execution, snapshot.clone(), 2);
    assert_ne!(snapshot_address, original_address);
    assert_eq!(view_addr(&mut execution, snapshot, 2), snapshot_address);
    let independent =
        ByteSequenceView::new(ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap());
    assert_ne!(view_addr(&mut execution, independent, 2), snapshot_address);
}

#[test]
fn component_alias_checks_compare_intervals_in_the_original_array() {
    let mut owner = execution();
    let first = array(&mut owner, 17);
    let other = array(&mut owner, 18);
    let mut address = |array: ArrayStorage, offset, length| {
        owner
            .lent_array_window_address(&OriginalByteArrayWindow {
                array,
                array_type: StructuralTypeId::new(2).unwrap(),
                offset,
                length,
            })
            .unwrap()
            .unwrap()
    };
    let a = address(first.clone(), 0, 3);
    let b = address(first, 1, 2);
    let c = address(other, 1, 2);
    assert!(
        a.byte_range(1, 2)
            .unwrap()
            .overlaps(&b.byte_range(0, 2).unwrap())
    );
    assert!(
        !a.byte_range(0, 1)
            .unwrap()
            .overlaps(&b.byte_range(0, 2).unwrap())
    );
    assert!(
        !a.byte_range(1, 2)
            .unwrap()
            .overlaps(&c.byte_range(0, 2).unwrap())
    );
}

#[test]
fn a_shared_component_subslice_keeps_its_callers_element_address() {
    let mut caller = execution();
    let array = array(&mut caller, 17);
    let (namespace, root, path) = array_addr(&mut caller, &array, 2);
    let address = (
        namespace.or(caller.local_structural_identities.exposure_namespace),
        root,
        path,
    );
    let mut window = shared(&caller, &array).subslice(1, 4).unwrap();
    window.lend_array_to_component(&mut caller).unwrap();

    let mut child = execution();
    let mut nested = window.subslice(1, 2).unwrap();
    assert_eq!(view_addr(&mut child, nested.clone(), 0), address);
    nested.lend_array_to_component(&mut child).unwrap();
    assert_eq!(view_addr(&mut execution(), nested, 0), address);
}

#[test]
fn mutable_component_windows_share_original_addresses_and_expire_with_the_parent_loan() {
    use crate::storage::scalar_storage::ScalarLoanScope;
    let mut caller = execution();
    let original = array(&mut caller, 21);
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let descriptor = StructuralTypeId::new(3).unwrap();
    let parent = ScalarLoanScope::new();
    let mut child = execution();
    let input = caller
        .lend_component_byte_array(
            &OriginalByteArrayWindow {
                array: original.clone(),
                array_type: structural_type_id,
                offset: 1,
                length: 2,
            },
            &parent,
        )
        .unwrap();
    let home = TerminalStructuralValue::minted(33, descriptor, Vec::new());
    let ByteSequenceBinding::MutableArray { array: first, .. } =
        input.bind(&mut child, home.clone()).unwrap()
    else {
        panic!("expected a mutable loan")
    };
    assert_eq!(child.stored_byte_array_read(&first, 0).unwrap(), 2);
    assert!(child.stored_byte_array_write(&first, 2, 90).is_err());
    let mut nested = execution();
    let scope = ScalarLoanScope::new();
    let input = child
        .lend_component_byte_array(
            &OriginalByteArrayWindow {
                array: first.clone(),
                array_type: descriptor,
                offset: 1,
                length: 1,
            },
            &scope,
        )
        .unwrap();
    let ByteSequenceBinding::MutableArray { array: second, .. } =
        input.bind(&mut nested, home).unwrap()
    else {
        panic!("expected a nested loan")
    };
    let (namespace, root, path) = array_addr(&mut caller, &original, 2);
    assert_eq!(
        array_addr(&mut nested, &second, 0),
        (
            namespace.or(caller.local_structural_identities.exposure_namespace),
            root,
            path
        )
    );
    nested.stored_byte_array_write(&second, 0, 89).unwrap();
    assert_eq!(
        caller
            .stored_byte_array_snapshot(&original, 0, 4)
            .unwrap()
            .bytes(),
        &[1, 2, 89, 4]
    );
    drop(parent);
    assert!(child.stored_byte_array_read(&first, 0).is_err());
    assert!(nested.stored_byte_array_write(&second, 0, 90).is_err());
    assert_eq!(caller.stored_byte_array_read(&original, 2).unwrap(), 89);
}

#[test]
fn upgrading_a_shared_window_keeps_its_original_cell_and_bounds() {
    let mut execution = execution();
    let original = array(&mut execution, 19);
    let bytes = shared(&execution, &original)
        .subslice(1, 4)
        .unwrap()
        .subslice(1, 2)
        .unwrap();
    let mut referent =
        TerminalStructuralValue::minted(19, StructuralTypeId::new(3).unwrap(), Vec::new());
    referent
        .path
        .push(StructuralPathSegment::FixedRange { start: 2, end: 3 });
    let snapshot = ByteSequenceBinding::Immutable(bytes.owned_snapshot());
    assert!(snapshot.exclusive_reborrow(&execution, &referent).is_err());
    let shared = ByteSequenceBinding::Immutable(bytes);
    let ByteSequenceBinding::MutableArray {
        array,
        offset,
        length,
        ..
    } = shared.exclusive_reborrow(&execution, &referent).unwrap()
    else {
        panic!("an upgraded array window needs its live backing");
    };
    assert_eq!((offset, length), (2, 1));
    execution
        .stored_byte_array_write(&array, usize::try_from(offset).unwrap(), 91)
        .unwrap();
    let actual = (0..4)
        .map(|i| execution.stored_byte_array_read(&original, i).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(actual, [1, 2, 91, 4]);
    referent.path = vec![StructuralPathSegment::FixedRange { start: 1, end: 3 }];
    assert!(shared.exclusive_reborrow(&execution, &referent).is_err());
}

#[test]
fn upgraded_view_descriptors_preserve_the_source_array_and_exact_subslice() {
    let mut execution = execution();
    let array = array(&mut execution, 19);
    let source = TerminalStructuralValue::minted(30, StructuralTypeId::new(3).unwrap(), Vec::new());
    let destination = TerminalStructuralValue::minted(31, source.structural_type, Vec::new());
    let shared = shared(&execution, &array)
        .subslice(1, 4)
        .unwrap()
        .subslice(1, 2)
        .unwrap()
        .with_descriptor_home(source);
    let binding = ByteSequenceBinding::Immutable(shared);
    let exclusive = binding
        .exclusive_view_descriptor(&execution, &destination)
        .unwrap();
    assert_eq!(
        execution
            .byte_descriptor_length(&exclusive, &destination)
            .unwrap(),
        1
    );
    let ByteSequenceBinding::MutableArray {
        array: backing,
        offset,
        ..
    } = exclusive
    else {
        panic!("an upgraded byte descriptor needs the live array");
    };
    assert_eq!(offset, 2);
    execution.stored_byte_array_write(&backing, 2, 91).unwrap();
    assert_eq!(
        (0..4)
            .map(|i| execution.stored_byte_array_read(&array, i).unwrap())
            .collect::<Vec<_>>(),
        [1, 2, 91, 4]
    );

    let original =
        TerminalStructuralValue::minted(40, StructuralTypeId::new(4).unwrap(), Vec::new());
    let view = crate::storage::element_views::ElementView::structural(
        original.clone(),
        6,
        StructuralAccess::SharedBorrow,
        None,
        semantic_vocabulary::PlaceId::new(1).unwrap(),
    );
    let shared = view
        .subslice(1, 5, StructuralAccess::SharedBorrow)
        .unwrap()
        .subslice(1, 3, StructuralAccess::SharedBorrow)
        .unwrap();
    let exclusive = shared
        .exclusive_reborrow()
        .unwrap()
        .with_descriptor_home(destination);
    assert_eq!(exclusive.len(), 2);
    for index in 0..6 {
        let mut selected = original.clone();
        selected.path.push(StructuralPathSegment::FixedIndex(index));
        assert_eq!(
            exclusive.lends_structural_storage(&selected),
            (2..4).contains(&index)
        );
        assert!(!shared.lends_structural_storage(&selected));
    }
}

#[test]
fn shared_reborrow_of_a_mutable_array_window_preserves_its_element_address() {
    let mut execution = execution();
    let original = array(&mut execution, 19);
    let mut referent =
        TerminalStructuralValue::minted(19, StructuralTypeId::new(3).unwrap(), Vec::new());
    referent
        .path
        .push(StructuralPathSegment::FixedRange { start: 1, end: 4 });
    let binding = ByteSequenceBinding::MutableArray {
        array: original.clone(),
        array_type: StructuralTypeId::new(2).unwrap(),
        offset: 1,
        length: 3,
        referent: referent.clone(),
        descriptor_home: None,
    };
    let shared = execution
        .reborrow_byte_sequence_binding(&binding, &referent, StructuralAccess::SharedBorrow)
        .unwrap();
    let bytes = shared.immutable().unwrap().subslice(1, 2).unwrap();
    let actual = view_addr(&mut execution, bytes, 0);
    let expected = array_addr(&mut execution, &original, 2);
    assert_eq!(actual, expected);
}

#[test]
fn shared_frame_array_view_exposes_the_same_runtime_occurrence() {
    use semantic_vocabulary::PlaceId;
    let mut execution = execution();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let arrays: Vec<_> = [1, 2]
        .into_iter()
        .map(|id| {
            let place = PlaceId::new(id).unwrap();
            publish_packed(&mut execution, place, structural_type_id, &[1, 2, 3, 4]);
            frame_array(place, structural_type_id, Vec::new())
        })
        .collect();
    let bytes = shared(&execution, &arrays[0]).subslice(1, 4).unwrap();
    let expected = array_addr(&mut execution, &arrays[0], 2);
    assert_eq!(view_addr(&mut execution, bytes, 1), expected);
    let other = shared(&execution, &arrays[1]);
    assert_ne!(view_addr(&mut execution, other, 2), expected);
}

#[test]
fn shared_projected_frame_arrays_preserve_absolute_storage_coordinates() {
    use crate::storage::primitive_storage::PrimitiveStorageHome;
    use semantic_vocabulary::{MachineId, PlaceId};
    let mut execution = execution();
    let place = PlaceId::new(1).unwrap();
    let structural_type = StructuralTypeId::new(4).unwrap();
    publish_packed(
        &mut execution,
        place,
        structural_type,
        &[1, 2, 3, 4, 5, 6, 7, 8],
    );
    let mut exposed = Vec::new();
    for child in [0, 1] {
        let array = frame_array(
            place,
            structural_type,
            vec![StructuralPathSegment::FixedIndex(child)],
        );
        let bytes = shared(&execution, &array).subslice(1, 4).unwrap();
        let view_address = view_addr(&mut execution, bytes, 1);
        let direct = execution
            .endpoint_identity(PrimitiveStorageEndpoint::OwnedArrayElement {
                home: PrimitiveStorageHome::captured_frame(
                    0,
                    MachineId::new(1).unwrap(),
                    place,
                    structural_type,
                ),
                index: child as usize * 4 + 2,
            })
            .unwrap();
        assert_eq!(view_address, direct);
        exposed.push(view_address);
    }
    assert_ne!(exposed[0], exposed[1]);
}

#[test]
fn the_resumed_array_loan_writes_the_same_retired_backing() {
    use crate::storage::primitive_storage::{PrimitiveStorage, PrimitiveStorageHome};
    use semantic_vocabulary::{MachineId, PlaceId};

    let mut execution = execution();
    let place = PlaceId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let home = PrimitiveStorageHome::captured_frame(
        0,
        execution.current_machine,
        place,
        structural_type_id,
    );
    publish_packed(&mut execution, place, structural_type_id, &[1, 2, 3, 4]);
    execution.scalar_array_values.remove(&place);
    assert!(execution.retains_entry_array_element(&home, 2));
    assert!(!execution.retains_entry_array_element(&home, 4));

    let mut endpoint = PrimitiveStorageEndpoint::OwnedArrayElement { home, index: 2 };
    let original = execution.endpoint_identity(endpoint.clone()).unwrap();
    execution.current_machine = MachineId::new(2).unwrap();
    assert!(!execution.retains_entry_array_element(&home, 2));
    let PrimitiveStorageEndpoint::OwnedArrayElement { home, .. } = &mut endpoint else {
        unreachable!()
    };
    *home = PrimitiveStorageHome::captured_frame(
        0,
        execution.current_machine,
        place,
        structural_type_id,
    );
    assert_eq!(
        execution.endpoint_identity(endpoint.clone()).unwrap(),
        original
    );

    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let replacement = crate::TerminalScalarValue::Integer {
        scalar_type,
        value: semantic_vocabulary::IntegerValue::Unsigned(7),
    };
    execution
        .store_primitive_storage(
            place,
            PrimitiveStorage {
                endpoint,
                encoding: None,
            },
            ScalarType::Integer(scalar_type),
            replacement.clone(),
        )
        .unwrap();
    assert_eq!(
        execution
            .scalar_array_values
            .backing(&place)
            .unwrap()
            .element(2)
            .unwrap(),
        Some(replacement)
    );
}

#[test]
fn captured_array_addresses_refuse_invalid_view_and_backing_windows() {
    let mut execution = execution();
    let original = array(&mut execution, 20);
    for (offset, length, index) in [(0, 4, 4), (0, 1, 1), (3, 3, 1), (usize::MAX, 2, 1)] {
        let bytes = shared(&execution, &original).with_original_array(OriginalByteArrayWindow {
            array: original.clone(),
            array_type: StructuralTypeId::new(2).unwrap(),
            offset,
            length,
        });
        assert!(
            execution
                .endpoint_identity(PrimitiveStorageEndpoint::ViewByte { bytes, index })
                .is_err(),
            "invalid window {offset}/{length} at {index}"
        );
    }
    let shortened = shared(&execution, &original)
        .subslice(0, 1)
        .unwrap()
        .with_original_array(OriginalByteArrayWindow {
            array: original,
            array_type: StructuralTypeId::new(2).unwrap(),
            offset: 0,
            length: 4,
        });
    assert!(
        execution
            .endpoint_identity(PrimitiveStorageEndpoint::ViewByte {
                bytes: shortened,
                index: 1,
            })
            .is_err()
    );
}

#[test]
fn field_and_array_coordinates_do_not_collide() {
    let field = encode(0, 7, &[(3, 1)]).unwrap();
    let nested = encode(0, 7, &[(0, 0), (1, 1)]).unwrap();
    assert_ne!(field, nested);
    assert_ne!(field, encode(1, 7, &[(3, 1)]).unwrap());
    assert_eq!(field, encode(0, 7, &[(3, 1)]).unwrap());
}

#[test]
fn complete_identity_overflow_rejects() {
    assert!(encode(u64::MAX, 0, &[]).is_err());
    assert!(encode(0, u64::MAX, &[]).is_err());
    assert_ne!(encode(0, 0, &[]).unwrap(), 0);
    assert_eq!(encode(0, 0, &[]).unwrap() & 1, 1);
}
