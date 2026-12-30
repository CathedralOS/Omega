// Unit tests for storage observation cursors, direct walkers, borrowed entry storage, and projected host atoms.

use super::*;
use crate::embedding::program::TerminalProgram;
use crate::engine::calls::frames::tests::{empty_program, publish_fixture};
use crate::{TerminalExecutionResult, TerminalExecutionStatus, TerminalScalarValue};
use semantic_vocabulary::{EdgeId, ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    BoundaryParameterKind, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralResultDeclaration, StructuralTypeDeclaration, TerminalMachineResult, Terminator,
};

fn instance(
    value: TerminalScalarValue,
) -> Result<TerminalInstance<'static, 'static>, TerminalInterpretError> {
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let mut identities = module.identities.clone().into_builder();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: structural_type,
            identity: identities.intern("borrowed Boolean"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            scalar_restriction: None,
            requires: Vec::new(),
        });
    module.identities = identities.build();
    let machine = &mut module.machines[0];
    machine.parameter_order = vec![BoundaryParameterKind::Structural];
    machine.structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    machine.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    machine.blocks[0].terminator = Terminator::ReturnStructural {
        edge: EdgeId::new(1).unwrap(),
        source: place,
        returned_claims: Vec::new(),
        cleanup_actions: Vec::new().into(),
    };
    let program = publish_fixture(&program);
    let execution = TerminalExecution::start_with_program(
        program.program.clone(),
        &[],
        crate::TerminalStructuralInputs {
            arguments: &[TerminalStructuralValue::minted(
                42,
                structural_type,
                Vec::new(),
            )],
            primitive_values: &[crate::TerminalStructuralPrimitiveValue {
                argument_index: 0,
                value,
            }],
            ..Default::default()
        },
        None,
        None,
    )?;
    Ok(TerminalInstance::new(program, execution, Vec::new()))
}

fn projected_fixture(
    no_code_affine_cleanup: bool,
) -> (TerminalProgram<'static>, crate::TerminalProjectedHostAtom) {
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let mut identities = module.identities.clone().into_builder();
    let field_identity = identities.intern("facet");
    let field = terminal_psi::StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(1).unwrap(),
        identity: field_identity,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: terminal_psi::StructuralFieldType::Structural(
            StructuralTypeId::new(2).unwrap(),
        ),
        storage: None,
    };
    for (id, name, fields) in [
        (1, "host carrier", vec![field]),
        (2, "empty host value", Vec::new()),
    ] {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: StructuralTypeId::new(id).unwrap(),
                identity: identities.intern(name),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup,
                descriptor_cleanup: no_code_affine_cleanup,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields,
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
    }
    module.identities = identities.build();
    let machine = &mut module.machines[0];
    let place = PlaceId::new(1).unwrap();
    machine
        .structural_places
        .push(terminal_psi::StructuralPlaceDeclaration {
            id: place,
            kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
        });
    machine.parameter_order = vec![BoundaryParameterKind::Structural];
    machine.structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::MutableBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    let atom = crate::TerminalProjectedHostAtom {
        argument_index: 0,
        path: vec![terminal_psi::StructuralPathSegment::Field(field_identity)],
        value: TerminalStructuralValue::minted(100, StructuralTypeId::new(2).unwrap(), Vec::new()),
    };
    (TerminalProgram { program }, atom)
}

fn projected_instance(
    program: &TerminalProgram<'static>,
    atoms: &[crate::TerminalProjectedHostAtom],
) -> Result<TerminalInstance<'static, 'static>, TerminalInterpretError> {
    projected_accounted_instance(program, atoms, None)
}

fn projected_accounted_instance(
    program: &TerminalProgram<'static>,
    atoms: &[crate::TerminalProjectedHostAtom],
    account: Option<build_model::accounting::EvaluationInvocationAccount>,
) -> Result<TerminalInstance<'static, 'static>, TerminalInterpretError> {
    let entry = program
        .program
        .machine(program.program.resolve_entry(None)?)?;
    let arguments: Vec<_> = entry
        .structural_parameters
        .iter()
        .map(|parameter| {
            TerminalStructuralValue::minted(
                42 + u64::from(parameter.position),
                parameter.structural_type,
                Vec::new(),
            )
        })
        .collect();
    let initialized: Vec<_> = entry
        .structural_parameters
        .iter()
        .map(|parameter| parameter.position)
        .collect();
    let execution = TerminalExecution::start_with_program(
        program.program.clone(),
        &[],
        crate::TerminalStructuralInputs {
            arguments: &arguments,
            zero_initialized_arguments: &initialized,
            projected_host_atoms: atoms,
            ..Default::default()
        },
        None,
        account,
    )?;
    Ok(TerminalInstance::new(
        program.clone(),
        execution,
        Vec::new(),
    ))
}

#[test]
fn borrowed_storage_keeps_argument_indices_across_owned_inputs() {
    let (mut program, mut atom) = projected_fixture(true);
    let module = std::sync::Arc::get_mut(&mut program.program)
        .unwrap()
        .fixture_module_mut();
    // The owned inputs are unused by this machine and need no affine cleanup.
    for declaration in &mut module.types.structural_types {
        declaration.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    let machine = &mut module.machines[0];
    machine.structural_parameters[0].multiplicity = StructuralMultiplicity::Unrestricted;
    let first = machine.structural_parameters[0].clone();
    for position in 1..=5 {
        let place = PlaceId::new(u64::from(position) + 1).unwrap();
        let access = match position {
            2 => StructuralAccess::MutableBorrow,
            5 => StructuralAccess::SharedBorrow,
            _ => StructuralAccess::Owned,
        };
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position,
                access,
                ..first.clone()
            });
        machine
            .structural_places
            .push(terminal_psi::StructuralPlaceDeclaration {
                id: place,
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position },
            });
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
    }
    atom.argument_index = 2;
    let program = publish_fixture(&program.program);
    let mut instance = projected_instance(&program, std::slice::from_ref(&atom)).unwrap();
    let execution = instance.execution.as_ref().unwrap();
    assert_eq!(execution.borrowed_entry_storage.len(), 3);
    for index in [0, 2, 5] {
        let (place, value) = borrowed_entry(execution, index).unwrap();
        assert_eq!(place, PlaceId::new(u64::from(index) + 1).unwrap());
        assert_eq!(value.opaque_identity, 42 + u64::from(index));
    }
    assert_eq!(
        borrowed_argument(execution, TerminalObservationRoot::ReturnedArgument(1)).unwrap_err(),
        TerminalStorageObservationError::NormalReturnRequired
    );
    assert_eq!(
        borrowed_argument(execution, TerminalObservationRoot::ArgumentAtHostCall(1)).unwrap_err(),
        TerminalStorageObservationError::PendingHostComputationRequired
    );

    instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(100))
        .unwrap();
    assert_eq!(
        instance.borrowed_entry_host_atom(2, &atom.path).unwrap(),
        Some(atom.value)
    );
    for argument_index in [1, 3, 4, 6, u32::MAX] {
        assert_eq!(
            instance
                .observe_storage(
                    TerminalObservationRoot::ReturnedArgument(argument_index),
                    &[]
                )
                .unwrap_err(),
            TerminalStorageObservationError::NotBorrowedEntryArgument { argument_index }
        );
        assert!(
            instance
                .borrowed_entry_host_atom(argument_index, &atom.path)
                .is_err()
        );
    }
}

#[test]
fn whole_borrowed_marker_copies_keep_the_issued_value_and_distinct_homes() {
    let (mut program, mut marker) = projected_fixture(true);
    marker.path.clear();
    let mut other = marker.clone();
    other.argument_index = 1;
    let module = std::sync::Arc::get_mut(&mut program.program)
        .unwrap()
        .fixture_module_mut();
    let machine = &mut module.machines[0];
    let first = &mut machine.structural_parameters[0];
    first.structural_type = marker.value.structural_type;
    let source = first.place;
    let destination = PlaceId::new(2).unwrap();
    let second = StructuralParameterDeclaration {
        place: destination,
        position: 1,
        ..first.clone()
    };
    machine.structural_parameters.push(second);
    machine
        .structural_places
        .push(terminal_psi::StructuralPlaceDeclaration {
            id: destination,
            kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 1 },
        });
    machine
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    assert!(matches!(
        projected_instance(&program, &[marker.clone(), other.clone()]),
        Err(TerminalInterpretError::StructuralArgumentAliasing(100))
    ));

    let module = std::sync::Arc::get_mut(&mut program.program)
        .unwrap()
        .fixture_module_mut();
    module.types.structural_types[1].multiplicity = StructuralMultiplicity::Unrestricted;
    let machine = &mut module.machines[0];
    for parameter in &mut machine.structural_parameters {
        parameter.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    machine.blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Unit,
            terminal_psi::OperationKind::StoreStructuralField {
                streaming: false,
                disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
                destination,
                path: Vec::new(),
                field: None,
                value: terminal_psi::StructuralArgument::whole(source, StructuralAccess::Owned),
            },
        ));

    let program = publish_fixture(&program.program);
    let mut conflict = other.clone();
    conflict
        .value
        .qualifications
        .push(semantic_vocabulary::StructuralDomainId::new(1).unwrap());
    assert!(matches!(
        projected_instance(&program, &[marker.clone(), conflict]),
        Err(TerminalInterpretError::StructuralArgumentAliasing(100))
    ));
    assert!(projected_instance(&program, &[marker.clone(), marker.clone()]).is_err());
    let mut different = other.clone();
    different.value.opaque_identity = 101;
    for (atoms, expected) in [
        (vec![marker.clone(), other], Some(&marker.value)),
        (vec![marker.clone(), different.clone()], Some(&marker.value)),
        (vec![different.clone(), marker.clone()], Some(&marker.value)),
        (vec![different], None),
    ] {
        let mut instance = projected_instance(&program, &atoms).unwrap();
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(100))
            .unwrap();
        for index in [0, 1] {
            assert_eq!(
                instance
                    .borrowed_entry_host_atom(index, &[])
                    .unwrap()
                    .as_ref(),
                expected
            );
            assert_eq!(
                instance.execution.as_ref().unwrap().borrowed_entry_storage[index as usize]
                    .2
                    .opaque_identity,
                42 + u64::from(index)
            );
        }
    }
}

#[test]
fn projected_host_atoms_require_exact_paths_types_memberships_and_fresh_identities() {
    let (program, atom) = projected_fixture(true);
    let (uncertified, same_slot) = projected_fixture(false);
    assert!(projected_instance(&uncertified, &[same_slot]).is_err());
    for identity in [1, 42] {
        let mut invalid = atom.clone();
        invalid.value.opaque_identity = identity;
        assert!(matches!(projected_instance(&program, &[invalid]),
            Err(TerminalInterpretError::StructuralArgumentAliasing(actual)) if actual == identity));
    }
    let mut invalid = atom.clone();
    invalid.argument_index = 1;
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid.path.clear(); // The root is a nonempty record.
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid.path = vec![terminal_psi::StructuralPathSegment::Field(
        terminal_psi::TerminalIdentityIndex(u32::MAX),
    )];
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid.value.structural_type = StructuralTypeId::new(1).unwrap();
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid.value.path = invalid.path.clone();
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid.path = vec![terminal_psi::StructuralPathSegment::Referent];
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut invalid = atom.clone();
    invalid
        .value
        .qualifications
        .push(semantic_vocabulary::StructuralDomainId::new(1).unwrap());
    assert!(projected_instance(&program, &[invalid]).is_err());
    let mut duplicate = atom.clone();
    duplicate.value.opaque_identity = 101;
    assert!(projected_instance(&program, &[atom.clone(), duplicate]).is_err());
    assert!(projected_instance(&program, &[atom.clone(), atom]).is_err());
}

#[test]
fn projected_host_observation_preserves_absence_and_replacement() {
    let (program, atom) = projected_fixture(true);
    let program = publish_fixture(&program.program);
    let mut instance = projected_instance(&program, std::slice::from_ref(&atom)).unwrap();
    assert!(instance.borrowed_entry_host_atom(0, &atom.path).is_err());
    assert!(matches!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(100))
            .unwrap(),
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
    ));
    assert_eq!(
        instance.borrowed_entry_host_atom(0, &atom.path).unwrap(),
        Some(atom.value.clone())
    );
    assert!(instance.borrowed_entry_host_atom(1, &atom.path).is_err());
    assert!(instance.borrowed_entry_host_atom(0, &[]).is_err());
    let execution = instance.execution.as_mut().unwrap();
    let (_, _, root) = &execution.borrowed_entry_storage[0];
    let selected = execution
        .projected_empty_host_value(root, &atom.path)
        .unwrap();
    let home = StructuralRuntimePlace::from(&selected);
    execution
        .structural_host_atoms
        .insert(
            home.clone(),
            crate::storage::structural_storage::HostStructuralPayload::Modified,
        )
        .unwrap();
    assert!(
        instance.borrowed_entry_host_atom(0, &atom.path).is_err(),
        "invalid payload state is not an ordinary absent value"
    );
    let execution = instance.execution.as_mut().unwrap();
    execution
        .structural_host_atoms
        .insert(
            home.clone(),
            crate::storage::structural_storage::HostStructuralPayload::Opaque(
                atom.value.opaque_identity,
            ),
        )
        .unwrap();
    let retirement = execution.prepare_subtree_retirement(&home).unwrap();
    execution.prune_subtree(retirement).unwrap();
    assert_eq!(
        execution.borrowed_entry_storage[0].2.opaque_identity, 42,
        "replacing the value does not change its stable borrowed home"
    );
    assert_eq!(
        instance.borrowed_entry_host_atom(0, &atom.path).unwrap(),
        None
    );

    let mut absent = projected_instance(&program, &[]).unwrap();
    absent
        .invoke(&mut terminal_work::WorkMeter::with_budget(100))
        .unwrap();
    assert_eq!(
        absent.borrowed_entry_host_atom(0, &atom.path).unwrap(),
        None
    );
}

#[test]
fn projected_host_copies_preserve_reservation_error_order() {
    let (program, atom) = projected_fixture(true);
    // The supplied root already owns 42. The repeated affine atom at 100
    // would also fail, but reservations must report the lower identity first.
    let mut collision = atom.clone();
    collision.value.opaque_identity = 42;
    for atoms in [
        [collision.clone(), atom.clone(), atom.clone()],
        [atom.clone(), collision, atom.clone()],
    ] {
        assert!(matches!(
            projected_instance(&program, &atoms),
            Err(TerminalInterpretError::StructuralArgumentAliasing(42))
        ));
    }
}

#[test]
fn projected_host_tokens_are_reserved_before_local_allocation() {
    let (program, mut atom) = projected_fixture(true);
    atom.value.opaque_identity = 0;
    let mut instance = projected_instance(&program, std::slice::from_ref(&atom)).unwrap();
    let execution = instance.execution.as_mut().unwrap();
    let identity = execution.local_structural_identities.allocate().unwrap();
    assert!(
        ![0, 1, 42].contains(&identity),
        "projected, static and supplied identities are reserved"
    );
}

#[test]
fn entry_and_result_observe_typed_storage_and_reject_unknown_coordinates() {
    for value in [false, true] {
        let mut instance = instance(TerminalScalarValue::BooleanBits(
            value,
            semantic_vocabulary::BooleanWidth::BYTE,
        ))
        .unwrap();
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::ArgumentAtHostCall(0), &[])
                .unwrap_err(),
            TerminalStorageObservationError::PendingHostComputationRequired
        );
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::ReturnedArgument(0), &[])
                .unwrap_err(),
            TerminalStorageObservationError::NormalReturnRequired
        );
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::Result, &[])
                .unwrap_err(),
            TerminalStorageObservationError::NormalReturnRequired
        );
        assert!(matches!(
            instance
                .invoke(&mut terminal_work::WorkMeter::with_budget(100))
                .unwrap(),
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Structural(_))
        ));
        let expected =
            TerminalStorageObservationValue::Storage(crate::TerminalStorageContents::Scalar {
                value: TerminalScalarValue::BooleanBits(
                    value,
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                stored_scalar: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            });
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::ReturnedArgument(0), &[])
                .unwrap(),
            expected
        );
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::Result, &[])
                .unwrap(),
            expected
        );
        let unknown = [Path::Field(StructuralFieldId::new(99).unwrap())];
        assert_eq!(
            instance
                .observe_storage(
                    crate::TerminalObservationRoot::ReturnedArgument(0),
                    &unknown
                )
                .unwrap_err(),
            TerminalStorageObservationError::UnknownPath
        );
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::Result, &unknown)
                .unwrap_err(),
            TerminalStorageObservationError::UnknownPath
        );
        assert_eq!(
            instance
                .observe_storage(crate::TerminalObservationRoot::ReturnedArgument(1), &[])
                .unwrap_err(),
            TerminalStorageObservationError::NotBorrowedEntryArgument { argument_index: 1 }
        );
    }
}

#[test]
fn direct_walker_matches_cursor_observe_and_refuses_mismatched_or_restricted_fields() {
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let mut identities = module.identities.clone().into_builder();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let sum_type = StructuralTypeId::new(3).unwrap();
    let root_type = StructuralTypeId::new(4).unwrap();
    let active_case = StructuralCaseId::new(1).unwrap();
    let payload_field_id = StructuralFieldId::new(1).unwrap();
    let count_field_id = StructuralFieldId::new(1).unwrap();
    let items_field_id = StructuralFieldId::new(2).unwrap();
    let state_field_id = StructuralFieldId::new(3).unwrap();
    let count_name = identities.intern("count");
    let items_name = identities.intern("items");
    let state_name = identities.intern("state");
    let payload_name = identities.intern("tag");

    let count_field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: count_field_id,
        identity: count_name,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Scalar(u64_scalar),
        storage: None,
    };
    let items_field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: items_field_id,
        identity: items_name,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(array_type),
        storage: None,
    };
    let state_field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: state_field_id,
        identity: state_name,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(sum_type),
        storage: None,
    };
    let payload_field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: payload_field_id,
        identity: payload_name,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Scalar(u64_scalar),
        storage: None,
    };
    let root_fields = vec![count_field.clone(), items_field, state_field];
    let payload_fields = vec![payload_field.clone()];

    for declaration in [
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: element_type,
            identity: identities.intern("elem_u64"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(u64_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: array_type,
            identity: identities.intern("elem_array"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: terminal_psi::ArrayExtent::Literal(3),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: sum_type,
            identity: identities.intern("sum_state"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Sum {
                cases: vec![terminal_psi::StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: active_case,
                    identity: identities.intern("Active"),
                    fields: payload_fields.clone(),
                }],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: root_type,
            identity: identities.intern("root_record"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: root_fields.clone(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ] {
        module.types.structural_types.push(declaration);
    }
    module.identities = identities.build();
    let place = PlaceId::new(1).unwrap();
    let machine = &mut module.machines[0];
    machine.parameter_order = vec![BoundaryParameterKind::Structural];
    machine.structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: root_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    machine.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place,
        structural_type: root_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    machine.blocks[0].terminator = Terminator::ReturnStructural {
        edge: EdgeId::new(1).unwrap(),
        source: place,
        returned_claims: Vec::new(),
        cleanup_actions: Vec::new().into(),
    };

    let program = publish_fixture(&program);
    let execution = TerminalExecution::start_with_program(
        program.program.clone(),
        &[],
        crate::TerminalStructuralInputs {
            arguments: &[TerminalStructuralValue::minted(7, root_type, Vec::new())],
            zero_initialized_arguments: &[0],
            ..Default::default()
        },
        None,
        None,
    )
    .unwrap();
    let mut instance = TerminalInstance::new(program, execution, Vec::new());
    instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(100))
        .unwrap();

    let cursor = instance
        .observation_cursor(TerminalObservationRoot::Result)
        .unwrap();
    assert!(cursor.direct_walker(element_type).is_none());
    let mut walker = cursor
        .direct_walker(root_type)
        .expect("eligible root walker");

    assert_eq!(
        TerminalStorageObservationValue::Storage(
            walker
                .observe_scalar_field(&root_fields, &count_field, false)
                .unwrap()
        ),
        cursor.observe(&[Path::Field(count_field_id)]).unwrap()
    );

    walker.push_field(state_name);
    assert_eq!(walker.observe_sum_case(sum_type).unwrap(), active_case);
    assert!(walker.observe_sum_case(root_type).is_err());
    assert_eq!(
        TerminalStorageObservationValue::Storage(
            walker
                .observe_scalar_field(&payload_fields, &payload_field, true)
                .unwrap()
        ),
        cursor
            .observe(&[
                Path::Field(state_field_id),
                Path::Case(active_case),
                Path::Field(payload_field_id),
            ])
            .unwrap()
    );
    walker.pop();

    let element_declaration = instance.program().structural_type(element_type).unwrap();
    walker.push_field(items_name);
    for idx in 0..3 {
        walker.push_index(idx);
        assert_eq!(
            TerminalStorageObservationValue::Storage(
                walker
                    .observe_primitive_scalar(element_declaration, u64_scalar)
                    .unwrap()
                    .unwrap()
            ),
            cursor
                .observe(&[Path::Field(items_field_id), Path::FixedIndex(idx)])
                .unwrap()
        );
        walker.pop();
    }
    walker.pop();

    let atomic_field = StructuralFieldDeclaration {
        field_type: StructuralFieldType::Atomic(u64_scalar),
        ..count_field.clone()
    };
    assert_eq!(
        walker
            .observe_scalar_field(std::slice::from_ref(&atomic_field), &atomic_field, false)
            .unwrap_err(),
        TerminalStorageObservationError::UnknownPath
    );
    let erased_field = StructuralFieldDeclaration {
        relevance: terminal_psi::BindingRelevance::Erased,
        ..count_field.clone()
    };
    assert_eq!(
        walker
            .observe_scalar_field(std::slice::from_ref(&erased_field), &erased_field, false)
            .unwrap_err(),
        TerminalStorageObservationError::UnknownPath
    );
    let fragmented_field = StructuralFieldDeclaration {
        storage: Some(AuthoredFieldStorage::Fragmented(
            semantic_vocabulary::AuthoredBitFragments::new(Vec::new()),
        )),
        ..count_field.clone()
    };
    assert!(
        walker
            .observe_scalar_field(
                std::slice::from_ref(&fragmented_field),
                &fragmented_field,
                false
            )
            .is_err()
    );
}
