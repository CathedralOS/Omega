// Unit tests for receiving native-borrow and reference-view geometry validation in
// `storage_foundations`.

use super::validate_establish_reference;
use crate::codec_error::CodecError;
use crate::semantic_module::entry_tests::unit_machine;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, IntegerValue, MachineId,
    OperationId, PlaceId, ScalarType, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
    ValueId,
};
use terminal_psi::*;

#[test]
fn native_borrows_require_address_or_exact_shared_reference_and_affine_result() {
    use super::validate_native_borrow;
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    let ty = |id| StructuralTypeId::new(id).unwrap();
    let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let address_type = ScalarType::Integer(IntegerType::address(64).unwrap());
    let address = ValueId::new(1).unwrap();
    let argument = PlaceId::new(1).unwrap();
    let mut module = TerminalModule::declarations();
    let shapes = [
        StructuralTypeShape::PrimitiveScalar(byte),
        StructuralTypeShape::Reference {
            referent: ty(1),
            access: SharedBorrow,
        },
        StructuralTypeShape::Reference {
            referent: ty(1),
            access: MutableBorrow,
        },
        StructuralTypeShape::Reference {
            referent: ty(2),
            access: MutableBorrow,
        },
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(SharedBorrow),
        }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(MutableBorrow),
        }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            access: Some(SharedBorrow),
            capacity: 4,
        }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            access: Some(MutableBorrow),
            capacity: 4,
        }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            access: Some(MutableBorrow),
            capacity: 8,
        }),
        StructuralTypeShape::ElementView {
            element: ty(1),
            access: Some(SharedBorrow),
        },
        StructuralTypeShape::ElementView {
            element: ty(1),
            access: Some(MutableBorrow),
        },
        StructuralTypeShape::ElementView {
            element: ty(2),
            access: Some(MutableBorrow),
        },
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 4 }),
    ];
    for (index, shape) in shapes.into_iter().enumerate() {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: ty(index as u64 + 1),
                identity: TerminalIdentityIndex(index as u32 + 1),
                shape,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            });
    }
    let mut machine = unit_machine(MachineId::new(1).unwrap());
    machine.parameters.push(ValueDeclaration {
        id: address,
        scalar_type: address_type,
        qualifications: Default::default(),
    });
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: argument,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    machine
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place: argument,
            position: 0,
            structural_type: ty(2),
            multiplicity: StructuralMultiplicity::Affine,
            access: SharedBorrow,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: vec![],
        });
    let operation = |kind, result_ty, multiplicity| Operation {
        id: OperationId::new(1).unwrap(),
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
        result: OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
            place: PlaceId::new(2).unwrap(),
            structural_type: result_ty,
            multiplicity,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: vec![],
            qualification_establishments: vec![],
            claims: vec![],
        })),
        kind,
    };
    let check_native = |module: &TerminalModule, body: &TerminalMachine, op: &Operation| {
        let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
        let scalar_index = terminal_semantics::MachineScalarIndex::new(body);
        validate_native_borrow(&analyses, body, op, &scalar_index)
    };
    let affine = StructuralMultiplicity::Affine;
    let at = OperationKind::BorrowAt {
        address,
        element_count: None,
    };
    for result in [ty(2), ty(3)] {
        check_native(&module, &machine, &operation(at.clone(), result, affine)).unwrap();
    }
    assert!(check_native(&module, &machine, &operation(at.clone(), ty(1), affine)).is_err());
    assert!(check_native(&module, &machine, &operation(at.clone(), ty(6), affine)).is_err());
    machine.parameters[0].scalar_type = byte;
    assert!(check_native(&module, &machine, &operation(at, ty(3), affine)).is_err());

    let element_count = ValueId::new(2).unwrap();
    let unsigned_count = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    machine.parameters[0].scalar_type = unsigned_count;
    machine.parameters.push(ValueDeclaration {
        id: element_count,
        scalar_type: unsigned_count,
        qualifications: Default::default(),
    });
    let slice = OperationKind::BorrowAt {
        address,
        element_count: Some(element_count),
    };
    for result in [ty(5), ty(6), ty(10), ty(11)] {
        check_native(&module, &machine, &operation(slice.clone(), result, affine)).unwrap();
    }
    for result in [ty(3), ty(7), ty(13), ty(14)] {
        assert!(
            check_native(&module, &machine, &operation(slice.clone(), result, affine)).is_err()
        );
    }
    machine.parameters[1].scalar_type = byte;
    assert!(check_native(&module, &machine, &operation(slice, ty(10), affine)).is_err());

    let upgrade = OperationKind::UpgradeMutability {
        source: StructuralArgument::whole(argument, SharedBorrow),
    };
    check_native(
        &module,
        &machine,
        &operation(upgrade.clone(), ty(3), affine),
    )
    .unwrap();
    for (result, multiplicity) in [
        (ty(2), affine),
        (ty(4), affine),
        (ty(3), StructuralMultiplicity::Unrestricted),
    ] {
        assert!(
            check_native(
                &module,
                &machine,
                &operation(upgrade.clone(), result, multiplicity)
            )
            .is_err()
        );
    }
    machine.structural_parameters[0].structural_type = ty(3);
    assert!(check_native(&module, &machine, &operation(upgrade, ty(3), affine)).is_err());

    let upgrade = || OperationKind::UpgradeMutability {
        source: StructuralArgument::whole(argument, SharedBorrow),
    };
    for (input, output, accepted) in [
        (5, 6, true),
        (7, 8, true),
        (10, 11, true),
        (7, 9, false),
        (10, 12, false),
        (7, 6, false),
        (14, 8, false),
        (10, 3, false),
        (2, 11, false),
        (5, 5, false),
        (6, 6, false),
        (13, 6, true),
        (5, 13, false),
    ] {
        machine.structural_parameters[0].structural_type = ty(input);
        assert_eq!(
            check_native(&module, &machine, &operation(upgrade(), ty(output), affine)).is_ok(),
            accepted,
            "upgrade {input} to {output}",
        );
    }
    machine.structural_parameters[0].structural_type = ty(13);
    machine.structural_parameters[0].access = MutableBorrow;
    assert!(check_native(&module, &machine, &operation(upgrade(), ty(6), affine)).is_err());
}

#[test]
fn byte_views_measure_the_original_field_and_keep_reference_crossings() {
    // This field presents u64 but occupies four bytes. Its logical
    // read type must not authorize an eight-byte view of that storage.
    let ty = |raw| StructuralTypeId::new(raw).unwrap();
    let scalar = |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    let mut module = TerminalModule::declarations();
    let shapes = [
        StructuralTypeShape::PrimitiveScalar(scalar(64)),
        StructuralTypeShape::PrimitiveScalar(scalar(8)),
        StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(7),
                field_type: StructuralFieldType::Scalar(scalar(64)),
                storage: Some(AuthoredFieldStorage::Scalar {
                    byte_offset: 0,
                    stored_scalar: Some(scalar(32)),
                }),
                inline_carrier: Some(ty(1)),
                relevance: BindingRelevance::Relevant,
            }],
            storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                byte_size: 4,
                byte_alignment: 4,
            }),
        },
        StructuralTypeShape::FixedArray {
            element: ty(2),
            length: ArrayExtent::Literal(8),
        },
        StructuralTypeShape::Reference {
            referent: ty(4),
            access: StructuralAccess::SharedBorrow,
        },
        StructuralTypeShape::Reference {
            referent: ty(1),
            access: StructuralAccess::SharedBorrow,
        },
    ];
    for (index, shape) in shapes.into_iter().enumerate() {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: ty(index as u64 + 1),
                identity: TerminalIdentityIndex(index as u32 + 1),
                shape,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: Vec::new(),
            });
    }
    let source = PlaceId::new(1).unwrap();
    let offset = ValueId::new(1).unwrap();
    let mut machine = unit_machine(MachineId::new(1).unwrap());
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: source,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    machine
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place: source,
            position: 0,
            structural_type: ty(3),
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        });
    machine.blocks[0].operations.push(Operation {
        id: OperationId::new(1).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        result: OperationResult::Scalar(ValueDeclaration {
            id: offset,
            scalar_type: scalar(64),
            qualifications: Default::default(),
        }),
        kind: OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(0),
        },
    });
    let mut formation = Operation {
        id: OperationId::new(2).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        result: OperationResult::Structural(std::sync::Arc::new(StructuralOperationResult {
            place: PlaceId::new(2).unwrap(),
            structural_type: ty(5),
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        })),
        kind: OperationKind::EstablishReference {
            source: StructuralArgument {
                place: source,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(7))],
                access: StructuralAccess::SharedBorrow,
            },
            storage: Some(ReferenceStorageView {
                window_end: None,
                byte_offset: offset,
                stored_scalar: None,
            }),
        },
    };
    let check_ref = |module: &TerminalModule, body: &TerminalMachine, op: &Operation| {
        let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
        let scalar_index = terminal_semantics::MachineScalarIndex::new(body);
        validate_establish_reference(&analyses, body, op, &scalar_index, false)
    };
    assert_eq!(
        check_ref(&module, &machine, &formation),
        Err(CodecError::MalformedStructuralFoundation(
            "reference establishment has incompatible source storage geometry"
        ))
    );
    // Saving the field loan before recasting it must give the same answer
    // as a direct view. Its u64 presentation alone cannot prove eight bytes.
    let saved = |module: &TerminalModule, replaced, moved, intermediate| {
        let mut body = machine.clone();
        let define = |body: &mut TerminalMachine, mut op: Operation| {
            let next = body.blocks[0].operations.len() as u64 + 1;
            let place = PlaceId::new(next + 1).unwrap();
            op.id = OperationId::new(next).unwrap();
            let Some(result) = op.result.structural_mut() else {
                unreachable!()
            };
            result.place = place;
            result.structural_type = ty(6);
            body.structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op.id,
                    structural_type: ty(6),
                },
            });
            body.blocks[0].operations.push(op);
            place
        };
        let mut parent = formation.clone();
        let OperationKind::EstablishReference { storage, .. } = &mut parent.kind else {
            unreachable!()
        };
        *storage = None;
        let mut descriptor = define(&mut body, parent.clone());
        if replaced {
            // A whole descriptor store must invalidate the original capture.
            let replacement = define(&mut body, parent);
            body.blocks[0].operations.push(Operation {
                id: OperationId::new(4).unwrap(),
                kind: OperationKind::StoreStructuralField {
                    streaming: false,
                    destination: descriptor,
                    path: Vec::new(),
                    field: None,
                    value: StructuralArgument {
                        place: replacement,
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    },
                    disposition: StructuralStoreDisposition::ReplaceDiscardable,
                },
                result: OperationResult::Unit,
                ..formation.clone()
            });
        }
        if let Some(previous) = intermediate {
            // A second cast must still measure the field behind the first view.
            let mut view = formation.clone();
            let OperationKind::EstablishReference {
                source,
                storage: Some(storage),
            } = &mut view.kind
            else {
                unreachable!()
            };
            source.place = descriptor;
            source.path = vec![StructuralPathSegment::Referent];
            *storage = previous;
            descriptor = define(&mut body, view);
        }
        if moved {
            let mut transfer = formation.clone();
            transfer.kind = OperationKind::MoveStructuralValue {
                source: StructuralArgument {
                    place: descriptor,
                    path: Vec::new(),
                    access: StructuralAccess::Owned,
                },
            };
            descriptor = define(&mut body, transfer);
        }
        let mut child = formation.clone();
        child.id = OperationId::new(body.blocks[0].operations.len() as u64 + 1).unwrap();
        let OperationKind::EstablishReference { source, .. } = &mut child.kind else {
            unreachable!()
        };
        source.place = descriptor;
        source.path = vec![StructuralPathSegment::Referent];
        body.blocks[0].operations.push(child.clone());
        let analyses = terminal_semantics::ModuleAnalyses::new(module).unwrap();
        let scalar_index = terminal_semantics::MachineScalarIndex::new(&body);
        validate_establish_reference(&analyses, &body, &child, &scalar_index, false)
    };
    let whole = |bits| ReferenceStorageView {
        byte_offset: offset,
        window_end: None,
        stored_scalar: Some(scalar(bits)),
    };
    for moved in [false, true] {
        for intermediate in [None, Some(whole(64)), Some(whole(32))] {
            assert_eq!(
                saved(&module, false, moved, intermediate),
                Err(CodecError::MalformedStructuralFoundation(
                    "reference establishment has incompatible source storage geometry"
                ))
            );
        }
    }
    let StructuralTypeShape::Record { fields, storage } =
        &mut module.types.structural_types[2].shape
    else {
        unreachable!()
    };
    fields[0].storage = Some(AuthoredFieldStorage::Scalar {
        byte_offset: 0,
        stored_scalar: Some(scalar(64)),
    });
    *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
        byte_size: 8,
        byte_alignment: 8,
    });
    assert_eq!(check_ref(&module, &machine, &formation), Ok(()));

    let shifted = ReferenceStorageView {
        byte_offset: ValueId::new(2).unwrap(),
        ..whole(64)
    };
    assert_eq!(
        saved(&module, false, false, Some(shifted)),
        Err(CodecError::MalformedStructuralFoundation(
            "reference establishment has incompatible source storage geometry"
        ))
    );
    for moved in [false, true] {
        for intermediate in [None, Some(whole(64))] {
            assert_eq!(saved(&module, false, moved, intermediate), Ok(()));
            assert_eq!(
                saved(&module, true, moved, intermediate),
                Err(CodecError::MalformedStructuralFoundation(
                    "reference view crossing requires its captured physical storage correspondence"
                ))
            );
        }
    }
    // The source producer marks shared references as copyable. The
    // importer must retain that permission without granting it to
    // an exclusive reference or inventing a linear claim.
    let Some(result) = formation.result.structural_mut() else {
        unreachable!()
    };
    result.multiplicity = StructuralMultiplicity::Unrestricted;
    assert_eq!(check_ref(&module, &machine, &formation), Ok(()));
    let StructuralTypeShape::Reference { access, .. } = &mut module.types.structural_types[4].shape
    else {
        unreachable!()
    };
    *access = StructuralAccess::MutableBorrow;
    let OperationKind::EstablishReference { source, .. } = &mut formation.kind else {
        unreachable!()
    };
    source.access = StructuralAccess::MutableBorrow;
    machine.structural_parameters[0].access = StructuralAccess::MutableBorrow;
    assert_eq!(
        check_ref(&module, &machine, &formation),
        Err(CodecError::MalformedStructuralFoundation(
            "reference establishment has inconsistent carrier ownership or access"
        ))
    );
    let StructuralTypeShape::Reference { access, .. } = &mut module.types.structural_types[4].shape
    else {
        unreachable!()
    };
    *access = StructuralAccess::SharedBorrow;
    let OperationKind::EstablishReference { source, .. } = &mut formation.kind else {
        unreachable!()
    };
    source.access = StructuralAccess::SharedBorrow;
    machine.structural_parameters[0].access = StructuralAccess::SharedBorrow;
    let Some(result) = formation.result.structural_mut() else {
        unreachable!()
    };
    result.multiplicity = StructuralMultiplicity::Linear;
    assert_eq!(
        check_ref(&module, &machine, &formation),
        Err(CodecError::MalformedStructuralFoundation(
            "reference establishment has inconsistent carrier ownership or access"
        ))
    );
    let Some(result) = formation.result.structural_mut() else {
        unreachable!()
    };
    result.multiplicity = StructuralMultiplicity::Affine;

    // A reference result can retain its own narrower physical codec.
    // Reducing its referent to u64 must not erase the crossing fence.
    machine.structural_parameters[0].structural_type = ty(6);
    machine.structural_parameters[0].access = StructuralAccess::Owned;
    let OperationKind::EstablishReference { source, .. } = &mut formation.kind else {
        unreachable!()
    };
    source.path = vec![StructuralPathSegment::Referent];
    assert_eq!(
        check_ref(&module, &machine, &formation),
        Err(CodecError::MalformedStructuralFoundation(
            "reference view crossing requires its captured physical storage correspondence"
        ))
    );
}
