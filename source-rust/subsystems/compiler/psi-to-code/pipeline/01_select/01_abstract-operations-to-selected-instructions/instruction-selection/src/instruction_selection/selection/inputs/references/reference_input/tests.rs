// Unit tests for `reference_input` covering storage-view alignment and extent
// checks, opened package-witness call arguments, and resident access-reference paths.

use operation_operands::access_references::{AccessReferenceBacking, ResidentReferenceBacking};
use semantic_vocabulary::{
    IntegerSign, IntegerType, ObligationId, PlaceId, ScalarType, StructuralDomainId,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    BindingRelevance, ResidentReferenceSource, StructuralAccess, StructuralArgument,
    StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

fn type_id(value: u64) -> StructuralTypeId {
    StructuralTypeId::new(value).unwrap()
}

fn field(identity: u32, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(u64::from(identity)).unwrap(),
        identity: TerminalIdentityIndex(identity),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

fn declaration(identity: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: type_id(u64::from(identity)),
        identity: TerminalIdentityIndex(identity),
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: if identity == 1 {
            terminal_psi::StructuralMultiplicity::Linear
        } else {
            terminal_psi::StructuralMultiplicity::Affine
        },
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    }
}

fn catalog() -> Vec<StructuralTypeDeclaration> {
    let length = StructuralFieldType::Scalar(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    ));
    let mut region = declaration(
        7,
        StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: StructuralRecordStorage::Packed,
        },
    );
    region.owns_linear_claim = true;
    region.multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    let mut region_field = field(12, StructuralFieldType::Structural(type_id(7)));
    region_field.relevance = BindingRelevance::Erased;
    vec![
        declaration(
            1,
            StructuralTypeShape::Record {
                fields: vec![
                    field(10, length.clone()),
                    field(
                        11,
                        StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                    ),
                    region_field,
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            2,
            StructuralTypeShape::Reference {
                referent: type_id(1),
                access: StructuralAccess::MutableBorrow,
            },
        ),
        declaration(
            3,
            StructuralTypeShape::Record {
                fields: vec![
                    field(20, length),
                    field(21, StructuralFieldType::Structural(type_id(2))),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            4,
            StructuralTypeShape::FixedArray {
                element: type_id(3),
                length: terminal_psi::ArrayExtent::Literal(4),
            },
        ),
        declaration(5, StructuralTypeShape::Opaque),
        declaration(6, StructuralTypeShape::Opaque),
        region,
    ]
}

fn backing() -> AccessReferenceBacking {
    AccessReferenceBacking::Resident(ResidentReferenceBacking {
        owner: type_id(1),
        schema: type_id(5),
        carrier: type_id(6),
        roles: ResidentReferenceSource {
            base: StructuralFieldId::new(11).unwrap(),
            length: StructuralFieldId::new(10).unwrap(),
            granted: StructuralDomainId::new(1).unwrap(),
            resident: StructuralDomainId::new(2).unwrap(),
        },
        placement_commitment: [7; 32],
    })
}

// These are the native declarations captured from the unchanged
// CLayout Words16 + tail16 view of Receiver's byte field. The scalar
// inline carrier is renamed 16 -> 5 and unreferenced declarations
// are omitted. The source/target geometry and row stay exact.
fn storage_view_function(
    byte_length: u64,
    misaligned: bool,
) -> crate::test_support::fixtures::FunctionFixture {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
        LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedScalarTerminator,
        LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, BlockId, EdgeId, MachineId, OperationId,
        StructuralCaseId, StructuralPlaceKind,
    };
    use terminal_psi::{
        ArrayExtent, ReferenceStorageView, StructuralCaseDeclaration, StructuralMultiplicity,
        StructuralOperationResult, StructuralParameterDeclaration, StructuralPlaceDeclaration,
    };

    let integer =
        |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    let plain = |identity, shape| StructuralTypeDeclaration {
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        ..declaration(identity, shape)
    };
    let word = |id, identity, offset| StructuralFieldDeclaration {
        id: StructuralFieldId::new(id).unwrap(),
        inline_carrier: Some(type_id(5)),
        storage: Some(AuthoredFieldStorage::Direct {
            byte_offset: offset,
        }),
        ..field(identity, StructuralFieldType::Scalar(integer(64)))
    };
    let mut receiver_fields = vec![
        StructuralFieldDeclaration {
            id: StructuralFieldId::new(1).unwrap(),
            ..field(6, StructuralFieldType::Structural(type_id(1)))
        },
        StructuralFieldDeclaration {
            id: StructuralFieldId::new(2).unwrap(),
            inline_carrier: Some(type_id(5)),
            ..field(7, StructuralFieldType::Scalar(integer(64)))
        },
        StructuralFieldDeclaration {
            id: StructuralFieldId::new(3).unwrap(),
            ..field(8, StructuralFieldType::Structural(type_id(3)))
        },
    ];
    if misaligned {
        receiver_fields.insert(2, field(20, StructuralFieldType::Scalar(integer(8))));
    }
    let types = vec![
        plain(
            1,
            StructuralTypeShape::Sum {
                cases: (1..=2)
                    .map(|identity| StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(u64::from(identity)).unwrap(),
                        identity: TerminalIdentityIndex(identity),
                        fields: Vec::new(),
                    })
                    .collect(),
            },
        ),
        plain(2, StructuralTypeShape::PrimitiveScalar(integer(8))),
        plain(
            3,
            StructuralTypeShape::FixedArray {
                element: type_id(2),
                length: ArrayExtent::Literal(byte_length),
            },
        ),
        plain(
            4,
            StructuralTypeShape::Record {
                fields: receiver_fields,
                storage: StructuralRecordStorage::Packed,
            },
        ),
        plain(5, StructuralTypeShape::PrimitiveScalar(integer(64))),
        plain(
            6,
            StructuralTypeShape::Record {
                fields: vec![word(6, 10, 0), word(7, 11, 8)],
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                }),
            },
        ),
        plain(
            7,
            StructuralTypeShape::FixedArray {
                element: type_id(2),
                length: ArrayExtent::Literal(16),
            },
        ),
        plain(
            8,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        id: StructuralFieldId::new(8).unwrap(),
                        ..field(15, StructuralFieldType::Structural(type_id(6)))
                    },
                    StructuralFieldDeclaration {
                        id: StructuralFieldId::new(9).unwrap(),
                        ..field(16, StructuralFieldType::Structural(type_id(7)))
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        StructuralTypeDeclaration {
            multiplicity: StructuralMultiplicity::Affine,
            ..plain(
                9,
                StructuralTypeShape::Reference {
                    referent: type_id(8),
                    access: StructuralAccess::SharedBorrow,
                },
            )
        },
    ];
    let source_place = PlaceId::new(1).unwrap();
    let result_place = PlaceId::new(2).unwrap();
    let operation = OperationId::new(2).unwrap();
    let shape = ValueShape::borrowed_reference(if misaligned { 56 } else { 48 }, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target::NativeTarget::linux_x64()),
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap();
    let parameter = StructuralParameterDeclaration {
        place: source_place,
        position: 0,
        structural_type: type_id(4),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let row = LegalizedScalarInstruction {
        operation,
        result: None,
        kind: LegalizedScalarInstructionKind::EstablishReference {
            result: StructuralOperationResult {
                place: result_place,
                structural_type: type_id(9),
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
            source: StructuralArgument {
                place: source_place,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(8))].into(),
                access: StructuralAccess::SharedBorrow,
            },
            storage: Some(ReferenceStorageView {
                window_end: None,
                byte_offset: ValueId::new(2).unwrap(),
                stored_scalar: None,
            }),
            indices: Vec::new().into(),
            shape: ValueShape::integer(8, 8),
        },
        work: Vec::new().into(),
        effect: EffectLink {
            input: 0,
            output: 0,
        },
        ownership: Vec::new().into(),
    };
    crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(2).unwrap(),
        attachment: None,
        provenance: Default::default(),
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.into(),
            parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                semantic: parameter,
                target: target_vocabulary::TargetStructuralParameter {
                    place: source_place,
                    structural_type: type_id(4),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    projected_qualifications: Vec::new().into(),
                    shape,
                    placement: call_plan.parameters[0].clone(),
                },
            }]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: source_place,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: result_place,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: operation,
                        structural_type: type_id(9),
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        call_plan,
        entry_block: BlockId::new(1).unwrap(),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new().into(),
            instructions: vec![row],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: Vec::new().into(),
            }),
        }],
    }
}

#[test]
fn storage_view_establishment_keeps_prepared_native_geometry() {
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use calling_conventions::ValueShape;
    use legalized_operations::LegalizedScalarInstructionKind;

    for (length, misaligned, accepted) in [(31, false, false), (32, true, false), (32, false, true)]
    {
        let function = storage_view_function(length, misaligned);
        let catalog = &function.structural.as_ref().unwrap().structural_types;
        let geometry = NativeGeometry::new(catalog, target::NativeTarget::linux_x64()).unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let prepared = NativeFunction::new(&fixture, &geometry);
        let row = &function.blocks[0].instructions[0];
        let LegalizedScalarInstructionKind::EstablishReference {
            result,
            source,
            shape,
            ..
        } = &row.kind
        else {
            unreachable!()
        };
        assert_eq!(*shape, ValueShape::integer(8, 8));
        assert_eq!(super::root_type(&prepared, source.place), Some(type_id(4)));
        assert_eq!(
            crate::instruction_selection::selection::aggregate_result_input::home(
                &prepared,
                result.place
            ),
            Some((row.operation, result))
        );
        let projected = crate::instruction_selection::reference_formation_geometry(
            type_id(4),
            &source.path,
            &geometry,
        )
        .unwrap();
        assert_eq!(projected.byte_offset, if misaligned { 17 } else { 16 });
        assert_eq!(projected.selected.as_structural(), Some(type_id(3)));
        assert!(projected.elements.is_empty());
        assert!(projected.pointer_slots.is_empty());
        assert_eq!(geometry.shape(type_id(4)).unwrap().alignment, 8);
        assert_eq!(
            function.structural.as_ref().unwrap().parameters[0]
                .target
                .shape,
            ValueShape::borrowed_reference(geometry.shape(type_id(4)).unwrap().byte_size, 8)
        );
        assert_eq!(
            geometry.shape(type_id(8)).unwrap(),
            ValueShape::integer(32, 8)
        );

        if accepted {
            let mut wrong_shape = function.clone();
            let LegalizedScalarInstructionKind::EstablishReference { shape, .. } =
                &mut wrong_shape.blocks[0].instructions[0].kind
            else {
                unreachable!()
            };
            *shape = ValueShape::integer(16, 8);
            let wrong_geometry = NativeGeometry::new(
                &wrong_shape.structural.as_ref().unwrap().structural_types,
                target::NativeTarget::linux_x64(),
            )
            .unwrap();
            assert!(
                super::establishment(
                    &NativeFunction::new(
                        &crate::test_support::fixture_slab(wrong_shape.clone()),
                        &wrong_geometry
                    ),
                    Some(&wrong_shape.blocks[0].instructions[0].kind),
                    wrong_shape.blocks[0].instructions[0].result,
                    wrong_shape.blocks[0].instructions[0].operation
                )
                .is_none()
            );
            let mut owned_source = function.clone();
            let LegalizedScalarInstructionKind::EstablishReference { source, .. } =
                &mut owned_source.blocks[0].instructions[0].kind
            else {
                unreachable!()
            };
            source.access = StructuralAccess::Owned;
            let owned_geometry = NativeGeometry::new(
                &owned_source.structural.as_ref().unwrap().structural_types,
                target::NativeTarget::linux_x64(),
            )
            .unwrap();
            assert!(
                super::establishment(
                    &NativeFunction::new(
                        &crate::test_support::fixture_slab(owned_source.clone()),
                        &owned_geometry
                    ),
                    Some(&owned_source.blocks[0].instructions[0].kind),
                    owned_source.blocks[0].instructions[0].result,
                    owned_source.blocks[0].instructions[0].operation
                )
                .is_none()
            );
        }
        let address = super::establishment(&prepared, Some(&row.kind), row.result, row.operation);
        if accepted {
            let address =
                address.expect("aligned 32-byte field needs its prepared native geometry");
            assert_eq!(address.place, source.place);
            assert_eq!(address.byte_offset, 16);
            assert!(!address.load_pointer);
            assert!(!address.load_codec);
            assert!(address.codec.is_none());
            assert!(address.indices.is_empty());
            assert!(address.pointer_slots.is_empty());
        } else {
            assert!(
                address.is_none(),
                "short or misaligned field must remain refused"
            );
        }
    }
}

#[test]
fn storage_view_ranges_keep_exact_extent_and_projection() {
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use legalized_operations::LegalizedScalarInstructionKind;

    for (end, accepted) in [(32, true), (31, false), (33, false)] {
        let mut function = storage_view_function(32, false);
        let LegalizedScalarInstructionKind::EstablishReference { source, .. } =
            &mut function.blocks[0].instructions[0].kind
        else {
            unreachable!()
        };
        source
            .path
            .push(StructuralPathSegment::FixedRange { start: 0, end });
        let geometry = NativeGeometry::new(
            &function.structural.as_ref().unwrap().structural_types,
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let fixture = crate::test_support::fixture_slab(function.clone());
        let prepared = NativeFunction::new(&fixture, &geometry);
        let row = &function.blocks[0].instructions[0];
        let LegalizedScalarInstructionKind::EstablishReference { source, .. } = &row.kind else {
            unreachable!()
        };
        let projected = crate::instruction_selection::reference_formation_geometry(
            type_id(4),
            &source.path,
            &geometry,
        );
        let region = geometry.storage_region(type_id(4), &source.path);
        if end <= 32 {
            assert_eq!(projected.unwrap().byte_offset, 16);
            let region = region.unwrap();
            assert_eq!(region.byte_offset, 16);
            assert_eq!(region.byte_length, end);
            assert!(region.array.is_some());
        } else {
            assert!(projected.is_none());
            assert!(region.is_none());
        }
        let address = super::establishment(&prepared, Some(&row.kind), row.result, row.operation);
        assert_eq!(address.is_some(), accepted, "range end {end}");
        if let Some(address) = address {
            assert_eq!(address.byte_offset, 16);
            assert_eq!(address.place, PlaceId::new(1).unwrap());
        }
    }
}

#[test]
fn storage_view_geometry_does_not_grant_validity_or_missing_layout() {
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};

    for unresolved in [false, true] {
        let mut function = storage_view_function(32, false);
        let words = function
            .structural
            .as_mut()
            .unwrap()
            .structural_types
            .make_mut()
            .iter_mut()
            .find(|row| row.id == type_id(6))
            .unwrap();
        let StructuralTypeShape::Record { fields, storage } = &mut words.shape else {
            unreachable!()
        };
        if unresolved {
            *storage = StructuralRecordStorage::TargetLayout(terminal_psi::LayoutApplicationId(77));
        } else {
            // Equal native footprint cannot manufacture a reference
            // permission from arbitrary source bytes.
            fields[0].field_type = StructuralFieldType::Structural(type_id(9));
            fields[0].inline_carrier = None;
        }
        let geometry = NativeGeometry::new(
            &function.structural.as_ref().unwrap().structural_types,
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        if unresolved {
            assert!(geometry.shape(type_id(8)).is_err());
        } else {
            assert_eq!(
                geometry.shape(type_id(8)).unwrap(),
                calling_conventions::ValueShape::integer(32, 8)
            );
        }
        let fixture = crate::test_support::fixture_slab(function.clone());
        let prepared = NativeFunction::new(&fixture, &geometry);
        assert!(
            super::establishment(
                &prepared,
                Some(&function.blocks[0].instructions[0].kind),
                function.blocks[0].instructions[0].result,
                function.blocks[0].instructions[0].operation
            )
            .is_none()
        );
    }
}

#[test]
fn opened_call_addresses_the_two_words_of_its_exact_array_member() {
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use structural_storage::structural_type_catalog::StorageLayoutInputs;
    use target_vocabulary::{TargetStructuralArgument, TargetStructuralArgumentSource};

    let mut types = catalog();
    types[0].shape = StructuralTypeShape::Opaque;
    let target = target::NativeTarget::linux_x64();
    let witnesses = [type_id(1), type_id(5)];
    let geometry = NativeGeometry::with_storage_inputs(
        &types,
        StorageLayoutInputs {
            package_witnesses: &witnesses,
            ..Default::default()
        },
        target,
    )
    .unwrap();
    let semantic = StructuralArgument {
        place: PlaceId::new(1).unwrap(),
        access: StructuralAccess::MutableBorrow,
        path: vec![
            StructuralPathSegment::FixedIndex(1),
            StructuralPathSegment::Field(TerminalIdentityIndex(21)),
            StructuralPathSegment::Referent,
        ]
        .into(),
    };
    let destination = evaluate_call_plan(
        CallingPolicy::native_for_target(target),
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap()
    .parameters
    .remove(0);
    let mut function = storage_view_function(32, false);
    let signature = function.structural.as_mut().unwrap();
    signature.structural_types = types.clone().into();
    let mut params = signature.parameters.to_vec();
    params[0].semantic.access = StructuralAccess::MutableBorrow;
    params[0].target.access = StructuralAccess::MutableBorrow;
    signature.parameters = params.into();
    let indirect = |byte_offset| {
        target_vocabulary::StructuralArgumentDerivation::IndirectLoan(
            [super::PointerSlot {
                byte_offset,
                indices: 0..0,
                scalar_descriptor: false,
            }]
            .into(),
        )
    };
    let mut argument = TargetStructuralArgument {
        derivation: indirect(32),
        opened_referent: Some(type_id(5)),
        place: semantic.place,
        access: semantic.access,
        path: semantic.path.clone().into(),
        root_structural_type: type_id(4),
        structural_type: type_id(1),
        shape: destination.shape,
        source_byte_offset: 0,
        fixed_array_length: None,
        element_stride: None,
        indices: Vec::new().into(),
        source: TargetStructuralArgumentSource::Placement(
            signature.parameters[0].target.placement.clone(),
        ),
        destination,
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let checked = NativeFunction::new(&fixture, &geometry);
    let validate = |source: &NativeFunction<'_>, argument: &TargetStructuralArgument| {
        super::validate_loan(
            source,
            &source.structural.as_ref()?.parameters[0].semantic,
            &semantic,
            argument,
            &[],
        )
    };
    validate(&checked, &argument).unwrap();
    let target_vocabulary::StructuralArgumentDerivation::IndirectLoan(slots) = &argument.derivation
    else {
        unreachable!()
    };
    let address = super::BorrowedReferenceAddress::new(&argument, slots, &[]).unwrap();
    assert!(address.opened_package);
    assert_eq!(address.pointer_slots.len(), 1);
    // The record contains an eight-byte prefix and a sixteen-byte reference.
    assert_eq!(address.pointer_slots[0].byte_offset, 24 + 8);
    assert_eq!(address.referent_offset, 0);
    assert!(
        super::reference_projection(
            type_id(4),
            &semantic.path,
            semantic.access,
            Some(type_id(5)),
            &geometry,
        )
        .is_none()
    );
    let mut hidden_field = semantic.path.clone();
    hidden_field.push(StructuralPathSegment::Field(TerminalIdentityIndex(10)));
    assert!(
        super::reference_projection(
            type_id(4),
            &hidden_field,
            semantic.access,
            Some(type_id(1)),
            &geometry,
        )
        .is_none()
    );
    argument.opened_referent = Some(type_id(1));
    assert!(validate(&checked, &argument).is_none());
    argument.opened_referent = None;
    assert!(validate(&checked, &argument).is_none());
    let ordinary = NativeGeometry::new(&types, target).unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let ordinary = NativeFunction::new(&fixture, &ordinary);
    assert!(validate(&ordinary, &argument).is_none());
    argument.derivation = indirect(16 + 8);
    validate(&ordinary, &argument).unwrap();
    argument.opened_referent = Some(type_id(5));
    assert!(validate(&ordinary, &argument).is_none());
}

#[test]
fn resident_address_uses_authenticated_field_without_replacing_owner() {
    let types = catalog();
    let source =
        StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::MutableBorrow);
    let physical = backing().address_source(&source, &types).unwrap();
    assert!(source.path.is_empty());
    assert_eq!(physical.place, source.place);
    assert_eq!(physical.access, source.access);
    assert_eq!(
        physical.path,
        vec![StructuralPathSegment::Field(TerminalIdentityIndex(11))]
    );
    let native_geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &types,
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let geometry = crate::instruction_selection::reference_formation_geometry(
        type_id(1),
        &physical.path,
        &native_geometry,
    )
    .unwrap();
    assert_eq!(geometry.byte_offset, 8);
    assert!(geometry.pointer_slots.is_empty());
    assert_eq!(
        geometry.selected.scalar_type(),
        Some(ScalarType::Integer(IntegerType::address(64).unwrap()))
    );
    terminal_semantics::validate_resident_owner_geometry_in_types(
        &types,
        type_id(1),
        StructuralFieldId::new(11).unwrap(),
        StructuralFieldId::new(10).unwrap(),
    )
    .unwrap();
    terminal_semantics::validate_resident_owner_geometry_in_types(
        &types,
        type_id(1),
        StructuralFieldId::new(10).unwrap(),
        StructuralFieldId::new(11).unwrap(),
    )
    .unwrap_err();
}

#[test]
fn resident_address_retains_indices_before_pointer_crossings() {
    let types = catalog();
    let source = StructuralArgument {
        place: PlaceId::new(9).unwrap(),
        access: StructuralAccess::MutableBorrow,
        path: vec![
            StructuralPathSegment::RuntimeIndex {
                index: ValueId::new(3).unwrap(),
                obligation: ObligationId::new(4).unwrap(),
            },
            StructuralPathSegment::Field(TerminalIdentityIndex(21)),
            StructuralPathSegment::Referent,
        ]
        .into(),
    };
    let physical = backing().address_source(&source, &types).unwrap();
    assert_eq!(&physical.path[..source.path.len()], source.path.as_slice());
    assert_eq!(physical.place, source.place);
    let native_geometry = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &types,
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let geometry = crate::instruction_selection::reference_formation_geometry(
        type_id(4),
        &physical.path,
        &native_geometry,
    )
    .unwrap();
    assert_eq!(geometry.byte_offset, 8);
    assert_eq!(geometry.pointer_slots.len(), 1);
    assert_eq!(geometry.pointer_slots[0].byte_offset, 8);
    assert_eq!(geometry.pointer_slots[0].indices, 0..1);
    assert_eq!(geometry.elements.len(), 1);
    assert_eq!(geometry.elements[0].index, ValueId::new(3).unwrap());
    assert_eq!(geometry.elements[0].stride, 16);
    assert_eq!(geometry.elements[0].extent, Some(4));
}

// The body of read_product carries @ProductCapture into a loop block. A call
// in the Registered arm dereferences the buffers field in the case payload.
#[test]
fn read_product_checks_the_joined_reference_against_its_source_and_call_plan() {
    use crate::instruction_selection::SelectedInstructionError;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use crate::instruction_selection::selection::scalar_call_abi::{
        ResolvedCallValidation, function_tables::FunctionCallTables, key_index::CallKeyIndex,
        unit_key_indexed, validate_with_resolved_key,
    };
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind,
    };
    use semantic_vocabulary::{MachineId, StructuralPlaceKind};
    use target_lowering::test_support::{
        block_id, case_id, op, parameter_at, place, reference_type, sum_type, ty,
    };
    use target_vocabulary::{
        AbstractCallTarget, CallSiteOwner, NativeCallOrigin, TargetStructuralArgument,
        TargetStructuralArgumentSource,
    };
    use terminal_psi::{StructuralPlaceDeclaration, TerminalIdentityTableBuilder};

    // Reuse the two-word, eight-aligned record from the storage fixture as
    // the referent. Selection sees only the retained call and declarations.
    let mut names = TerminalIdentityTableBuilder::default();
    let buffers = reference_type(10, names.intern("BuffersRef"), ty(6));
    let payload = field(17, StructuralFieldType::Structural(buffers.id));
    let supply = sum_type(11, names.intern("Supply"), &mut names, &[payload]);
    let capture = declaration(
        12,
        StructuralTypeShape::Record {
            fields: vec![field(18, StructuralFieldType::Structural(supply.id))],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let mut function = storage_view_function(32, false);
    let contract = function.structural.as_mut().unwrap();
    let mut types = contract.structural_types.to_vec();
    types.extend([buffers, supply, capture]);
    contract.structural_types = types.into();
    let joined = parameter_at(3, ty(12));
    let owner = block_id(2);
    let mut places = contract.structural_places.to_vec();
    places.push(StructuralPlaceDeclaration {
        id: joined.place,
        kind: StructuralPlaceKind::BlockParameter {
            block: owner,
            position: joined.position,
        },
    });
    contract.structural_places = places.into();
    let types = contract.structural_types.clone();
    let mut body = function.blocks[0].clone();
    body.id = owner;
    body.structural_parameters = [joined].into();
    body.instructions[0].operation = op(67);
    function.blocks.push(body);

    let target = target::NativeTarget::linux_x64();
    let policy = CallingPolicy::native_for_target(target);
    let geometry = NativeGeometry::new(&types, target).unwrap();
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let key_index = CallKeyIndex::new(&environment);
    let semantic = StructuralArgument {
        place: place(3),
        access: StructuralAccess::SharedBorrow,
        path: vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(18)),
            StructuralPathSegment::Case(case_id(1)),
            StructuralPathSegment::Field(TerminalIdentityIndex(17)),
            StructuralPathSegment::Referent,
        ]
        .into(),
    };
    let plan = |shape| {
        evaluate_call_plan(
            policy,
            &CallSignature {
                parameters: vec![shape],
                result: None,
            },
        )
        .unwrap()
    };
    let shape = ValueShape::borrowed_reference(16, 8);
    let projection = super::reference_projection(
        ty(12),
        &semantic.path,
        semantic.access,
        Some(ty(6)),
        &geometry,
    )
    .unwrap();
    let argument = TargetStructuralArgument {
        derivation: target_vocabulary::StructuralArgumentDerivation::IndirectLoan(
            projection.pointer_slots.into(),
        ),
        opened_referent: None,
        place: semantic.place,
        access: semantic.access,
        path: semantic.path.clone().into(),
        root_structural_type: ty(12),
        structural_type: ty(6),
        shape,
        source_byte_offset: 0,
        fixed_array_length: None,
        element_stride: None,
        indices: Vec::new().into(),
        source: TargetStructuralArgumentSource::BlockParameter {
            block: owner,
            place: semantic.place,
        },
        destination: plan(shape).parameters[0].clone(),
    };
    let mut validate = |argument: TargetStructuralArgument, access| {
        // Keep the plan and the destination consistent even in the wrong-ABI
        // case. Only the retained source can disprove that placement.
        let call_plan = plan(argument.destination.shape);
        let call = LegalizedScalarCall {
            source: NativeCallOrigin::Authored,
            target: AbstractCallTarget::Machine(MachineId::new(3).unwrap()),
            call_plan,
            arguments: vec![LegalizedScalarArgument::Structural {
                semantic: semantic.clone(),
                target: argument,
                indices: std::sync::Arc::from([]),
            }]
            .into(),
            suspension_crossing: None,
            result_placement: None,
            structural_result: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        };
        assert!(call.stored_plan_placements(policy).is_some());
        let key = unit_key_indexed(&call, &environment, &key_index).unwrap();
        std::sync::Arc::make_mut(&mut function.blocks[1].structural_parameters)[0].access = access;
        function.blocks[1].instructions[0].kind =
            LegalizedScalarInstructionKind::Call(call.clone().into());
        let fixture = crate::test_support::fixture_slab(function.clone());
        let source = NativeFunction::new(&fixture, &geometry);
        validate_with_resolved_key(
            0,
            &source,
            &call,
            ResolvedCallValidation {
                owner: CallSiteOwner::Operation(op(67)),
                key,
                row: environment.constraint(key).unwrap(),
                environment: &environment,
                key_index: &key_index,
                call_tables: &FunctionCallTables::new(&source),
                key_already_verified: false,
            },
        )
    };
    validate(argument.clone(), StructuralAccess::SharedBorrow).unwrap();
    let refused = |result: Result<(), SelectedInstructionError>| {
        let error = result.unwrap_err();
        let SelectedInstructionError::SourceCustodyMismatch { site, reason, .. } = error else {
            panic!("expected a custody refusal, got {error:?}");
        };
        assert!(site.file().ends_with("call_abi.rs"));
        assert_eq!(
            reason,
            Some("borrowed call argument does not match its retained source geometry and ABI")
        );
    };
    refused(validate(
        argument.clone(),
        StructuralAccess::WriteOnlyBorrow,
    ));
    let wrong_shape = ValueShape::borrowed_reference(8, 8);
    for invalid in [
        TargetStructuralArgument {
            derivation: target_vocabulary::StructuralArgumentDerivation::InlineLoan,
            ..argument.clone()
        },
        TargetStructuralArgument {
            destination: plan(wrong_shape).parameters[0].clone(),
            ..argument.clone()
        },
        TargetStructuralArgument {
            source_byte_offset: 1,
            ..argument.clone()
        },
        TargetStructuralArgument {
            shape: wrong_shape,
            ..argument.clone()
        },
        TargetStructuralArgument {
            source: TargetStructuralArgumentSource::BlockParameter {
                block: block_id(1),
                place: semantic.place,
            },
            ..argument
        },
    ] {
        refused(validate(invalid, StructuralAccess::SharedBorrow));
    }
}

#[test]
fn slice_field_loan_rejects_an_inline_address_or_a_changed_selector() {
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use target_vocabulary::{
        LegalizedRuntimeIndexOperand, PointerSlot, StructuralArgumentDerivation as Derivation,
        TargetStructuralArgument, TargetStructuralRuntimeIndex, TargetUnitScalarArgumentSource,
    };
    let mut function = storage_view_function(32, false);
    let contract = function.structural.as_mut().unwrap();
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut types = contract.structural_types.to_vec();
    types.extend([
        declaration(
            10,
            StructuralTypeShape::Record {
                fields: (1..=12)
                    .map(|name| field(name, StructuralFieldType::Scalar(word)))
                    .collect(),
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            11,
            StructuralTypeShape::ElementView {
                element: type_id(10),
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        declaration(
            12,
            StructuralTypeShape::Record {
                fields: vec![
                    field(13, StructuralFieldType::Scalar(word)),
                    field(14, StructuralFieldType::Structural(type_id(11))),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ]);
    contract.structural_types = types.clone().into();
    let target = target::NativeTarget::linux_x64();
    let geometry = NativeGeometry::new(&types, target).unwrap();
    let mut root = contract.parameters[0].semantic.clone();
    root.structural_type = type_id(12);
    root.access = StructuralAccess::Owned;
    let index = ValueId::new(3).unwrap();
    let obligation = ObligationId::new(5).unwrap();
    let mut semantic = StructuralArgument {
        place: root.place,
        access: StructuralAccess::SharedBorrow,
        path: vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(14)),
            StructuralPathSegment::RuntimeIndex { index, obligation },
        ]
        .into(),
    };
    let shape = ValueShape::borrowed_reference(96, 8);
    let plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target),
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap();
    let indirect = |byte_offset| {
        Derivation::IndirectLoan(
            [PointerSlot {
                byte_offset,
                indices: 0..0,
                scalar_descriptor: false,
            }]
            .into(),
        )
    };
    let mut argument = TargetStructuralArgument {
        derivation: indirect(8),
        opened_referent: None,
        place: semantic.place,
        access: semantic.access,
        path: semantic.path.clone().into(),
        root_structural_type: root.structural_type,
        structural_type: type_id(10),
        shape,
        source_byte_offset: 0,
        fixed_array_length: None,
        element_stride: None,
        indices: vec![TargetStructuralRuntimeIndex {
            operand: TargetUnitScalarArgumentSource::Parameter {
                parameter_index: 0,
                source_value: index,
                scalar_type: word,
            },
            stride: 96,
            extent: None,
            obligation,
        }]
        .into(),
        source: contract.parameters[0].target.placement.clone().into(),
        destination: plan.parameters[0].clone(),
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    let operand = LegalizedRuntimeIndexOperand {
        operand: operation_operands::values::AbstractResult {
            value: index,
            scalar_type: word,
        },
        stride: 96,
        extent: None,
        obligation,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
    };
    let valid = |root: &terminal_psi::StructuralParameterDeclaration,
                 semantic: &StructuralArgument,
                 argument: &TargetStructuralArgument,
                 operand: &LegalizedRuntimeIndexOperand| {
        super::validate_loan(
            &source,
            root,
            semantic,
            argument,
            std::slice::from_ref(operand),
        )
        .is_some()
    };
    assert!(valid(&root, &semantic, &argument, &operand));
    for invalid in [
        Derivation::InlineLoan,
        Derivation::WholeBorrow,
        indirect(0),
        indirect(16),
    ] {
        argument.derivation = invalid;
        assert!(!valid(&root, &semantic, &argument, &operand));
    }
    argument.derivation = indirect(8);
    argument.source_byte_offset = 8;
    assert!(!valid(&root, &semantic, &argument, &operand));
    argument.source_byte_offset = 0;
    for invalid in [
        LegalizedRuntimeIndexOperand {
            stride: 8,
            ..operand
        },
        LegalizedRuntimeIndexOperand {
            obligation: ObligationId::new(6).unwrap(),
            ..operand
        },
        LegalizedRuntimeIndexOperand {
            extent: Some(3),
            ..operand
        },
    ] {
        assert!(!valid(&root, &semantic, &argument, &invalid));
    }
    root.access = StructuralAccess::WriteOnlyBorrow;
    assert!(!valid(&root, &semantic, &argument, &operand));
    root.access = StructuralAccess::Owned;
    semantic.access = StructuralAccess::MutableBorrow;
    argument.access = semantic.access;
    assert!(!valid(&root, &semantic, &argument, &operand));
}
