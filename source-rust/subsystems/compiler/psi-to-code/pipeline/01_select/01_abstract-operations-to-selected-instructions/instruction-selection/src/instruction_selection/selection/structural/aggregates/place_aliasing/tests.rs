// Unit tests for `PlaceAliasingFacts` covering deferred locals, fragment eligibility, dead zero-fills,
// direct indirect-return records, packed vector forwarding, and same-block leaf copies.

use super::PlaceAliasingFacts;
use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
use calling_conventions::{
    CallSignature, CallingPolicy, ValueClass, ValueShape, evaluate_call_plan,
};
use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn,
    LegalizedScalarReturnValue, LegalizedScalarSuccessor, LegalizedScalarTerminator,
    LegalizedStructuralBinding, LegalizedStructuralContract,
};
use operation_evidence::provenance::EffectLink;
use operation_operands::structural_stores::{StructuralCopyPath, StructuralScalarStoreDestination};
use operation_operands::values::AbstractStructuralBinding;
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
    StructuralTypeId,
};
use std::sync::Arc;
use target::NativeTarget;
use terminal_psi::{
    ArrayExtent, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralOperationResult, StructuralParameterDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityTableBuilder,
};

fn test_types(
    element_type: StructuralTypeId,
    array_type: StructuralTypeId,
) -> Vec<StructuralTypeDeclaration> {
    let mut names = TerminalIdentityTableBuilder::default();
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: element_type,
            identity: names.intern("i32"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(i32_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_type,
            identity: names.intern("[i32; 4]"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(4),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ]
}

fn test_result(
    place: PlaceId,
    type_id: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
) -> StructuralOperationResult {
    StructuralOperationResult {
        place,
        structural_type: type_id,
        multiplicity,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    }
}

fn test_instruction(op: u64, kind: Kind) -> LegalizedScalarInstruction {
    LegalizedScalarInstruction {
        operation: OperationId::new(op).unwrap(),
        result: None,
        kind,
        work: Vec::new().into(),
        effect: EffectLink {
            input: op,
            output: op + 1,
        },
        ownership: Vec::new().into(),
    }
}

fn test_shape() -> ValueShape {
    ValueShape {
        byte_size: 16,
        alignment: 4,
        class: ValueClass::IntegerAggregate,
    }
}

fn analyze_blocks(
    element_type: StructuralTypeId,
    array_type: StructuralTypeId,
    blocks: Vec<crate::test_support::fixtures::BlockFixture>,
) -> PlaceAliasingFacts {
    let entry_block = blocks[0].id;
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: test_types(element_type, array_type).into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks,
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    PlaceAliasingFacts::analyze(&source, false)
}

fn ret_unit(edge: u64) -> LegalizedScalarTerminator {
    LegalizedScalarTerminator::Return(LegalizedScalarReturn {
        edge: EdgeId::new(edge).unwrap(),
        value: LegalizedScalarReturnValue::Unit,
        work: Vec::new().into(),
        effect: EffectLink {
            input: edge,
            output: edge + 1,
        },
        ownership: Vec::new().into(),
    })
}

#[test]
fn deferred_local_aliases_across_single_predecessor_jump() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let destination_place = PlaceId::new(1).unwrap();
    let source_place = PlaceId::new(2).unwrap();
    let shape = test_shape();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let dest_res = test_result(
        destination_place,
        structural_type_id,
        StructuralMultiplicity::Affine,
    );
    let facts = analyze_blocks(
        element_type,
        structural_type_id,
        vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(
                        1,
                        Kind::EstablishZeroedStructural {
                            result: dest_res.clone(),
                            shape,
                        },
                    ),
                    test_instruction(
                        2,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                source_place,
                                structural_type_id,
                                StructuralMultiplicity::Affine,
                            ),
                            shape,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        work: Vec::new().into(),
                        structural_bindings: Vec::new(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: EffectLink {
                        input: 3,
                        output: 4,
                    },
                    ownership: Vec::new().into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![test_instruction(
                    3,
                    Kind::StoreStructuralField {
                        streaming: false,
                        destination: StructuralScalarStoreDestination::OwnedResult {
                            producer: OperationId::new(1).unwrap(),
                            result: dest_res,
                        },
                        path: Vec::new().into(),
                        field: None,
                        value: source_place,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new().into(),
                    },
                )],
                terminator: ret_unit(2),
            },
        ],
    );
    assert!(facts.is_deferred_establish(OperationId::new(1).unwrap(), destination_place));
    assert!(facts.is_deferred_store(
        OperationId::new(3).unwrap(),
        destination_place,
        source_place
    ));
    assert!(facts.is_immutable_source(destination_place));
    assert!(facts.is_immutable_result(source_place));
}

#[test]
fn deferred_local_rejects_second_store_or_intervening_read() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let destination_place = PlaceId::new(1).unwrap();
    let source_place = PlaceId::new(2).unwrap();
    let copy = PlaceId::new(3).unwrap();
    let shape = test_shape();
    let block_1 = BlockId::new(1).unwrap();
    let dest_res = test_result(
        destination_place,
        structural_type_id,
        StructuralMultiplicity::Affine,
    );
    let store_row = |op: u64| {
        test_instruction(
            op,
            Kind::StoreStructuralField {
                streaming: false,
                destination: StructuralScalarStoreDestination::OwnedResult {
                    producer: OperationId::new(1).unwrap(),
                    result: dest_res.clone(),
                },
                path: Vec::new().into(),
                field: None,
                value: source_place,
                byte_offset: 0,
                shape,
                indices: Vec::new().into(),
            },
        )
    };

    // Case 1: two stores to the same local must not defer.
    let two_stores = analyze_blocks(
        element_type,
        structural_type_id,
        vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: vec![
                test_instruction(
                    1,
                    Kind::EstablishZeroedStructural {
                        result: dest_res.clone(),
                        shape,
                    },
                ),
                test_instruction(
                    2,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            source_place,
                            structural_type_id,
                            StructuralMultiplicity::Affine,
                        ),
                        shape,
                    },
                ),
                store_row(3),
                store_row(4),
            ],
            terminator: ret_unit(1),
        }],
    );
    assert!(!two_stores.is_deferred_establish(OperationId::new(1).unwrap(), destination_place));
    assert!(!two_stores.is_immutable_source(destination_place));

    // Case 2: an intervening read before the sole store observes the zeroed bytes.
    let intervening = analyze_blocks(
        element_type,
        structural_type_id,
        vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: vec![
                test_instruction(
                    1,
                    Kind::EstablishZeroedStructural {
                        result: dest_res.clone(),
                        shape,
                    },
                ),
                test_instruction(
                    2,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            source_place,
                            structural_type_id,
                            StructuralMultiplicity::Affine,
                        ),
                        shape,
                    },
                ),
                test_instruction(
                    3,
                    Kind::StructuralLeafCopy {
                        result: test_result(
                            copy,
                            structural_type_id,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        source: destination_place,
                        byte_offset: 0,
                        shape,
                        indices: Vec::new().into(),
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                    },
                ),
                store_row(4),
            ],
            terminator: ret_unit(1),
        }],
    );
    assert!(!intervening.is_deferred_establish(OperationId::new(1).unwrap(), destination_place));
    assert!(!intervening.is_immutable_source(destination_place));
}

#[test]
fn linear_and_block_parameter_places_never_alias() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let structural_type_id = StructuralTypeId::new(2).unwrap();
    let linear = PlaceId::new(1).unwrap();
    let passed = PlaceId::new(2).unwrap();
    let parameter = PlaceId::new(3).unwrap();
    let shape = test_shape();
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let facts = analyze_blocks(
        element_type,
        structural_type_id,
        vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![
                    test_instruction(
                        1,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                linear,
                                structural_type_id,
                                StructuralMultiplicity::Linear,
                            ),
                            shape,
                        },
                    ),
                    test_instruction(
                        2,
                        Kind::EstablishZeroedStructural {
                            result: test_result(
                                passed,
                                structural_type_id,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        work: Vec::new().into(),
                        structural_bindings: vec![LegalizedStructuralBinding {
                            semantic: AbstractStructuralBinding {
                                parameter,
                                argument: StructuralArgument {
                                    place: passed,
                                    access: StructuralAccess::SharedBorrow,
                                    path: Vec::new().into(),
                                },
                            },
                            indices: Vec::new().into(),
                        }],
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: EffectLink {
                        input: 3,
                        output: 4,
                    },
                    ownership: Vec::new().into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: Vec::new(),
                structural_parameters: Arc::from([StructuralParameterDeclaration {
                    position: 0,
                    place: parameter,
                    structural_type: structural_type_id,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                }]),
                instructions: Vec::new(),
                terminator: ret_unit(2),
            },
        ],
    );
    assert!(!facts.is_immutable_result(linear));
    assert!(!facts.is_immutable_source(linear));
    assert!(!facts.is_immutable_result(passed));
    assert!(!facts.is_immutable_source(passed));
    assert!(!facts.is_immutable_result(parameter));
    assert!(!facts.is_immutable_source(parameter));
}

#[test]
fn fragment_eligibility_accepts_direct_reads_and_owned_calls_and_rejects_borrows() {
    let mut names = TerminalIdentityTableBuilder::default();
    let u64_closed =
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u64_ty = StructuralTypeId::new(1).unwrap();
    let rec_type = StructuralTypeId::new(2).unwrap();
    let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    let lo_ident = names.intern("lo");
    let hi_ident = names.intern("hi");
    let types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: u64_ty,
            identity: names.intern("u64"),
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
            quotient_carrier: None,
            id: rec_type,
            identity: names.intern("Pair"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: f1,
                        identity: lo_ident,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: f2,
                        identity: hi_ident,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    let shape = ValueShape::integer(16, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let borrow_call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: vec![ValueShape::borrowed_reference(16, 8)],
            result: None,
        },
    )
    .unwrap();
    let frag_place = PlaceId::new(10).unwrap();
    let borrowed_place = PlaceId::new(11).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let mut read_row = test_instruction(
        3,
        Kind::PrimitiveScalarRead {
            source: frag_place,
            path: vec![terminal_psi::StructuralPathSegment::Field(lo_ident)].into(),
            indices: Vec::new().into(),
            storage_scalar: u64_scalar,
        },
    );
    read_row.result = Some(legalized_operations::LegalizedValueDefinition {
        value: semantic_vocabulary::ValueId::new(1).unwrap(),
        definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
            block: block_1,
            node: 2,
        },
        scalar_type: semantic_vocabulary::ClosedScalarType::Integer(u64_closed),
    });
    let borrow_call = legalized_operations::LegalizedScalarCall {
        suspension_crossing: None,
        arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
            semantic: StructuralArgument {
                place: borrowed_place,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
            },
            indices: std::sync::Arc::from([]),
            target: target_vocabulary::TargetStructuralArgument {
                derivation: target_vocabulary::StructuralArgumentDerivation::WholeBorrow,
                opened_referent: None,
                place: borrowed_place,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
                root_structural_type: rec_type,
                structural_type: rec_type,
                shape,
                source_byte_offset: 0,
                fixed_array_length: None,
                element_stride: None,
                indices: Vec::new().into(),
                source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: OperationId::new(2).unwrap(),
                },
                destination: borrow_call_plan.parameters[0].clone(),
            },
        }]
        .into(),
        call_plan: borrow_call_plan,
        source: target_vocabulary::NativeCallOrigin::Authored,
        target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block: block_1,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                terminal_psi::StructuralPlaceDeclaration {
                    id: frag_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: rec_type,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: borrowed_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(2).unwrap(),
                        structural_type: rec_type,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: vec![
                test_instruction(
                    1,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            frag_place,
                            rec_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                test_instruction(
                    2,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            borrowed_place,
                            rec_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                read_row,
                test_instruction(4, Kind::Call(borrow_call.into())),
            ],
            terminator: ret_unit(1),
        }],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(facts.is_fragment_eligible(frag_place));
    assert!(facts.is_immutable_result(borrowed_place));
    assert!(!facts.is_fragment_eligible(borrowed_place));
}

#[test]
fn overwritten_before_read_marks_full_overwrite_and_rejects_intervening_mention() {
    let mut names = TerminalIdentityTableBuilder::default();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u64_ty = StructuralTypeId::new(1).unwrap();
    let rec_type = StructuralTypeId::new(2).unwrap();
    let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    let lo_ident = names.intern("lo");
    let hi_ident = names.intern("hi");
    let types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: u64_ty,
            identity: names.intern("u64"),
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
            quotient_carrier: None,
            id: rec_type,
            identity: names.intern("Pair"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: f1,
                        identity: lo_ident,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: f2,
                        identity: hi_ident,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u64_scalar),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    let shape = ValueShape::integer(16, 8);
    let block_1 = BlockId::new(1).unwrap();
    let source_place = PlaceId::new(1).unwrap();
    let good_dest = PlaceId::new(2).unwrap();
    let bad_dest = PlaceId::new(3).unwrap();
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let borrow_call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: vec![ValueShape::borrowed_reference(16, 8)],
            result: None,
        },
    )
    .unwrap();
    let borrow_call = legalized_operations::LegalizedScalarCall {
        suspension_crossing: None,
        arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
            semantic: StructuralArgument {
                place: bad_dest,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
            },
            indices: std::sync::Arc::from([]),
            target: target_vocabulary::TargetStructuralArgument {
                derivation: target_vocabulary::StructuralArgumentDerivation::WholeBorrow,
                opened_referent: None,
                place: bad_dest,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
                root_structural_type: rec_type,
                structural_type: rec_type,
                shape,
                source_byte_offset: 0,
                fixed_array_length: None,
                element_stride: None,
                indices: Vec::new().into(),
                source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: OperationId::new(4).unwrap(),
                },
                destination: borrow_call_plan.parameters[0].clone(),
            },
        }]
        .into(),
        call_plan: borrow_call_plan,
        source: target_vocabulary::NativeCallOrigin::Authored,
        target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
    };
    let source_call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: Some(shape),
        },
    )
    .unwrap();
    let source_call = legalized_operations::LegalizedScalarCall {
        suspension_crossing: None,
        arguments: std::sync::Arc::from([]),
        result_placement: source_call_plan.result.clone(),
        call_plan: source_call_plan,
        source: target_vocabulary::NativeCallOrigin::Authored,
        target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(3).unwrap()),
        structural_result: Some(test_result(
            source_place,
            rec_type,
            StructuralMultiplicity::Unrestricted,
        )),
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
    };
    let full_store = |op: u64, producer: u64, dest: PlaceId| {
        test_instruction(
            op,
            Kind::StoreStructuralField {
                streaming: false,
                destination: StructuralScalarStoreDestination::OwnedResult {
                    producer: OperationId::new(producer).unwrap(),
                    result: test_result(dest, rec_type, StructuralMultiplicity::Unrestricted),
                },
                path: Vec::new().into(),
                field: None,
                value: source_place,
                byte_offset: 0,
                shape,
                indices: Vec::new().into(),
            },
        )
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block: block_1,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                terminal_psi::StructuralPlaceDeclaration {
                    id: source_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: rec_type,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: good_dest,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(2).unwrap(),
                        structural_type: rec_type,
                    },
                },
                terminal_psi::StructuralPlaceDeclaration {
                    id: bad_dest,
                    kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(4).unwrap(),
                        structural_type: rec_type,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: vec![
                test_instruction(1, Kind::Call(source_call.into())),
                test_instruction(
                    2,
                    Kind::EstablishStructuralLocal {
                        result: test_result(
                            good_dest,
                            rec_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                full_store(3, 2, good_dest),
                test_instruction(
                    4,
                    Kind::EstablishZeroedStructural {
                        result: test_result(
                            bad_dest,
                            rec_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                        shape,
                    },
                ),
                // Intervening read/borrow before the overwrite must keep zero-fill.
                test_instruction(5, Kind::Call(borrow_call.into())),
                full_store(6, 4, bad_dest),
            ],
            terminator: ret_unit(1),
        }],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    // Positive: `good_dest` is overwritten by a full-extent store from a fragment-backed
    // call result with no intervening mention, so its zero-fill is dead.
    assert!(facts.is_overwritten_before_read(OperationId::new(2).unwrap(), good_dest));
    // Negative: `bad_dest` is borrowed by an intervening call before the store, so its
    // zero-fill must be preserved.
    assert!(!facts.is_overwritten_before_read(OperationId::new(4).unwrap(), bad_dest));
}

#[test]
fn packed_result_gpr_pair_return_accepts_direct_chain_and_rejects_extra_use_or_hfa() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let shape = test_shape();
    let block_1 = BlockId::new(1).unwrap();
    let a = PlaceId::new(1).unwrap();
    let b = PlaceId::new(2).unwrap();
    let packed = PlaceId::new(3).unwrap();
    let local = PlaceId::new(4).unwrap();
    let copied = PlaceId::new(6).unwrap();
    let op_packed = OperationId::new(1).unwrap();
    let op_local = OperationId::new(2).unwrap();
    let op_copy = OperationId::new(6).unwrap();

    let make_fn = |return_shape: ValueShape,
                   extra_use: bool|
     -> crate::test_support::fixtures::FunctionFixture {
        let mut instructions = vec![
            test_instruction(
                1,
                Kind::PackedIntegerBinary {
                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                    left: StructuralArgument {
                        place: a,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    right: StructuralArgument {
                        place: b,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    result: test_result(packed, array_type, StructuralMultiplicity::Unrestricted),
                },
            ),
            test_instruction(
                2,
                Kind::EstablishStructuralLocal {
                    result: test_result(local, array_type, StructuralMultiplicity::Unrestricted),
                    shape,
                },
            ),
            test_instruction(
                3,
                Kind::StoreStructuralField {
                    streaming: false,
                    destination: StructuralScalarStoreDestination::OwnedResult {
                        producer: op_local,
                        result: test_result(
                            local,
                            array_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                    path: Vec::new().into(),
                    field: None,
                    value: packed,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new().into(),
                },
            ),
            test_instruction(
                6,
                Kind::StructuralLeafCopy {
                    result: test_result(copied, array_type, StructuralMultiplicity::Unrestricted),
                    source: local,
                    path: StructuralCopyPath::Ordinary(Vec::new()),
                    byte_offset: 0,
                    shape,
                    indices: Vec::new().into(),
                },
            ),
        ];
        if extra_use {
            instructions.push(test_instruction(
                4,
                Kind::PackedIntegerBinary {
                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                    left: StructuralArgument {
                        place: packed,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    right: StructuralArgument {
                        place: b,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    result: test_result(
                        PlaceId::new(5).unwrap(),
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                },
            ));
        }
        let signature = CallSignature {
            parameters: Vec::new(),
            result: Some(return_shape),
        };
        let target = NativeTarget::macos_arm64();
        let call_plan =
            evaluate_call_plan(CallingPolicy::native_for_target(target), &signature).unwrap();
        let mut structural_places = vec![
            terminal_psi::StructuralPlaceDeclaration {
                id: packed,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: op_packed,
                    structural_type: array_type,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: local,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: op_local,
                    structural_type: array_type,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: copied,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: op_copy,
                    structural_type: array_type,
                },
            },
        ];
        if extra_use {
            structural_places.push(terminal_psi::StructuralPlaceDeclaration {
                id: PlaceId::new(5).unwrap(),
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(4).unwrap(),
                    structural_type: array_type,
                },
            });
        }
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: test_types(element_type, array_type).into(),
                parameters: std::sync::Arc::from([]),
                structural_places: structural_places.into(),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Structural {
                        source:
                            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                operation: op_copy,
                                result: test_result(
                                    copied,
                                    array_type,
                                    StructuralMultiplicity::Unrestricted,
                                ),
                            },
                    },
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 1,
                        output: 2,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        }
    };

    // Positive: 16B aggregate returned in two 64-bit GPRs through a deferred local.
    let target = NativeTarget::macos_arm64();
    let positive = make_fn(shape, false);
    let fixture = crate::test_support::fixture_slab(positive.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        target,
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(facts.packed_result_returns_in_gprs(&source, op_packed, packed, 16));

    // Negative: extra non-return borrow of `packed` requires a real stack slot.
    let extra = make_fn(shape, true);
    let fixture = crate::test_support::fixture_slab(extra.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        target,
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(!facts.packed_result_returns_in_gprs(&source, op_packed, packed, 16));

    // Negative: homogeneous float aggregate returned in FP/SIMD registers is not a GPR pair.
    let hfa = make_fn(
        ValueShape {
            byte_size: 16,
            alignment: 8,
            class: ValueClass::HomogeneousFloatAggregate { members: 2 },
        },
        false,
    );
    let fixture = crate::test_support::fixture_slab(hfa.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        target,
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(!facts.packed_result_returns_in_gprs(&source, op_packed, packed, 16));
}

#[test]
fn packed_local_vector_only_accepts_deferred_chain_and_rejects_escape() {
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let a = PlaceId::new(1).unwrap();
    let b = PlaceId::new(2).unwrap();
    let prod_tmp = PlaceId::new(3).unwrap();
    let prod_local = PlaceId::new(4).unwrap();
    let out_place = PlaceId::new(5).unwrap();
    let op_local = OperationId::new(1).unwrap();
    let op_udot = OperationId::new(2).unwrap();
    let op_add = OperationId::new(4).unwrap();
    let shape = ValueShape {
        byte_size: 16,
        alignment: 4,
        class: ValueClass::Integer,
    };
    let make_fn = |escape_to_return: bool| {
        let mut b2_insts = vec![
            test_instruction(
                2,
                Kind::PackedIntegerBinary {
                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
                    left: StructuralArgument {
                        place: a,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    right: StructuralArgument {
                        place: b,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    result: test_result(prod_tmp, array_type, StructuralMultiplicity::Unrestricted),
                },
            ),
            test_instruction(
                3,
                Kind::StoreStructuralField {
                    streaming: false,
                    destination: StructuralScalarStoreDestination::OwnedResult {
                        producer: op_local,
                        result: test_result(
                            prod_local,
                            array_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                    path: Vec::new().into(),
                    field: None,
                    value: prod_tmp,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new().into(),
                },
            ),
            test_instruction(
                4,
                Kind::PackedIntegerBinary {
                    operation: semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4,
                    left: StructuralArgument {
                        place: a,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    right: StructuralArgument {
                        place: prod_local,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                    },
                    result: test_result(
                        out_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                },
            ),
        ];
        let returned_place = if escape_to_return {
            prod_local
        } else {
            out_place
        };
        let returned_op = if escape_to_return { op_local } else { op_add };
        let signature = CallSignature {
            parameters: Vec::new(),
            result: Some(shape),
        };
        let target = NativeTarget::host();
        let call_plan =
            evaluate_call_plan(CallingPolicy::native_for_target(target), &signature).unwrap();
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: test_types(element_type, array_type).into(),
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([
                    terminal_psi::StructuralPlaceDeclaration {
                        id: prod_tmp,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: op_udot,
                            structural_type: array_type,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: prod_local,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: op_local,
                            structural_type: array_type,
                        },
                    },
                    terminal_psi::StructuralPlaceDeclaration {
                        id: out_place,
                        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                            producer: op_add,
                            structural_type: array_type,
                        },
                    },
                ]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![
                crate::test_support::fixtures::BlockFixture {
                    id: block_1,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![test_instruction(
                        1,
                        Kind::EstablishStructuralLocal {
                            result: test_result(
                                prod_local,
                                array_type,
                                StructuralMultiplicity::Unrestricted,
                            ),
                            shape,
                        },
                    )],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: legalized_operations::LegalizedScalarSuccessor {
                            target: block_2,
                            edge: EdgeId::new(2).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
cleanup_calls: Vec::new().into(),
work: Vec::new().into(),
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 1,
                        },
ownership: Vec::new().into(),
                    },
                },
                crate::test_support::fixtures::BlockFixture {
                    id: block_2,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: std::mem::take(&mut b2_insts),
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Structural {
                            source: legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                                operation: returned_op,
                                result: test_result(
                                    returned_place,
                                    array_type,
                                    StructuralMultiplicity::Unrestricted,
                                ),
                            },
                        },
work: Vec::new().into(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
ownership: Vec::new().into(),
                    }),
                },
            ],
        }
    };

    let admits = |inst: legalized_operations::native_geometry::NativeRow<'_>, target: PlaceId| {
        matches!(
            &*inst.kind(),
            Kind::PackedIntegerBinary {
                result,
                right,
                ..
            } if result.place != target && right.place == target
        )
    };

    // Positive: `prod_tmp` -> deferred store into `prod_local` (established in b1) -> packed add in b2.
    let positive = make_fn(false);
    let fixture = crate::test_support::fixture_slab(positive.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(facts.packed_result_is_local_vector_only(&source, op_udot, prod_tmp, admits));

    // Negative: `prod_local` escapes into the block terminator `Return`.
    let escaping = make_fn(true);
    let fixture = crate::test_support::fixture_slab(escaping.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, false);
    assert!(!facts.packed_result_is_local_vector_only(&source, op_udot, prod_tmp, admits));
}

#[test]
fn direct_indirect_return_record_accepts_direct_and_deferred_and_rejects_extra_use_or_direct_return()
 {
    let element_type = StructuralTypeId::new(1).unwrap();
    let big_type = StructuralTypeId::new(2).unwrap();
    let mut names = TerminalIdentityTableBuilder::default();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let big_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: element_type,
            identity: names.intern("u64"),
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
            quotient_carrier: None,
            id: big_type,
            identity: names.intern("[u64; 6]"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(6),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    let big_shape = ValueShape::integer(48, 8);
    let block_1 = BlockId::new(1).unwrap();
    let rec_place = PlaceId::new(1).unwrap();
    let local_place = PlaceId::new(2).unwrap();
    let extra_copy = PlaceId::new(3).unwrap();
    let ret_place = PlaceId::new(4).unwrap();
    let op_rec = OperationId::new(10).unwrap();
    let op_local = OperationId::new(11).unwrap();

    let analyze_case = |return_shape: ValueShape,
                        via_deferred: bool,
                        extra_use: bool,
                        cleanup_ret: bool| {
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: Some(return_shape),
            },
        )
        .unwrap();
        let mut instructions = Vec::new();
        if via_deferred {
            instructions.push(test_instruction(
                11,
                Kind::EstablishZeroedStructural {
                    result: test_result(
                        local_place,
                        big_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                    shape: big_shape,
                },
            ));
        }
        instructions.push(test_instruction(
            10,
            Kind::EstablishRecord {
                result: test_result(rec_place, big_type, StructuralMultiplicity::Unrestricted),
                instantiated: Default::default(),
                fields: Vec::new().into(),
                shape: big_shape,
            },
        ));
        if extra_use {
            instructions.push(test_instruction(
                12,
                Kind::StructuralLeafCopy {
                    result: test_result(extra_copy, big_type, StructuralMultiplicity::Unrestricted),
                    source: rec_place,
                    byte_offset: 0,
                    shape: big_shape,
                    indices: Vec::new().into(),
                    path: StructuralCopyPath::Ordinary(Vec::new()),
                },
            ));
        }
        if via_deferred {
            instructions.push(test_instruction(
                13,
                Kind::StoreStructuralField {
                    streaming: false,
                    destination: StructuralScalarStoreDestination::OwnedResult {
                        producer: op_local,
                        result: test_result(
                            local_place,
                            big_type,
                            StructuralMultiplicity::Unrestricted,
                        ),
                    },
                    path: Vec::new().into(),
                    field: None,
                    value: rec_place,
                    byte_offset: 0,
                    shape: big_shape,
                    indices: Vec::new().into(),
                },
            ));
        }
        let (ret_op, ret_target) = if via_deferred {
            (op_local, local_place)
        } else {
            (op_rec, rec_place)
        };
        let returned = LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Structural {
                source: legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                    operation: ret_op,
                    result: test_result(ret_target, big_type, StructuralMultiplicity::Unrestricted),
                },
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 20,
                output: 21,
            },
            ownership: Vec::new().into(),
        };
        let terminator = if cleanup_ret {
            LegalizedScalarTerminator::ReturnCleanup {
                returned,
                calls: Vec::new().into(),
            }
        } else {
            LegalizedScalarTerminator::Return(returned)
        };
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_1,
            structural: Some(LegalizedStructuralContract {
                result: Some(terminal_psi::StructuralResultDeclaration {
                    place: ret_place,
                    structural_type: big_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    reference_sources: Vec::new().into(),
                }),
                structural_types: big_types.clone().into(),
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions,
                terminator,
            }],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
        PlaceAliasingFacts::analyze(&source, false)
    };

    // Positive: direct indirect-returned EstablishRecord.
    assert!(
        analyze_case(big_shape, false, false, false)
            .is_direct_indirect_return_record(op_rec, rec_place)
    );
    // Positive: EstablishRecord -> deferred local -> indirect Return.
    assert!(
        analyze_case(big_shape, true, false, false)
            .is_direct_indirect_return_record(op_rec, rec_place)
    );
    // Negative: extra use of the established record before Return.
    assert!(
        !analyze_case(big_shape, false, true, false)
            .is_direct_indirect_return_record(op_rec, rec_place)
    );
    // Negative: ReturnCleanup terminator.
    assert!(
        !analyze_case(big_shape, false, false, true)
            .is_direct_indirect_return_record(op_rec, rec_place)
    );
    // Negative: direct (register-returned) 16-byte result shape.
    assert!(
        !analyze_case(ValueShape::integer(16, 8), false, false, false)
            .is_direct_indirect_return_record(op_rec, rec_place)
    );
}

#[test]
fn same_block_leaf_copy_accepts_read_before_mutation_and_owned_call_and_rejects_intervening_store_or_borrow_call()
 {
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let shape = ValueShape::integer(16, 4);
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let source_place = PlaceId::new(1).unwrap();
    let copy_place = PlaceId::new(2).unwrap();
    let updated_place = PlaceId::new(3).unwrap();
    let op_copy = OperationId::new(2).unwrap();

    let make_call = |access: StructuralAccess| {
        let arg_shape = if access == StructuralAccess::Owned {
            shape
        } else {
            ValueShape::borrowed_reference(shape.byte_size, shape.alignment)
        };
        let callee_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: vec![arg_shape],
                result: None,
            },
        )
        .unwrap();
        legalized_operations::LegalizedScalarCall {
            suspension_crossing: None,
            arguments: vec![legalized_operations::LegalizedScalarArgument::Structural {
                semantic: StructuralArgument {
                    place: copy_place,
                    access,
                    path: Vec::new().into(),
                },
                indices: std::sync::Arc::from([]),
                target: target_vocabulary::TargetStructuralArgument {
                    derivation: target_vocabulary::StructuralArgumentDerivation::whole(access),
                    opened_referent: None,
                    place: copy_place,
                    access,
                    path: Vec::new().into(),
                    root_structural_type: array_type,
                    structural_type: array_type,
                    shape,
                    source_byte_offset: 0,
                    fixed_array_length: None,
                    element_stride: None,
                    indices: Vec::new().into(),
                    source: target_vocabulary::TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: op_copy,
                    },
                    destination: callee_plan.parameters[0].clone(),
                },
            }]
            .into(),
            call_plan: callee_plan,
            source: target_vocabulary::NativeCallOrigin::Authored,
            target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
        }
    };

    let store_to_src = |op: u64| {
        test_instruction(
            op,
            Kind::StoreStructuralField {
                streaming: false,
                destination: StructuralScalarStoreDestination::OwnedResult {
                    producer: OperationId::new(1).unwrap(),
                    result: test_result(
                        source_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                },
                path: Vec::new().into(),
                field: None,
                value: updated_place,
                byte_offset: 0,
                shape,
                indices: Vec::new().into(),
            },
        )
    };

    let base_prefix = || {
        vec![
            test_instruction(
                1,
                Kind::EstablishZeroedStructural {
                    result: test_result(
                        source_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                    shape,
                },
            ),
            test_instruction(
                9,
                Kind::EstablishZeroedStructural {
                    result: test_result(
                        updated_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                    shape,
                },
            ),
            test_instruction(
                2,
                Kind::StructuralLeafCopy {
                    result: test_result(
                        copy_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                    source: source_place,
                    byte_offset: 0,
                    shape,
                    indices: Vec::new().into(),
                    path: StructuralCopyPath::Ordinary(Vec::new()),
                },
            ),
        ]
    };

    // Positive: copy consumed by Owned call, then src is mutated afterwards.
    let mut positive_insts = base_prefix();
    positive_insts.push(test_instruction(
        3,
        Kind::Call(make_call(StructuralAccess::Owned).into()),
    ));
    positive_insts.push(store_to_src(4));
    let facts = analyze_blocks(
        element_type,
        array_type,
        vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: positive_insts,
            terminator: ret_unit(1),
        }],
    );
    assert!(facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

    // Negative 1: src is mutated between the copy and its use.
    let mut intervening_insts = base_prefix();
    intervening_insts.push(store_to_src(3));
    intervening_insts.push(test_instruction(
        4,
        Kind::Call(make_call(StructuralAccess::Owned).into()),
    ));
    let facts = analyze_blocks(
        element_type,
        array_type,
        vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: intervening_insts,
            terminator: ret_unit(1),
        }],
    );
    assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

    // Negative 2: copy is passed by SharedBorrow to a call (callee may mutate src).
    let mut borrow_insts = base_prefix();
    borrow_insts.push(test_instruction(
        3,
        Kind::Call(make_call(StructuralAccess::SharedBorrow).into()),
    ));
    let facts = analyze_blocks(
        element_type,
        array_type,
        vec![crate::test_support::fixtures::BlockFixture {
            id: block_1,
            parameters: Vec::new(),
            structural_parameters: Arc::from([]),
            instructions: borrow_insts,
            terminator: ret_unit(1),
        }],
    );
    assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));

    // Negative 3: copy escapes into a successor block.
    let mut escape_insts = base_prefix();
    escape_insts.push(test_instruction(
        3,
        Kind::Call(make_call(StructuralAccess::Owned).into()),
    ));
    let facts = analyze_blocks(
        element_type,
        array_type,
        vec![
            crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: escape_insts,
                terminator: LegalizedScalarTerminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: block_2,
                        bindings: Vec::new(),
                        work: Vec::new().into(),
                        structural_bindings: Vec::new(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: EffectLink {
                        input: 10,
                        output: 11,
                    },
                    ownership: Vec::new().into(),
                },
            },
            crate::test_support::fixtures::BlockFixture {
                id: block_2,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![test_instruction(
                    5,
                    Kind::Call(make_call(StructuralAccess::Owned).into()),
                )],
                terminator: ret_unit(2),
            },
        ],
    );
    assert!(!facts.is_same_block_unmutated_leaf_copy(op_copy, copy_place));
}

#[test]
fn direct_zero_store_admits_single_use_zeroed_and_rejects_streaming_multi_use_or_deferred() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let shape = ValueShape::integer(4096, 4);
    let block_1 = BlockId::new(1).unwrap();
    let parameter_place = PlaceId::new(1).unwrap();
    let zero_place = PlaceId::new(2).unwrap();
    let local_place = PlaceId::new(3).unwrap();
    let op_zero = OperationId::new(1).unwrap();
    let op_store = OperationId::new(2).unwrap();
    let op_extra = OperationId::new(3).unwrap();

    let mut names = TerminalIdentityTableBuilder::default();
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let types = vec![
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: element_type,
            identity: names.intern("u32"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(u32_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_type,
            identity: names.intern("[u32; 1024]"),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: element_type,
                length: ArrayExtent::Literal(1024),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];
    let parameter_declaration = StructuralParameterDeclaration {
        position: 0,
        place: parameter_place,
        structural_type: array_type,
        access: StructuralAccess::MutableBorrow,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();

    let analyze_case = |instructions: Vec<LegalizedScalarInstruction>| {
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            entry_block: block_1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: types.clone().into(),
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([parameter_declaration.clone()]),
                instructions,
                terminator: ret_unit(1),
            }],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            NativeTarget::host(),
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
        PlaceAliasingFacts::analyze(&source, false)
    };

    let establish_zero = test_instruction(
        op_zero.get(),
        Kind::EstablishZeroedStructural {
            result: test_result(zero_place, array_type, StructuralMultiplicity::Unrestricted),
            shape,
        },
    );
    let store_to_param = |op: OperationId, streaming: bool| {
        test_instruction(
            op.get(),
            Kind::StoreStructuralField {
                streaming,
                destination: StructuralScalarStoreDestination::Parameter(
                    parameter_declaration.clone(),
                ),
                path: Vec::new().into(),
                field: None,
                value: zero_place,
                byte_offset: 0,
                shape,
                indices: Vec::new().into(),
            },
        )
    };

    // Positive: single-use EstablishZeroedStructural stored into @mutable parameter.
    let positive = analyze_case(vec![
        establish_zero.clone(),
        store_to_param(op_store, false),
    ]);
    assert!(positive.is_direct_zero_store_establish(op_zero, zero_place));
    assert!(positive.is_direct_zero_store(op_store, zero_place));

    // Negative 1: streaming store stays on the streaming copy path.
    let streaming_case = analyze_case(vec![establish_zero.clone(), store_to_param(op_store, true)]);
    assert!(!streaming_case.is_direct_zero_store_establish(op_zero, zero_place));
    assert!(!streaming_case.is_direct_zero_store(op_store, zero_place));

    // Negative 2: zeroed temporary reused by a second store must keep its home.
    let multi_use = analyze_case(vec![
        establish_zero.clone(),
        store_to_param(op_store, false),
        store_to_param(op_extra, false),
    ]);
    assert!(!multi_use.is_direct_zero_store_establish(op_zero, zero_place));
    assert!(!multi_use.is_direct_zero_store(op_store, zero_place));

    // Negative 3: zeroed temporary consumed by a deferred local alias must keep its home.
    let deferred_case = analyze_case(vec![
        establish_zero,
        test_instruction(
            op_extra.get(),
            Kind::EstablishStructuralLocal {
                result: test_result(
                    local_place,
                    array_type,
                    StructuralMultiplicity::Unrestricted,
                ),
                shape,
            },
        ),
        test_instruction(
            op_store.get(),
            Kind::StoreStructuralField {
                streaming: false,
                destination: StructuralScalarStoreDestination::OwnedResult {
                    producer: op_extra,
                    result: test_result(
                        local_place,
                        array_type,
                        StructuralMultiplicity::Unrestricted,
                    ),
                },
                path: Vec::new().into(),
                field: None,
                value: zero_place,
                byte_offset: 0,
                shape,
                indices: Vec::new().into(),
            },
        ),
    ]);
    assert!(deferred_case.is_deferred_establish(op_extra, local_place));
    assert!(deferred_case.is_deferred_store(op_store, local_place, zero_place));
    assert!(!deferred_case.is_direct_zero_store_establish(op_zero, zero_place));
    assert!(!deferred_case.is_direct_zero_store(op_store, zero_place));
}

#[test]
fn entry_vector128_parameter_retains_mention_index_without_packed_ops() {
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let types = test_types(element_type, array_type);
    let shape = ValueShape::integer(16, 4);
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u64_closed =
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let block_1 = BlockId::new(1).unwrap();
    let parameter_place = PlaceId::new(6).unwrap();

    let analyze_case = |with_vector128_param: bool| {
        let param_shape = if with_vector128_param {
            ValueShape::vector128(16)
        } else {
            shape
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![param_shape],
                result: None,
            },
        )
        .unwrap();
        let mut read_row = test_instruction(
            1,
            Kind::PrimitiveScalarRead {
                source: parameter_place,
                path: vec![terminal_psi::StructuralPathSegment::RuntimeIndex {
                    index: semantic_vocabulary::ValueId::new(1).unwrap(),
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                }]
                .into(),
                indices: vec![legalized_operations::LegalizedRuntimeIndexOperand {
                    operand: abstract_operations::AbstractResult {
                        value: semantic_vocabulary::ValueId::new(1).unwrap(),
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                    },
                    stride: 4,
                    extent: Some(4),
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [0; 32],
                    ),
                }]
                .into(),
                storage_scalar: u32_scalar,
            },
        );
        read_row.result = Some(legalized_operations::LegalizedValueDefinition {
            value: semantic_vocabulary::ValueId::new(2).unwrap(),
            definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_1,
                node: 0,
            },
            scalar_type: semantic_vocabulary::ClosedScalarType::Integer(u64_closed),
        });
        let semantic = StructuralParameterDeclaration {
            place: parameter_place,
            position: 0,
            structural_type: array_type,
            access: StructuralAccess::Owned,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            entry_block: block_1,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: types.clone().into(),
                parameters: std::sync::Arc::from([
                    legalized_operations::LegalizedCallUnitParameter {
                        semantic,
                        target: target_vocabulary::TargetStructuralParameter {
                            place: parameter_place,
                            structural_type: array_type,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            access: StructuralAccess::Owned,
                            projected_qualifications: Vec::new().into(),
                            shape,
                            placement: call_plan.parameters[0].clone(),
                        },
                    },
                ]),
                structural_places: std::sync::Arc::from([]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Arc::from([]),
                instructions: vec![read_row],
                terminator: ret_unit(1),
            }],
        };
        let fixture = crate::test_support::fixture_slab(function.clone());
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            NativeTarget::linux_x64(),
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        PlaceAliasingFacts::analyze(
            &NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap()),
            false,
        )
    };

    // Positive: EntryVector128 parameter retains mention index even with zero packed ops.
    let vec_facts = analyze_case(true);
    assert!(vec_facts.has_mention_index());
    assert_eq!(vec_facts.mentions_of(parameter_place).len(), 1);

    // Negative twin: non-vector128 parameter with zero packed ops does not retain mention index.
    let scalar_facts = analyze_case(false);
    assert!(!scalar_facts.has_mention_index());
    assert!(scalar_facts.mentions_of(parameter_place).is_empty());
}

#[test]
fn byte_sequence_literal_and_float_classify_do_not_poison_unrelated_aliasing() {
    let block_id = BlockId::new(1).unwrap();
    let element_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let literal_place = PlaceId::new(10).unwrap();
    let classify_place = PlaceId::new(11).unwrap();
    let zero_place = PlaceId::new(12).unwrap();
    let destination_place = PlaceId::new(13).unwrap();
    let source_place = PlaceId::new(14).unwrap();
    let copy_place = PlaceId::new(15).unwrap();
    let destination_parameter = StructuralParameterDeclaration {
        position: 0,
        place: destination_place,
        structural_type: array_type,
        access: StructuralAccess::MutableBorrow,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let array_shape = ValueShape::integer(16, 4);
    let literal_declaration = terminal_psi::StructuralPlaceDeclaration {
        id: literal_place,
        kind: semantic_vocabulary::StructuralPlaceKind::Result,
    };
    let array_declaration = test_types(element_type, array_type).remove(1);
    let op_literal = test_instruction(
        1,
        Kind::EstablishByteSequenceLiteral {
            destination: literal_declaration,
            structural_type: array_declaration,
            bytes: vec![1, 2, 3, 4].into(),
        },
    );
    let op_classify = test_instruction(
        2,
        Kind::IeeeFloatClassify {
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            format: semantic_vocabulary::IeeeFloatFormat::Binary32,
            argument: semantic_vocabulary::ValueId::new(1).unwrap(),
            result: test_result(
                classify_place,
                array_type,
                StructuralMultiplicity::Unrestricted,
            ),
            layout: calling_conventions::ConventionalSumLayout {
                shape: test_shape(),
                tag_byte_offset: 0,
                tag_shape: ValueShape {
                    byte_size: 1,
                    alignment: 1,
                    class: ValueClass::IntegerAggregate,
                },
                case_tag_values: None,
                common_fields: Vec::new(),
                payload_byte_offset: 4,
                cases: Vec::new(),
                discriminant: calling_conventions::SumDiscriminantEncoding::Tagged,
            }
            .into(),
        },
    );
    let zero_op = OperationId::new(3).unwrap();
    let op_zero = test_instruction(
        zero_op.get(),
        Kind::EstablishZeroedStructural {
            result: test_result(zero_place, array_type, StructuralMultiplicity::Unrestricted),
            shape: array_shape,
        },
    );
    let store_op = OperationId::new(4).unwrap();
    let op_store = test_instruction(
        store_op.get(),
        Kind::StoreStructuralField {
            streaming: false,
            destination: StructuralScalarStoreDestination::Parameter(destination_parameter.clone()),
            path: Vec::new().into(),
            field: None,
            value: zero_place,
            byte_offset: 0,
            shape: array_shape,
            indices: Vec::new().into(),
        },
    );
    let copy_op = OperationId::new(5).unwrap();
    let op_copy = test_instruction(
        copy_op.get(),
        Kind::StructuralLeafCopy {
            result: test_result(copy_place, array_type, StructuralMultiplicity::Unrestricted),
            source: source_place,
            path: StructuralCopyPath::Ordinary(Vec::new()),
            byte_offset: 0,
            shape: array_shape,
            indices: Vec::new().into(),
        },
    );
    let op_read_copy = test_instruction(
        6,
        Kind::StructuralScalarFieldRead {
            source: StructuralArgument {
                place: copy_place,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
            },
            case: None,
            field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        },
    );
    let op_byte_view_store = test_instruction(
        7,
        Kind::StructuralByteViewFieldStore {
            indices: Vec::new().into(),
            destination: StructuralArgument {
                place: destination_place,
                access: StructuralAccess::MutableBorrow,
                path: Vec::new().into(),
            },
            field: None,
            source: source_place,
        },
    );
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(NativeTarget::host()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        parameters: Vec::new(),
        entry_block: block_id,
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: test_types(element_type, array_type).into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        blocks: vec![crate::test_support::fixtures::BlockFixture {
            id: block_id,
            parameters: Vec::new(),
            structural_parameters: Arc::from([destination_parameter]),
            instructions: vec![
                op_literal,
                op_classify,
                op_zero,
                op_store,
                op_copy,
                op_read_copy,
                op_byte_view_store,
            ],
            terminator: ret_unit(1),
        }],
    };
    let fixture = crate::test_support::fixture_slab(function.clone());
    let geometries = NativeGeometries::new(
        std::iter::once(fixture.header().native_layout_inputs()),
        NativeTarget::host(),
    )
    .unwrap();
    let (declaration, inputs) = fixture.header().native_layout_inputs();
    let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());
    let facts = PlaceAliasingFacts::analyze(&source, true);
    assert!(facts.has_mention_index());
    assert!(facts.is_direct_zero_store_establish(zero_op, zero_place));
    assert!(facts.is_direct_zero_store(store_op, zero_place));
    assert!(facts.is_same_block_unmutated_leaf_copy(copy_op, copy_place));
    assert_eq!(facts.mentions_of(literal_place).len(), 1);
    assert_eq!(facts.mentions_of(classify_place).len(), 1);
    assert_eq!(facts.mentions_of(source_place).len(), 2);
    assert!(!facts.is_fragment_eligible(source_place));
}
