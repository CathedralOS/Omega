// Unit tests for invariant structural and scalar block-parameter elimination, position renumbering, and fail-closed rejection cases.

use super::*;
use abstract_operations::{AbstractResult, AbstractStructuralBinding, ValueBinding};
use arena::NumericId;
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use legalized_operations::{
    LegalizedCallUnitParameter, LegalizedScalarParameter, LegalizedScalarReturn,
    LegalizedValueDefinition,
};
use operation_evidence::provenance::EffectLink;
use semantic_vocabulary::{
    BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerType, IntegerValue,
    MachineId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use structural_storage::structural_type_catalog::StructuralTypeCatalog;
use target_vocabulary::{
    NativeCallOrigin, NativeCallTarget, TargetStructuralArgument, TargetStructuralParameter,
    TerminalPsiProvenance,
};
use terminal_psi::{
    BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralArgument,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralOperationResult, StructuralParameterDeclaration, StructuralPlaceDeclaration,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

fn id<T: NumericId>(raw: u64) -> T {
    T::new(raw).expect("nonzero test id")
}

fn u64_ty() -> ClosedScalarType {
    ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).expect("valid u64"))
}

fn effect() -> EffectLink {
    EffectLink {
        input: 0,
        output: 0,
    }
}

fn provenance() -> TerminalPsiProvenance {
    TerminalPsiProvenance {
        operations: std::sync::Arc::from([]),
        edges: std::sync::Arc::from([]),
    }
}

fn base_type_decl(
    id_val: StructuralTypeId,
    shape: StructuralTypeShape,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: id_val,
        identity: TerminalIdentityIndex(0),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        requires: Vec::new(),
        scalar_restriction: None,
        shape,
    }
}

fn record_type_decl(ty_id: StructuralTypeId) -> StructuralTypeDeclaration {
    base_type_decl(
        ty_id,
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: id(1),
                identity: TerminalIdentityIndex(1),
                field_type: StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                )),
                inline_carrier: None,
                relevance: BindingRelevance::Relevant,
                storage: None,
            }],
        },
    )
}

fn byte_view_type_decl(ty_id: StructuralTypeId) -> StructuralTypeDeclaration {
    base_type_decl(
        ty_id,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
    )
}

fn param_decl(
    place: PlaceId,
    position: u32,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
) -> StructuralParameterDeclaration {
    StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

fn entry_param(
    place: PlaceId,
    position: u32,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
    placement: ValuePlacement,
    shape: ValueShape,
) -> LegalizedCallUnitParameter {
    let semantic = param_decl(place, position, structural_type, access);
    LegalizedCallUnitParameter {
        semantic,
        target: TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: Vec::new().into(),
            shape,
            placement,
        },
    }
}

fn structural_binding(
    parameter: PlaceId,
    argument_place: PlaceId,
    access: StructuralAccess,
    path: Vec<StructuralPathSegment>,
) -> LegalizedStructuralBinding {
    LegalizedStructuralBinding {
        semantic: AbstractStructuralBinding {
            parameter,
            argument: StructuralArgument {
                place: argument_place,
                path: path.into(),
                access,
            },
        },
        indices: Vec::new().into(),
    }
}

fn jump_term(
    edge: EdgeId,
    target: BlockId,
    bindings: Vec<ValueBinding>,
    structural_bindings: Vec<LegalizedStructuralBinding>,
) -> Terminator {
    Terminator::Jump {
        successor: LegalizedScalarSuccessor {
            edge,
            target,
            bindings,
            structural_bindings,
            work: Vec::new().into(),
            cleanup_calls: Vec::new().into(),
        },
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

fn cond_term(
    condition: ValueId,
    when_true: LegalizedScalarSuccessor,
    when_false: LegalizedScalarSuccessor,
) -> Terminator {
    Terminator::Conditional {
        condition,
        when_true,
        when_false,
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

fn return_unit(edge: EdgeId) -> Terminator {
    Terminator::Return(LegalizedScalarReturn {
        edge,
        value: LegalizedScalarReturnValue::Unit,
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    })
}

fn dummy_call_plan(parameter_shapes: Vec<ValueShape>) -> calling_conventions::CallPlan {
    evaluate_call_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: parameter_shapes,
            result: None,
        },
    )
    .expect("valid call plan")
}

fn make_store_instr(
    operation: OperationId,
    destination: StructuralScalarStoreDestination,
    value: ValueId,
) -> LegalizedScalarInstruction {
    LegalizedScalarInstruction {
        operation,
        result: None,
        kind: Kind::StructuralScalarFieldStore {
            destination,
            path: Vec::new().into(),
            field: id(1),
            storage_scalar: u64_ty().into(),
            value: AbstractResult {
                value,
                scalar_type: u64_ty().into(),
            },
            byte_offset: 0,
            byte_size: 8,
            indices: Vec::new().into(),
        },
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

fn make_structural_call(
    operation: OperationId,
    place: PlaceId,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
    source: TargetStructuralArgumentSource,
    descriptor_origins: Vec<LegalizedDescriptorOrigin>,
) -> LegalizedScalarInstruction {
    let shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![shape]);
    let destination = call_plan.parameters[0].clone();
    LegalizedScalarInstruction {
        operation,
        result: None,
        kind: Kind::Call(std::sync::Arc::new(LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: descriptor_origins.into(),
            access_bindings: std::sync::Arc::from([]),
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(id::<MachineId>(99)),
            call_plan,
            arguments: vec![LegalizedScalarArgument::Structural {
                semantic: StructuralArgument {
                    place,
                    path: Vec::new().into(),
                    access,
                },
                target: TargetStructuralArgument {
                    derivation: target_vocabulary::StructuralArgumentDerivation::whole(access),
                    opened_referent: None,
                    place,
                    access,
                    path: Vec::new().into(),
                    root_structural_type: structural_type,
                    structural_type,
                    shape,
                    source_byte_offset: 0,
                    fixed_array_length: None,
                    element_stride: None,
                    indices: Vec::new().into(),
                    source,
                    destination,
                },
                indices: std::sync::Arc::from([]),
            }]
            .into(),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        })),
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

fn make_scalar_param(
    value: ValueId,
    position: u32,
    placement: ValuePlacement,
) -> LegalizedScalarParameter {
    LegalizedScalarParameter {
        value,
        scalar_type: u64_ty(),
        definition_site: ValueDefinitionSite::FunctionParameter(position),
        placement,
    }
}

fn make_block_scalar_param(
    value: ValueId,
    block: BlockId,
    position: u32,
) -> LegalizedValueDefinition {
    LegalizedValueDefinition {
        value,
        scalar_type: u64_ty(),
        definition_site: ValueDefinitionSite::BlockParameter { block, position },
    }
}

fn make_bool_const(operation: OperationId, value: ValueId) -> LegalizedScalarInstruction {
    LegalizedScalarInstruction {
        operation,
        result: Some(LegalizedValueDefinition {
            value,
            scalar_type: ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            definition_site: ValueDefinitionSite::Node {
                block: id(1),
                node: 0,
            },
        }),
        kind: Kind::Constant(IntegerValue::Unsigned(1)),
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

#[test]
fn eliminates_invariant_mutable_borrow_across_cycle_and_rewrites_uses() {
    let rec_type = id::<StructuralTypeId>(1);
    let ptr_shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![ValueShape::integer(8, 8), ptr_shape]);
    let entry_scalar_place = call_plan.parameters[0].clone();
    let entry_struct_place = call_plan.parameters[1].clone();

    let (b0, b1, b2, b_exit) = (
        id::<BlockId>(1),
        id::<BlockId>(2),
        id::<BlockId>(3),
        id::<BlockId>(4),
    );
    let (p_entry, p_b1, p_b2) = (id::<PlaceId>(1), id::<PlaceId>(2), id::<PlaceId>(3));
    let (v_val, v_cond) = (id::<ValueId>(1), id::<ValueId>(2));

    let b1_decl = param_decl(p_b1, 0, rec_type, StructuralAccess::MutableBorrow);
    let b2_decl = param_decl(p_b2, 0, rec_type, StructuralAccess::MutableBorrow);

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: vec![make_scalar_param(v_val, 0, entry_scalar_place)],
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([entry_param(
                p_entry,
                0,
                rec_type,
                StructuralAccess::MutableBorrow,
                entry_struct_place.clone(),
                ptr_shape,
            )]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_entry,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_b1,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_b2,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b2,
                        position: 0,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![make_bool_const(id(10), v_cond)],
                terminator: jump_term(
                    id(1),
                    b1,
                    Vec::new(),
                    vec![structural_binding(
                        p_b1,
                        p_entry,
                        StructuralAccess::MutableBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![b1_decl.clone()].into(),
                instructions: vec![
                    make_store_instr(
                        id(11),
                        StructuralScalarStoreDestination::Parameter(b1_decl.clone()),
                        v_val,
                    ),
                    make_structural_call(
                        id(12),
                        p_b1,
                        rec_type,
                        StructuralAccess::MutableBorrow,
                        TargetStructuralArgumentSource::BlockParameter {
                            block: b1,
                            place: p_b1,
                        },
                        Vec::new(),
                    ),
                ],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b2,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_b2,
                            p_b1,
                            StructuralAccess::MutableBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(3),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b2,
                parameters: Vec::new(),
                structural_parameters: vec![b2_decl].into(),
                instructions: Vec::new(),
                terminator: jump_term(
                    id(4),
                    b1,
                    Vec::new(),
                    vec![structural_binding(
                        p_b1,
                        p_b2,
                        StructuralAccess::MutableBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(5)),
            },
        ],
    };

    eliminate(&mut function);

    assert!(function.blocks[1].structural_parameters.is_empty());
    assert!(function.blocks[2].structural_parameters.is_empty());
    let contract = function.structural.as_ref().unwrap();
    assert_eq!(contract.structural_places.len(), 1);
    assert_eq!(contract.structural_places[0].id, p_entry);

    let Kind::StructuralScalarFieldStore { destination, .. } =
        &function.blocks[1].instructions[0].kind
    else {
        panic!("expected store");
    };
    assert_eq!(destination.place(), p_entry);

    let Kind::Call(call) = &function.blocks[1].instructions[1].kind else {
        panic!("expected call");
    };
    let LegalizedScalarArgument::Structural {
        semantic, target, ..
    } = &call.arguments[0]
    else {
        panic!("expected structural arg");
    };
    assert_eq!(semantic.place, p_entry);
    assert_eq!(target.place, p_entry);
    assert_eq!(
        target.source,
        TargetStructuralArgumentSource::Placement(entry_struct_place)
    );
}

#[test]
fn eliminates_invariant_shared_view_through_same_block_leaf_copy() {
    let view_type = id::<StructuralTypeId>(2);
    let view_shape = ValueShape::borrowed_reference(16, 8);
    let call_plan = dummy_call_plan(vec![view_shape]);
    let entry_view_place = call_plan.parameters[0].clone();

    let (b0, b1, b_exit) = (id::<BlockId>(1), id::<BlockId>(2), id::<BlockId>(3));
    let (p_entry, p_b1, p_tmp0, p_tmp1) = (
        id::<PlaceId>(1),
        id::<PlaceId>(2),
        id::<PlaceId>(10),
        id::<PlaceId>(11),
    );
    let (v_cond, v_len) = (id::<ValueId>(1), id::<ValueId>(2));

    let make_copy = |op: OperationId, dst: PlaceId, src: PlaceId| LegalizedScalarInstruction {
        operation: op,
        result: None,
        kind: Kind::StructuralLeafCopy {
            result: StructuralOperationResult {
                place: dst,
                structural_type: view_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                claims: Vec::new().into(),
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
            },
            source: src,
            path: StructuralCopyPath::Ordinary(Vec::new()),
            byte_offset: 0,
            shape: view_shape,
            indices: Vec::new().into(),
        },
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    };

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![byte_view_type_decl(view_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([entry_param(
                p_entry,
                0,
                view_type,
                StructuralAccess::SharedBorrow,
                entry_view_place,
                view_shape,
            )]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_entry,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_b1,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_tmp0,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: id(20),
                        structural_type: view_type,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_tmp1,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: id(21),
                        structural_type: view_type,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![
                    make_bool_const(id(10), v_cond),
                    make_copy(id(20), p_tmp0, p_entry),
                ],
                terminator: jump_term(
                    id(1),
                    b1,
                    Vec::new(),
                    vec![structural_binding(
                        p_b1,
                        p_tmp0,
                        StructuralAccess::SharedBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![param_decl(
                    p_b1,
                    0,
                    view_type,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: id(22),
                        result: Some(LegalizedValueDefinition {
                            value: v_len,
                            scalar_type: u64_ty(),
                            definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                        }),
                        kind: Kind::ByteSequenceLength {
                            source: StructuralArgument {
                                place: p_b1,
                                path: Vec::new().into(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            length_byte_offset: 8,
                            indices: Vec::new().into(),
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                    make_copy(id(21), p_tmp1, p_b1),
                ],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b1,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_b1,
                            p_tmp1,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(3),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(4)),
            },
        ],
    };

    eliminate(&mut function);

    assert!(function.blocks[1].structural_parameters.is_empty());
    let Kind::ByteSequenceLength { source, .. } = &function.blocks[1].instructions[0].kind else {
        panic!("expected ByteSequenceLength");
    };
    assert_eq!(source.place, p_entry);
}

#[test]
fn eliminates_entry_owned_home_borrowed_into_loop() {
    let rec_type = id::<StructuralTypeId>(1);
    let call_plan = dummy_call_plan(Vec::new());
    let (b0, b1, b_exit) = (id::<BlockId>(1), id::<BlockId>(2), id::<BlockId>(3));
    let (p_home, p_loop) = (id::<PlaceId>(1), id::<PlaceId>(2));
    let (v_cond, v_read) = (id::<ValueId>(1), id::<ValueId>(2));
    let home_op = id::<OperationId>(100);

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_home,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: home_op,
                        structural_type: rec_type,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_loop,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![
                    make_bool_const(id(10), v_cond),
                    LegalizedScalarInstruction {
                        operation: home_op,
                        result: None,
                        kind: Kind::EstablishZeroedStructural {
                            result: StructuralOperationResult {
                                place: p_home,
                                structural_type: rec_type,
                                multiplicity: StructuralMultiplicity::Unrestricted,
                                claims: Vec::new().into(),
                                qualifications: Vec::new().into(),
                                projected_qualifications: Vec::new().into(),
                                additional_input_qualifications: Vec::new().into(),
                                qualification_establishments: Vec::new().into(),
                            },
                            shape: ValueShape::integer(8, 8),
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                ],
                terminator: jump_term(
                    id(1),
                    b1,
                    Vec::new(),
                    vec![structural_binding(
                        p_loop,
                        p_home,
                        StructuralAccess::SharedBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![param_decl(
                    p_loop,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: id(101),
                        result: Some(LegalizedValueDefinition {
                            value: v_read,
                            scalar_type: u64_ty(),
                            definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                        }),
                        kind: Kind::StructuralScalarFieldRead {
                            source: StructuralArgument {
                                place: p_loop,
                                path: Vec::new().into(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            case: None,
                            field: id(1),
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                    make_structural_call(
                        id(102),
                        p_loop,
                        rec_type,
                        StructuralAccess::SharedBorrow,
                        TargetStructuralArgumentSource::BlockParameter {
                            block: b1,
                            place: p_loop,
                        },
                        Vec::new(),
                    ),
                ],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b1,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_loop,
                            p_loop,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(3),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(4)),
            },
        ],
    };

    eliminate(&mut function);

    assert!(function.blocks[1].structural_parameters.is_empty());
    let Kind::StructuralScalarFieldRead { source, .. } = &function.blocks[1].instructions[0].kind
    else {
        panic!("expected read");
    };
    assert_eq!(source.place, p_home);
    let Kind::Call(call) = &function.blocks[1].instructions[1].kind else {
        panic!("expected call");
    };
    let LegalizedScalarArgument::Structural { target, .. } = &call.arguments[0] else {
        panic!("expected structural arg");
    };
    assert_eq!(
        target.source,
        TargetStructuralArgumentSource::StructuralHome {
            psi_operation: home_op,
        }
    );
}

#[test]
fn eliminates_nested_inner_loop_parameter_over_varying_outer_parameter() {
    let rec_type = id::<StructuralTypeId>(1);
    let ptr_shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![ptr_shape, ptr_shape]);
    let (pl_a, pl_b) = (
        call_plan.parameters[0].clone(),
        call_plan.parameters[1].clone(),
    );

    let (b0, b_outer, b_inner, b_exit) = (
        id::<BlockId>(1),
        id::<BlockId>(2),
        id::<BlockId>(3),
        id::<BlockId>(4),
    );
    let (p_a, p_b, p_outer, p_inner) = (
        id::<PlaceId>(1),
        id::<PlaceId>(2),
        id::<PlaceId>(3),
        id::<PlaceId>(4),
    );
    let v_cond = id::<ValueId>(1);

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([
                entry_param(
                    p_a,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl_a,
                    ptr_shape,
                ),
                entry_param(
                    p_b,
                    1,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl_b,
                    ptr_shape,
                ),
            ]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_a,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_b,
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                },
                StructuralPlaceDeclaration {
                    id: p_outer,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b_outer,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_inner,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b_inner,
                        position: 0,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![make_bool_const(id(10), v_cond)],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(1),
                        target: b_outer,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_outer,
                            p_a,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b_outer,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_outer,
                            p_b,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_outer,
                parameters: Vec::new(),
                structural_parameters: vec![param_decl(
                    p_outer,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                instructions: Vec::new(),
                terminator: jump_term(
                    id(3),
                    b_inner,
                    Vec::new(),
                    vec![structural_binding(
                        p_inner,
                        p_outer,
                        StructuralAccess::SharedBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b_inner,
                parameters: Vec::new(),
                structural_parameters: vec![param_decl(
                    p_inner,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                instructions: vec![make_structural_call(
                    id(11),
                    p_inner,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    TargetStructuralArgumentSource::BlockParameter {
                        block: b_inner,
                        place: p_inner,
                    },
                    Vec::new(),
                )],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(4),
                        target: b_inner,
                        bindings: Vec::new(),
                        structural_bindings: vec![structural_binding(
                            p_inner,
                            p_inner,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(5),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(6)),
            },
        ],
    };

    eliminate(&mut function);

    assert_eq!(function.blocks[1].structural_parameters.len(), 1);
    assert_eq!(function.blocks[1].structural_parameters[0].place, p_outer);
    assert!(function.blocks[2].structural_parameters.is_empty());
    let Kind::Call(call) = &function.blocks[2].instructions[0].kind else {
        panic!("expected call");
    };
    let LegalizedScalarArgument::Structural { target, .. } = &call.arguments[0] else {
        panic!("expected structural arg");
    };
    assert_eq!(
        target.source,
        TargetStructuralArgumentSource::BlockParameter {
            block: b_outer,
            place: p_outer,
        }
    );
}

#[test]
fn renumbers_surviving_structural_parameter_positions_everywhere() {
    let rec_type = id::<StructuralTypeId>(1);
    let ptr_shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![
        ValueShape::integer(8, 8),
        ptr_shape,
        ptr_shape,
        ptr_shape,
    ]);
    let (pl_val, pl_inv, pl_a, pl_b) = (
        call_plan.parameters[0].clone(),
        call_plan.parameters[1].clone(),
        call_plan.parameters[2].clone(),
        call_plan.parameters[3].clone(),
    );

    let (b0, b1) = (id::<BlockId>(1), id::<BlockId>(2));
    let (p_inv_e, p_a_e, p_b_e, p_inv_b, p_var_b) = (
        id::<PlaceId>(1),
        id::<PlaceId>(2),
        id::<PlaceId>(3),
        id::<PlaceId>(4),
        id::<PlaceId>(5),
    );
    let (v_val, v_cond) = (id::<ValueId>(1), id::<ValueId>(2));

    let var_decl_pos1 = param_decl(p_var_b, 1, rec_type, StructuralAccess::MutableBorrow);

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: vec![make_scalar_param(v_val, 0, pl_val)],
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([
                entry_param(
                    p_inv_e,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl_inv,
                    ptr_shape,
                ),
                entry_param(
                    p_a_e,
                    1,
                    rec_type,
                    StructuralAccess::MutableBorrow,
                    pl_a,
                    ptr_shape,
                ),
                entry_param(
                    p_b_e,
                    2,
                    rec_type,
                    StructuralAccess::MutableBorrow,
                    pl_b,
                    ptr_shape,
                ),
            ]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_inv_e,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_a_e,
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                },
                StructuralPlaceDeclaration {
                    id: p_b_e,
                    kind: StructuralPlaceKind::Parameter { position: 2 },
                },
                StructuralPlaceDeclaration {
                    id: p_inv_b,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_var_b,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 1,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![make_bool_const(id(10), v_cond)],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(1),
                        target: b1,
                        bindings: Vec::new(),
                        structural_bindings: vec![
                            structural_binding(
                                p_inv_b,
                                p_inv_e,
                                StructuralAccess::SharedBorrow,
                                Vec::new(),
                            ),
                            structural_binding(
                                p_var_b,
                                p_a_e,
                                StructuralAccess::MutableBorrow,
                                Vec::new(),
                            ),
                        ],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b1,
                        bindings: Vec::new(),
                        structural_bindings: vec![
                            structural_binding(
                                p_inv_b,
                                p_inv_e,
                                StructuralAccess::SharedBorrow,
                                Vec::new(),
                            ),
                            structural_binding(
                                p_var_b,
                                p_b_e,
                                StructuralAccess::MutableBorrow,
                                Vec::new(),
                            ),
                        ],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![
                    param_decl(p_inv_b, 0, rec_type, StructuralAccess::SharedBorrow),
                    var_decl_pos1.clone(),
                ]
                .into(),
                instructions: vec![make_store_instr(
                    id(11),
                    StructuralScalarStoreDestination::Parameter(var_decl_pos1),
                    v_val,
                )],
                terminator: return_unit(id(3)),
            },
        ],
    };

    eliminate(&mut function);

    assert_eq!(function.blocks[1].structural_parameters.len(), 1);
    assert_eq!(function.blocks[1].structural_parameters[0].place, p_var_b);
    assert_eq!(function.blocks[1].structural_parameters[0].position, 0);

    let place_row = function
        .structural
        .as_ref()
        .unwrap()
        .structural_place(p_var_b)
        .expect("surviving place");
    assert_eq!(
        place_row.kind,
        StructuralPlaceKind::BlockParameter {
            block: b1,
            position: 0,
        }
    );

    let Kind::StructuralScalarFieldStore {
        destination: StructuralScalarStoreDestination::Parameter(decl),
        ..
    } = &function.blocks[1].instructions[0].kind
    else {
        panic!("expected store to parameter");
    };
    assert_eq!(decl.place, p_var_b);
    assert_eq!(decl.position, 0);
}

#[test]
fn eliminates_invariant_scalar_block_parameter_and_renumbers_surviving() {
    let call_plan = dummy_call_plan(vec![ValueShape::integer(8, 8), ValueShape::integer(8, 8)]);
    let (pl0, pl1) = (
        call_plan.parameters[0].clone(),
        call_plan.parameters[1].clone(),
    );
    let (b0, b1, b_exit) = (id::<BlockId>(1), id::<BlockId>(2), id::<BlockId>(3));
    let (v_inv, v_init, v_cond, v_b_inv, v_b_ctr, v_next) = (
        id::<ValueId>(1),
        id::<ValueId>(2),
        id::<ValueId>(3),
        id::<ValueId>(4),
        id::<ValueId>(5),
        id::<ValueId>(6),
    );

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: vec![
            make_scalar_param(v_inv, 0, pl0),
            make_scalar_param(v_init, 1, pl1),
        ],
        structural: None,
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![make_bool_const(id(10), v_cond)],
                terminator: jump_term(
                    id(1),
                    b1,
                    vec![
                        ValueBinding {
                            parameter: v_b_inv,
                            argument: v_inv,
                            scalar_type: u64_ty().into(),
                        },
                        ValueBinding {
                            parameter: v_b_ctr,
                            argument: v_init,
                            scalar_type: u64_ty().into(),
                        },
                    ],
                    Vec::new(),
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: vec![
                    make_block_scalar_param(v_b_inv, b1, 0),
                    make_block_scalar_param(v_b_ctr, b1, 1),
                ],
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: id(11),
                    result: Some(LegalizedValueDefinition {
                        value: v_next,
                        scalar_type: u64_ty(),
                        definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                    }),
                    kind: Kind::WrappingAdd {
                        left: v_b_ctr,
                        right: v_b_inv,
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b1,
                        bindings: vec![
                            ValueBinding {
                                parameter: v_b_inv,
                                argument: v_b_inv,
                                scalar_type: u64_ty().into(),
                            },
                            ValueBinding {
                                parameter: v_b_ctr,
                                argument: v_next,
                                scalar_type: u64_ty().into(),
                            },
                        ],
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(3),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(4)),
            },
        ],
    };

    let eliminated = eliminate(&mut function);
    assert_eq!(
        eliminated,
        [InvariantScalarParameter {
            machine: function.machine,
            parameter: v_b_inv,
            root: v_inv,
        }]
    );

    assert_eq!(function.blocks[1].parameters.len(), 1);
    assert_eq!(function.blocks[1].parameters[0].value, v_b_ctr);
    assert_eq!(
        function.blocks[1].parameters[0].definition_site,
        ValueDefinitionSite::BlockParameter {
            block: b1,
            position: 0,
        }
    );
    let Kind::WrappingAdd { left, right } = function.blocks[1].instructions[0].kind else {
        panic!("expected WrappingAdd");
    };
    assert_eq!(left, v_b_ctr);
    assert_eq!(right, v_inv);
}

#[test]
fn negative_projected_owned_mismatched_and_unsupported_uses_are_retained() {
    let rec_type = id::<StructuralTypeId>(1);
    let ptr_shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![ptr_shape, ptr_shape, ptr_shape]);
    let (pl0, pl1, pl2) = (
        call_plan.parameters[0].clone(),
        call_plan.parameters[1].clone(),
        call_plan.parameters[2].clone(),
    );
    let (b0, b1) = (id::<BlockId>(1), id::<BlockId>(2));
    let (p_mut_e, p_shr_e, p_own_e, p_proj, p_mismatch, p_plain_owned, p_ret_used) = (
        id::<PlaceId>(1),
        id::<PlaceId>(2),
        id::<PlaceId>(3),
        id::<PlaceId>(4),
        id::<PlaceId>(5),
        id::<PlaceId>(6),
        id::<PlaceId>(7),
    );

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([
                entry_param(
                    p_mut_e,
                    0,
                    rec_type,
                    StructuralAccess::MutableBorrow,
                    pl0,
                    ptr_shape,
                ),
                entry_param(
                    p_shr_e,
                    1,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl1,
                    ptr_shape,
                ),
                entry_param(
                    p_own_e,
                    2,
                    rec_type,
                    StructuralAccess::Owned,
                    pl2,
                    ValueShape::integer(8, 8),
                ),
            ]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_mut_e,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_shr_e,
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                },
                StructuralPlaceDeclaration {
                    id: p_own_e,
                    kind: StructuralPlaceKind::Parameter { position: 2 },
                },
                StructuralPlaceDeclaration {
                    id: p_proj,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_mismatch,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 1,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_plain_owned,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 2,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_ret_used,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 3,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: jump_term(
                    id(1),
                    b1,
                    Vec::new(),
                    vec![
                        structural_binding(
                            p_proj,
                            p_shr_e,
                            StructuralAccess::SharedBorrow,
                            vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
                        ),
                        structural_binding(
                            p_mismatch,
                            p_mut_e,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        ),
                        structural_binding(
                            p_plain_owned,
                            p_own_e,
                            StructuralAccess::Owned,
                            Vec::new(),
                        ),
                        structural_binding(
                            p_ret_used,
                            p_shr_e,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        ),
                    ],
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![
                    param_decl(p_proj, 0, rec_type, StructuralAccess::SharedBorrow),
                    param_decl(p_mismatch, 1, rec_type, StructuralAccess::SharedBorrow),
                    param_decl(p_plain_owned, 2, rec_type, StructuralAccess::Owned),
                    param_decl(p_ret_used, 3, rec_type, StructuralAccess::SharedBorrow),
                ]
                .into(),
                instructions: Vec::new(),
                terminator: Terminator::Return(LegalizedScalarReturn {
                    edge: id(2),
                    value: LegalizedScalarReturnValue::SharedDescriptor { place: p_ret_used },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };

    eliminate(&mut function);

    assert_eq!(function.blocks[1].structural_parameters.len(), 4);
}

#[test]
fn unreachable_block_only_blocks_candidates_it_references() {
    let rec_type = id::<StructuralTypeId>(1);
    let ptr_shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![ptr_shape, ptr_shape]);
    let (pl0, pl1) = (
        call_plan.parameters[0].clone(),
        call_plan.parameters[1].clone(),
    );
    let (b0, b1, b_dead) = (id::<BlockId>(1), id::<BlockId>(2), id::<BlockId>(3));
    let (p_e1, p_e2, p_ok, p_dead_ref) = (
        id::<PlaceId>(1),
        id::<PlaceId>(2),
        id::<PlaceId>(3),
        id::<PlaceId>(4),
    );
    let v_read = id::<ValueId>(1);

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([
                entry_param(
                    p_e1,
                    0,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl0,
                    ptr_shape,
                ),
                entry_param(
                    p_e2,
                    1,
                    rec_type,
                    StructuralAccess::SharedBorrow,
                    pl1,
                    ptr_shape,
                ),
            ]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_e1,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_e2,
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                },
                StructuralPlaceDeclaration {
                    id: p_ok,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_dead_ref,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b1,
                        position: 1,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: jump_term(
                    id(1),
                    b1,
                    Vec::new(),
                    vec![
                        structural_binding(p_ok, p_e1, StructuralAccess::SharedBorrow, Vec::new()),
                        structural_binding(
                            p_dead_ref,
                            p_e2,
                            StructuralAccess::SharedBorrow,
                            Vec::new(),
                        ),
                    ],
                ),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: vec![
                    param_decl(p_ok, 0, rec_type, StructuralAccess::SharedBorrow),
                    param_decl(p_dead_ref, 1, rec_type, StructuralAccess::SharedBorrow),
                ]
                .into(),
                instructions: Vec::new(),
                terminator: return_unit(id(2)),
            },
            LegalizedScalarBlock {
                id: b_dead,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: id(50),
                    result: Some(LegalizedValueDefinition {
                        value: v_read,
                        scalar_type: u64_ty(),
                        definition_site: ValueDefinitionSite::Node {
                            block: b_dead,
                            node: 0,
                        },
                    }),
                    kind: Kind::StructuralScalarFieldRead {
                        source: StructuralArgument {
                            place: p_dead_ref,
                            path: Vec::new().into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                        case: None,
                        field: id(1),
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }],
                terminator: return_unit(id(3)),
            },
        ],
    };

    eliminate(&mut function);

    assert_eq!(function.blocks[1].structural_parameters.len(), 1);
    assert_eq!(
        function.blocks[1].structural_parameters[0].place,
        p_dead_ref
    );
    assert_eq!(function.blocks[1].structural_parameters[0].position, 0);
}

#[test]
fn negative_cross_block_leaf_copy_is_not_unwrapped() {
    let view_type = id::<StructuralTypeId>(2);
    let view_shape = ValueShape::borrowed_reference(16, 8);
    let call_plan = dummy_call_plan(vec![view_shape]);
    let entry_view_place = call_plan.parameters[0].clone();

    let (b0, b1, b2) = (id::<BlockId>(1), id::<BlockId>(2), id::<BlockId>(3));
    let (p_entry, p_tmp, p_b2) = (id::<PlaceId>(1), id::<PlaceId>(10), id::<PlaceId>(2));

    let mut function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: StructuralTypeCatalog::new(
                vec![byte_view_type_decl(view_type)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([entry_param(
                p_entry,
                0,
                view_type,
                StructuralAccess::SharedBorrow,
                entry_view_place,
                view_shape,
            )]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_entry,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_tmp,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: id(20),
                        structural_type: view_type,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_b2,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b2,
                        position: 0,
                    },
                },
            ]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b0,
        blocks: vec![
            LegalizedScalarBlock {
                id: b0,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: id(20),
                    result: None,
                    kind: Kind::StructuralLeafCopy {
                        result: StructuralOperationResult {
                            place: p_tmp,
                            structural_type: view_type,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            claims: Vec::new().into(),
                            qualifications: Vec::new().into(),
                            projected_qualifications: Vec::new().into(),
                            additional_input_qualifications: Vec::new().into(),
                            qualification_establishments: Vec::new().into(),
                        },
                        source: p_entry,
                        path: StructuralCopyPath::Ordinary(Vec::new()),
                        byte_offset: 0,
                        shape: view_shape,
                        indices: Vec::new().into(),
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }],
                terminator: jump_term(id(1), b1, Vec::new(), Vec::new()),
            },
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: jump_term(
                    id(2),
                    b2,
                    Vec::new(),
                    vec![structural_binding(
                        p_b2,
                        p_tmp,
                        StructuralAccess::SharedBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b2,
                parameters: Vec::new(),
                structural_parameters: vec![param_decl(
                    p_b2,
                    0,
                    view_type,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                instructions: Vec::new(),
                terminator: return_unit(id(3)),
            },
        ],
    };

    eliminate(&mut function);

    assert_eq!(function.blocks[2].structural_parameters.len(), 1);
    assert_eq!(function.blocks[2].structural_parameters[0].place, p_b2);
}

#[test]
fn rejects_scalar_candidate_used_as_runtime_index_in_unrewritten_paths() {
    let index_parameter = id::<ValueId>(10);
    let idx_root = id::<ValueId>(1);
    let mut resolved = DenseIdMap::new();
    resolved.insert(index_parameter, idx_root);
    let runtime_index_path = vec![StructuralPathSegment::RuntimeIndex {
        index: index_parameter,
        obligation: id::<semantic_vocabulary::ObligationId>(1),
    }];
    let indexed_argument = StructuralArgument {
        place: id::<PlaceId>(1),
        path: runtime_index_path.clone().into(),
        access: StructuralAccess::SharedBorrow,
    };

    let cases = [
        Kind::ReleaseReference {
            source: id::<PlaceId>(1),
            path: runtime_index_path.into(),
        },
        Kind::DecomposeStructuralValue {
            subject: indexed_argument.clone(),
        },
        Kind::ByteSequenceEqual {
            left: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                source: indexed_argument.clone(),
                length: id::<ValueId>(2),
            },
            right: terminal_psi::control_flow::ByteSequenceOperand::Whole {
                source: StructuralArgument {
                    place: id::<PlaceId>(2),
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                },
                length: id::<ValueId>(3),
            },
        },
        Kind::ReleaseActivationClaim {
            source: indexed_argument,
            claim: id::<semantic_vocabulary::ClaimId>(1),
        },
    ];

    for kind in cases {
        let instr = LegalizedScalarInstruction {
            operation: id::<OperationId>(1),
            result: None,
            kind,
            work: Vec::new().into(),
            effect: effect(),
            ownership: Vec::new().into(),
        };
        let mut rejected = DenseIdSet::new();
        audit_unsupported_scalar_uses(&instr, &resolved, &mut rejected);
        assert!(
            rejected.contains(&index_parameter),
            "scalar block parameter referenced via RuntimeIndex in unrewritten path must be rejected: {:?}",
            instr.kind
        );
    }
}

#[test]
fn rejects_structural_candidate_used_in_prefetch_read_register_access() {
    let p_root = id::<PlaceId>(1);
    let p_cand = id::<PlaceId>(2);
    let structural_type_id = id::<StructuralTypeId>(1);
    let b1 = id::<BlockId>(1);
    let b2 = id::<BlockId>(2);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan,
        parameters: Vec::new(),
        entry_block: b1,
        structural: None,
        blocks: vec![
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: Terminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: id(1),
                        target: b2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: effect(),
                    ownership: Vec::new().into(),
                },
            },
            LegalizedScalarBlock {
                id: b2,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: Terminator::Return(LegalizedScalarReturn {
                    edge: id(2),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };
    let mut control_flow_dominance = CfgDominance::default();
    control_flow_dominance.rebuild(&function).unwrap();
    let first_order = control_flow_dominance.tin.to_vec();
    control_flow_dominance.rebuild(&function).unwrap();
    assert_eq!(control_flow_dominance.tin, first_order);
    let mut candidates = DenseIdMap::new();
    candidates.insert(
        p_cand,
        (
            1,
            b2,
            param_decl(
                p_cand,
                0,
                structural_type_id,
                StructuralAccess::SharedBorrow,
            ),
        ),
    );
    let mut resolved = DenseIdMap::new();
    resolved.insert(
        p_cand,
        StructuralRoot::BlockParameter {
            block_idx: 0,
            block: b1,
            declaration: param_decl(
                p_root,
                0,
                structural_type_id,
                StructuralAccess::SharedBorrow,
            ),
        },
    );
    let instruction = LegalizedScalarInstruction {
        operation: id(1),
        result: None,
        kind: Kind::RegisterAccess {
            service: None,
            event: terminal_psi::RegisterAccessEvent::PrefetchRead {
                source: p_cand,
                streaming: false,
            },
        },
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    };
    let mut rejected = DenseIdSet::new();
    audit_instruction_places(
        &instruction,
        1,
        &control_flow_dominance,
        &candidates,
        &resolved,
        &mut rejected,
    );
    assert!(
        rejected.contains(&p_cand),
        "PrefetchRead RegisterAccess must fail-closed and reject candidate PlaceId"
    );
}

#[test]
fn pass2_rewritten_store_destination_and_case_source_keep_renumbered_root_position() {
    let p_root = id::<PlaceId>(1);
    let p_inner = id::<PlaceId>(2);
    let structural_type_id = id::<StructuralTypeId>(1);
    let b1 = id::<BlockId>(1);

    let mut resolved = DenseIdMap::new();
    // Stale pre-renumbering position `1` on the surviving outer block parameter `p_root`.
    resolved.insert(
        p_inner,
        StructuralRoot::BlockParameter {
            block_idx: 1,
            block: b1,
            declaration: param_decl(
                p_root,
                1,
                structural_type_id,
                StructuralAccess::MutableBorrow,
            ),
        },
    );
    let mut renumbered_positions = DenseIdMap::new();
    renumbered_positions.insert(p_root, 0);

    let mut store_dest = StructuralScalarStoreDestination::Parameter(param_decl(
        p_inner,
        0,
        structural_type_id,
        StructuralAccess::MutableBorrow,
    ));
    rewrite_store_destination(&mut store_dest, &resolved, &renumbered_positions);
    match store_dest {
        StructuralScalarStoreDestination::Parameter(decl) => {
            assert_eq!(decl.place, p_root);
            assert_eq!(
                decl.position, 0,
                "rewritten store destination must apply renumbered position to substituted root"
            );
        }
        other @ StructuralScalarStoreDestination::OwnedResult { .. }
        | other @ StructuralScalarStoreDestination::OwnedBlockParameter { .. } => {
            panic!("unexpected store destination: {other:?}")
        }
    }

    let mut case_source = LegalizedStructuralCaseSource::BlockParameter {
        block: id(2),
        declaration: param_decl(
            p_inner,
            0,
            structural_type_id,
            StructuralAccess::MutableBorrow,
        ),
    };
    rewrite_case_source(&mut case_source, &resolved, &renumbered_positions);
    match case_source {
        LegalizedStructuralCaseSource::BlockParameter { block, declaration } => {
            assert_eq!(block, b1);
            assert_eq!(declaration.place, p_root);
            assert_eq!(
                declaration.position, 0,
                "rewritten case source must apply renumbered position to substituted root"
            );
        }
        other @ LegalizedStructuralCaseSource::OperationResult { .. }
        | other @ LegalizedStructuralCaseSource::Parameter { .. }
        | other @ LegalizedStructuralCaseSource::BorrowedParameter { .. } => {
            panic!("unexpected case source: {other:?}")
        }
    }
}

#[test]
fn rejects_scalar_candidates_in_static_interrupt_calls_external_completion_and_cleanup_selectors() {
    let v_root = id::<ValueId>(1);
    let v_sel = id::<ValueId>(2);
    let v_arg = id::<ValueId>(3);
    let v_ext = id::<ValueId>(4);
    let b1 = id::<BlockId>(1);
    let b2 = id::<BlockId>(2);
    let b_unreachable = id::<BlockId>(3);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    let make_call = |callee_val, arg_val| LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: NativeCallOrigin::Authored,
        target: NativeCallTarget::Callable {
            callee: callee_val,
            contract: id(1),
        },
        call_plan: call_plan.clone(),
        arguments: vec![LegalizedScalarArgument::Scalar {
            source: AbstractResult {
                value: arg_val,
                scalar_type: u64_ty().as_checking(),
            },
            placement: call_plan.parameters[0].clone(),
        }]
        .into(),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
    };

    let mut resolved = DenseIdMap::new();
    resolved.insert(v_sel, v_root);
    resolved.insert(v_arg, v_root);
    resolved.insert(v_ext, v_root);

    // 1. InstallStaticInterrupt calls: both Callable selector and Scalar arg must be rejected.
    let install_instruction = LegalizedScalarInstruction {
        operation: id(1),
        result: None,
        kind: Kind::InstallStaticInterrupt {
            boundary: id(1),
            arguments: Vec::new().into(),
            indices: Vec::new().into(),
            calls: std::sync::Arc::new([make_call(v_sel, v_arg), make_call(v_root, v_root)]),
        },
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    };
    let mut rejected = DenseIdSet::new();
    audit_unsupported_scalar_uses(&install_instruction, &resolved, &mut rejected);
    assert!(rejected.contains(&v_sel));
    assert!(rejected.contains(&v_arg));

    // 2. ExternalCompletion structural_arguments RuntimeIndex path and non-dominated cleanup call selector.
    let function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan: call_plan.clone(),
        parameters: Vec::new(),
        entry_block: b1,
        structural: None,
        blocks: vec![
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: Terminator::Jump {
                    successor: LegalizedScalarSuccessor {
                        edge: id(1),
                        target: b2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: effect(),
                    ownership: Vec::new().into(),
                },
            },
            LegalizedScalarBlock {
                id: b2,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: Terminator::Return(LegalizedScalarReturn {
                    edge: id(2),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            },
            LegalizedScalarBlock {
                id: b_unreachable,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: Terminator::Return(LegalizedScalarReturn {
                    edge: id(3),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };
    let mut control_flow_dominance = CfgDominance::default();
    control_flow_dominance.rebuild(&function).unwrap();
    let mut value_defs = DenseIdMap::new();
    value_defs.insert(v_root, (1, u64_ty()));

    let ext_term = Terminator::ExternalCompletion {
        psi_edge: id(1),
        boundary: id(1),
        kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
        arguments: Vec::new().into(),
        binding: target_vocabulary::ExternalCompletionBinding::Checked {
            callee: id(2),
            origin: NativeCallOrigin::Authored.into(),
            call_plan: call_plan.clone(),
        },
        structural_arguments: vec![StructuralArgument {
            place: id(1),
            path: vec![StructuralPathSegment::RuntimeIndex {
                index: v_ext,
                obligation: id(1),
            }]
            .into(),
            access: StructuralAccess::SharedBorrow,
        }]
        .into(),
        requirement_obligations: Vec::new().into(),
        frontier_lower_bound: Vec::new().into(),
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    };
    let mut ext_rejected = DenseIdSet::new();
    audit_terminator_scalar_uses(
        &ext_term,
        1,
        &control_flow_dominance,
        &value_defs,
        &resolved,
        &mut ext_rejected,
    );
    assert!(ext_rejected.contains(&v_ext));

    // Unreachable block (index 2) is not dominated by v_root's def block (index 1).
    let cleanup_term = Terminator::ReturnCleanup {
        returned: LegalizedScalarReturn {
            edge: id(4),
            value: LegalizedScalarReturnValue::Unit,
            work: Vec::new().into(),
            effect: effect(),
            ownership: Vec::new().into(),
        },
        calls: vec![(
            target_vocabulary::CallSiteOwner::CleanupAction {
                edge: id(4),
                action_ordinal: 0,
            },
            make_call(v_sel, v_root),
        )]
        .into(),
    };
    let mut cleanup_rejected = DenseIdSet::new();
    audit_terminator_scalar_uses(
        &cleanup_term,
        2,
        &control_flow_dominance,
        &value_defs,
        &resolved,
        &mut cleanup_rejected,
    );
    assert!(
        cleanup_rejected.contains(&v_sel),
        "non-dominated cleanup call Callable selector must be rejected"
    );
}

#[test]
fn eliminate_on_slab_matches_aos_elimination_for_scalar_and_structural_loops() {
    let shape = ValueShape::borrowed_reference(8, 8);
    let call_plan = dummy_call_plan(vec![shape, ValueShape::integer(8, 8)]);
    let p_entry: PlaceId = id(1);
    let p_loop: PlaceId = id(2);
    let v_root: ValueId = id(10);
    let v_inv: ValueId = id(11);
    let v_iv: ValueId = id(12);
    let v_zero: ValueId = id(13);
    let v_one: ValueId = id(14);
    let v_next: ValueId = id(15);
    let v_cond: ValueId = id(16);
    let rec_ty: StructuralTypeId = id(1);
    let b_entry: BlockId = id(1);
    let b_loop: BlockId = id(2);
    let b_exit: BlockId = id(3);

    let function = LegalizedScalarFunction {
        machine: id(1),
        attachment: None,
        provenance: provenance(),
        call_plan: call_plan.clone(),
        parameters: vec![make_scalar_param(
            v_root,
            0,
            call_plan.parameters[1].clone(),
        )],
        structural: Some(LegalizedStructuralContract {
            structural_types: StructuralTypeCatalog::new(
                vec![record_type_decl(rec_ty)],
                Vec::new(),
            ),
            parameters: std::sync::Arc::from([entry_param(
                p_entry,
                0,
                rec_ty,
                StructuralAccess::MutableBorrow,
                call_plan.parameters[0].clone(),
                shape,
            )]),
            structural_places: std::sync::Arc::from([
                StructuralPlaceDeclaration {
                    id: p_entry,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_loop,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b_loop,
                        position: 0,
                    },
                },
            ]),
            result: None,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
        entry_block: b_entry,
        blocks: vec![
            LegalizedScalarBlock {
                id: b_entry,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: vec![LegalizedScalarInstruction {
                    operation: id(1),
                    result: Some(LegalizedValueDefinition {
                        value: v_zero,
                        scalar_type: u64_ty(),
                        definition_site: ValueDefinitionSite::Node {
                            block: b_entry,
                            node: 0,
                        },
                    }),
                    kind: Kind::Constant(IntegerValue::Unsigned(0)),
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }],
                terminator: jump_term(
                    id(1),
                    b_loop,
                    vec![
                        ValueBinding {
                            parameter: v_inv,
                            argument: v_root,
                            scalar_type: u64_ty().into(),
                        },
                        ValueBinding {
                            parameter: v_iv,
                            argument: v_zero,
                            scalar_type: u64_ty().into(),
                        },
                    ],
                    vec![structural_binding(
                        p_loop,
                        p_entry,
                        StructuralAccess::MutableBorrow,
                        Vec::new(),
                    )],
                ),
            },
            LegalizedScalarBlock {
                id: b_loop,
                parameters: vec![
                    make_block_scalar_param(v_inv, b_loop, 0),
                    make_block_scalar_param(v_iv, b_loop, 1),
                ],
                structural_parameters: vec![param_decl(
                    p_loop,
                    0,
                    rec_ty,
                    StructuralAccess::MutableBorrow,
                )]
                .into(),
                instructions: vec![
                    make_store_instr(
                        id(2),
                        StructuralScalarStoreDestination::Parameter(param_decl(
                            p_loop,
                            0,
                            rec_ty,
                            StructuralAccess::MutableBorrow,
                        )),
                        v_inv,
                    ),
                    make_structural_call(
                        id(3),
                        p_loop,
                        rec_ty,
                        StructuralAccess::MutableBorrow,
                        TargetStructuralArgumentSource::BlockParameter {
                            block: b_loop,
                            place: p_loop,
                        },
                        Vec::new(),
                    ),
                    LegalizedScalarInstruction {
                        operation: id(4),
                        result: Some(LegalizedValueDefinition {
                            value: v_one,
                            scalar_type: u64_ty(),
                            definition_site: ValueDefinitionSite::Node {
                                block: b_loop,
                                node: 2,
                            },
                        }),
                        kind: Kind::Constant(IntegerValue::Unsigned(1)),
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: id(5),
                        result: Some(LegalizedValueDefinition {
                            value: v_next,
                            scalar_type: u64_ty(),
                            definition_site: ValueDefinitionSite::Node {
                                block: b_loop,
                                node: 3,
                            },
                        }),
                        kind: Kind::WrappingAdd {
                            left: v_iv,
                            right: v_one,
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: id(6),
                        result: Some(LegalizedValueDefinition {
                            value: v_cond,
                            scalar_type: ClosedScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                            definition_site: ValueDefinitionSite::Node {
                                block: b_loop,
                                node: 4,
                            },
                        }),
                        kind: Kind::Compare {
                            predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                            operand_type: u64_ty(),
                            right_operand_type: u64_ty(),
                            left: v_next,
                            right: v_inv,
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    },
                ],
                terminator: cond_term(
                    v_cond,
                    LegalizedScalarSuccessor {
                        edge: id(2),
                        target: b_loop,
                        bindings: vec![
                            ValueBinding {
                                parameter: v_inv,
                                argument: v_inv,
                                scalar_type: u64_ty().into(),
                            },
                            ValueBinding {
                                parameter: v_iv,
                                argument: v_next,
                                scalar_type: u64_ty().into(),
                            },
                        ],
                        structural_bindings: vec![structural_binding(
                            p_loop,
                            p_loop,
                            StructuralAccess::MutableBorrow,
                            Vec::new(),
                        )],
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    LegalizedScalarSuccessor {
                        edge: id(3),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                ),
            },
            LegalizedScalarBlock {
                id: b_exit,
                parameters: Vec::new(),
                structural_parameters: Vec::new().into(),
                instructions: Vec::new(),
                terminator: return_unit(id(4)),
            },
        ],
    };

    // Reference AoS elimination + LegalizedSlab::take_function.
    let mut aos = function.clone();
    let aos_eliminated = CfgDominance::default().eliminate(&mut aos, None);
    let aos_slab = legalized_operations::LegalizedSlab::take_function(aos);

    // Direct-to-slab streaming + in-place eliminate_on_slab.
    let mut header = function;
    let total_ops = header
        .blocks
        .iter()
        .map(|block| block.instructions.len())
        .sum();
    let mut slab =
        legalized_operations::LegalizedSlab::with_capacity(header.blocks.len(), total_ops);
    for block in &mut header.blocks {
        for instruction in std::mem::take(&mut block.instructions) {
            slab.push_owned(instruction);
        }
        slab.finish_block();
    }
    let slab_eliminated = CfgDominance::default().eliminate_on_slab(&mut slab, &mut header, None);
    let direct_slab = slab.finish(header);

    assert_eq!(slab_eliminated.len(), 1);
    assert_eq!(slab_eliminated, aos_eliminated);
    assert!(
        direct_slab.header().blocks[1]
            .structural_parameters
            .is_empty()
    );
    assert_eq!(direct_slab.header().blocks[1].parameters.len(), 1);
    assert_eq!(direct_slab, aos_slab);
}

mod call_operands;
