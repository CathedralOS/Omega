// Tests for loop-invariant code motion, slice-descriptor and `.rodata` load
// hoisting, pure integer ALU hoisting, register-pressure caps, loop scalar
// field promotion, and entry/edge def accounting across passes.

use super::*;
use operation_evidence::provenance::ValueDefinitionSite;
use operation_operands::values::ValueBinding;

fn entry_origin(parameter_index: usize, source_value: u64) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::EntryParameter {
        parameter_index,
        source_value: ValueId::new(source_value).unwrap(),
    }
}

fn scratch_origin(instruction: u32, operand: u16) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(instruction),
        operand,
    }
}

fn blk(
    id: u32,
    origin: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(origin).unwrap()),
        instructions,
        terminator,
    }
}

fn succ(block: u32, source_target: u64, psi_edge: u64) -> selected_instructions::SelectedSuccessor {
    sem_succ(
        SelectedBlockId(block),
        BlockId::new(source_target).unwrap(),
        Some(EdgeId::new(psi_edge).unwrap()),
    )
}

fn ret_unit(id: u32, key: register_model::RegisterConstraintKey, edge: u64) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction: inst0(
            SelectedInstructionId(id),
            SelectedInstructionKind::ReturnUnit,
            key,
        ),
        psi_return_edge: EdgeId::new(edge).unwrap(),
    }
}

fn ret_term(instruction: SelectedInstruction, edge: u64) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction,
        psi_return_edge: EdgeId::new(edge).unwrap(),
    }
}

fn jump_to(
    id: u32,
    key: register_model::RegisterConstraintKey,
    block: u32,
    source_target: u64,
    psi_edge: u64,
) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction: inst0(
            SelectedInstructionId(id),
            SelectedInstructionKind::Jump,
            key,
        ),
        successor: succ(block, source_target, psi_edge),
    }
}

fn legal_param(
    place: semantic_vocabulary::PlaceId,
    position: u32,
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> target_vocabulary::LegalizedCallUnitParameter {
    let shape = calling_conventions::ValueShape {
        class: calling_conventions::ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    target_vocabulary::LegalizedCallUnitParameter {
        semantic: terminal_psi::StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            qualifications: vec![],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: vec![],
        },
        target: target_vocabulary::TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: calling_conventions::ValuePlacement {
                shape,
                locations: vec![],
            },
        },
    }
}

fn plain_op(
    operand: u16,
    virtual_register: VirtualRegisterId,
    access: RegisterOperandAccess,
    class: register_model::RegisterClassId,
) -> SelectedOperand {
    SelectedOperand {
        operand,
        virtual_register,
        access,
        class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    }
}

fn plain_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    origin: VirtualRegisterOrigin,
) -> VirtualRegister {
    VirtualRegister {
        id,
        class,
        scalar_type,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn scratch_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    plain_vreg(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
    )
}

fn entry_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    source_value: semantic_vocabulary::ValueId,
    parameter_index: usize,
) -> VirtualRegister {
    plain_vreg(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index,
        },
    )
}

fn param_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    place: semantic_vocabulary::PlaceId,
    parameter_index: usize,
) -> VirtualRegister {
    plain_vreg(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        },
    )
}

fn inst0(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
) -> SelectedInstruction {
    plain_inst(id, kind, constraint, Default::default())
}

fn plain_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint,
        operands,
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn inst_prov(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        provenance,
        ..plain_inst(id, kind, constraint, operands)
    }
}

fn row_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    row: &register_model::RegisterInstructionConstraint,
) -> SelectedInstruction {
    imp_inst(
        id,
        kind,
        constraint,
        operands,
        row.implicit_uses.as_slice().into(),
        row.implicit_defs.as_slice().into(),
        row.clobbers.as_slice().into(),
    )
}

fn imp_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    implicit_uses: selected_instructions::RegisterUnitList,
    implicit_defs: selected_instructions::RegisterUnitList,
    clobbers: selected_instructions::RegisterUnitList,
) -> SelectedInstruction {
    SelectedInstruction {
        implicit_uses,
        implicit_defs,
        clobbers,
        ..plain_inst(id, kind, constraint, operands)
    }
}

fn sem_succ(
    block: SelectedBlockId,
    source_target: semantic_vocabulary::BlockId,
    psi_edge: Option<semantic_vocabulary::EdgeId>,
) -> selected_instructions::SelectedSuccessor {
    selected_instructions::SelectedSuccessor {
        block,
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        source_target,
        psi_edge,
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    }
}

#[test]
fn licm_hoists_packed_load128_from_shared_borrow_parameter_across_unrelated_stores() {
    use selected_instructions::SelectedBlocks;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::StructuralAccess;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let ao_key = keys.address_offset.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_k = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();

    let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
        legal_param(place, position, ty_id, access)
    };

    let k_ptr = VirtualRegisterId(0);
    let dst_ptr = VirtualRegisterId(1);
    let k80 = VirtualRegisterId(2);
    let v_c1 = VirtualRegisterId(3);
    let v_c2 = VirtualRegisterId(4);
    let v_c1_dup = VirtualRegisterId(5);
    let v_sum = VirtualRegisterId(6);

    let vregs = vec![
        param_vreg(k_ptr, gpr_class, i64_ty(), place_k, 0),
        param_vreg(dst_ptr, gpr_class, i64_ty(), place_dst, 1),
        scratch_vreg(k80, gpr_class, i64_ty(), SelectedInstructionId(10), 1),
        scratch_vreg(
            v_c1,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(11),
            1,
        ),
        scratch_vreg(
            v_c2,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(12),
            1,
        ),
        scratch_vreg(
            v_c1_dup,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(13),
            1,
        ),
        scratch_vreg(
            v_sum,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(14),
            2,
        ),
    ];

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| {
        row_inst(
            SelectedInstructionId(id),
            kind,
            key,
            (ops.iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            row,
        )
    };
    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
        jump_to(id, jump_key, target, src_blk, edge)
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        block_entry_claims: Vec::new(),
        published_service_ceiling: vec![],
    });
    func.blocks = SelectedBlocks::from(vec![
        // Block 0: preheader -> Block 1
        blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
        // Block 1: loop header -> Block 2 (body) or Block 3 (exit)
        blk(
            1,
            2,
            vec![],
            SelectedTerminator::ConditionalBranch {
                instruction: imp_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    br_key,
                    Default::default(),
                    (br_row.implicit_uses.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: succ(2, 3, 2),
                when_zero: succ(3, 4, 3),
            },
        ),
        // Block 2: loop body with SharedBorrow loads + duplicate + unrelated MutableBorrow store
        blk(
            2,
            3,
            vec![
                mk_inst(
                    11,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    load128_row,
                    &[k_ptr, v_c1],
                ),
                mk_inst(
                    10,
                    SelectedInstructionKind::AddressOffset { byte_offset: 80 },
                    ao_key,
                    ao_row,
                    &[k_ptr, k80],
                ),
                mk_inst(
                    12,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[k80, v_c2],
                ),
                mk_inst(
                    13,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    load128_row,
                    &[k_ptr, v_c1_dup],
                ),
                mk_inst(
                    14,
                    SelectedInstructionKind::PackedAddI16x8Reg,
                    add_key,
                    add_row,
                    &[v_c1_dup, v_c2, v_sum],
                ),
                mk_inst(
                    15,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[dst_ptr, v_sum],
                ),
            ],
            mk_jump(16, 1, 2, 4),
        ),
        // Block 3: exit
        blk(3, 4, vec![], ret_unit(17, ret_key, 5)),
    ]);

    let changed = super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
    assert!(changed);

    // Preheader must contain: PackedLoad128(k, 16) [11], AddressOffset(k, 80) [10], PackedLoad128(k80, 0) [12].
    // Duplicate PackedLoad128(k, 16) [13] must be CSE'd away.
    let preheader_ids: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.id).collect();
    assert_eq!(
        preheader_ids,
        vec![
            SelectedInstructionId(11),
            SelectedInstructionId(10),
            SelectedInstructionId(12),
        ]
    );

    // Loop body must have ZERO PackedLoad128 left; only PackedAddI16x8Reg [14] and PackedStore128 [15].
    let body_ids: Vec<_> = func.blocks[2].instructions.iter().map(|i| i.id).collect();
    assert_eq!(
        body_ids,
        vec![SelectedInstructionId(14), SelectedInstructionId(15)]
    );
    // And PackedAddI16x8Reg must now use `v_c1` (CSE'd from `v_c1_dup`).
    assert_eq!(
        func.blocks[2].instructions[0].operands[0].virtual_register,
        v_c1
    );
    assert_eq!(
        func.blocks[2].instructions[0].operands[1].virtual_register,
        v_c2
    );
}

#[test]
fn licm_hoists_packed_load128_from_non_escaping_local_slot_and_refuses_when_written() {
    use selected_instructions::SelectedBlocks;
    use std::collections::HashMap;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let dst_ptr = VirtualRegisterId(0);
    let local_ptr = VirtualRegisterId(1);
    let v_loaded = VirtualRegisterId(2);

    let build_func = |with_aliasing_local_store: bool| {
        let vregs = vec![
            entry_vreg(dst_ptr, gpr_class, i64_ty(), ValueId::new(1).unwrap(), 0),
            scratch_vreg(local_ptr, gpr_class, i64_ty(), SelectedInstructionId(10), 0),
            scratch_vreg(
                v_loaded,
                vec_class,
                super::packed_vector_scalar_type(),
                SelectedInstructionId(11),
                1,
            ),
        ];
        let mut body_insts = vec![
            row_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                fa_key,
                (vec![op_from(fa_row, 0, local_ptr)]).into(),
                fa_row,
            ),
            row_inst(
                SelectedInstructionId(11),
                SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                load128_key,
                (vec![
                    op_from(load128_row, 0, local_ptr),
                    op_from(load128_row, 1, v_loaded),
                ])
                .into(),
                load128_row,
            ),
            row_inst(
                SelectedInstructionId(12),
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                (vec![
                    op_from(store128_row, 0, dst_ptr),
                    op_from(store128_row, 1, v_loaded),
                ])
                .into(),
                store128_row,
            ),
        ];
        if with_aliasing_local_store {
            body_insts.push(row_inst(
                SelectedInstructionId(13),
                SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                store128_key,
                (vec![
                    op_from(store128_row, 0, local_ptr),
                    op_from(store128_row, 1, v_loaded),
                ])
                .into(),
                store128_row,
            ));
        }
        let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
            jump_to(id, jump_key, target, src_blk, edge)
        };
        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            vregs,
            vec![],
            SelectedInstructionId(99),
            ret_key,
        );
        func.blocks = SelectedBlocks::from(vec![
            blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
            blk(
                1,
                2,
                vec![],
                SelectedTerminator::ConditionalBranch {
                    instruction: imp_inst(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        (br_row.implicit_uses.as_slice()).into(),
                        Default::default(),
                        Default::default(),
                    ),
                    when_nonzero: succ(2, 3, 2),
                    when_zero: succ(3, 4, 3),
                },
            ),
            blk(2, 3, body_insts, mk_jump(14, 1, 2, 4)),
            blk(3, 4, vec![], ret_unit(15, ret_key, 5)),
        ]);
        func
    };

    let mut slot_sizes = HashMap::new();
    slot_sizes.insert(slot, 32usize);

    // Part A: read-only local slot -> both FrameAddress [10] and PackedLoad128 [11] hoist.
    let mut func_clean = build_func(false);
    super::licm::hoist_loop_invariants(
        &mut func_clean,
        &env,
        vec_class,
        |s| slot_sizes.get(&s).copied().unwrap_or(0),
        |_| false,
    );
    let preheader_clean: Vec<_> = func_clean.blocks[0]
        .instructions
        .iter()
        .map(|i| i.id)
        .collect();
    assert_eq!(
        preheader_clean,
        vec![SelectedInstructionId(10), SelectedInstructionId(11)]
    );

    // Part B: aliasing store to local slot inside loop -> FrameAddress [10] hoists, PackedLoad128 [11] stays.
    let mut func_written = build_func(true);
    super::licm::hoist_loop_invariants(
        &mut func_written,
        &env,
        vec_class,
        |s| slot_sizes.get(&s).copied().unwrap_or(0),
        |_| false,
    );
    let preheader_written: Vec<_> = func_written.blocks[0]
        .instructions
        .iter()
        .map(|i| i.id)
        .collect();
    assert_eq!(preheader_written, vec![SelectedInstructionId(10)]);
    assert!(
        func_written.blocks[2]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(11)),
        "PackedLoad128 must not be hoisted when the local slot is written in the loop"
    );
}

#[test]
fn licm_limits_packed_loads_by_access_calls_and_shared_vector_pressure() {
    use selected_instructions::SelectedBlocks;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::{LegalizedCallUnitParameter, LegalizedStructuralContract};
    use terminal_psi::StructuralAccess;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let call_key = keys.call_unit[0];
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_k = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
        legal_param(place, position, ty_id, access)
    };
    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
        jump_to(id, jump_key, target, src_blk, edge)
    };
    let wrap_loop = |vregs: Vec<VirtualRegister>,
                     params: Vec<LegalizedCallUnitParameter>,
                     body_insts: Vec<SelectedInstruction>| {
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: params,
            structural_places: vec![],
            entry_claims: vec![],
            block_entry_claims: Vec::new(),
            published_service_ceiling: vec![],
        });
        func.blocks = SelectedBlocks::from(vec![
            blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
            blk(
                1,
                2,
                vec![],
                SelectedTerminator::ConditionalBranch {
                    instruction: imp_inst(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        (br_row.implicit_uses.as_slice()).into(),
                        Default::default(),
                        Default::default(),
                    ),
                    when_nonzero: succ(2, 3, 2),
                    when_zero: succ(3, 4, 3),
                },
            ),
            blk(2, 3, body_insts, mk_jump(90, 1, 2, 4)),
            blk(3, 4, vec![], ret_unit(91, ret_key, 5)),
        ]);
        func
    };

    // Part A: MutableBorrow parameter + store in loop -> must NOT hoist.
    let k_ptr = VirtualRegisterId(0);
    let dst_ptr = VirtualRegisterId(1);
    let v_load = VirtualRegisterId(2);
    let base_vregs = vec![
        param_vreg(k_ptr, gpr_class, i64_ty(), place_k, 0),
        param_vreg(dst_ptr, gpr_class, i64_ty(), place_dst, 1),
        scratch_vreg(
            v_load,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(10),
            1,
        ),
    ];
    let mut func_mut = wrap_loop(
        base_vregs.clone(),
        vec![
            mk_param(place_k, 0, StructuralAccess::MutableBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        vec![
            row_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                (vec![
                    op_from(load128_row, 0, k_ptr),
                    op_from(load128_row, 1, v_load),
                ])
                .into(),
                load128_row,
            ),
            row_inst(
                SelectedInstructionId(11),
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                (vec![
                    op_from(store128_row, 0, dst_ptr),
                    op_from(store128_row, 1, v_load),
                ])
                .into(),
                store128_row,
            ),
        ],
    );
    super::licm::hoist_loop_invariants(&mut func_mut, &env, vec_class, |_| 0, |_| false);
    assert!(
        func_mut.blocks[0].instructions.is_empty(),
        "MutableBorrow PackedLoad128 must not be hoisted across loop stores"
    );

    // The outer body is the inner preheader. The two reads straddle a
    // block boundary and a store. Only shared input may reuse the first read.
    use SelectedInstructionKind as Kind;
    use target::{
        X86FeatureSet,
        X86TargetFeature::{Avx2, Avx512bw, Avx512f, Sse2},
    };
    use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};
    let wide = keys.packed_load_256.unwrap();
    let zmm = keys.packed_load_512.unwrap();
    let broadcast64 = Kind::PackedBroadcastLoad64To256 { byte_offset: 0 };
    let broadcast128 = Kind::PackedBroadcastLoad128To256 { byte_offset: 0 };
    let broadcast_word = Kind::PackedBroadcastGpr512 { lane_bytes: 2 };
    for (kind, key, feature, access, expected) in [
        (broadcast64, wide, Avx2, SharedBorrow, 1),
        (broadcast64, wide, Sse2, SharedBorrow, 0),
        (broadcast128, wide, Avx2, SharedBorrow, 1),
        (broadcast128, wide, Avx2, MutableBorrow, 0),
        (
            Kind::PackedLoad256 { byte_offset: 0 },
            wide,
            Avx2,
            SharedBorrow,
            1,
        ),
        (
            Kind::PackedLoad512 { byte_offset: 0 },
            zmm,
            Avx512f,
            SharedBorrow,
            1,
        ),
        (
            Kind::PackedBroadcastGpr512 { lane_bytes: 4 },
            zmm,
            Avx512f,
            SharedBorrow,
            2,
        ),
        (broadcast_word, zmm, Avx512f, SharedBorrow, 0),
        (broadcast_word, zmm, Avx512bw, SharedBorrow, 2),
    ] {
        let mut registers = base_vregs[..2].to_vec();
        let build = |id, kind, constraint, base, value| {
            selected_instruction_analyses::rewriting::instruction(
                SelectedInstructionId(id),
                kind,
                env.constraint(constraint).unwrap(),
                &[base, value],
            )
        };
        let address = VirtualRegisterId(2);
        registers.push(make_vreg(address, gpr_class, SelectedInstructionId(20), 1));
        let offset = build(
            20,
            Kind::AddressOffset { byte_offset: 16 },
            keys.address_offset.unwrap(),
            k_ptr,
            address,
        );
        let mut function = wrap_loop(
            vec![],
            vec![
                mk_param(place_k, 0, access),
                mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
            ],
            vec![],
        );
        let mut inner = function.blocks[1].clone();
        inner.id = SelectedBlockId(4);
        inner.origin = SelectedBlockOrigin::Source(BlockId::new(5).unwrap());
        let SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } = &mut inner.terminator
        else {
            unreachable!()
        };
        instruction.id = SelectedInstructionId(21);
        when_nonzero.block = SelectedBlockId(5);
        when_nonzero.source_target = BlockId::new(6).unwrap();
        when_nonzero.psi_edge = Some(EdgeId::new(7).unwrap());
        when_zero.block = SelectedBlockId(1);
        when_zero.source_target = BlockId::new(2).unwrap();
        when_zero.psi_edge = Some(EdgeId::new(8).unwrap());
        function.blocks[2].terminator = mk_jump(90, 4, 5, 4);
        inner.instructions.push(offset);
        function.blocks.push(inner);
        function
            .blocks
            .push(blk(5, 6, vec![], mk_jump(92, 4, 5, 9)));
        for index in 0..2 {
            let value = VirtualRegisterId(3 + index);
            let id = 22 + 2 * index;
            let class = env.constraint(key).unwrap().operands[1].class;
            registers.push(VirtualRegister {
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, if key == wide { 256 } else { 512 })
                        .unwrap(),
                ),
                ..make_vreg(value, class, SelectedInstructionId(id), 1)
            });
            let block = &mut function.blocks[4 + index as usize];
            block
                .instructions
                .push(build(id, kind, key, address, value));
            let (store, store_key) = if key == wide {
                (
                    Kind::PackedStore256 {
                        byte_offset: 32 * index,
                    },
                    keys.packed_store_256.unwrap(),
                )
            } else {
                (
                    Kind::PackedStore512 {
                        byte_offset: 64 * index,
                    },
                    keys.packed_store_512.unwrap(),
                )
            };
            block.instructions.push(build(
                id + 1,
                store,
                store_key,
                if access == StructuralAccess::MutableBorrow {
                    k_ptr
                } else {
                    dst_ptr
                },
                value,
            ));
        }
        function.virtual_registers = registers;
        let policies = target::TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::from_feature(feature).with_implied(),
            disabled: X86FeatureSet::EMPTY,
        };
        super::licm::hoist_invariants_for_machine(
            &FunctionMachineContext::from_policies(
                &function,
                &env,
                calling_conventions::CallingPolicy::native_for_target(env.target()),
                policies,
                target::X86FeatureSet::EMPTY,
            ),
            &mut function,
            &env,
            vec_class,
            |_| 0,
            |_| false,
            super::licm::LicmHoistOptions::default(),
        );
        let preheader = &function.blocks[0].instructions;
        assert_eq!(
            preheader.first().map(|inst| inst.id),
            Some(SelectedInstructionId(20))
        );
        assert_eq!(
            preheader.iter().filter(|inst| inst.kind == kind).count(),
            expected,
            "{kind:?} {access:?} {feature:?}"
        );
        assert!(function.blocks[2].instructions.is_empty());
        for index in 0..2 {
            let body = &function.blocks[4 + index].instructions;
            assert_eq!(body.len(), if expected == 0 { 2 } else { 1 });
            let source = body.last().unwrap().operands[1].virtual_register;
            assert_eq!(
                source,
                VirtualRegisterId(if expected == 1 { 3 } else { 3 + index as u32 })
            );
        }
    }

    // Two identical ZMM loads share one preheader definition only when
    // AVX-512F is already established there and the source cannot alias writes.
    for (access, guaranteed, expected) in [
        (StructuralAccess::SharedBorrow, true, 1),
        (StructuralAccess::SharedBorrow, false, 0),
        (StructuralAccess::MutableBorrow, true, 0),
    ] {
        let mut registers = base_vregs[..2].to_vec();
        let mut instructions = Vec::new();
        let load_key = keys.packed_load_512.unwrap();
        let store_key = keys.packed_store_512.unwrap();
        for index in 0..2 {
            let value = VirtualRegisterId(2 + index);
            let load_id = SelectedInstructionId(10 + index * 2);
            let class = env.constraint(load_key).unwrap().operands[1].class;
            registers.push(VirtualRegister {
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 512).unwrap(),
                ),
                ..make_vreg(value, class, load_id, 1)
            });
            for (id, kind, constraint, base) in [
                (
                    load_id,
                    SelectedInstructionKind::PackedLoad512 { byte_offset: 4 },
                    load_key,
                    k_ptr,
                ),
                (
                    SelectedInstructionId(load_id.0 + 1),
                    SelectedInstructionKind::PackedStore512 {
                        byte_offset: 64 * index,
                    },
                    store_key,
                    dst_ptr,
                ),
            ] {
                let row = env.constraint(constraint).unwrap();
                instructions.push(row_inst(
                    id,
                    kind,
                    constraint,
                    (vec![op_from(row, 0, base), op_from(row, 1, value)]).into(),
                    row,
                ));
            }
        }
        let mut function = wrap_loop(
            registers,
            vec![
                mk_param(place_k, 0, access),
                mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
            ],
            instructions,
        );
        let policies = target::TargetCpuFeaturePolicies::X86_64 {
            guaranteed: if guaranteed {
                target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx512f)
                    .with_implied()
            } else {
                target::X86FeatureSet::EMPTY
            },
            disabled: target::X86FeatureSet::EMPTY,
        };
        super::licm::hoist_invariants_for_machine(
            &FunctionMachineContext::from_policies(
                &function,
                &env,
                calling_conventions::CallingPolicy::native_for_target(env.target()),
                policies,
                target::X86FeatureSet::EMPTY,
            ),
            &mut function,
            &env,
            vec_class,
            |_| 0,
            |_| false,
            super::licm::LicmHoistOptions::default(),
        );
        assert_eq!(function.blocks[0].instructions.len(), expected);
        let body = &function.blocks[2].instructions;
        if expected == 1 {
            let load = &function.blocks[0].instructions[0];
            assert_eq!(
                load.kind,
                SelectedInstructionKind::PackedLoad512 { byte_offset: 4 }
            );
            assert_eq!(body.len(), 2);
            assert!(body.iter().all(|store| store.constraint == store_key
                && store.operands[1].virtual_register == load.operands[1].virtual_register));
        } else {
            assert_eq!(body.len(), 4);
        }
    }

    // The same byte offset can name both a 16-byte and a 32-byte load.
    // Keep both widths distinct. The same registers back XMM and YMM, so
    // six live values of each width leave no room after the four-register reserve.
    for (access, live_pairs, expected) in [
        (StructuralAccess::SharedBorrow, 0u32, 2),
        (StructuralAccess::MutableBorrow, 0, 0),
        (StructuralAccess::SharedBorrow, 6, 0),
    ] {
        let mut registers = base_vregs[..2].to_vec();
        let mut loads = Vec::new();
        let mut stores = Vec::new();
        for pair in 0..=live_pairs {
            let source = if pair < live_pairs { dst_ptr } else { k_ptr };
            let byte_offset = 32 * pair;
            for (load, load_key, store, store_key, scalar_type) in [
                (
                    SelectedInstructionKind::PackedLoad128 { byte_offset },
                    load128_key,
                    SelectedInstructionKind::PackedStore128 { byte_offset },
                    store128_key,
                    super::packed_vector_scalar_type(),
                ),
                (
                    SelectedInstructionKind::PackedLoad256 { byte_offset },
                    keys.packed_load_256.unwrap(),
                    SelectedInstructionKind::PackedStore256 { byte_offset },
                    keys.packed_store_256.unwrap(),
                    ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 256).expect("u256"),
                    ),
                ),
            ] {
                let value = VirtualRegisterId(registers.len() as u32);
                let load_id = SelectedInstructionId(10 + value.0);
                let class = env.constraint(load_key).unwrap().operands[1].class;
                registers.push(VirtualRegister {
                    scalar_type,
                    ..make_vreg(value, class, load_id, 1)
                });
                let transfer = |id, kind, constraint, base| {
                    let row = env.constraint(constraint).unwrap();
                    row_inst(
                        id,
                        kind,
                        constraint,
                        (vec![op_from(row, 0, base), op_from(row, 1, value)]).into(),
                        row,
                    )
                };
                loads.push(transfer(load_id, load, load_key, source));
                stores.push(transfer(
                    SelectedInstructionId(40 + value.0),
                    store,
                    store_key,
                    dst_ptr,
                ));
            }
        }
        loads.extend(stores);
        let mut mixed = wrap_loop(
            registers,
            vec![
                mk_param(place_k, 0, access),
                mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
            ],
            loads,
        );
        if live_pairs == 6 {
            let foundation = target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx512f)
                .with_implied();
            for (guaranteed, hoisted) in [
                (foundation, 0),
                (foundation.with(target::X86TargetFeature::Avx512vl), 2),
            ] {
                let mut guarded = mixed.clone();
                let policies = target::TargetCpuFeaturePolicies::X86_64 {
                    guaranteed,
                    disabled: target::X86FeatureSet::EMPTY,
                };
                super::licm::hoist_invariants_for_machine(
                    &FunctionMachineContext::from_policies(
                        &guarded,
                        &env,
                        calling_conventions::CallingPolicy::native_for_target(env.target()),
                        policies,
                        target::X86FeatureSet::EMPTY,
                    ),
                    &mut guarded,
                    &env,
                    vec_class,
                    |_| 0,
                    |_| false,
                    super::licm::LicmHoistOptions::default(),
                );
                assert_eq!(guarded.blocks[0].instructions.len(), hoisted);
            }
        }
        super::licm::hoist_loop_invariants(&mut mixed, &env, vec_class, |_| 0, |_| false);
        let preheader = &mixed.blocks[0].instructions;
        assert_eq!(
            preheader.len(),
            expected,
            "{access:?}, {live_pairs} live pairs"
        );
        if expected > 0 {
            assert_eq!(preheader[0].constraint, load128_key);
            assert_eq!(preheader[1].constraint, keys.packed_load_256.unwrap());
        }
    }

    // Part B: SharedBorrow parameter, but loop contains CallUnit -> must NOT hoist.
    let mut func_call = wrap_loop(
        base_vregs,
        vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        vec![
            row_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                (vec![
                    op_from(load128_row, 0, k_ptr),
                    op_from(load128_row, 1, v_load),
                ])
                .into(),
                load128_row,
            ),
            row_inst(
                SelectedInstructionId(11),
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                call_key,
                Default::default(),
                call_row,
            ),
        ],
    );
    super::licm::hoist_loop_invariants(&mut func_call, &env, vec_class, |_| 0, |_| false);
    assert!(
        func_call.blocks[0].instructions.is_empty(),
        "PackedLoad128 must not be hoisted out of a loop containing a call"
    );

    // Part C: Register-pressure cap on x86-64 (16 XMM regs):
    // 10 live working vectors from `dst_ptr` + 5 distinct SharedBorrow loads from `k_ptr`.
    // Reserve = 4 -> headroom <= 16 - 4 - 10 = 2, so at most 2 distinct loads hoist.
    let mut vregs_cap = vec![
        param_vreg(k_ptr, gpr_class, i64_ty(), place_k, 0),
        param_vreg(dst_ptr, gpr_class, i64_ty(), place_dst, 1),
    ];
    let mut body_cap = Vec::new();
    let mut next_v = 2u32;
    let mut next_i = 10u32;

    // 10 working vectors loaded from MutableBorrow `dst_ptr` (cannot hoist) all live at once.
    let mut work_vecs = Vec::new();
    for idx in 0..10u32 {
        let v = VirtualRegisterId(next_v);
        next_v += 1;
        let id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(scratch_vreg(
            v,
            vec_class,
            super::packed_vector_scalar_type(),
            id,
            1,
        ));
        body_cap.push(row_inst(
            id,
            SelectedInstructionKind::PackedLoad128 {
                byte_offset: idx * 16,
            },
            load128_key,
            (vec![op_from(load128_row, 0, dst_ptr), op_from(load128_row, 1, v)]).into(),
            load128_row,
        ));
        work_vecs.push(v);
    }

    // 5 distinct SharedBorrow loads from `k_ptr`, each consumed immediately with one working vector.
    for idx in 0..5u32 {
        let v_c = VirtualRegisterId(next_v);
        next_v += 1;
        let load_id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(scratch_vreg(
            v_c,
            vec_class,
            super::packed_vector_scalar_type(),
            load_id,
            1,
        ));
        body_cap.push(row_inst(
            load_id,
            SelectedInstructionKind::PackedLoad128 {
                byte_offset: idx * 16,
            },
            load128_key,
            (vec![op_from(load128_row, 0, k_ptr), op_from(load128_row, 1, v_c)]).into(),
            load128_row,
        ));

        let v_sum = VirtualRegisterId(next_v);
        next_v += 1;
        let add_id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(scratch_vreg(
            v_sum,
            vec_class,
            super::packed_vector_scalar_type(),
            add_id,
            2,
        ));
        body_cap.push(row_inst(
            add_id,
            SelectedInstructionKind::PackedAddI16x8Reg,
            add_key,
            (vec![
                op_from(add_row, 0, work_vecs[idx as usize]),
                op_from(add_row, 1, v_c),
                op_from(add_row, 2, v_sum),
            ])
            .into(),
            add_row,
        ));
        let st_id = SelectedInstructionId(next_i);
        next_i += 1;
        body_cap.push(row_inst(
            st_id,
            SelectedInstructionKind::PackedStore128 {
                byte_offset: idx * 16,
            },
            store128_key,
            (vec![
                op_from(store128_row, 0, dst_ptr),
                op_from(store128_row, 1, v_sum),
            ])
            .into(),
            store128_row,
        ));
    }
    // Keep the remaining 5 working vectors live past all 5 constant loads so peak_live >= 10.
    for (idx, &wv) in work_vecs.iter().enumerate().skip(5) {
        let st_id = SelectedInstructionId(next_i);
        next_i += 1;
        body_cap.push(row_inst(
            st_id,
            SelectedInstructionKind::PackedStore128 {
                byte_offset: (idx as u32) * 16,
            },
            store128_key,
            (vec![
                op_from(store128_row, 0, dst_ptr),
                op_from(store128_row, 1, wv),
            ])
            .into(),
            store128_row,
        ));
    }

    let mut func_cap = wrap_loop(
        vregs_cap,
        vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        body_cap,
    );
    super::licm::hoist_loop_invariants(&mut func_cap, &env, vec_class, |_| 0, |_| false);
    let hoisted_count = func_cap.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
        .count();
    assert!(
        (1..=2).contains(&hoisted_count),
        "expected pressure cap to hoist 1..=2 loads on x86-64 (16 XMM regs), got {hoisted_count}"
    );
}

#[test]
fn licm_hoists_slice_descriptor_base_pointers_and_dce_eliminates_dead_length_loads() {
    use selected_instructions::{
        SelectedBlocks, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let copy_key = keys.copy_i64;
    let bva_key = keys.add_i64;
    let sub_key = keys.subtract_i64;
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let load64_row = env.constraint(load64_key).unwrap();
    let copy_row = env.constraint(copy_key).unwrap();
    let bva_row = env.constraint(bva_key).unwrap();
    let sub_row = env.constraint(sub_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load64_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_src = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_src = StructuralTypeId::new(1).unwrap();
    let ty_dst = StructuralTypeId::new(2).unwrap();

    let mk_param = |place: PlaceId,
                    position: u32,
                    structural_type: StructuralTypeId,
                    access: StructuralAccess| {
        legal_param(place, position, structural_type, access)
    };

    let src_v = VirtualRegisterId(0);
    let dst_v = VirtualRegisterId(1);
    let idx_v = VirtualRegisterId(2);
    let src_copy = VirtualRegisterId(3);
    let src_ptr1 = VirtualRegisterId(4);
    let src_ptr2 = VirtualRegisterId(5);
    let src_addr1 = VirtualRegisterId(6);
    let src_addr2 = VirtualRegisterId(7);
    let vec1 = VirtualRegisterId(8);
    let vec2 = VirtualRegisterId(9);
    let dst_ptr1 = VirtualRegisterId(10);
    let dst_len1 = VirtualRegisterId(11);
    let dead_sub = VirtualRegisterId(12);
    let dst_addr1 = VirtualRegisterId(13);
    let dst_ptr2 = VirtualRegisterId(14);
    let dst_len2 = VirtualRegisterId(15);
    let dst_addr2 = VirtualRegisterId(16);

    let vregs = vec![
        param_vreg(src_v, gpr_class, u64_type(), place_src, 0),
        param_vreg(dst_v, gpr_class, u64_type(), place_dst, 1),
        entry_vreg(idx_v, gpr_class, u64_type(), ValueId::new(1).unwrap(), 2),
        scratch_vreg(
            src_copy,
            gpr_class,
            u64_type(),
            SelectedInstructionId(10),
            1,
        ),
        scratch_vreg(
            src_ptr1,
            gpr_class,
            u64_type(),
            SelectedInstructionId(11),
            1,
        ),
        scratch_vreg(
            src_ptr2,
            gpr_class,
            u64_type(),
            SelectedInstructionId(12),
            1,
        ),
        scratch_vreg(
            src_addr1,
            gpr_class,
            u64_type(),
            SelectedInstructionId(13),
            2,
        ),
        scratch_vreg(
            src_addr2,
            gpr_class,
            u64_type(),
            SelectedInstructionId(14),
            2,
        ),
        scratch_vreg(
            vec1,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(15),
            1,
        ),
        scratch_vreg(
            vec2,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(16),
            1,
        ),
        scratch_vreg(
            dst_ptr1,
            gpr_class,
            u64_type(),
            SelectedInstructionId(17),
            1,
        ),
        scratch_vreg(
            dst_len1,
            gpr_class,
            u64_type(),
            SelectedInstructionId(18),
            1,
        ),
        scratch_vreg(
            dead_sub,
            gpr_class,
            u64_type(),
            SelectedInstructionId(19),
            2,
        ),
        scratch_vreg(
            dst_addr1,
            gpr_class,
            u64_type(),
            SelectedInstructionId(20),
            2,
        ),
        scratch_vreg(
            dst_ptr2,
            gpr_class,
            u64_type(),
            SelectedInstructionId(22),
            1,
        ),
        scratch_vreg(
            dst_len2,
            gpr_class,
            u64_type(),
            SelectedInstructionId(23),
            1,
        ),
        scratch_vreg(
            dst_addr2,
            gpr_class,
            u64_type(),
            SelectedInstructionId(24),
            2,
        ),
    ];

    let body_insts = vec![
        row_inst(
            SelectedInstructionId(10),
            SelectedInstructionKind::CopyI64,
            copy_key,
            (vec![op_from(copy_row, 0, src_v), op_from(copy_row, 1, src_copy)]).into(),
            copy_row,
        ),
        row_inst(
            SelectedInstructionId(11),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, src_copy),
                op_from(load64_row, 1, src_ptr1),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(12),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, src_copy),
                op_from(load64_row, 1, src_ptr2),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(13),
            SelectedInstructionKind::ByteViewAddress,
            bva_key,
            (vec![
                op_from(bva_row, 0, src_ptr1),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, src_addr1),
            ])
            .into(),
            bva_row,
        ),
        row_inst(
            SelectedInstructionId(14),
            SelectedInstructionKind::ByteViewAddress,
            bva_key,
            (vec![
                op_from(bva_row, 0, src_ptr2),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, src_addr2),
            ])
            .into(),
            bva_row,
        ),
        row_inst(
            SelectedInstructionId(15),
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            (vec![
                op_from(load128_row, 0, src_addr1),
                op_from(load128_row, 1, vec1),
            ])
            .into(),
            load128_row,
        ),
        row_inst(
            SelectedInstructionId(16),
            SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            load128_key,
            (vec![
                op_from(load128_row, 0, src_addr2),
                op_from(load128_row, 1, vec2),
            ])
            .into(),
            load128_row,
        ),
        row_inst(
            SelectedInstructionId(17),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_ptr1),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(18),
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64_key,
            (vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_len1),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(19),
            SelectedInstructionKind::WrappingSubtractI64,
            sub_key,
            (vec![
                op_from(sub_row, 0, dst_len1),
                op_from(sub_row, 1, idx_v),
                op_from(sub_row, 2, dead_sub),
            ])
            .into(),
            sub_row,
        ),
        row_inst(
            SelectedInstructionId(20),
            SelectedInstructionKind::ByteViewAddress,
            bva_key,
            (vec![
                op_from(bva_row, 0, dst_ptr1),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, dst_addr1),
            ])
            .into(),
            bva_row,
        ),
        row_inst(
            SelectedInstructionId(21),
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            (vec![
                op_from(store128_row, 0, dst_addr1),
                op_from(store128_row, 1, vec1),
            ])
            .into(),
            store128_row,
        ),
        row_inst(
            SelectedInstructionId(22),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_ptr2),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(23),
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64_key,
            (vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_len2),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(24),
            SelectedInstructionKind::ByteViewAddress,
            bva_key,
            (vec![
                op_from(bva_row, 0, dst_ptr2),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, dst_addr2),
            ])
            .into(),
            bva_row,
        ),
        row_inst(
            SelectedInstructionId(25),
            SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            store128_key,
            (vec![
                op_from(store128_row, 0, dst_addr2),
                op_from(store128_row, 1, vec2),
            ])
            .into(),
            store128_row,
        ),
    ];

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
        jump_to(id, jump_key, target, src_blk, edge)
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: ty_src,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: ty_dst,
                identity: TerminalIdentityIndex(2),
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
            },
        ]
        .into(),
        parameters: vec![
            mk_param(place_src, 0, ty_src, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, ty_dst, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        block_entry_claims: Vec::new(),
        published_service_ceiling: vec![],
    });
    Arc::make_mut(&mut func.contracts).memory_accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(11),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_src,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(17),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(21),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 0,
            byte_count: 16,
            role: SelectedMemoryAccessRole::WriteBacking,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(25),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 16,
            byte_count: 16,
            role: SelectedMemoryAccessRole::WriteBacking,
        },
    ];
    func.blocks = SelectedBlocks::from(vec![
        blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
        blk(
            1,
            2,
            vec![],
            SelectedTerminator::ConditionalBranch {
                instruction: imp_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    br_key,
                    Default::default(),
                    (br_row.implicit_uses.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: succ(2, 3, 2),
                when_zero: succ(3, 4, 3),
            },
        ),
        blk(2, 3, body_insts, mk_jump(90, 1, 2, 4)),
        blk(3, 4, vec![], ret_unit(91, ret_key, 5)),
    ]);

    let empty_slots = super::SlotMap::new();
    let empty_non_escaping = super::FlatSet::new();
    let empty_edge_reads = super::FlatMap::new();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        |_| false,
        |_| false,
    );
    let hoisted = super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |_| false,
    );
    assert!(
        hoisted,
        "expected src.ptr and dst.ptr to hoist to preheader"
    );
    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        |_| false,
        |_| false,
    );

    let preheader_load64s = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    let loop_load64s = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    let any_len_load = func.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 8 }))
    });
    let any_dead_sub = func.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::WrappingSubtractI64))
    });
    let preheader_bvas = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::ByteViewAddress))
        .count();
    let loop_bvas = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::ByteViewAddress))
        .count();

    assert_eq!(
        preheader_load64s, 2,
        "expected exactly 2 hoisted Load64(0) in preheader (src.ptr + dst.ptr)"
    );
    assert_eq!(loop_load64s, 0, "expected 0 Load64 remaining in loop body");
    assert!(!any_len_load, "expected dead .len Load64(8) to be deleted");
    assert!(
        !any_dead_sub,
        "expected dead sub consuming .len to be deleted"
    );
    assert_eq!(
        preheader_bvas, 2,
        "expected invariant ByteViewAddress pairs to hoist to preheader and CSE to 1 each"
    );
    assert_eq!(
        loop_bvas, 0,
        "expected 0 invariant ByteViewAddress remaining in loop body"
    );
}

#[test]
fn licm_and_dce_refuse_mutable_non_view_and_written_descriptor_load64() {
    use selected_instructions::{
        SelectedBlocks, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load64_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;

    let place_mut = PlaceId::new(1).unwrap();
    let place_view = PlaceId::new(2).unwrap();
    let ty_non_view = StructuralTypeId::new(1).unwrap();
    let ty_view = StructuralTypeId::new(2).unwrap();

    let mk_param = |place: PlaceId,
                    position: u32,
                    structural_type: StructuralTypeId,
                    access: StructuralAccess| {
        legal_param(place, position, structural_type, access)
    };

    let mut_ptr = VirtualRegisterId(0);
    let view_ptr = VirtualRegisterId(1);
    let val_a = VirtualRegisterId(2);
    let val_b = VirtualRegisterId(3);

    let vregs = vec![
        param_vreg(mut_ptr, gpr_class, u64_type(), place_mut, 0),
        param_vreg(view_ptr, gpr_class, u64_type(), place_view, 1),
        scratch_vreg(val_a, gpr_class, u64_type(), SelectedInstructionId(10), 1),
        scratch_vreg(val_b, gpr_class, u64_type(), SelectedInstructionId(11), 1),
    ];

    // Both Load64s must stay inside the loop:
    // - `mut_ptr` is a non-view MutableBorrow whose backing memory can be mutated.
    // - `view_ptr` is a view descriptor whose own place has a `WritePlace` inside the loop.
    let body_insts = vec![
        row_inst(
            SelectedInstructionId(10),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, mut_ptr),
                op_from(load64_row, 1, val_a),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(11),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            (vec![
                op_from(load64_row, 0, view_ptr),
                op_from(load64_row, 1, val_b),
            ])
            .into(),
            load64_row,
        ),
        row_inst(
            SelectedInstructionId(12),
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            (vec![
                op_from(store_row, 0, view_ptr),
                op_from(store_row, 1, val_b),
            ])
            .into(),
            store_row,
        ),
    ];

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
        jump_to(id, jump_key, target, src_blk, edge)
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: vec![StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: ty_view,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        }]
        .into(),
        parameters: vec![
            mk_param(place_mut, 0, ty_non_view, StructuralAccess::MutableBorrow),
            mk_param(place_view, 1, ty_view, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        block_entry_claims: Vec::new(),
        published_service_ceiling: vec![],
    });
    Arc::make_mut(&mut func.contracts).memory_accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(12),
        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
        place: place_view,
        byte_offset: 0,
        byte_count: 8,
        role: SelectedMemoryAccessRole::WritePlace,
    }];
    func.blocks = SelectedBlocks::from(vec![
        blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
        blk(
            1,
            2,
            vec![],
            SelectedTerminator::ConditionalBranch {
                instruction: imp_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    br_key,
                    Default::default(),
                    (br_row.implicit_uses.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: succ(2, 3, 2),
                when_zero: succ(3, 4, 3),
            },
        ),
        blk(2, 3, body_insts, mk_jump(90, 1, 2, 4)),
        blk(3, 4, vec![], ret_unit(91, ret_key, 5)),
    ]);

    let empty_slots = super::SlotMap::new();
    let empty_non_escaping = super::FlatSet::new();
    let empty_edge_reads = super::FlatMap::new();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        |_| false,
        |_| false,
    );
    let hoisted = super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |_| false,
    );
    assert!(
        !hoisted,
        "must not hoist Load64 from non-view MutableBorrow or written view descriptor"
    );
    let loop_load64s = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        loop_load64s, 2,
        "both non-view MutableBorrow and written descriptor Load64 must stay in loop body"
    );
}

#[test]
fn licm_hoists_rodata_byte_literal_image_address_and_packed_load128_across_stores() {
    use selected_instructions::{SelectedBlocks, SelectedImageAddressReference};
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let img_key = keys.byte_literal_image_address.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let add_key = keys.packed_add_i16x8_reg.unwrap();
        let ao_key = keys.address_offset.unwrap();
        let jump_key = keys.jump;
        let br_key = keys.conditional_branch;
        let ret_key = keys.return_unit;

        let img_row = env.constraint(img_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let ao_row = env.constraint(ao_key).unwrap();
        let br_row = env.constraint(br_key).unwrap();

        let gpr_class = load128_row.operands[0].class;
        let vec_class = load128_row.operands[1].class;

        let dst_ptr = VirtualRegisterId(0);
        let ro_base = VirtualRegisterId(1);
        let ro_off = VirtualRegisterId(2);
        let v_c0 = VirtualRegisterId(3);
        let v_c1 = VirtualRegisterId(4);
        let v_sum = VirtualRegisterId(5);

        let vregs = vec![
            entry_vreg(dst_ptr, gpr_class, i64_ty(), ValueId::new(1).unwrap(), 0),
            scratch_vreg(ro_base, gpr_class, i64_ty(), SelectedInstructionId(10), 0),
            scratch_vreg(ro_off, gpr_class, i64_ty(), SelectedInstructionId(11), 1),
            scratch_vreg(
                v_c0,
                vec_class,
                super::packed_vector_scalar_type(),
                SelectedInstructionId(12),
                1,
            ),
            scratch_vreg(
                v_c1,
                vec_class,
                super::packed_vector_scalar_type(),
                SelectedInstructionId(13),
                1,
            ),
            scratch_vreg(
                v_sum,
                vec_class,
                super::packed_vector_scalar_type(),
                SelectedInstructionId(14),
                2,
            ),
        ];

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| {
            row_inst(
                SelectedInstructionId(id),
                kind,
                key,
                (ops.iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect::<Vec<_>>())
                .into(),
                row,
            )
        };
        let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
            jump_to(id, jump_key, target, src_blk, edge)
        };

        let body_insts = vec![
            mk_inst(
                10,
                SelectedInstructionKind::ImageAddress {
                    reference: SelectedImageAddressReference::ByteLiteral {
                        operation: OperationId::new(1).unwrap(),
                        place: PlaceId::new(1).unwrap(),
                    },
                },
                img_key,
                img_row,
                &[ro_base],
            ),
            mk_inst(
                11,
                SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                ao_key,
                ao_row,
                &[ro_base, ro_off],
            ),
            mk_inst(
                12,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[ro_base, v_c0],
            ),
            mk_inst(
                13,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[ro_off, v_c1],
            ),
            mk_inst(
                14,
                SelectedInstructionKind::PackedAddI16x8Reg,
                add_key,
                add_row,
                &[v_c0, v_c1, v_sum],
            ),
            mk_inst(
                15,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[dst_ptr, v_sum],
            ),
        ];

        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.blocks = SelectedBlocks::from(vec![
            blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
            blk(
                1,
                2,
                vec![],
                SelectedTerminator::ConditionalBranch {
                    instruction: imp_inst(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        (br_row.implicit_uses.as_slice()).into(),
                        Default::default(),
                        Default::default(),
                    ),
                    when_nonzero: succ(2, 3, 2),
                    when_zero: succ(3, 4, 3),
                },
            ),
            blk(2, 3, body_insts, mk_jump(90, 1, 2, 4)),
            blk(3, 4, vec![], ret_unit(91, ret_key, 5)),
        ]);

        let hoisted =
            super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
        assert!(
            hoisted,
            "expected .rodata ImageAddress + PackedLoad128 to be hoisted"
        );
        let loop_rodata_loads = func.blocks[2]
            .instructions
            .iter()
            .filter(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::ImageAddress { .. }
                        | SelectedInstructionKind::PackedLoad128 { .. }
                )
            })
            .count();
        assert_eq!(
            loop_rodata_loads, 0,
            "all .rodata ImageAddress and PackedLoad128 instructions must be hoisted out of the loop"
        );
        let preheader_loads = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
            .count();
        assert_eq!(
            preheader_loads, 2,
            "both .rodata PackedLoad128 instructions must land in the preheader"
        );
    }
}

#[test]
fn licm_hoists_pure_integer_alu_on_arm64_and_x64() {
    use selected_instructions::{SelectedBlocks, SelectedInstructionProvenanceData};
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let vec_class = env
            .constraint(keys.packed_add_i16x8_reg.unwrap())
            .unwrap()
            .operands[2]
            .class;
        let add_row = env.constraint(keys.add_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let shl_imm_key = keys.extend_integer_word;
        let shl_imm_row = env.constraint(shl_imm_key).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let gpr_class = add_row.operands[0].class;
        let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            plain_op(
                row.operands[idx].operand,
                vreg,
                row.operands[idx].access,
                row.operands[idx].class,
            )
        };

        // Entry-live invariant inputs: stride (v0), row_base (v1), x (v2).
        // Inside loop body (block 2):
        //   v3 = stride << 1          (stride * 2, ShiftLeftI64Immediate)
        //   v4 = 3                    (MaterializeI64)
        //   v5 = stride * v4          (stride * 3, ExactMultiplyI64 with obligation)
        //   v6 = row_base + x         (ExactAddI64 with obligation)
        //   v7 = v6 + v3              (WrappingAddI64 chained on hoisted defs)
        //   v8 = v7 + v5              (WrappingAddI64 chained on hoisted defs)
        let v_stride = VirtualRegisterId(0);
        let v_row_base = VirtualRegisterId(1);
        let v_x = VirtualRegisterId(2);
        let v_cond = v_stride;
        let v_stride2 = VirtualRegisterId(3);
        let v_three = VirtualRegisterId(4);
        let v_stride3 = VirtualRegisterId(5);
        let v_row_x = VirtualRegisterId(6);
        let v_chain = VirtualRegisterId(7);
        let v_out = VirtualRegisterId(8);

        let ob_mul = ObligationId::new(11).unwrap();
        let ob_add = ObligationId::new(12).unwrap();
        let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]);

        let vregs: Vec<VirtualRegister> = (0..9u32)
            .map(|id| {
                plain_vreg(
                    VirtualRegisterId(id),
                    gpr_class,
                    i64_ty(),
                    if id < 3 {
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: id as usize,
                            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                        }
                    } else {
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(id + 7),
                            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                        }
                    },
                )
            })
            .collect();

        let mk_jump = |inst_id: u32, target_blk: u32, src_blk: u64, edge: u64| {
            jump_to(inst_id, keys.jump, target_blk, src_blk, edge)
        };

        let body_insts = vec![
            plain_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 },
                shl_imm_key,
                (vec![
                    op_from(shl_imm_row, 0, v_stride),
                    op_from(shl_imm_row, 1, v_stride2),
                ])
                .into(),
            ),
            plain_inst(
                SelectedInstructionId(11),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(3),
                },
                keys.materialize_i64,
                (vec![op_from(mat_row, 0, v_three)]).into(),
            ),
            inst_prov(
                SelectedInstructionId(12),
                SelectedInstructionKind::ExactMultiplyI64 {
                    obligation: ob_mul,
                    accepted_fact: fact,
                },
                keys.multiply_i64,
                (vec![
                    op_from(mul_row, 0, v_stride),
                    op_from(mul_row, 1, v_three),
                    op_from(mul_row, 2, v_stride3),
                ])
                .into(),
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    obligations: vec![ob_mul],
                    ..Default::default()
                }),
            ),
            inst_prov(
                SelectedInstructionId(13),
                SelectedInstructionKind::ExactAddI64 {
                    obligation: ob_add,
                    accepted_fact: fact,
                },
                keys.add_i64,
                (vec![
                    op_from(add_row, 0, v_row_base),
                    op_from(add_row, 1, v_x),
                    op_from(add_row, 2, v_row_x),
                ])
                .into(),
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    obligations: vec![ob_add],
                    ..Default::default()
                }),
            ),
            plain_inst(
                SelectedInstructionId(14),
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                (vec![
                    op_from(add_row, 0, v_row_x),
                    op_from(add_row, 1, v_stride2),
                    op_from(add_row, 2, v_chain),
                ])
                .into(),
            ),
            plain_inst(
                SelectedInstructionId(15),
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                (vec![
                    op_from(add_row, 0, v_chain),
                    op_from(add_row, 1, v_stride3),
                    op_from(add_row, 2, v_out),
                ])
                .into(),
            ),
        ];

        let mut func = base_function(
            vec![],
            vregs,
            vec![],
            SelectedInstructionId(99),
            keys.return_unit,
        );
        func.blocks = SelectedBlocks::from(vec![
            blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
            blk(
                1,
                2,
                vec![plain_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![op_from(cmp_row, 0, v_cond)]).into(),
                )],
                SelectedTerminator::ConditionalBranch {
                    instruction: inst0(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                    ),
                    when_nonzero: succ(2, 3, 2),
                    when_zero: succ(3, 4, 3),
                },
            ),
            blk(2, 3, body_insts, mk_jump(90, 1, 2, 4)),
            blk(3, 4, vec![], ret_unit(91, keys.return_unit, 5)),
        ]);

        if target == NativeTarget::linux_x64() {
            // Model the real flag clobber of a shift, followed by a compare
            // which either replaces those flags or needs their prior value.
            let mut header_shift = func.clone();
            let mut shift = header_shift.blocks[2].instructions.remove(0);
            assert!(!cmp_row.implicit_defs.is_empty());
            shift.clobbers = (cmp_row.implicit_defs).as_slice().into();
            let header = &mut header_shift.blocks[1].instructions;
            header[0].implicit_defs = (cmp_row.implicit_defs).as_slice().into();
            header.insert(0, shift);
            let mut live = header_shift.clone();
            live.blocks[1].instructions[1].implicit_uses = cmp_row.implicit_defs.as_slice().into();

            assert!(!super::licm::hoist_scalar_bits(&mut live, &env, |_| false));
            let mut no_compare = header_shift.clone();
            no_compare.blocks[1].instructions[1].implicit_defs.clear();
            assert!(!super::licm::hoist_scalar_bits(
                &mut no_compare,
                &env,
                |_| false
            ));
            assert!(super::licm::hoist_scalar_bits(
                &mut header_shift,
                &env,
                |_| false
            ));
            assert_eq!(header_shift.blocks[0].instructions.len(), 1);
            assert_eq!(
                header_shift.blocks[0].instructions[0].id,
                SelectedInstructionId(10)
            );
        }

        let hoisted =
            super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
        assert!(
            hoisted,
            "{target:?}: expected pure integer ALU ops to hoist"
        );

        let preheader_kinds: Vec<&SelectedInstructionKind> = func.blocks[0]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .collect();
        assert!(
            preheader_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 }
            )),
            "{target:?}: expected stride*2 ShiftLeftI64Immediate in preheader, got {preheader_kinds:?}"
        );
        assert!(
            preheader_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::ExactMultiplyI64 { .. })),
            "{target:?}: expected stride*3 ExactMultiplyI64 in preheader, got {preheader_kinds:?}"
        );
        assert!(
            preheader_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::ExactAddI64 { .. })),
            "{target:?}: expected row_base+x ExactAddI64 in preheader, got {preheader_kinds:?}"
        );
        if target == NativeTarget::macos_arm64() {
            assert!(
                func.blocks[2].instructions.is_empty(),
                "{target:?}: expected all invariant pure ALU ops hoisted out of loop body, remaining: {:?}",
                func.blocks[2].instructions
            );
        }

        // Discharged obligations from hoisted Exact* ops must remain accounted for on block 2's terminator.
        let term_obls = &terminator_instruction(&func.blocks[2].terminator)
            .provenance
            .obligations;
        assert!(
            term_obls.contains(&ob_mul) && term_obls.contains(&ob_add),
            "{target:?}: expected hoisted Exact* obligations preserved on source block terminator, got {term_obls:?}"
        );
    }
}

#[test]
fn licm_refuses_hoisting_local_escaped_via_cfg_edge_argument() {
    use selected_instructions::{
        SelectedBlocks, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
        SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::PlaceId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load64_row.operands[0].class;
    let vec_class = store128_row.operands[1].class;

    let local_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let ptr_x = VirtualRegisterId(0);
    let phi_ptr = VirtualRegisterId(1);
    let val_vec = VirtualRegisterId(2);
    let loaded = VirtualRegisterId(3);

    let vregs = vec![
        scratch_vreg(ptr_x, gpr_class, i64_ty(), SelectedInstructionId(10), 0),
        plain_vreg(
            phi_ptr,
            gpr_class,
            i64_ty(),
            VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(1),
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 0,
            },
        ),
        entry_vreg(
            val_vec,
            vec_class,
            super::packed_vector_scalar_type(),
            ValueId::new(1).unwrap(),
            0,
        ),
        scratch_vreg(loaded, gpr_class, i64_ty(), SelectedInstructionId(12), 1),
    ];

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    // Roster the indirect store via `phi_ptr` as `WritePlace` (not `WriteLocal`),
    // so only CFG edge-argument escape tracking protects `local_slot` from hoisting.
    Arc::make_mut(&mut func.contracts).memory_accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(11),
        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
        place: PlaceId::new(7).unwrap(),
        byte_offset: 0,
        byte_count: 16,
        role: SelectedMemoryAccessRole::WritePlace,
    }];

    let edge_binding = SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(2).unwrap(),
            argument: ValueId::new(1).unwrap(),
            scalar_type: i64_ty(),
        },
        transport: SelectedValueTransport::Registers {
            argument: ptr_x,
            parameter: phi_ptr,
        },
    };

    func.blocks = SelectedBlocks::from(vec![
        // Block 0 (preheader): ptr_x = FrameAddress(Local(0)); jump header(phi_ptr = ptr_x)
        blk(
            0,
            1,
            vec![row_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                fa_key,
                (vec![op_from(fa_row, 0, ptr_x)]).into(),
                fa_row,
            )],
            SelectedTerminator::Jump {
                instruction: inst0(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::Jump,
                    jump_key,
                ),
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    structural_case: None,
                    bindings: vec![edge_binding],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        ),
        // Block 1 (header)
        blk(
            1,
            2,
            vec![],
            SelectedTerminator::ConditionalBranch {
                instruction: imp_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    br_key,
                    Default::default(),
                    (br_row.implicit_uses.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: succ(2, 3, 2),
                when_zero: succ(3, 4, 3),
            },
        ),
        // Block 2 (body): PackedStore128(phi_ptr, val_vec); Load64(ptr_x, 0) -> loaded
        blk(
            2,
            3,
            vec![
                row_inst(
                    SelectedInstructionId(11),
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    (vec![
                        op_from(store128_row, 0, phi_ptr),
                        op_from(store128_row, 1, val_vec),
                    ])
                    .into(),
                    store128_row,
                ),
                row_inst(
                    SelectedInstructionId(12),
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    (vec![
                        op_from(load64_row, 0, ptr_x),
                        op_from(load64_row, 1, loaded),
                    ])
                    .into(),
                    load64_row,
                ),
            ],
            SelectedTerminator::Jump {
                instruction: inst0(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::Jump,
                    jump_key,
                ),
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(4).unwrap()),
                    structural_case: None,
                    bindings: vec![SelectedValueBinding {
                        semantic: ValueBinding {
                            parameter: ValueId::new(2).unwrap(),
                            argument: ValueId::new(2).unwrap(),
                            scalar_type: i64_ty(),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: phi_ptr,
                            parameter: phi_ptr,
                        },
                    }],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        ),
        // Block 3 (exit)
        blk(3, 4, vec![], ret_unit(4, ret_key, 5)),
    ]);

    let hoisted = super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 16, |_| false);
    assert!(
        !hoisted,
        "local slot escaped through a CFG edge argument must not have its load hoisted past a store"
    );
    assert!(
        func.blocks[2]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. })),
        "Load64 from escaped local slot must stay inside the loop body"
    );
}

#[test]
fn licm_refuses_hoisting_shared_borrow_across_unrostered_external_write() {
    use selected_instructions::SelectedBlocks;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::StructuralAccess;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_k = PlaceId::new(1).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let k_ptr = VirtualRegisterId(0);
    let ext_ptr = VirtualRegisterId(1);
    let val_vec = VirtualRegisterId(2);
    let v_loaded = VirtualRegisterId(3);

    let vregs = vec![
        param_vreg(k_ptr, gpr_class, i64_ty(), place_k, 0),
        entry_vreg(ext_ptr, gpr_class, i64_ty(), ValueId::new(1).unwrap(), 1),
        entry_vreg(
            val_vec,
            vec_class,
            super::packed_vector_scalar_type(),
            ValueId::new(2).unwrap(),
            2,
        ),
        scratch_vreg(
            v_loaded,
            vec_class,
            super::packed_vector_scalar_type(),
            SelectedInstructionId(11),
            1,
        ),
    ];

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: vec![legal_param(
            place_k,
            0,
            ty_id,
            StructuralAccess::SharedBorrow,
        )],
        structural_places: vec![],
        entry_claims: vec![],
        block_entry_claims: Vec::new(),
        published_service_ceiling: vec![],
    });

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| {
        jump_to(id, jump_key, target, src_blk, edge)
    };

    func.blocks = SelectedBlocks::from(vec![
        blk(0, 1, vec![], mk_jump(1, 1, 2, 1)),
        blk(
            1,
            2,
            vec![],
            SelectedTerminator::ConditionalBranch {
                instruction: imp_inst(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    br_key,
                    Default::default(),
                    (br_row.implicit_uses.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: succ(2, 3, 2),
                when_zero: succ(3, 4, 3),
            },
        ),
        // Loop body: unrostered PackedStore128(ext_ptr, val_vec) + PackedLoad128(k_ptr) -> v_loaded
        blk(
            2,
            3,
            vec![
                row_inst(
                    SelectedInstructionId(10),
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    (vec![
                        op_from(store128_row, 0, ext_ptr),
                        op_from(store128_row, 1, val_vec),
                    ])
                    .into(),
                    store128_row,
                ),
                row_inst(
                    SelectedInstructionId(11),
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    (vec![
                        op_from(load128_row, 0, k_ptr),
                        op_from(load128_row, 1, v_loaded),
                    ])
                    .into(),
                    load128_row,
                ),
            ],
            mk_jump(3, 1, 2, 4),
        ),
        blk(3, 4, vec![], ret_unit(4, ret_key, 5)),
    ]);

    let hoisted = super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
    assert!(
        !hoisted,
        "unrostered PackedStore128 through an External pointer must block hoisting SharedBorrow loads"
    );
    assert!(
        func.blocks[2]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. })),
        "PackedLoad128 must stay inside the loop body across an unrostered external write"
    );
}

#[test]
fn def_accounting_guards_entry_and_edge_parameters_across_passes() {
    use selected_instructions::{
        SelectedBlocks, SelectedCaseDispatchSource, SelectedCasePayloadBinding,
        SelectedCasePayloadTransport, SelectedStructuralCaseEdge, SelectedSuccessor,
        SelectedSuccessorRole, SelectedValueBinding,
    };
    use semantic_vocabulary::{
        ClosedScalarType, IntegerValue, PlaceId, StructuralCaseId, StructuralFieldId,
    };
    use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let mul_key = keys.multiply_i64;
    let cmp_key = keys.compare_i64;
    let cmp0_key = keys.compare_i64_zero;
    let mat_bool_key = keys.materialize_boolean;
    let sel_key = keys.select_i64.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let mat_row = env.constraint(mat_key).unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let cmp_row = env.constraint(cmp_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let mat_bool_row = env.constraint(mat_bool_key).unwrap();
    let sel_row = env.constraint(sel_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr_class = mat_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let fixed_gpr = env.physical().model().class(gpr_class).unwrap().views[0];

    let mk_vreg = |id: u32,
                   origin: VirtualRegisterOrigin,
                   entry_fixed_view: Option<register_model::RegisterViewId>| {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: i64_ty(),
            origin,
            definition_site: None,
            entry_fixed_view,
        }
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| {
        row_inst(
            SelectedInstructionId(id),
            kind,
            key,
            (ops.iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            row,
        )
    };
    let mk_jump = |id: u32,
                   target: u32,
                   src_blk: u64,
                   edge: u64,
                   bindings: Vec<SelectedValueBinding>,
                   structural_case: Option<SelectedStructuralCaseEdge>| {
        SelectedTerminator::Jump {
            instruction: inst0(
                SelectedInstructionId(id),
                SelectedInstructionKind::Jump,
                jump_key,
            ),
            successor: SelectedSuccessor {
                block: SelectedBlockId(target),
                role: SelectedSuccessorRole::Semantic,
                source_target: BlockId::new(src_blk).unwrap(),
                psi_edge: Some(EdgeId::new(edge).unwrap()),
                structural_case,
                bindings,
                structural_bindings: vec![],
                work: vec![],
            },
        }
    };
    let mk_ret = |id: u32, edge: u64| ret_unit(id, ret_key, edge);
    let mk_case_edge = |ptr: VirtualRegisterId, transport: SelectedCasePayloadTransport| {
        SelectedStructuralCaseEdge {
            source: SelectedCaseDispatchSource::Borrowed {
                place: PlaceId::new(1).unwrap(),
                pointer: ptr,
                byte_size: 8,
            },
            case: StructuralCaseId::new(1).unwrap(),
            case_tag: 0,
            payloads: vec![SelectedCasePayloadBinding {
                semantic: LegalizedStructuralCasePayload {
                    field: StructuralFieldId::new(1).unwrap(),
                    field_byte_offset: 0,
                    parameter: LegalizedValueDefinition {
                        value: ValueId::new(3).unwrap(),
                        scalar_type: ClosedScalarType::Boolean,
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(2).unwrap(),
                            position: 0,
                        },
                    },
                },
                transport,
            }],
            cleanup_actions: vec![],
        }
    };

    // 1. `collect_multi_def_vregs`: ActivationOwner, entry_fixed_view, and CaseParameter
    //    redefined by instructions must be multi-def; a pure multi-predecessor BlockParameter
    //    must remain single-def.
    {
        let v_act = VirtualRegisterId(0);
        let v_fixed = VirtualRegisterId(1);
        let v_case_dst = VirtualRegisterId(2);
        let v_loop_phi = VirtualRegisterId(3);
        let v_arg = VirtualRegisterId(4);
        let vregs = vec![
            mk_vreg(0, VirtualRegisterOrigin::ActivationOwner, None),
            mk_vreg(1, scratch_origin(11, 0), Some(fixed_gpr)),
            mk_vreg(2, scratch_origin(12, 0), None),
            mk_vreg(
                3,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(1),
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 0,
                },
                None,
            ),
            mk_vreg(4, entry_origin(0, 1), None),
        ];
        let phi_binding = SelectedValueBinding {
            semantic: operation_operands::values::ValueBinding {
                parameter: ValueId::new(2).unwrap(),
                argument: ValueId::new(1).unwrap(),
                scalar_type: i64_ty(),
            },
            transport: SelectedValueTransport::Registers {
                argument: v_arg,
                parameter: v_loop_phi,
            },
        };
        let case_edge = mk_case_edge(
            v_arg,
            SelectedCasePayloadTransport::Registers {
                argument: v_arg,
                parameter: v_case_dst,
            },
        );
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.blocks = SelectedBlocks::from(vec![
            blk(
                0,
                1,
                vec![
                    mk_inst(
                        10,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        mat_key,
                        mat_row,
                        &[v_act],
                    ),
                    mk_inst(
                        11,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(2),
                        },
                        mat_key,
                        mat_row,
                        &[v_fixed],
                    ),
                    mk_inst(
                        12,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(3),
                        },
                        mat_key,
                        mat_row,
                        &[v_case_dst],
                    ),
                ],
                mk_jump(1, 1, 2, 1, vec![phi_binding.clone()], Some(case_edge)),
            ),
            blk(1, 2, vec![], mk_jump(2, 1, 2, 2, vec![phi_binding], None)),
        ]);
        let multi = super::slot_analysis::collect_multi_def_vregs(&func);
        assert!(
            multi.contains(&v_act),
            "redefined ActivationOwner must be multi-def"
        );
        assert!(
            multi.contains(&v_fixed),
            "redefined entry_fixed_view must be multi-def"
        );
        assert!(
            multi.contains(&v_case_dst),
            "redefined CaseParameter must be multi-def"
        );
        assert!(
            !multi.contains(&v_loop_phi),
            "pure multi-predecessor BlockParameter must stay single-def"
        );
    }

    // 2. `strength_reduce_constant_multiplies`: a constant MaterializeI64 into a pure vreg
    //    is strength-reduced, while one into a CaseParameter vreg must not be reduced.
    for is_case_param in [false, true] {
        let v_x = VirtualRegisterId(0);
        let v_stride = VirtualRegisterId(1);
        let v_dst = VirtualRegisterId(2);
        let vregs = vec![
            mk_vreg(0, entry_origin(0, 1), None),
            mk_vreg(1, scratch_origin(10, 0), None),
            mk_vreg(2, scratch_origin(11, 2), None),
        ];
        let case_edge = is_case_param.then(|| {
            mk_case_edge(
                v_x,
                SelectedCasePayloadTransport::Registers {
                    argument: v_x,
                    parameter: v_stride,
                },
            )
        });
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.blocks = SelectedBlocks::from(vec![
            blk(
                0,
                1,
                vec![mk_inst(
                    10,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(3),
                    },
                    mat_key,
                    mat_row,
                    &[v_stride],
                )],
                mk_jump(1, 1, 2, 1, vec![], case_edge),
            ),
            blk(
                1,
                2,
                vec![mk_inst(
                    11,
                    SelectedInstructionKind::WrappingMultiplyI64,
                    mul_key,
                    mul_row,
                    &[v_x, v_stride, v_dst],
                )],
                mk_ret(2, 2),
            ),
        ]);
        let changed = super::strength_reduce::strength_reduce_constant_multiplies(
            &mut func, &env, &keys, gpr_class,
        );
        if is_case_param {
            assert!(
                !changed,
                "CaseParameter redefined by MaterializeI64 must not be strength-reduced as constant"
            );
        } else {
            assert!(
                changed,
                "single-def MaterializeI64(3) multiply must be strength-reduced"
            );
        }
    }

    // 3. `licm::hoist_loop_invariants`: MaterializeI64 into a pure vreg hoists to the preheader,
    //    while one writing an ActivationOwner vreg must stay inside the loop.
    for is_activation_owner in [false, true] {
        let v_inv = VirtualRegisterId(0);
        let origin = if is_activation_owner {
            VirtualRegisterOrigin::ActivationOwner
        } else {
            scratch_origin(10, 0)
        };
        let vregs = vec![mk_vreg(0, origin, None)];
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.blocks = SelectedBlocks::from(vec![
            blk(0, 1, vec![], mk_jump(1, 1, 2, 1, vec![], None)),
            blk(
                1,
                2,
                vec![],
                SelectedTerminator::ConditionalBranch {
                    instruction: imp_inst(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        (br_row.implicit_uses.as_slice()).into(),
                        Default::default(),
                        Default::default(),
                    ),
                    when_nonzero: succ(2, 3, 2),
                    when_zero: succ(3, 4, 3),
                },
            ),
            blk(
                2,
                3,
                vec![mk_inst(
                    10,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(42),
                    },
                    mat_key,
                    mat_row,
                    &[v_inv],
                )],
                mk_jump(3, 1, 2, 4, vec![], None),
            ),
            blk(3, 4, vec![], mk_ret(4, 5)),
        ]);
        let hoisted =
            super::licm::hoist_loop_invariants(&mut func, &env, vec_class, |_| 0, |_| false);
        if is_activation_owner {
            assert!(
                !hoisted,
                "LICM must not hoist an instruction writing an ActivationOwner vreg"
            );
        } else {
            assert!(
                hoisted,
                "LICM must hoist a pure loop-invariant MaterializeI64 to the preheader"
            );
        }
    }

    // 4. `flag_reuse`: a boolean also defined by an `Unmaterialized` case payload parameter
    //    must be treated as multi-def so dead-code cleanup does not delete `MaterializeBooleanEqual`.
    for is_case_param in [false, true] {
        let v_a = VirtualRegisterId(0);
        let v_b = VirtualRegisterId(1);
        let v_bool = VirtualRegisterId(2);
        let v_sel = VirtualRegisterId(3);
        let vregs = vec![
            mk_vreg(0, entry_origin(0, 1), None),
            mk_vreg(1, entry_origin(1, 2), None),
            mk_vreg(2, scratch_origin(11, 0), None),
            mk_vreg(3, scratch_origin(13, 2), None),
        ];
        let case_edge = is_case_param.then(|| {
            mk_case_edge(
                v_a,
                SelectedCasePayloadTransport::Unmaterialized { parameter: v_bool },
            )
        });
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.blocks = SelectedBlocks::from(vec![
            blk(
                0,
                1,
                vec![
                    mk_inst(
                        10,
                        SelectedInstructionKind::CompareI64,
                        cmp_key,
                        cmp_row,
                        &[v_a, v_b],
                    ),
                    mk_inst(
                        11,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        mat_bool_key,
                        mat_bool_row,
                        &[v_bool],
                    ),
                    mk_inst(
                        12,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp0_key,
                        cmp0_row,
                        &[v_bool],
                    ),
                    mk_inst(
                        13,
                        SelectedInstructionKind::SelectI64 {
                            condition: selected_instructions::SelectI64Condition::NotEqual,
                        },
                        sel_key,
                        sel_row,
                        &[v_a, v_b, v_sel],
                    ),
                ],
                mk_jump(1, 1, 2, 1, vec![], case_edge),
            ),
            blk(1, 2, vec![], mk_ret(2, 2)),
        ]);
        super::if_convert::fold_select_flag_reuse(&mut func, &env, &keys);
        let has_mat_bool = func.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::MaterializeBooleanEqual));
        if is_case_param {
            assert!(
                has_mat_bool,
                "MaterializeBooleanEqual targeting a CaseParameter vreg must not be deleted as dead"
            );
        } else {
            assert!(
                !has_mat_bool,
                "MaterializeBooleanEqual with no remaining uses should be eliminated after flag reuse"
            );
        }
    }
}

#[test]
fn loop_scalar_promotion_promotes_mutable_struct_field_and_refuses_overlapping_widths() {
    use selected_instructions::{SelectedMemoryAccess, SelectedMemoryAccessOrigin};
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::StructuralAccess;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let load32_key = keys.load32.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let add_key = keys.add_i64_immediate;
    let cmp0_key = keys.compare_i64_zero;
    let br_key = keys.conditional_branch;
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let load32_row = env.constraint(load32_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let jump_row = env.constraint(jump_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let build_loop_func = |with_overlapping_load64: bool| {
        let place_mut = PlaceId::new(1).unwrap();
        let ty_struct = StructuralTypeId::new(1).unwrap();
        let param_mut = legal_param(place_mut, 0, ty_struct, StructuralAccess::MutableBorrow);

        let struct_ptr = VirtualRegisterId(0);
        let loaded_field = VirtualRegisterId(1);
        let incremented = VirtualRegisterId(2);
        let overlap_val = VirtualRegisterId(3);
        let vregs = vec![
            param_vreg(struct_ptr, gpr_class, u64_type(), place_mut, 0),
            scratch_vreg(
                loaded_field,
                gpr_class,
                u64_type(),
                SelectedInstructionId(10),
                1,
            ),
            scratch_vreg(
                incremented,
                gpr_class,
                u64_type(),
                SelectedInstructionId(11),
                1,
            ),
            scratch_vreg(
                overlap_val,
                gpr_class,
                u64_type(),
                SelectedInstructionId(15),
                1,
            ),
        ];

        let mut body_insts = vec![
            row_inst(
                SelectedInstructionId(10),
                SelectedInstructionKind::Load32 { byte_offset: 4 },
                load32_key,
                (vec![
                    op_from(load32_row, 0, struct_ptr),
                    op_from(load32_row, 1, loaded_field),
                ])
                .into(),
                load32_row,
            ),
            row_inst(
                SelectedInstructionId(11),
                SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                add_key,
                (vec![
                    op_from(add_row, 0, loaded_field),
                    op_from(add_row, 1, incremented),
                ])
                .into(),
                add_row,
            ),
            row_inst(
                SelectedInstructionId(12),
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                store_key,
                (vec![
                    op_from(store_row, 0, struct_ptr),
                    op_from(store_row, 1, incremented),
                ])
                .into(),
                store_row,
            ),
        ];
        if with_overlapping_load64 {
            body_insts.push(row_inst(
                SelectedInstructionId(15),
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                (vec![
                    op_from(load64_row, 0, struct_ptr),
                    op_from(load64_row, 1, overlap_val),
                ])
                .into(),
                load64_row,
            ));
        }
        body_insts.push(row_inst(
            SelectedInstructionId(13),
            SelectedInstructionKind::CompareI64Zero,
            cmp0_key,
            (vec![op_from(cmp0_row, 0, incremented)]).into(),
            cmp0_row,
        ));

        let mk_succ = |target: u32, src_blk: u64, edge: u64| succ(target, src_blk, edge);

        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
            result: None,
            structural_types: vec![].into(),
            parameters: vec![param_mut],
            structural_places: vec![],
            entry_claims: vec![],
            block_entry_claims: Vec::new(),
            published_service_ceiling: vec![],
        });
        Arc::make_mut(&mut func.contracts).memory_accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(10),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place: place_mut,
                byte_offset: 4,
                byte_count: 4,
                role: SelectedMemoryAccessRole::ReadPlace,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(12),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place: place_mut,
                byte_offset: 4,
                byte_count: 4,
                role: SelectedMemoryAccessRole::WritePlace,
            },
        ];
        func.blocks = SelectedBlocks::from(vec![
            blk(
                0,
                1,
                vec![],
                SelectedTerminator::Jump {
                    instruction: row_inst(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::Jump,
                        jump_key,
                        Default::default(),
                        jump_row,
                    ),
                    successor: mk_succ(1, 2, 1),
                },
            ),
            blk(
                1,
                2,
                body_insts,
                SelectedTerminator::ConditionalBranch {
                    instruction: row_inst(
                        SelectedInstructionId(14),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        br_row,
                    ),
                    when_nonzero: mk_succ(1, 2, 2),
                    when_zero: mk_succ(2, 3, 3),
                },
            ),
            blk(
                2,
                3,
                vec![],
                ret_term(
                    row_inst(
                        SelectedInstructionId(20),
                        SelectedInstructionKind::ReturnUnit,
                        ret_key,
                        Default::default(),
                        ret_row,
                    ),
                    4,
                ),
            ),
        ]);
        func
    };

    // Positive: non-overlapping mutable struct field is promoted out of the loop.
    let mut promoted_func = build_loop_func(false);
    assert!(super::licm::hoist_loop_invariants(
        &mut promoted_func,
        &env,
        vec_class,
        |_| 0,
        |_| false,
    ));
    assert!(
        promoted_func.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Load32 { byte_offset: 4 }
            )),
        "preheader must load the promoted field once"
    );
    assert!(
        !promoted_func.blocks[1]
            .instructions
            .iter()
            .any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Load32 { .. } | SelectedInstructionKind::Store { .. }
            )),
        "loop body must not reload or store the promoted field"
    );
    assert!(
        promoted_func.blocks[2]
            .instructions
            .iter()
            .any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4
                }
            )),
        "loop exit must write the promoted field back once"
    );

    // Negative: overlapping Load64 at offset 0 disqualifies the [4, 8) field.
    let mut overlap_func = build_loop_func(true);
    let changed =
        super::licm::hoist_loop_invariants(&mut overlap_func, &env, vec_class, |_| 0, |_| false);
    assert!(!changed);
    assert!(
        overlap_func.blocks[1]
            .instructions
            .iter()
            .any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store { byte_offset: 4, .. }
            )),
        "overlapping field must remain stored inside the loop"
    );

    // Sub-word store promotion must use `keys.copy_i64`, matching the ISA machine-effect
    // declaration for `ZeroExtendU32` on both AArch64 and x86-64.
    let zext = promoted_func.blocks[1]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::ZeroExtendU32))
        .expect("promoted sub-word store must emit ZeroExtendU32");
    assert_eq!(
        zext.constraint, keys.copy_i64,
        "promoted sub-word store must emit ZeroExtendU32 with copy_i64 constraint"
    );
    assert_eq!(
        keys.for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU32),
        Some(zext.constraint)
    );
    let aarch64_catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        env.target(),
        env.constraints(),
    )
    .unwrap();
    assert!(
        aarch64_catalog
            .catalog()
            .declarations
            .iter()
            .any(
                |decl| decl.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && decl.constraint == zext.constraint
            ),
        "AArch64 machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zext.constraint
    );
}

#[test]
fn loop_scalar_promotion_enforces_x86_flags_sparse_settlements_and_untracked_aliasing() {
    use selected_instructions::{
        SelectedBoundarySettlement, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::StructuralAccess;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let load32_key = keys.load32.unwrap();
    let store_key = keys.store.unwrap();
    let add_imm_key = keys.add_i64_immediate;
    let add_key = keys.add_i64;
    let cmp0_key = keys.compare_i64_zero;
    let br_key = keys.conditional_branch;
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let load32_row = env.constraint(load32_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_imm_row = env.constraint(add_imm_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let jump_row = env.constraint(jump_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let build_x86_func = |store_after_compare: bool,
                          with_untracked_rostered_store: bool,
                          sparse_settled_body: bool| {
        let place_mut = PlaceId::new(1).unwrap();
        let ty_struct = StructuralTypeId::new(1).unwrap();
        let param_mut = legal_param(place_mut, 0, ty_struct, StructuralAccess::MutableBorrow);

        let struct_ptr = VirtualRegisterId(0);
        let loaded_field = VirtualRegisterId(1);
        let incremented = VirtualRegisterId(2);
        let derived_ptr = VirtualRegisterId(3);
        let vregs = vec![
            param_vreg(struct_ptr, gpr_class, u64_type(), place_mut, 0),
            scratch_vreg(
                loaded_field,
                gpr_class,
                u64_type(),
                SelectedInstructionId(10),
                1,
            ),
            scratch_vreg(
                incremented,
                gpr_class,
                u64_type(),
                SelectedInstructionId(11),
                1,
            ),
            scratch_vreg(
                derived_ptr,
                gpr_class,
                u64_type(),
                SelectedInstructionId(15),
                2,
            ),
        ];

        let load_inst = row_inst(
            SelectedInstructionId(10),
            SelectedInstructionKind::Load32 { byte_offset: 4 },
            load32_key,
            (vec![
                op_from(load32_row, 0, struct_ptr),
                op_from(load32_row, 1, loaded_field),
            ])
            .into(),
            load32_row,
        );
        let add_inst = row_inst(
            SelectedInstructionId(11),
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
            add_imm_key,
            (vec![
                op_from(add_imm_row, 0, loaded_field),
                op_from(add_imm_row, 1, incremented),
            ])
            .into(),
            add_imm_row,
        );
        let store_inst = row_inst(
            SelectedInstructionId(12),
            SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            store_key,
            (vec![
                op_from(store_row, 0, struct_ptr),
                op_from(store_row, 1, incremented),
            ])
            .into(),
            store_row,
        );
        let cmp_inst = row_inst(
            SelectedInstructionId(13),
            SelectedInstructionKind::CompareI64Zero,
            cmp0_key,
            (vec![op_from(cmp0_row, 0, incremented)]).into(),
            cmp0_row,
        );

        let mut body_insts = vec![load_inst, add_inst];
        if with_untracked_rostered_store {
            body_insts.push(row_inst(
                SelectedInstructionId(15),
                SelectedInstructionKind::WrappingAddI64,
                add_key,
                (vec![
                    op_from(add_row, 0, struct_ptr),
                    op_from(add_row, 1, incremented),
                    op_from(add_row, 2, derived_ptr),
                ])
                .into(),
                add_row,
            ));
            body_insts.push(row_inst(
                SelectedInstructionId(16),
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                (vec![
                    op_from(store_row, 0, derived_ptr),
                    op_from(store_row, 1, incremented),
                ])
                .into(),
                store_row,
            ));
        }
        if store_after_compare {
            body_insts.push(cmp_inst);
            body_insts.push(store_inst);
        } else {
            body_insts.push(store_inst);
            body_insts.push(cmp_inst);
        }

        let preheader_id = if sparse_settled_body { 10 } else { 0 };
        let header_id = if sparse_settled_body { 20 } else { 1 };
        let exit_id = if sparse_settled_body { 30 } else { 2 };
        let mk_succ = |target: u32, src_blk: u64, edge: u64| succ(target, src_blk, edge);

        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        func.entry_block = SelectedBlockId(preheader_id);
        let contracts = Arc::make_mut(&mut func.contracts);
        contracts.structural = Some(LegalizedStructuralContract {
            result: None,
            structural_types: vec![].into(),
            parameters: vec![param_mut],
            structural_places: vec![],
            entry_claims: vec![],
            block_entry_claims: Vec::new(),
            published_service_ceiling: vec![],
        });
        contracts.memory_accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(10),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place: place_mut,
                byte_offset: 4,
                byte_count: 4,
                role: SelectedMemoryAccessRole::ReadPlace,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(12),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place: place_mut,
                byte_offset: 4,
                byte_count: 4,
                role: SelectedMemoryAccessRole::WritePlace,
            },
        ];
        if with_untracked_rostered_store {
            contracts.memory_accesses.push(SelectedMemoryAccess {
                instruction: SelectedInstructionId(16),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place: place_mut,
                byte_offset: 0,
                byte_count: 4,
                role: SelectedMemoryAccessRole::WritePlace,
            });
        }
        if sparse_settled_body {
            contracts
                .boundary_settlements
                .push(SelectedBoundarySettlement {
                block: SelectedBlockId(header_id),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
            });
        }
        func.blocks = SelectedBlocks::from(vec![
            blk(
                preheader_id,
                1,
                vec![],
                SelectedTerminator::Jump {
                    instruction: row_inst(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::Jump,
                        jump_key,
                        Default::default(),
                        jump_row,
                    ),
                    successor: mk_succ(header_id, 2, 1),
                },
            ),
            blk(
                header_id,
                2,
                body_insts,
                SelectedTerminator::ConditionalBranch {
                    instruction: row_inst(
                        SelectedInstructionId(14),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        br_key,
                        Default::default(),
                        br_row,
                    ),
                    when_nonzero: mk_succ(header_id, 2, 2),
                    when_zero: mk_succ(exit_id, 3, 3),
                },
            ),
            blk(
                exit_id,
                3,
                vec![],
                ret_term(
                    row_inst(
                        SelectedInstructionId(20),
                        SelectedInstructionKind::ReturnUnit,
                        ret_key,
                        Default::default(),
                        ret_row,
                    ),
                    4,
                ),
            ),
        ]);
        func
    };

    // 1. On x86-64, a sub-word store sitting between CompareI64Zero and
    //    ConditionalBranchNonZero promotes safely to ZeroExtendU32 (`mov r32, r32`),
    //    which uses `keys.copy_i64` with empty clobbers and preserves condition_flags.
    let mut live_flags_func = build_x86_func(true, false, false);
    assert!(
        super::licm::hoist_loop_invariants(&mut live_flags_func, &env, vec_class, |_| 0, |_| false),
        "sub-word promotion with flag-preserving ZeroExtendU32 (copy_i64) must succeed"
    );
    let zext = live_flags_func.blocks[1]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::ZeroExtendU32))
        .expect("promoted sub-word store must emit ZeroExtendU32");
    assert_eq!(zext.constraint, keys.copy_i64);
    assert!(zext.clobbers.is_empty());
    let x86_catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        env.target(),
        env.constraints(),
    )
    .unwrap();
    assert!(
        x86_catalog
            .catalog()
            .declarations
            .iter()
            .any(
                |decl| decl.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && decl.constraint == zext.constraint
            ),
        "x86-64 machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zext.constraint
    );

    // 2. An untracked rostered store to the same place via derived pointer
    //    must disqualify promotion of that place.
    let mut alias_func = build_x86_func(false, true, false);
    assert!(
        !super::licm::hoist_loop_invariants(&mut alias_func, &env, vec_class, |_| 0, |_| false),
        "must refuse promotion when an untracked rostered store mutates the same place"
    );

    // 3. A boundary settlement on a loop block with sparse SelectedBlockId(20)
    //    must refuse promotion (settled_blocks is keyed by block.id.0, not index).
    let mut settled_func = build_x86_func(false, false, true);
    assert!(
        !super::licm::hoist_loop_invariants(&mut settled_func, &env, vec_class, |_| 0, |_| false),
        "must refuse promotion on settled loop blocks even with sparse SelectedBlockId"
    );
}
