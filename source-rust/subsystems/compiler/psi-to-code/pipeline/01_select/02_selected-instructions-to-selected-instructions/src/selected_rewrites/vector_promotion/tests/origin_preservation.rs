// Regression tests for virtual-register origin preservation across
// `vector_promotion` rewrites, verifying that entry `AbiTransport` and
// `StructuralObservation` anchors survive pairing, folding, and compare deletion.

use super::*;
use selected_instructions::{
    SelectI64Condition, SelectedSuccessor, SelectedSuccessorRole,
    verify_selected_function_invariants,
};
use semantic_vocabulary::PlaceId;

fn mk_inst(
    id: u32,
    kind: SelectedInstructionKind,
    key: register_model::RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    vregs: &[u32],
) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: row
            .operands
            .iter()
            .zip(vregs)
            .map(|(constraint, &vreg)| SelectedOperand {
                operand: constraint.operand,
                virtual_register: VirtualRegisterId(vreg),
                access: constraint.access,
                class: constraint.class,
                fixed_view: constraint.fixed_view,
                tied_to: constraint.tied_to,
                early_clobber: constraint.early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.as_slice().into(),
        implicit_defs: row.implicit_defs.as_slice().into(),
        clobbers: row.clobbers.as_slice().into(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn entry_param_vreg(
    id: u32,
    class: register_model::RegisterClassId,
    parameter_index: usize,
) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn entry_abi_transport_vreg(
    id: u32,
    class: register_model::RegisterClassId,
    anchor: SelectedInstructionId,
    view: register_model::RegisterViewId,
) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::AbiTransport {
            instruction: anchor,
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
        },
        definition_site: None,
        entry_fixed_view: Some(view),
    }
}

fn result_vreg(
    id: u32,
    class: register_model::RegisterClassId,
    instruction: SelectedInstructionId,
) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value: ValueId::new(u64::from(id) + 100).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

#[test]
fn pair_aarch64_packed_128_frame_transfers_rebinds_unrelated_entry_abi_transport_origin() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let store_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedStore128Frame)
        .unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let vec_class = store_row.operands[0].class;
    let gpr_class = copy_row.operands[0].class;
    let x8_view = env.physical().model().view_named("x8").unwrap().id;
    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let vec_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let inst0_id = SelectedInstructionId(0);
    let inst1_id = SelectedInstructionId(1);
    let inst2_id = SelectedInstructionId(2);
    let term_id = SelectedInstructionId(3);

    let mut function = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 32,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        }],
        vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: vec_ty,
                class: vec_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec_ty,
                class: vec_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            make_vreg(VirtualRegisterId(2), gpr_class, inst0_id, 1),
            make_vreg(VirtualRegisterId(3), gpr_class, inst1_id, 1),
            // Entry indirect-result pointer rebound to entry_block.instructions[0]
            // (which will be removed when instructions[0] and [1] pair into [1]).
            entry_abi_transport_vreg(4, gpr_class, inst0_id, x8_view),
            result_vreg(5, gpr_class, inst2_id),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::PackedStore128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                store_key,
                store_row,
                &[0, 2],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::PackedStore128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 16,
                },
                store_key,
                store_row,
                &[1, 3],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[4, 5],
            ),
        ],
        term_id,
        keys.return_unit,
    );
    verify_selected_function_invariants(&function).unwrap();

    let remaps = cleanup::pair_aarch64_packed_128_frame_transfers(&mut function, &env, &keys);
    assert_eq!(remaps.len(), 1);
    selected_instructions::compaction::prune_dead_metadata(&mut function);
    selected_instructions::compaction::renumber_function(&mut function);
    verify_selected_function_invariants(&function).unwrap();
    assert!(
        function.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::PackedStore128FramePair { .. }
        )),
        "expected PackedStore128FramePair after pairing"
    );
}

#[test]
fn strength_reduce_preserves_entry_abi_transport_origin_on_shift_and_select_range() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let shift_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::ShiftLeftI64Immediate)
        .unwrap();
    let shift_row = env.constraint(shift_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = add_row.operands[0].class;
    let rdi_view = env.physical().model().view_named("rdi").unwrap().id;

    // Case 1: ShiftLeftI64Immediate at entry_block.instructions[0] anchored by v_abi.
    let mut shift_fn = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            entry_param_vreg(1, gpr_class, 1),
            result_vreg(2, gpr_class, SelectedInstructionId(0)),
            result_vreg(3, gpr_class, SelectedInstructionId(1)),
            entry_abi_transport_vreg(4, gpr_class, SelectedInstructionId(0), rdi_view),
            result_vreg(5, gpr_class, SelectedInstructionId(2)),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                shift_key,
                shift_row,
                &[0, 2],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                add_row,
                &[1, 2, 3],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[4, 5],
            ),
        ],
        SelectedInstructionId(3),
        keys.return_unit,
    );
    verify_selected_function_invariants(&shift_fn).unwrap();
    assert!(!strength_reduce::fuse_shifted_alu_and_adds(
        &mut shift_fn,
        &env,
        &keys,
        gpr_class
    ));
    verify_selected_function_invariants(&shift_fn).unwrap();

    // Case 2: fold_select_range_checks with CompareI64Immediate at instructions[0]
    // anchored by surviving entry_fixed_view AbiTransport register.
    let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
    let sel_key = keys.select_i64.unwrap();
    let sel_row = env.constraint(sel_key).unwrap();
    let mut range_fn = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            result_vreg(1, gpr_class, SelectedInstructionId(1)),
            result_vreg(2, gpr_class, SelectedInstructionId(2)),
            result_vreg(3, gpr_class, SelectedInstructionId(4)),
            entry_abi_transport_vreg(4, gpr_class, SelectedInstructionId(0), rdi_view),
            result_vreg(5, gpr_class, SelectedInstructionId(5)),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(10),
                },
                keys.compare_i64_immediate,
                cmp_imm_row,
                &[0],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                keys.materialize_boolean,
                mat_bool_row,
                &[1],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                keys.materialize_i64,
                mat_i64_row,
                &[2],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(2),
                },
                keys.compare_i64_immediate,
                cmp_imm_row,
                &[0],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                sel_key,
                sel_row,
                &[1, 2, 3],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[4, 5],
            ),
        ],
        SelectedInstructionId(6),
        keys.return_unit,
    );
    verify_selected_function_invariants(&range_fn).unwrap();
    assert!(!strength_reduce::fold_range_checks(
        &mut range_fn,
        &env,
        &keys,
        gpr_class
    ));
    verify_selected_function_invariants(&range_fn).unwrap();
}

#[test]
fn flag_reuse_preserves_entry_abi_transport_origin_on_compare_deletions() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let sel_key = keys.select_i64.unwrap();
    let sel_row = env.constraint(sel_key).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let rdi_view = env.physical().model().view_named("rdi").unwrap().id;
    let rsi_view = env.physical().model().view_named("rsi").unwrap().id;
    let rdx_view = env.physical().model().view_named("rdx").unwrap().id;

    // Covers all 3 compare-deletion sites in `fold_select_flag_reuse`:
    // - id 0: flag-dead CompareI64 (overwritten by id 1) anchored by v4;
    // - id 1: duplicate consecutive CompareI64 anchored by v5;
    // - id 2: unanchored duplicate CompareI64 (elided so `block_changed = true`,
    //   triggering the post-fold flag-dead compare pass);
    // - id 4: boolean CompareI64Zero(v2) anchored by v6.
    let mut function = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            entry_param_vreg(1, gpr_class, 1),
            result_vreg(2, gpr_class, SelectedInstructionId(3)),
            result_vreg(3, gpr_class, SelectedInstructionId(5)),
            entry_abi_transport_vreg(4, gpr_class, SelectedInstructionId(0), rdi_view),
            entry_abi_transport_vreg(5, gpr_class, SelectedInstructionId(1), rsi_view),
            entry_abi_transport_vreg(6, gpr_class, SelectedInstructionId(4), rdx_view),
            result_vreg(7, gpr_class, SelectedInstructionId(6)),
            result_vreg(8, gpr_class, SelectedInstructionId(7)),
            result_vreg(9, gpr_class, SelectedInstructionId(8)),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[0, 1],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[0, 1],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[0, 1],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::MaterializeBooleanEqual,
                keys.materialize_boolean,
                mat_bool_row,
                &[2],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                cmp_zero_row,
                &[2],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::NotEqual,
                },
                sel_key,
                sel_row,
                &[0, 1, 3],
            ),
            mk_inst(
                6,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[4, 7],
            ),
            mk_inst(
                7,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[5, 8],
            ),
            mk_inst(
                8,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[6, 9],
            ),
        ],
        SelectedInstructionId(9),
        keys.return_unit,
    );
    verify_selected_function_invariants(&function).unwrap();

    assert!(flag_reuse::fold_select_flag_reuse(
        &mut function,
        &env,
        &keys
    ));
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(0))
    );
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(1))
    );
    assert!(
        !function.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(2))
    );
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(4))
    );
    verify_selected_function_invariants(&function).unwrap();
}

#[test]
fn x86_scalar_memory_alu_fold_preserves_other_and_structural_observation_origins() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let rdi_view = env.physical().model().view_named("rdi").unwrap().id;

    // Case 1: Load64 at id 0 anchored by another surviving AbiTransport register.
    let mut function = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            entry_param_vreg(1, gpr_class, 1),
            result_vreg(2, gpr_class, SelectedInstructionId(0)),
            entry_abi_transport_vreg(3, gpr_class, SelectedInstructionId(0), rdi_view),
            result_vreg(4, gpr_class, SelectedInstructionId(2)),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[0, 2],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[1, 2],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[3, 4],
            ),
        ],
        SelectedInstructionId(3),
        keys.return_unit,
    );
    verify_selected_function_invariants(&function).unwrap();
    let changed = address_mode_fold::fold_x86_scalar_memory_alu_operands(
        &mut function,
        &env,
        &keys,
        |_| false,
        |_, _| {},
    );
    assert!(!changed);
    verify_selected_function_invariants(&function).unwrap();

    // Case 2: Load64 defining a StructuralObservation register must also be protected.
    let mut obs_fn = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            entry_param_vreg(1, gpr_class, 1),
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(0),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[0, 2],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[1, 2],
            ),
        ],
        SelectedInstructionId(2),
        keys.return_unit,
    );
    verify_selected_function_invariants(&obs_fn).unwrap();
    let changed = address_mode_fold::fold_x86_scalar_memory_alu_operands(
        &mut obs_fn,
        &env,
        &keys,
        |_| false,
        |_, _| {},
    );
    assert!(!changed);
    verify_selected_function_invariants(&obs_fn).unwrap();
}

#[test]
fn fold_boolean_branches_pass2_preserves_entry_abi_transport_origin() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let cond_br_row = env.constraint(keys.conditional_branch).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let rdi_view = env.physical().model().view_named("rdi").unwrap().id;

    let entry_block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            mk_inst(
                0,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(5),
                },
                keys.compare_i64_immediate,
                cmp_imm_row,
                &[0],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::MaterializeBooleanEqual,
                keys.materialize_boolean,
                mat_bool_row,
                &[1],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                cmp_zero_row,
                &[1],
            ),
        ],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                constraint: keys.conditional_branch,
                operands: Default::default(),
                implicit_uses: (cond_br_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cond_br_row.implicit_defs.as_slice()).into(),
                clobbers: (cond_br_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_nonzero: SelectedSuccessor {
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                psi_edge: None,
                role: SelectedSuccessorRole::Semantic,
                work: Vec::new(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
            },
            when_zero: SelectedSuccessor {
                block: SelectedBlockId(2),
                source_target: BlockId::new(3).unwrap(),
                psi_edge: None,
                role: SelectedSuccessorRole::Semantic,
                work: Vec::new(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
            },
        },
    };
    let ret_block = |id: u32, src_block: u64, copy_id: Option<u32>, term_id: u32| SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(src_block).unwrap()),
        instructions: copy_id
            .map(|cid| {
                vec![mk_inst(
                    cid,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    copy_row,
                    &[2, 3],
                )]
            })
            .unwrap_or_default(),
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(term_id),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: keys.return_unit,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![
                entry_param_vreg(0, gpr_class, 0),
                result_vreg(1, gpr_class, SelectedInstructionId(1)),
                // Anchored to `cmp_final` (id 2) which Pass 2 would otherwise drain.
                entry_abi_transport_vreg(2, gpr_class, SelectedInstructionId(2), rdi_view),
                result_vreg(3, gpr_class, SelectedInstructionId(4)),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            entry_block,
            ret_block(1, 2, Some(4), 5),
            ret_block(2, 3, None, 6),
        ]
        .into(),
    };
    verify_selected_function_invariants(&function).unwrap();

    assert!(!cleanup::fold_boolean_branches(&mut function, &env, |_| {
        false
    }));
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(2))
    );
    verify_selected_function_invariants(&function).unwrap();
}

#[test]
fn dead_compare_refuses_to_delete_compare_anchored_by_surviving_origin() {
    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let rdi_view = env.physical().model().view_named("rdi").unwrap().id;

    let function = base_function(
        Vec::new(),
        vec![
            entry_param_vreg(0, gpr_class, 0),
            entry_param_vreg(1, gpr_class, 1),
            entry_abi_transport_vreg(2, gpr_class, SelectedInstructionId(0), rdi_view),
            result_vreg(3, gpr_class, SelectedInstructionId(1)),
        ],
        vec![
            mk_inst(
                0,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[0, 1],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[2, 3],
            ),
        ],
        SelectedInstructionId(2),
        keys.return_unit,
    );
    verify_selected_function_invariants(&function).unwrap();

    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = NativeTarget::linux_x64();
    plan.entry = function.machine;
    plan.functions = vec![function].into();
    let program = selected_instructions::SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([7; 32]),
    };
    let source = selected_instruction_analyses::OwnedSelectedProgram::retain(&program);
    let budget =
        optimization_core::OptimizationWorkBudget::new(1024, 1024, 1024, 1024, 1024).unwrap();

    let err =
        crate::selected_rewrites::branch_and_compare_rewrites::dead_compare::remove_dead_compare(
            &source,
            0,
            SelectedInstructionId(0),
            &env,
            budget,
        )
        .unwrap_err();
    assert_eq!(
        err,
        crate::selected_rewrites::branch_and_compare_rewrites::dead_compare::DeadCompareError::UnsupportedInstruction
    );
}

#[test]
fn word_rotate_needs_complementary_shifts_and_a_proved_zero_high_half() {
    use SelectedInstructionKind as Kind;
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let unary = keys.extend_integer_word;
        let class = environment.constraint(unary).unwrap().operands[0].class;
        let instruction = |index, kind, key, registers: &[u32]| {
            mk_inst(
                index,
                kind,
                key,
                environment.constraint(key).unwrap(),
                registers,
            )
        };
        let example = |shift: u8| {
            let mut registers = vec![entry_param_vreg(0, class, 0)];
            registers
                .extend((1..=5).map(|id| result_vreg(id, class, SelectedInstructionId(id - 1))));
            base_function(
                Vec::new(),
                registers,
                vec![
                    instruction(0, Kind::ZeroExtendU32, unary, &[0, 1]),
                    instruction(1, Kind::ShiftRightU64Immediate { shift }, unary, &[1, 2]),
                    instruction(
                        2,
                        Kind::ShiftLeftI64Immediate { shift: 32 - shift },
                        unary,
                        &[1, 3],
                    ),
                    instruction(3, Kind::ZeroExtendU32, unary, &[3, 4]),
                    instruction(4, Kind::BitwiseOrI64, keys.subtract_i64, &[2, 4, 5]),
                ],
                SelectedInstructionId(5),
                keys.return_unit,
            )
        };
        let fold = |mut function: SelectedFunction, explicit, repeated| {
            super::super::cleanup_passes::fold_known_widths(
                &mut function,
                &environment,
                &keys,
                |register| repeated == Some(register),
                None,
                explicit,
            );
            function.blocks[0].instructions[4].clone()
        };
        for shift in 1..32 {
            let result = fold(example(shift), true, None);
            assert_eq!(
                result.kind,
                Kind::RotateRightI32Immediate { shift },
                "{target:?}"
            );
            assert_eq!(result.operands[0].virtual_register, VirtualRegisterId(1));
            assert_eq!(result.operands[1].virtual_register, VirtualRegisterId(5));
        }
        let mut reversed = example(7);
        reversed.blocks[0].instructions.swap(1, 2);
        reversed.blocks[0].instructions[4] =
            instruction(4, Kind::BitwiseOrI64, keys.subtract_i64, &[4, 2, 5]);
        assert_eq!(
            fold(reversed, true, None).kind,
            Kind::RotateRightI32Immediate { shift: 7 }
        );

        let mut unknown = example(7);
        unknown.blocks[0].instructions[0] = instruction(0, Kind::CopyI64, keys.copy_i64, &[0, 1]);
        let mut different = example(7);
        different.blocks[0].instructions[2].operands[0].virtual_register = VirtualRegisterId(0);
        let mut wrong_count = example(7);
        wrong_count.blocks[0].instructions[2].kind = Kind::ShiftLeftI64Immediate { shift: 24 };
        let mut unmasked = example(7);
        unmasked.blocks[0].instructions[3] = instruction(3, Kind::CopyI64, keys.copy_i64, &[3, 4]);
        for refused in [unknown, different, wrong_count, unmasked, example(0)] {
            assert_eq!(fold(refused, true, None).kind, Kind::BitwiseOrI64);
        }
        assert_eq!(fold(example(7), false, None).kind, Kind::BitwiseOrI64);
        for register in 1..=4 {
            assert_eq!(
                fold(example(7), true, Some(VirtualRegisterId(register))).kind,
                Kind::BitwiseOrI64
            );
        }
    }
}
