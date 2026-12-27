// Tests for DCE, copy propagation, GPR-pair round-trip elimination, dead local
// store and zero-init elision, baseline addressing deferral, foreign-call
// scalar home preservation, and atomic/fence barriers.

use super::*;

#[test]
fn licm_preserves_edge_transfer_and_tied_definitions_inside_loop() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let mat_row = env.constraint(mat_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr_class = mat_row.operands[0].class;

    let cond = VirtualRegisterId(0);
    let p_merge = VirtualRegisterId(1);
    let edge_arg = VirtualRegisterId(2);
    let back_arg = VirtualRegisterId(3);
    let hoisted_const = VirtualRegisterId(4);

    let vregs = vec![
        VirtualRegister {
            id: cond,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_merge,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(4),
                parameter_index: 0,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: edge_arg,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(10),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: back_arg,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(11),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: hoisted_const,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(12),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk_mat = |id: u32, dst: VirtualRegisterId, val: i64| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::for_sign(IntegerSign::Signed, val as i128).unwrap(),
        },
        constraint: mat_key,
        operands: (vec![op_from(mat_row, 0, dst)]).into(),
        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
        clobbers: (mat_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_jump =
        |id: u32, target: u32, src_blk: u64, edge: u64, bindings: Vec<SelectedValueBinding>| {
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(target),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(src_blk).unwrap(),
                    psi_edge: Some(EdgeId::new(edge).unwrap()),
                    structural_case: None,
                    bindings,
                    structural_bindings: vec![],
                    work: vec![],
                },
            }
        };
    let binding = |arg: VirtualRegisterId, arg_sv: u64| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(arg_sv).unwrap(),
            parameter: ValueId::new(2).unwrap(),
            scalar_type: i64_ty(),
        },
        transport: SelectedValueTransport::Registers {
            argument: arg,
            parameter: p_merge,
        },
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    func.blocks = SelectedBlocks::from(vec![
        // Block 0 (preheader) -> Block 1 (loop header)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![],
            terminator: mk_jump(1, 1, 2, 1, vec![]),
        },
        // Block 1 (loop header): branch -> Block 2 (const branch) or Block 3 (alt branch)
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2: defines `edge_arg` (edge-transfer arg) and `hoisted_const` (plain loop-invariant)
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![mk_mat(10, edge_arg, 7), mk_mat(12, hoisted_const, 42)],
            terminator: mk_jump(13, 4, 5, 4, vec![binding(edge_arg, 3)]),
        },
        // Block 3: defines `back_arg` -> Block 4
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![mk_mat(11, back_arg, 9)],
            terminator: mk_jump(14, 4, 5, 5, vec![binding(back_arg, 4)]),
        },
        // Block 4 (merge inside loop): backedge to Block 1 or exit Block 5
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(15),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(6).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(5),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(6).unwrap(),
                    psi_edge: Some(EdgeId::new(7).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 5 (exit)
        SelectedBlock {
            id: SelectedBlockId(5),
            origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(16),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(8).unwrap(),
            },
        },
    ]);

    let vec128_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    super::licm::hoist_loop_invariants(&mut func, &env, vec128_class, |_| 0, |_| false);

    // Plain `hoisted_const` moves to preheader Block 0, whereas `edge_arg` must
    // stay inside Block 2 so its live range never overlaps `p_merge` in Block 4.
    let preheader_ids: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.id).collect();
    let block2_ids: Vec<_> = func.blocks[2].instructions.iter().map(|i| i.id).collect();
    assert_eq!(preheader_ids, vec![SelectedInstructionId(12)]);
    assert_eq!(block2_ids, vec![SelectedInstructionId(10)]);
}

#[test]
fn folds_boolean_branches_for_immediate_one_not_chain_and_less_or_equal() {
    use selected_instructions::{SelectedSuccessor, SelectedSuccessorRole};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let cmp_key = keys.compare_i64;
    let cmpz_key = keys.compare_i64_zero;
    let cmp_imm_key = keys.compare_i64_immediate;
    let mat_key = keys.materialize_boolean;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let cmp_row = env.constraint(cmp_key).unwrap();
    let cmpz_row = env.constraint(cmpz_key).unwrap();
    let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;

    let v_lhs = VirtualRegisterId(0);
    let v_rhs = VirtualRegisterId(1);
    let v_cmp = VirtualRegisterId(2);
    let v_not = VirtualRegisterId(3);
    let mk_vreg = |id: VirtualRegisterId, origin: VirtualRegisterOrigin| VirtualRegister {
        id,
        class: gpr_class,
        scalar_type: i64_ty(),
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let make_vregs = || {
        vec![
            mk_vreg(
                v_lhs,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                v_rhs,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            mk_vreg(
                v_cmp,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            mk_vreg(
                v_not,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
        ]
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let succ = |blk: u32, src: u64, edge: u64| SelectedSuccessor {
        block: SelectedBlockId(blk),
        role: SelectedSuccessorRole::Semantic,
        source_target: BlockId::new(src).unwrap(),
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    };
    let ret_block = |blk: u32, src: u64, id: u32, edge: u64| SelectedBlock {
        id: SelectedBlockId(blk),
        origin: SelectedBlockOrigin::Source(BlockId::new(src).unwrap()),
        instructions: vec![],
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: ret_key,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(edge).unwrap(),
        },
    };

    // Case 1: CompareI64 + MaterializeBooleanI64LessOrEqual -> BooleanNot -> CompareI64Immediate(1)
    // Double inversion cancels out: `true_is_when_zero` becomes false, yielding direct
    // `ConditionalBranchI64LessThan` with swapped operands `(v_rhs, v_lhs)`.
    let mut func_swap = base_function(
        vec![],
        make_vregs(),
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func_swap.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64,
                    cmp_key,
                    cmp_row,
                    &[v_lhs, v_rhs],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::MaterializeBooleanI64LessOrEqual,
                    mat_key,
                    mat_row,
                    &[v_cmp],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::CompareI64Zero,
                    cmpz_key,
                    cmpz_row,
                    &[v_cmp],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    mat_key,
                    mat_row,
                    &[v_not],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_not],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: succ(1, 2, 1),
                when_zero: succ(2, 3, 2),
            },
        },
        ret_block(1, 2, 10, 3),
        ret_block(2, 3, 11, 4),
    ]
    .into();
    assert!(super::cleanup::fold_boolean_branches(
        &mut func_swap,
        &env,
        |_| false
    ));
    assert_eq!(func_swap.blocks[0].instructions.len(), 1);
    assert_eq!(
        func_swap.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[0].virtual_register,
        v_rhs
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[1].virtual_register,
        v_lhs
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[0].operand,
        cmp_row.operands[0].operand
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[1].operand,
        cmp_row.operands[1].operand
    );
    assert!(matches!(
        func_swap.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchI64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));

    // Case 2: CompareI64Immediate(15) + MaterializeBooleanU64LessOrEqual -> CompareI64Immediate(1)
    // Safe fallthrough inversion swaps `when_nonzero` and `when_zero`, bumping immediate to `16`.
    let mut func_bump = base_function(
        vec![],
        make_vregs(),
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func_bump.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(15),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_lhs],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                    mat_key,
                    mat_row,
                    &[v_cmp],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_cmp],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: Default::default(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: succ(1, 2, 1),
                when_zero: succ(2, 3, 2),
            },
        },
        ret_block(1, 2, 10, 3),
        ret_block(2, 3, 11, 4),
    ]
    .into();
    assert!(super::cleanup::fold_boolean_branches(
        &mut func_bump,
        &env,
        |_| false
    ));
    assert_eq!(func_bump.blocks[0].instructions.len(), 1);
    assert_eq!(
        func_bump.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(16),
        }
    );
    assert!(matches!(
        func_bump.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));
}

#[test]
fn scalar_unsigned_immediate_limit_queries_target_architecture() {
    let aarch64 =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let x86_64 =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();

    assert!(aarch64.admits_scalar_unsigned_immediate(4095));
    assert!(aarch64.admits_scalar_unsigned_immediate(4096));
    assert!(aarch64.admits_scalar_unsigned_immediate(4095 << 12));
    assert!(!aarch64.admits_scalar_unsigned_immediate(4097));
    assert!(!aarch64.admits_scalar_unsigned_immediate(4096 << 12));
    assert!(!aarch64.admits_scalar_unsigned_immediate(u64::MAX));

    assert!(x86_64.admits_scalar_unsigned_immediate(4096));
    assert!(x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64));
    assert!(!x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64 + 1));
}

/// `ScalarFloatCompareFlags` has no explicit `Def` operand (only implicit `nzcv`),
/// so `dce_and_copy_prop` must never delete it or the float arithmetic feeding it.
/// Regression test for `#10009` miscompiling sequential AArch64 `fcmp` + `b.lo`
/// branches (e.g. `sin_f64_unchecked::reduce`).
#[test]
fn dce_preserves_scalar_float_compare_flags_before_conditional_branches() {
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedSuccessor,
        SelectedSuccessorRole,
    };
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fcmp_flags_key = keys.scalar_float_compare_flags.unwrap();
    let fbin_key = keys.scalar_float_binary_reg.unwrap();
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fcmp_row = env.constraint(fcmp_flags_key).unwrap();
    let fbin_row = env.constraint(fbin_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let vec_class = fcmp_row.operands[0].class;

    let v_x = VirtualRegisterId(0);
    let v_k = VirtualRegisterId(1);
    let v_pi = VirtualRegisterId(2);
    let v_one = VirtualRegisterId(3);
    let v_hi = VirtualRegisterId(4);
    let v_dead = VirtualRegisterId(5);
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let mk_vreg = |id: VirtualRegisterId, origin: VirtualRegisterOrigin| VirtualRegister {
        id,
        class: vec_class,
        scalar_type: f64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let succ = |blk: u32, src: u64, edge: u64| SelectedSuccessor {
        block: SelectedBlockId(blk),
        role: SelectedSuccessorRole::Semantic,
        source_target: BlockId::new(src).unwrap(),
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    };
    let br_lt =
        |id: u32, less: u32, not_less: u32| SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                constraint: br_key,
                operands: Default::default(),
                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                implicit_defs: Default::default(),
                clobbers: (br_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_less: succ(less, (less + 1) as u64, (id * 2) as u64),
            when_not_less: succ(not_less, (not_less + 1) as u64, (id * 2 + 1) as u64),
        };

    // Block 0: hi = pi * k; dead = x * pi; fcmp(k, 1.0); b.lo -> Block 2 else Block 1
    // Block 1: fcmp(hi, x); b.lo -> Block 0 (loop) else Block 2
    // Block 2: return
    let mut func = base_function(
        vec![],
        vec![
            mk_vreg(
                v_x,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                v_k,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            mk_vreg(
                v_pi,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
            ),
            mk_vreg(
                v_one,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(4).unwrap(),
                    parameter_index: 3,
                },
            ),
            mk_vreg(
                v_hi,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
            mk_vreg(
                v_dead,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(6).unwrap(),
                },
            ),
        ],
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::ScalarFloatBinaryReg {
                        form: IeeeFloatArithmeticForm {
                            operation: IeeeFloatArithmeticOperation::Multiply,
                            format: IeeeFloatFormat::Binary64,
                        },
                    },
                    fbin_key,
                    fbin_row,
                    &[v_pi, v_k, v_hi],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::ScalarFloatBinaryReg {
                        form: IeeeFloatArithmeticForm {
                            operation: IeeeFloatArithmeticOperation::Multiply,
                            format: IeeeFloatFormat::Binary64,
                        },
                    },
                    fbin_key,
                    fbin_row,
                    &[v_x, v_pi, v_dead],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::ScalarFloatCompareFlags {
                        format: IeeeFloatFormat::Binary64,
                    },
                    fcmp_flags_key,
                    fcmp_row,
                    &[v_k, v_one],
                ),
            ],
            terminator: br_lt(10, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                3,
                SelectedInstructionKind::ScalarFloatCompareFlags {
                    format: IeeeFloatFormat::Binary64,
                },
                fcmp_flags_key,
                fcmp_row,
                &[v_hi, v_x],
            )],
            terminator: br_lt(11, 0, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(12),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(30).unwrap(),
            },
        },
    ]
    .into();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );

    // Block 0 must keep `hi = pi * k` and `fcmp(k, 1.0)`, while dropping `dead = x * pi`.
    assert_eq!(func.blocks[0].instructions.len(), 2);
    assert_eq!(func.blocks[0].instructions[0].id, SelectedInstructionId(0));
    assert_eq!(
        func.blocks[0].instructions[1].kind,
        SelectedInstructionKind::ScalarFloatCompareFlags {
            format: IeeeFloatFormat::Binary64,
        }
    );
    // Block 1 must keep `fcmp(hi, x)`.
    assert_eq!(func.blocks[1].instructions.len(), 1);
    assert_eq!(
        func.blocks[1].instructions[0].kind,
        SelectedInstructionKind::ScalarFloatCompareFlags {
            format: IeeeFloatFormat::Binary64,
        }
    );
}

#[test]
fn dce_eliminates_dead_frame_address_and_edge_copy_by_transferring_provenance_to_block_host() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{
        SelectedInstructionProvenanceData, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::OperationId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let copy_key = keys.copy_i64;
    let load128_key = keys.packed_load_128.unwrap();
    let add_reg_key = keys.packed_add_i16x8_reg.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let copy_row = env.constraint(copy_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let add_reg_row = env.constraint(add_reg_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();

    let gp_class = copy_row.operands[0].class;
    let vec_class = add_reg_row.operands[2].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let op_fa = OperationId::new(10).unwrap();
    let op_cont = OperationId::new(11).unwrap();
    let folded_edge = EdgeId::new(7).unwrap();
    let ret_edge = EdgeId::new(8).unwrap();
    let b0_src = BlockId::new(1).unwrap();

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let dead_fa_ptr = VirtualRegisterId(2);
    let dead_edge_copy = VirtualRegisterId(3);
    let v_in = VirtualRegisterId(4);
    let v_sum = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_fa_ptr,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_edge_copy,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_in,
            scalar_type: u128_ty,
            class: vec_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            scalar_type: u128_ty,
            class: vec_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(6).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        }],
        vregs,
        vec![],
        SelectedInstructionId(99),
        ret_key,
    );
    func.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0_src),
            instructions: vec![
                // Dead FrameAddress carrying work provenance, read only by dead_edge_copy.
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: (vec![op_from(fa_row, 0, dead_fa_ptr)]).into(),
                    implicit_uses: (fa_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (fa_row.implicit_defs.as_slice()).into(),
                    clobbers: (fa_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            operations: vec![op_fa],
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Operation(op_fa),
                                units: 1,
                            }],
                            ..Default::default()
                        },
                    ),
                },
                // Dead CopyI64 carrying edge provenance (as emitted by EdgeTransfer folding).
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: (vec![
                        op_from(copy_row, 0, dead_fa_ptr),
                        op_from(copy_row, 1, dead_edge_copy),
                    ])
                    .into(),
                    implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                    clobbers: (copy_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            edges: vec![folded_edge],
                            ..Default::default()
                        },
                    ),
                },
                // Live promoted NEON instructions that serve as the block provenance host.
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    constraint: load128_key,
                    operands: (vec![
                        op_from(load128_row, 0, ext_in),
                        op_from(load128_row, 1, v_in),
                    ])
                    .into(),
                    implicit_uses: (load128_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (load128_row.implicit_defs.as_slice()).into(),
                    clobbers: (load128_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::PackedAddI16x8Reg,
                    constraint: add_reg_key,
                    operands: (vec![
                        op_from(add_reg_row, 0, v_in),
                        op_from(add_reg_row, 1, v_in),
                        op_from(add_reg_row, 2, v_sum),
                    ])
                    .into(),
                    implicit_uses: (add_reg_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (add_reg_row.implicit_defs.as_slice()).into(),
                    clobbers: (add_reg_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    constraint: store128_key,
                    operands: (vec![
                        op_from(store128_row, 0, ext_out),
                        op_from(store128_row, 1, v_sum),
                    ])
                    .into(),
                    implicit_uses: (store128_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (store128_row.implicit_defs.as_slice()).into(),
                    clobbers: (store128_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            // OperationContinuation terminator forbids attaching work/edges to the terminator.
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            operations: vec![op_cont],
                            ..Default::default()
                        },
                    ),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::OperationContinuation { operation: op_cont },
                    source_target: b0_src,
                    psi_edge: None,
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Operation {
                source: b0_src,
                operation: op_cont,
            },
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: ret_edge,
            },
        },
    ]
    .into();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );

    assert!(
        func.blocks[0].instructions.iter().all(|i| !matches!(
            i.kind,
            SelectedInstructionKind::FrameAddress { .. } | SelectedInstructionKind::CopyI64
        )),
        "both dead CopyI64 (edge provenance) and dead FrameAddress (work provenance) must be eliminated"
    );
    // Terminator must remain clean (empty work and edges) for OperationContinuation validity.
    let SelectedTerminator::Jump {
        instruction: term_inst,
        ..
    } = &func.blocks[0].terminator
    else {
        panic!("expected Jump terminator");
    };
    assert!(term_inst.provenance.work.is_empty());
    assert!(term_inst.provenance.edges.is_empty());
    // Surviving host instruction must carry both the transferred work and folded edge.
    let host = func.blocks[0].instructions.last().unwrap();
    assert!(host.provenance.edges.contains(&folded_edge));
    assert!(host.provenance.operations.contains(&op_fa));
    assert_eq!(host.provenance.work.len(), 1);
}

#[test]
fn gpr_pair_vec_lane_provenance_cleared_across_call_prevents_vector_live_across_call() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let to_lo_key = keys.packed_to_gpr64.unwrap();
    let to_hi_key = keys.packed_high_to_gpr64.unwrap();
    let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
    let call_key = keys.call_unit[0];
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let to_lo_row = env.constraint(to_lo_key).unwrap();
    let to_hi_row = env.constraint(to_hi_key).unwrap();
    let from_pair_row = env.constraint(from_pair_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();

    let gp_class = to_lo_row.operands[1].class;
    let vec_class = load128_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let v_in = VirtualRegisterId(2);
    let g_lo = VirtualRegisterId(3);
    let g_hi = VirtualRegisterId(4);
    let v_after = VirtualRegisterId(5);

    let mk_param = |id: VirtualRegisterId, parameter_index: usize, val: u64| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index,
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, inst: u32, val: u64, is_vec: bool| VirtualRegister {
        id,
        scalar_type: if is_vec { u128_ty } else { i64_ty() },
        class: if is_vec { vec_class } else { gp_class },
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let vregs = vec![
        mk_param(ext_in, 0, 1),
        mk_param(ext_out, 1, 2),
        mk_res(v_in, 0, 3, true),
        mk_res(g_lo, 1, 4, false),
        mk_res(g_hi, 2, 5, false),
        mk_res(v_after, 4, 6, true),
    ];

    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_in, v_in],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::PackedToGpr64,
            to_lo_key,
            to_lo_row,
            &[v_in, g_lo],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::PackedHighToGpr64,
            to_hi_key,
            to_hi_row,
            &[v_in, g_hi],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            call_key,
            call_row,
            &[],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::PackedFromGpr64Pair,
            from_pair_key,
            from_pair_row,
            &[g_lo, g_hi, v_after],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            store128_row,
            &[ext_out, v_after],
        ),
    ];

    let mut funcs = vec![base_function(
        vec![],
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    )];

    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedFromGpr64Pair)),
        "PackedFromGpr64Pair after CallUnit must not be folded back to pre-call VECTOR128 register: {kinds:?}"
    );
}

#[test]
fn dead_local_store_elimination_preserves_stores_read_by_direct_frame_loads() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let store64_key = keys.store64.unwrap();
        let store32_frame_key = keys.store32_frame.unwrap();
        let load64_frame_key = keys.load64_frame.unwrap();
        let load32_frame_key = keys.load32_frame.unwrap();
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;

        let store64_row = env.constraint(store64_key).unwrap();
        let store32_frame_row = env.constraint(store32_frame_key).unwrap();
        let load64_frame_row = env.constraint(load64_frame_key).unwrap();
        let load32_frame_row = env.constraint(load32_frame_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gpr = store64_row.operands[0].class;

        let mk_param = |id: VirtualRegisterId, parameter_index: usize, val: u64| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index,
                source_value: ValueId::new(val).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_res = |id: VirtualRegisterId, inst: u32, val: u64| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst),
                source_value: ValueId::new(val).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (vregs
                .iter()
                .enumerate()
                .map(|(i, &r)| op_from(row, i, r))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let run_case = |read_back: bool| -> Vec<SelectedInstructionKind> {
            let ext_out = VirtualRegisterId(1);
            let val64 = VirtualRegisterId(2);
            let val32 = VirtualRegisterId(3);
            let loaded64 = VirtualRegisterId(4);
            let loaded32 = VirtualRegisterId(5);
            let slot = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            };
            let mut vregs = vec![
                mk_param(ext_out, 0, 1),
                mk_param(val64, 1, 2),
                mk_param(val32, 2, 3),
            ];
            let mut insts = vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    store64_key,
                    store64_row,
                    &[val64],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::Store32Frame {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 8,
                    },
                    store32_frame_key,
                    store32_frame_row,
                    &[val32],
                ),
            ];
            if read_back {
                vregs.push(mk_res(loaded64, 3, 4));
                vregs.push(mk_res(loaded32, 4, 5));
                insts.extend([
                    mk_inst(
                        3,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[loaded64],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::Load32Frame {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 8,
                        },
                        load32_frame_key,
                        load32_frame_row,
                        &[loaded32],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        store_key,
                        store_row,
                        &[ext_out, loaded64],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::Store {
                            byte_offset: 8,
                            byte_size: 4,
                        },
                        store_key,
                        store_row,
                        &[ext_out, loaded32],
                    ),
                ]);
            }
            let mut funcs = vec![base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                vregs,
                insts,
                SelectedInstructionId(7),
                ret_key,
            )];
            promote_and_simplify(&mut funcs, &env).unwrap();
            funcs[0].blocks[0]
                .instructions
                .iter()
                .map(|i| i.kind)
                .collect()
        };

        // Positive twin: direct frame loads keep the preceding local stores live.
        let live_kinds = run_case(true);
        assert!(
            live_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store64 { byte_offset: 0, .. })),
            "{target:?}: Store64 read by Load64Frame must not be deleted as dead: {live_kinds:?}"
        );
        assert!(
            live_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store32Frame { byte_offset: 8, .. }
            )),
            "{target:?}: Store32Frame read by Load32Frame must not be deleted as dead: {live_kinds:?}"
        );

        // Negative twin: local stores with no subsequent direct or indirect read are dead.
        let dead_kinds = run_case(false);
        assert!(
            !dead_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store64 { .. })),
            "{target:?}: unread Store64 should still be eliminated: {dead_kinds:?}"
        );
        assert!(
            !dead_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store32Frame { .. })),
            "{target:?}: unread Store32Frame should still be eliminated: {dead_kinds:?}"
        );
    }
}

/// `normalize_baseline_addressing` must defer folding when
/// `SelectedPackedVectorPromotion` is selected so `FrameAddress + Load`
/// stays canonical for scalar replacement and dead local store elimination,
/// while still folding baseline builds that do not select promotion.
#[test]
fn baseline_addressing_defers_for_packed_promotion_so_local_slots_promote_while_baseline_folds() {
    use optimization_core::{Optimization, OptimizationSelections, OptimizationUnitIdentity};
    use selected_instructions::{
        FrameStorageSlotId, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedProgram, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use std::sync::Arc;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let store64_key = keys.store64.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let store64_row = env.constraint(store64_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gp_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;

        let slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let ext_out = VirtualRegisterId(0);
        let val64 = VirtualRegisterId(1);
        let slot_ptr = VirtualRegisterId(2);
        let loaded64 = VirtualRegisterId(3);

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (regs
                .iter()
                .enumerate()
                .map(|(i, r)| op_from(row, i, *r))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let make_program = || {
            let func = base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                vec![
                    VirtualRegister {
                        id: ext_out,
                        scalar_type: i64_ty(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: val64,
                        scalar_type: i64_ty(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 1,
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: slot_ptr,
                        scalar_type: i64_ty(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: ValueId::new(3).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: loaded64,
                        scalar_type: i64_ty(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: ValueId::new(4).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
                vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        store64_key,
                        store64_row,
                        &[val64],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        fa_key,
                        fa_row,
                        &[slot_ptr],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        load64_key,
                        load64_row,
                        &[slot_ptr, loaded64],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        store_key,
                        store_row,
                        &[ext_out, loaded64],
                    ),
                ],
                SelectedInstructionId(5),
                ret_key,
            );
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = target;
            plan.entry = func.machine;
            plan.functions = vec![func].into();
            SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: OptimizationUnitIdentity::from_bytes([9; 32]),
            }
        };

        // Positive twin: when SelectedPackedVectorPromotion is selected (even
        // alongside SelectedScalarCleanup), normalize_baseline_addressing
        // leaves FrameAddress + Load64 canonical so promote_and_simplify
        // eliminates the entire local-slot round-trip.
        let mut promoted = make_program();
        let promoted_sel = OptimizationSelections::new([
            Optimization::SelectedPackedVectorPromotion,
            Optimization::SelectedScalarCleanup,
        ])
        .unwrap();
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut promoted,
            &env,
            &promoted_sel,
        )
        .unwrap();
        assert!(
            !promoted.plan.functions[0].blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::Load64Frame { .. })),
            "{target:?}: normalize_baseline_addressing must defer Load64Frame folding when SelectedPackedVectorPromotion is selected"
        );
        let mut funcs: Vec<_> = promoted.plan.functions.iter().cloned().collect();
        promote_and_simplify(&mut funcs, &env).unwrap();
        let kinds: Vec<_> = funcs[0].blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
                    | SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
            )),
            "{target:?}: promote_and_simplify should eliminate the local-slot round-trip: {kinds:?}"
        );
        assert_eq!(
            funcs[0].blocks[0].instructions.len(),
            1,
            "{target:?}: only the external store should survive: {kinds:?}"
        );

        // Empty selection twin: leaves FrameAddress + Load64 literally untouched.
        let mut empty = make_program();
        let before_empty = Arc::clone(&empty.plan);
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut empty,
            &env,
            &OptimizationSelections::default(),
        )
        .unwrap();
        assert!(
            Arc::ptr_eq(&before_empty, &empty.plan),
            "{target:?}: empty selection must skip normalize_baseline_addressing"
        );

        // Opt-in twin: SelectedScalarCleanup without SelectedPackedVectorPromotion
        // folds FrameAddress + Load64 into Load64Frame.
        let mut cleanup = make_program();
        let cleanup_sel =
            OptimizationSelections::new([Optimization::SelectedScalarCleanup]).unwrap();
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut cleanup,
            &env,
            &cleanup_sel,
        )
        .unwrap();
        assert!(
            cleanup.plan.functions[0].blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::Load64Frame { .. })),
            "{target:?}: SelectedScalarCleanup without SelectedPackedVectorPromotion must fold FrameAddress + Load64 into Load64Frame"
        );
    }
}

#[test]
fn entry_block_dead_zero_init_elides_full_overwrite_before_escape_and_preserves_partial_or_read() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let zero_vec_key = keys.packed_materialize_zero.expect("packed zero key");
        let pstore128_key = keys.packed_store_128.expect("packed store128 key");
        let store_key = keys.store.unwrap();
        let load64_key = keys.load64.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let zero_vec_row = env.constraint(zero_vec_key).unwrap();
        let pstore128_row = env.constraint(pstore128_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();

        let gp_class = fa_row.operands[0].class;
        let vec_class = zero_vec_row.operands[0].class;

        let slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let ext_out = VirtualRegisterId(0);
        let v0 = VirtualRegisterId(1);
        let v1 = VirtualRegisterId(2);
        let v2 = VirtualRegisterId(3);
        let v3 = VirtualRegisterId(4);
        let slot_ptr = VirtualRegisterId(5);
        let zero_vec = VirtualRegisterId(6);
        let loaded = VirtualRegisterId(7);

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (regs
                .iter()
                .enumerate()
                .map(|(i, r)| op_from(row, i, *r))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let make_func = |overwrite_all: bool, intervening_read: bool| {
            let mut vregs = vec![
                VirtualRegister {
                    id: ext_out,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v0,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 1,
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v1,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 2,
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v2,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 3,
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v3,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 4,
                        source_value: ValueId::new(5).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: slot_ptr,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(6).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: zero_vec,
                    scalar_type: i64_ty(),
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(7).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            let mut insts = vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[slot_ptr],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedMaterializeZero,
                    zero_vec_key,
                    zero_vec_row,
                    &[zero_vec],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    pstore128_key,
                    pstore128_row,
                    &[slot_ptr, zero_vec],
                ),
            ];
            if intervening_read {
                vregs.push(VirtualRegister {
                    id: loaded,
                    scalar_type: i64_ty(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(20),
                        source_value: ValueId::new(8).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                insts.push(mk_inst(
                    20,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[slot_ptr, loaded],
                ));
                insts.push(mk_inst(
                    21,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ext_out, loaded],
                ));
            }
            for (idx, (off, val)) in [(0, v0), (4, v1), (8, v2)].into_iter().enumerate() {
                insts.push(mk_inst(
                    4 + idx as u32,
                    SelectedInstructionKind::Store {
                        byte_offset: off,
                        byte_size: 4,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, val],
                ));
            }
            if overwrite_all {
                insts.push(mk_inst(
                    7,
                    SelectedInstructionKind::Store {
                        byte_offset: 12,
                        byte_size: 4,
                    },
                    store_key,
                    store_row,
                    &[slot_ptr, v3],
                ));
            }
            // Escape `slot_ptr` by storing the address itself to external memory.
            insts.push(mk_inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[ext_out, slot_ptr],
            ));
            base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                vregs,
                insts,
                SelectedInstructionId(99),
                ret_key,
            )
        };

        // Positive: all 16 bytes overwritten before escape -> zero-init elided.
        let mut full = vec![make_func(true, false)];
        promote_and_simplify(&mut full, &env).unwrap();
        assert!(
            !full[0].blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::PackedMaterializeZero
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore128Frame { .. }
            )),
            "{target:?}: fully overwritten local slot should elide dead zero-init: {:?}",
            full[0].blocks[0]
                .instructions
                .iter()
                .map(|i| i.kind)
                .collect::<Vec<_>>()
        );

        // Negative twin 1: partial overwrite (12 of 16 bytes) -> zero-init preserved.
        let mut partial = vec![make_func(false, false)];
        promote_and_simplify(&mut partial, &env).unwrap();
        assert!(
            partial[0].blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore128Frame { .. }
            )),
            "{target:?}: partially overwritten local slot must keep zero-init"
        );

        // Negative twin 2: intervening read before overwrite -> zero-init preserved.
        let mut read_before = vec![make_func(true, true)];
        promote_and_simplify(&mut read_before, &env).unwrap();
        assert!(
            read_before[0].blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(
                    i.kind,
                    SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Frame { .. }
                )),
            "{target:?}: intervening read before overwrite must keep zero-init"
        );
    }
}

#[test]
fn unknown_slot_does_not_alias_unknown_gpr_via_match_gpr32_lane() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let addr_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let ret_key = keys.return_unit;

        let addr_row = env.constraint(addr_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();

        let gp_class = addr_row.operands[0].class;
        let vec_class = load128_row.operands[1].class;

        let slot_a = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let slot_b = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 1,
        };
        let ext_out = VirtualRegisterId(1);
        let ptr_a = VirtualRegisterId(2);
        let ptr_b = VirtualRegisterId(3);
        let unrelated_gpr = VirtualRegisterId(4);
        let vec_a = VirtualRegisterId(5);

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (regs
                .iter()
                .enumerate()
                .map(|(i, r)| op_from(row, i, *r))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let mk_res = |id: VirtualRegisterId, inst: u32, val: u64, is_vec: bool| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: if is_vec { vec_class } else { gp_class },
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst),
                source_value: ValueId::new(val).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };

        let vregs = vec![
            VirtualRegister {
                id: ext_out,
                scalar_type: i64_ty(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            mk_res(ptr_a, 1, 2, false),
            mk_res(ptr_b, 2, 3, false),
            mk_res(unrelated_gpr, 3, 4, false),
            mk_res(vec_a, 4, 5, true),
        ];
        // Loading 8 bytes from uninitialized/unknown `slot_b` records
        // `[SymByte::Unknown; 8]` in `gpr_bytes[unrelated_gpr]`. Loading 16
        // bytes from unknown `slot_a` must read `slot_a` via `PackedLoad128`
        // rather than matching `[SymByte::Unknown; 4]` lanes against
        // `unrelated_gpr` and splatting it via `PackedFromGpr64Pair`.
        let insts = vec![
            mk_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a),
                    byte_offset: 0,
                },
                addr_key,
                addr_row,
                &[ptr_a],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b),
                    byte_offset: 0,
                },
                addr_key,
                addr_row,
                &[ptr_b],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[ptr_b, unrelated_gpr],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[ptr_a, vec_a],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[ext_out, vec_a],
            ),
        ];

        let mut funcs = vec![base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 16,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                },
                SelectedLocalStorageSlot {
                    id: slot_b,
                    byte_size: 16,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_b),
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(6),
            ret_key,
        )];
        promote_and_simplify(&mut funcs, &env).unwrap();
        let kinds: Vec<_> = funcs[0].blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            !kinds.contains(&SelectedInstructionKind::PackedFromGpr64Pair),
            "{target:?}: unknown local slot must not alias unrelated unknown GPR via PackedFromGpr64Pair: {kinds:?}"
        );
        assert!(
            kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedLoad128Frame { .. }
            )),
            "{target:?}: unknown local slot must still be loaded from memory: {kinds:?}"
        );
    }
}

#[test]
fn dce_and_copy_prop_preserves_normalized_foreign_call_scalar_home_producer_copy() {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::OperationId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_key = keys.copy_i64;
    let add_key = keys.add_i64;
    let ret_key = keys.return_unit;
    let copy_row = env.constraint(copy_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let gp_class = copy_row.operands[0].class;

    let u32_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    let shape = ValueShape::integer(4, 4);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let placement = boundary_entry_plan.call.parameters[0].clone();

    let v_src = VirtualRegisterId(0);
    let v_pinned = VirtualRegisterId(1);
    let v_foreign_arg = VirtualRegisterId(2);
    let v_unpinned = VirtualRegisterId(3);
    let v_sum = VirtualRegisterId(4);

    let pinned_op = OperationId::new(8).unwrap();
    let unpinned_op = OperationId::new(9).unwrap();
    let foreign_op = OperationId::new(10).unwrap();
    let add_op = OperationId::new(11).unwrap();

    let vregs = vec![
        VirtualRegister {
            id: v_src,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(7).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_pinned,
            scalar_type: u32_ty,
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(9).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_foreign_arg,
            scalar_type: u32_ty,
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(9).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_unpinned,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(10).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(4),
                source_value: ValueId::new(11).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let prov = |op: OperationId, val: u64| {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op],
                values: vec![ValueId::new(val).unwrap()],
                ..Default::default()
            },
        )
    };

    let insts = vec![
        // Narrowing exact-cast CopyI64 pinned as a NormalizedForeignCall scalar home.
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: (vec![op_from(copy_row, 0, v_src), op_from(copy_row, 1, v_pinned)]).into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
            provenance: prov(pinned_op, 9),
        },
        // Foreign-call argument transport CopyI64 reading `v_pinned`.
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: (vec![
                op_from(copy_row, 0, v_pinned),
                op_from(copy_row, 1, v_foreign_arg),
            ])
            .into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
            provenance: prov(foreign_op, 9),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            constraint: ret_key,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: v_foreign_arg,
                access: RegisterOperandAccess::Use,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: prov(foreign_op, 9),
        },
        // Unrelated CopyI64 that should still copy-propagate into the add below.
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: (vec![
                op_from(copy_row, 0, v_src),
                op_from(copy_row, 1, v_unpinned),
            ])
            .into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
            provenance: prov(unpinned_op, 10),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: add_key,
            operands: (vec![
                op_from(add_row, 0, v_unpinned),
                op_from(add_row, 1, v_src),
                op_from(add_row, 2, v_sum),
            ])
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: prov(add_op, 11),
        },
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(5), ret_key);
    Arc::make_mut(&mut func.contracts)
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: SelectedInstructionId(2),
            invocation_site: semantic_vocabulary::InvocationSite::Operation(foreign_op),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap()
                    .into(),
                binding: target_vocabulary::NormalizedForeignCallBinding {
                    boundary_entry_plan,
                    mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                        stack: target_vocabulary::NativeBindingStack::Hosted,
                        locator: target::normalize_foreign_locator(
                            target::ForeignLocatorCandidate::PeByName {
                                library: b"kernel32.dll".to_vec(),
                                export: b"ReadFile".to_vec(),
                            },
                            target::TargetProfile::WindowsX64,
                        )
                        .unwrap(),
                        receipt: [0u8; 32],
                        requirement_identity: "ReadFile".into(),
                    },
                },
                scalar_arguments: vec![target_vocabulary::TargetUnitScalarCallArgument {
                    parameter_index: 0,
                    source: target_vocabulary::TargetUnitScalarArgumentSource::Home(
                        target_vocabulary::TargetUnitScalarHomeRequirement {
                            defining_operation: pinned_op,
                            source_value: ValueId::new(9).unwrap(),
                            scalar_type: u32_ty,
                            shape,
                        },
                    ),
                    placement,
                }]
                .into(),
                structural_arguments: std::sync::Arc::from([]),
                structural_indices: std::sync::Arc::from([]),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Unit,
                callbacks: std::sync::Arc::from([]),
            },
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });

    // Give the arithmetic after the call a live result. The graph can
    // eliminate its copy, but must keep the identical-looking home and
    // argument transport before the call.
    let mut selected = func.clone();
    let return_row = env.constraint(keys.return_i64).unwrap();
    let SelectedTerminator::Return { instruction, .. } = &mut selected.blocks[0].terminator else {
        unreachable!()
    };
    instruction.constraint = keys.return_i64;
    instruction.kind = SelectedInstructionKind::ReturnScalar;
    instruction.operands = (make_test_return_operands(return_row, v_sum)).into();
    instruction.implicit_uses = (return_row.implicit_uses.clone()).into();
    instruction.implicit_defs = (return_row.implicit_defs.clone()).into();
    instruction.clobbers = (return_row.clobbers.clone()).into();
    promote_and_simplify(std::slice::from_mut(&mut selected), &env).unwrap();
    assert_eq!(selected.blocks[0].instructions.len(), 4);
    assert_eq!(
        selected.blocks[0].instructions[..3],
        func.blocks[0].instructions[..3]
    );
    assert_eq!(
        selected.normalized_foreign_calls,
        func.normalized_foreign_calls
    );

    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(&func);
    crate::selected_rewrites::vector_promotion::cleanup::DceScratch::default().run(
        &mut func,
        crate::selected_rewrites::vector_promotion::cleanup::DceInputs {
            slot_sizes: &super::SlotMap::new(),
            non_escaping_slots: &super::FlatSet::new(),
            structural_edge_read_slots: &super::FlatMap::new(),
            allow_store_forwarding: false,
        },
        &|v| multi_def.contains(&v),
        &|_| false,
    );

    let block_insts = &func.blocks[0].instructions;
    let pinned_copy = block_insts
        .iter()
        .find(|i| i.id == SelectedInstructionId(0))
        .expect("foreign-call scalar home producer CopyI64 must survive DCE and copy propagation");
    assert_eq!(pinned_copy.provenance.operations, vec![pinned_op]);
    let arg_transport = block_insts
        .iter()
        .find(|i| i.id == SelectedInstructionId(1))
        .expect("foreign-call argument transport CopyI64 must remain");
    assert_eq!(
        arg_transport.operands[0].virtual_register, v_pinned,
        "foreign-call argument transport must still read the pinned scalar home producer"
    );
    assert!(
        !block_insts.iter().any(|i| i.id == SelectedInstructionId(3)),
        "unrelated CopyI64 should still be copy-propagated and eliminated"
    );
}

#[test]
fn aarch64_atomic_and_fence_barriers_block_cse_dse_and_licm() {
    use selected_instructions::{AtomicForm, AtomicOperation, AtomicWidth};

    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let atomic_load_key = keys.atomic_load.expect("aarch64 atomic_load key");
        let atomic_store_key = keys.atomic_store.expect("aarch64 atomic_store key");
        let atomic_fence_key = keys.atomic_fence.expect("aarch64 atomic_fence key");
        let store_key = keys.store.expect("aarch64 store key");
        let addr_off_key = keys.address_offset.expect("aarch64 address_offset key");
        let ret_key = keys.return_unit;

        let atomic_load_row = environment.constraint(atomic_load_key).unwrap();
        let atomic_store_row = environment.constraint(atomic_store_key).unwrap();
        let atomic_fence_row = environment.constraint(atomic_fence_key).unwrap();
        let store_row = environment.constraint(store_key).unwrap();
        let addr_off_row = environment.constraint(addr_off_key).unwrap();
        let gpr_class = store_row.operands[0].class;

        let load64_form = AtomicForm {
            operation: AtomicOperation::Load,
            width: AtomicWidth::Bits64,
        };
        let store64_form = AtomicForm {
            operation: AtomicOperation::Store,
            width: AtomicWidth::Bits64,
        };

        let make_param =
            |id: VirtualRegisterId, parameter_index: usize, value_id: u64| VirtualRegister {
                id,
                scalar_type: i64_ty(),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index,
                    source_value: ValueId::new(value_id).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            };
        let make_result = |id: VirtualRegisterId, inst_id: u32, value_id: u64| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst_id),
                source_value: ValueId::new(value_id).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         key: register_model::RegisterConstraintKey,
                         row: &RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (vregs
                .iter()
                .enumerate()
                .map(|(operand_index, &register)| op_from(row, operand_index, register))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let base_ptr = VirtualRegisterId(1);
        let value_a = VirtualRegisterId(2);
        let value_b = VirtualRegisterId(3);
        let addr_before = VirtualRegisterId(4);
        let addr_after = VirtualRegisterId(5);
        let atomic_loaded_1 = VirtualRegisterId(6);
        let atomic_loaded_2 = VirtualRegisterId(7);

        let vregs = vec![
            make_param(base_ptr, 0, 1),
            make_param(value_a, 1, 2),
            make_param(value_b, 2, 3),
            make_result(addr_before, 1, 4),
            make_result(addr_after, 3, 5),
            make_result(atomic_loaded_1, 4, 6),
            make_result(atomic_loaded_2, 5, 7),
        ];
        let insts = vec![
            make_inst(
                1,
                SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                addr_off_key,
                addr_off_row,
                &[base_ptr, addr_before],
            ),
            make_inst(
                2,
                SelectedInstructionKind::AtomicFence,
                atomic_fence_key,
                atomic_fence_row,
                &[],
            ),
            make_inst(
                3,
                SelectedInstructionKind::AddressOffset { byte_offset: 16 },
                addr_off_key,
                addr_off_row,
                &[base_ptr, addr_after],
            ),
            make_inst(
                4,
                SelectedInstructionKind::AtomicAccess { form: load64_form },
                atomic_load_key,
                atomic_load_row,
                &[addr_before, atomic_loaded_1],
            ),
            make_inst(
                5,
                SelectedInstructionKind::AtomicAccess { form: load64_form },
                atomic_load_key,
                atomic_load_row,
                &[addr_after, atomic_loaded_2],
            ),
            make_inst(
                6,
                SelectedInstructionKind::AtomicAccess { form: store64_form },
                atomic_store_key,
                atomic_store_row,
                &[base_ptr, value_a],
            ),
            make_inst(
                7,
                SelectedInstructionKind::AtomicAccess { form: store64_form },
                atomic_store_key,
                atomic_store_row,
                &[base_ptr, value_b],
            ),
            make_inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[base_ptr, atomic_loaded_1],
            ),
            make_inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[base_ptr, atomic_loaded_2],
            ),
        ];

        let mut functions = vec![base_function(
            Vec::new(),
            vregs,
            insts,
            SelectedInstructionId(99),
            ret_key,
        )];
        promote_and_simplify(&mut functions, &environment).unwrap();

        let remaining = &functions[0].blocks[0].instructions;
        let atomic_load_count = remaining
            .iter()
            .filter(|inst| inst.kind == SelectedInstructionKind::AtomicAccess { form: load64_form })
            .count();
        let atomic_store_count = remaining
            .iter()
            .filter(|inst| {
                inst.kind == SelectedInstructionKind::AtomicAccess { form: store64_form }
            })
            .count();
        let fence_count = remaining
            .iter()
            .filter(|inst| inst.kind == SelectedInstructionKind::AtomicFence)
            .count();
        assert_eq!(
            atomic_load_count, 2,
            "both AtomicAccess(Load) instructions must survive CSE/DCE on {target:?}"
        );
        assert_eq!(
            atomic_store_count, 2,
            "both AtomicAccess(Store) instructions must survive DSE/DCE on {target:?}"
        );
        assert_eq!(
            fence_count, 1,
            "AtomicFence must survive CSE/DCE on {target:?}"
        );
    }
}

#[test]
fn dce_does_not_attach_dead_obligations_to_foreign_call_result_normalization() {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::{BlockId, EdgeId, ObligationId, OperationId, ValueId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_key = keys.copy_i64;
    let mat_key = keys.materialize_i64;
    let branch_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let copy_row = env.constraint(copy_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let branch_row = env.constraint(branch_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();
    let gp_class = copy_row.operands[0].class;

    let shape = ValueShape::integer(8, 8);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::Aapcs64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(shape),
        },
    )
    .unwrap()
    .plan()
    .clone();

    let v_dead = VirtualRegisterId(0);
    let v_raw_ret = VirtualRegisterId(1);
    let v_norm_ret = VirtualRegisterId(2);

    let dead_op = OperationId::new(22).unwrap();
    let foreign_op = OperationId::new(34).unwrap();
    let dead_obl = ObligationId::new(1).unwrap();
    let ret_val = ValueId::new(31).unwrap();

    let vregs = vec![
        VirtualRegister {
            id: v_dead,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(20).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_raw_ret,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ret_val,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_norm_ret,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ret_val,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let insts = vec![
        // Dead instruction with an obligation in a ConditionalBranch block;
        // DCE prefers a non-call host over the branch terminator, but must
        // refuse the foreign-call result normalization CopyI64.
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(3),
            },
            constraint: mat_key,
            operands: (vec![op_from(mat_row, 0, v_dead)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![dead_op],
                    obligations: vec![dead_obl],
                    ..Default::default()
                },
            ),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::NormalizedForeignCall {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            },
            constraint: ret_key,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: v_raw_ret,
                access: RegisterOperandAccess::Def,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![foreign_op],
                    ..Default::default()
                },
            ),
        },
        // Scalar result normalization CopyI64: Stage 09 requires provenance.operations == [foreign_op].
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: (vec![
                op_from(copy_row, 0, v_raw_ret),
                op_from(copy_row, 1, v_norm_ret),
            ])
            .into(),
            implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![foreign_op],
                    values: vec![ret_val],
                    ..Default::default()
                },
            ),
        },
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(9), ret_key);
    let branch_inst = SelectedInstruction {
        id: SelectedInstructionId(3),
        kind: SelectedInstructionKind::ConditionalBranchZero,
        constraint: branch_key,
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register: v_norm_ret,
            access: RegisterOperandAccess::Use,
            class: gp_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: (branch_row.implicit_uses.as_slice()).into(),
        implicit_defs: (branch_row.implicit_defs.as_slice()).into(),
        clobbers: (branch_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let make_ret_block = |id: u32, inst_id: u32| SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(inst_id),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: ret_key,
                operands: Default::default(),
                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                clobbers: (ret_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(u64::from(id) + 10).unwrap(),
        },
    };
    func.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
        instruction: branch_inst,
        when_zero: selected_instructions::SelectedSuccessor {
            block: SelectedBlockId(1),
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
        when_nonzero: selected_instructions::SelectedSuccessor {
            block: SelectedBlockId(2),
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            source_target: BlockId::new(3).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(make_ret_block(1, 4));
    func.blocks.push(make_ret_block(2, 5));

    Arc::make_mut(&mut func.contracts)
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: SelectedInstructionId(1),
            invocation_site: semantic_vocabulary::InvocationSite::Operation(foreign_op),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap()
                    .into(),
                binding: target_vocabulary::NormalizedForeignCallBinding {
                    boundary_entry_plan,
                    mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                        stack: target_vocabulary::NativeBindingStack::Hosted,
                        locator: target::normalize_foreign_locator(
                            target::ForeignLocatorCandidate::ElfVersioned {
                                object: b"libX11.so.6".to_vec(),
                                symbol: b"XGetImage".to_vec(),
                                version: Vec::new(),
                            },
                            target::TargetProfile::LinuxArm64,
                        )
                        .unwrap(),
                        receipt: [0u8; 32],
                        requirement_identity: "XGetImage".into(),
                    },
                },
                scalar_arguments: std::sync::Arc::from([]),
                structural_arguments: std::sync::Arc::from([]),
                structural_indices: std::sync::Arc::from([]),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Scalar(
                    target_vocabulary::TargetUnitScalarHomeRequirement {
                        defining_operation: foreign_op,
                        source_value: ret_val,
                        scalar_type: i64_ty(),
                        shape,
                    },
                ),
                callbacks: std::sync::Arc::from([]),
            },
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });

    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(&func);
    crate::selected_rewrites::vector_promotion::cleanup::DceScratch::default().run(
        &mut func,
        crate::selected_rewrites::vector_promotion::cleanup::DceInputs {
            slot_sizes: &super::SlotMap::new(),
            non_escaping_slots: &super::FlatSet::new(),
            structural_edge_read_slots: &super::FlatMap::new(),
            allow_store_forwarding: false,
        },
        &|v| multi_def.contains(&v),
        &|_| false,
    );

    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(0)),
        "dead MaterializeI64 should be eliminated by DCE"
    );
    let norm_copy = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.id == SelectedInstructionId(2))
        .expect("foreign-call scalar result normalization CopyI64 must survive");
    assert_eq!(
        norm_copy.provenance.operations,
        vec![foreign_op],
        "foreign-call result normalization CopyI64 must not absorb dead operation provenance"
    );
    assert!(
        !norm_copy.provenance.has_any_obligations(),
        "foreign-call result normalization CopyI64 must not absorb dead obligations"
    );
    let term_prov = &terminator_instruction(&func.blocks[0].terminator).provenance;
    assert!(
        term_prov.operations.contains(&dead_op),
        "dead operation provenance should fall back to the block terminator"
    );
    assert!(
        term_prov.obligations.contains(&dead_obl),
        "dead obligation should fall back to the block terminator"
    );
}
