// Unit tests for scalar immediate folding.

use super::*;
use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
    SelectedInstructionProvenance, SelectedTerminator, VirtualRegister,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType, ValueId,
};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;

#[test]
fn fold_scalar_immediates_clears_masked_mod64_and_guards_work_barriers() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();
    let shl_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingShiftLeftI64)
        .unwrap();
    let shl_row = env.constraint(shl_key).unwrap();
    let gpr_class = mat_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, entry: bool| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin: if entry {
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                parameter_index: id as usize,
            }
        } else {
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id + 50),
                operand: 0,
            }
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst =
        |id: u32,
         key: RegisterConstraintKey,
         row: &RegisterInstructionConstraint,
         kind: SelectedInstructionKind,
         regs: &[VirtualRegisterId],
         provenance: SelectedInstructionProvenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, regs).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance,
        };
    let wrap = |instructions: Vec<SelectedInstruction>, num_vregs: u32| SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: (0..num_vregs).map(|id| mk_vreg(id, id < 2)).collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(99),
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
        }]),
    };

    // Case 1: overwriting `v2` after `BitwiseAndI64Mask { width: 6 }` must clear
    // `masked_mod64[v2]` so a later shift does not read the stale unmasked `v0`.
    let mut stale_mask = wrap(
        vec![
            mk_inst(
                1,
                keys.extend_integer_word,
                ext_row,
                SelectedInstructionKind::BitwiseAndI64Mask { width: 6 },
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
                SelectedInstructionProvenance::default(),
            ),
            mk_inst(
                2,
                keys.materialize_i64,
                mat_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(3),
                },
                &[VirtualRegisterId(2)],
                SelectedInstructionProvenance::default(),
            ),
            mk_inst(
                3,
                shl_key,
                shl_row,
                SelectedInstructionKind::WrappingShiftLeftI64,
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
                SelectedInstructionProvenance::default(),
            ),
        ],
        4,
    );
    fold_scalar_immediates(&mut stale_mask, &env, &keys, |_| false);
    assert_eq!(
        stale_mask.blocks[0].instructions[2].kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
        "overwritten shift count must not reuse stale masked_mod64 source"
    );

    // Case 2: folding a constant across an AtomicFence must not transfer work across it.
    let build_work_test = |with_fence: bool| {
        let op_id = OperationId::new(1).unwrap();
        let mut mat_prov = SelectedInstructionProvenance::default();
        mat_prov.operations.push(op_id);
        mat_prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op_id),
            units: 1,
        });
        let mut insts = vec![mk_inst(
            1,
            keys.materialize_i64,
            mat_row,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(4),
            },
            &[VirtualRegisterId(2)],
            mat_prov,
        )];
        if with_fence {
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::AtomicFence,
                constraint: keys.jump,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        insts.push(mk_inst(
            3,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::WrappingAddI64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ],
            SelectedInstructionProvenance::default(),
        ));
        wrap(insts, 4)
    };

    let mut plain = build_work_test(false);
    fold_scalar_immediates(&mut plain, &env, &keys, |_| false);
    assert!(
        plain.blocks[0].instructions[0].provenance.work.is_empty(),
        "without a barrier, folded constant work should transfer to consumer"
    );
    assert_eq!(plain.blocks[0].instructions[1].provenance.work.len(), 1);

    let mut fenced = build_work_test(true);
    fold_scalar_immediates(&mut fenced, &env, &keys, |_| false);
    assert_eq!(
        fenced.blocks[0].instructions[0].provenance.work.len(),
        1,
        "must not move folded constant work across an AtomicFence barrier"
    );
    assert!(fenced.blocks[0].instructions[2].provenance.work.is_empty());

    // Case 3: intervening trapping op (`ExactRemainderI64`) and `inlined_obligations`
    // must both block transferring folded constant work, and `inlined_obligations`
    // on `MaterializeI64` itself must keep its provenance on the constant definition.
    let mut mat_with_inlined_obl = build_work_test(false);
    mat_with_inlined_obl.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
    fold_scalar_immediates(&mut mat_with_inlined_obl, &env, &keys, |_| false);
    assert_eq!(
        mat_with_inlined_obl.blocks[0].instructions[0]
            .provenance
            .work
            .len(),
        1,
        "MaterializeI64 with inlined_obligations must retain its provenance"
    );
    assert!(
        mat_with_inlined_obl.blocks[0].instructions[1]
            .provenance
            .work
            .is_empty()
    );

    let mut mid_inlined_obl = build_work_test(false);
    let mut barrier_inst = mk_inst(
        2,
        keys.add_i64,
        add_row,
        SelectedInstructionKind::WrappingAddI64,
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(1),
        ],
        SelectedInstructionProvenance::default(),
    );
    barrier_inst.provenance.push_inlined_obligation(
        MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(1).unwrap(),
    );
    mid_inlined_obl.blocks[0]
        .instructions
        .insert(1, barrier_inst);
    fold_scalar_immediates(&mut mid_inlined_obl, &env, &keys, |_| false);
    assert_eq!(
        mid_inlined_obl.blocks[0].instructions[0]
            .provenance
            .work
            .len(),
        1,
        "must not move folded constant work across an intervening inlined_obligations barrier"
    );
    assert!(
        mid_inlined_obl.blocks[0].instructions[2]
            .provenance
            .work
            .is_empty()
    );

    let mut mid_trap = build_work_test(false);
    let trap_inst = mk_inst(
        2,
        keys.add_i64,
        add_row,
        SelectedInstructionKind::ExactRemainderI64 {
            obligation: semantic_vocabulary::ObligationId::new(2).unwrap(),
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(1),
        ],
        SelectedInstructionProvenance::default(),
    );
    mid_trap.blocks[0].instructions.insert(1, trap_inst);
    fold_scalar_immediates(&mut mid_trap, &env, &keys, |_| false);
    assert_eq!(
        mid_trap.blocks[0].instructions[0].provenance.work.len(),
        1,
        "must not move folded constant work across a trapping instruction"
    );
    assert!(
        mid_trap.blocks[0].instructions[2]
            .provenance
            .work
            .is_empty()
    );

    // Case 4: rewriting an instruction with non-empty `implicit_defs` must not drop
    // those `implicit_defs` when the replacement row does not define them.
    let mut imp_def_add = build_work_test(false);
    let flag_unit = env.constraint(keys.compare_i64).unwrap().implicit_defs[0];
    imp_def_add.blocks[0].instructions[1]
        .implicit_defs
        .push(flag_unit);
    fold_scalar_immediates(&mut imp_def_add, &env, &keys, |_| false);
    assert_eq!(
        imp_def_add.blocks[0].instructions[1].kind,
        SelectedInstructionKind::WrappingAddI64,
        "must not drop existing implicit_defs when folding WrappingAddI64 to immediate form"
    );

    // Case 5: boundary settlement between MaterializeI64 and consumer blocks work transfer.
    let mut settled = build_work_test(false);
    std::sync::Arc::make_mut(&mut settled.contracts)
        .boundary_settlements
        .push(selected_instructions::SelectedBoundarySettlement {
            block: SelectedBlockId(0),
            instruction_index: 1,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        });
    fold_scalar_immediates(&mut settled, &env, &keys, |_| false);
    assert_eq!(
        settled.blocks[0].instructions[0].provenance.work.len(),
        1,
        "must not move folded constant work across a boundary settlement"
    );
}

#[test]
fn self_identity_ops_fold_while_trapping_ops_fail_closed() {
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedFunctionContracts, TrappingForm,
        verify_selected_function_invariants,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target::NativeTarget;

    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr = sub_row.operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let run_case = |kind: SelectedInstructionKind| {
            let mut function = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(0),
                                source_value: ValueId::new(2).unwrap(),
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind,
                        constraint: keys.subtract_i64,
                        operands: (super::cleanup::make_operands(
                            sub_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                            ],
                        ))
                        .into(),
                        implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                        clobbers: (sub_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::ReturnScalar,
                            constraint: keys.return_i64,
                            operands: (super::cleanup::make_operands(
                                ret_row,
                                &[VirtualRegisterId(1)],
                            ))
                            .into(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            fold_scalar_immediates(&mut function, &env, &keys, |_| false);
            verify_selected_function_invariants(&function).unwrap();
            function.blocks[0].instructions[0].kind
        };

        assert_eq!(
            run_case(SelectedInstructionKind::WrappingSubtractI64),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0)
            },
            "{target:?}: x - x must fold to 0"
        );
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseXorI64),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0)
            },
            "{target:?}: x ^ x must fold to 0"
        );
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseAndI64),
            SelectedInstructionKind::CopyI64,
            "{target:?}: x & x must fold to CopyI64"
        );
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseOrI64),
            SelectedInstructionKind::CopyI64,
            "{target:?}: x | x must fold to CopyI64"
        );
        // Negative twin: trapping integer operations must fail closed.
        let trapping = SelectedInstructionKind::TrappingInteger {
            form: TrappingForm::ALL[0],
        };
        assert_eq!(
            run_case(trapping),
            trapping,
            "{target:?}: trapping integer op must fail closed"
        );
    }
}

#[test]
fn fold_scalar_immediates_commutes_lhs_constant_compare_for_unsigned_and_eq_branches() {
    use selected_instructions::{
        SelectedInstructionKind as Op, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator as Term, verify_selected_function_invariants,
    };
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_succ =
            |block_idx: u32, edge_id: u64, role: SelectedSuccessorRole| SelectedSuccessor {
                role,
                psi_edge: Some(EdgeId::new(edge_id).unwrap()),
                block: SelectedBlockId(block_idx),
                source_target: BlockId::new(u64::from(block_idx) + 1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            };
        let mk_branch_inst = |id: u32, kind: Op| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: keys.conditional_branch,
            operands: Default::default(),
            implicit_uses: (br_row.implicit_uses.as_slice()).into(),
            implicit_defs: (br_row.implicit_defs.as_slice()).into(),
            clobbers: (br_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_ret_block = |block_idx: u32, inst_id: u32, edge_id: u64| SelectedBlock {
            id: SelectedBlockId(block_idx),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(block_idx) + 1).unwrap()),
            instructions: Vec::new(),
            terminator: Term::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(inst_id),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Default::default(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(edge_id).unwrap(),
            },
        };

        let run_case =
            |const_val: u64, extra_after_cmp: Option<SelectedInstruction>, terminator: Term| {
                let mut instructions = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: Op::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(const_val)),
                        },
                        constraint: keys.materialize_i64,
                        operands: (super::cleanup::make_operands(mat_row, &[VirtualRegisterId(1)]))
                            .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: Op::CompareI64,
                        constraint: keys.compare_i64,
                        operands: (super::cleanup::make_operands(
                            cmp_row,
                            &[VirtualRegisterId(1), VirtualRegisterId(0)],
                        ))
                        .into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                if let Some(extra) = extra_after_cmp {
                    instructions.push(extra);
                }
                let mut function = SelectedFunction {
                    contracts: Arc::new(SelectedFunctionContracts {
                        structural_block_parameters: Vec::new(),
                        machine: MachineId::new(1).unwrap(),
                        attachment: None,
                        provenance: TerminalPsiProvenance::default(),
                        structural: None,
                        local_storage_slots: Vec::new(),
                        outgoing_arguments: Vec::new(),
                        calls: Vec::new(),
                        normalized_foreign_calls: Vec::new(),
                        memory_accesses: Vec::new(),
                        boundary_settlements: Vec::new(),
                        virtual_registers: vec![
                            VirtualRegister {
                                id: VirtualRegisterId(0),
                                class: gpr_class,
                                scalar_type: u64_ty,
                                origin: VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(1).unwrap(),
                                    parameter_index: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                            VirtualRegister {
                                id: VirtualRegisterId(1),
                                class: gpr_class,
                                scalar_type: u64_ty,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(0),
                                    operand: 0,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            },
                        ],
                    }),
                    entry_block: SelectedBlockId(0),
                    blocks: SelectedBlocks::from(vec![
                        SelectedBlock {
                            id: SelectedBlockId(0),
                            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                            instructions,
                            terminator,
                        },
                        mk_ret_block(1, 20, 10),
                        mk_ret_block(2, 21, 11),
                    ]),
                };
                fold_scalar_immediates(&mut function, &env, &keys, |_| false);
                verify_selected_function_invariants(&function).unwrap();
                (
                    function.blocks[0].instructions[1].clone(),
                    function.blocks[0].terminator.clone(),
                )
            };

        let s1 = mk_succ(1, 2, SelectedSuccessorRole::Semantic);
        let s2 = mk_succ(2, 3, SelectedSuccessorRole::Semantic);

        // Positive 1: 0x32000 < rhs (shifted 12-bit imm on AArch64) -> cmp rhs, #0x32000; b.hi
        let (cmp, term) = run_case(
            0x32000,
            None,
            Term::ConditionalBranchU64LessThan {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                when_less: s1.clone(),
                when_not_less: s2.clone(),
            },
        );
        assert_eq!(
            cmp.kind,
            Op::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0x32000)
            }
        );
        assert_eq!(cmp.operands[0].virtual_register, VirtualRegisterId(0));
        assert!(matches!(
            term,
            Term::ConditionalBranchU64GreaterThan {
                ref when_greater,
                ref when_less_or_equal,
                ..
            } if when_greater.block == SelectedBlockId(1)
                && when_less_or_equal.block == SelectedBlockId(2)
        ));

        // Positive 2: 0 >= rhs -> cmp rhs, #0; b.ls
        let (cmp, term) = run_case(
            0,
            None,
            Term::ConditionalBranchU64GreaterOrEqual {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64GreaterOrEqual),
                when_not_less: s1.clone(),
                when_less: s2.clone(),
            },
        );
        assert_eq!(cmp.kind, Op::CompareI64Zero);
        assert!(matches!(
            term,
            Term::ConditionalBranchU64LessOrEqual {
                ref when_less_or_equal,
                ref when_greater,
                ..
            } if when_less_or_equal.block == SelectedBlockId(1)
                && when_greater.block == SelectedBlockId(2)
        ));

        // Positive 3: 7 <= rhs -> cmp rhs, #7; b.hs
        let (cmp, term) = run_case(
            7,
            None,
            Term::ConditionalBranchU64LessOrEqual {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessOrEqual),
                when_less_or_equal: s1.clone(),
                when_greater: s2.clone(),
            },
        );
        assert_eq!(
            cmp.kind,
            Op::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(7)
            }
        );
        assert!(matches!(
            term,
            Term::ConditionalBranchU64GreaterOrEqual {
                ref when_not_less,
                ref when_less,
                ..
            } if when_not_less.block == SelectedBlockId(1)
                && when_less.block == SelectedBlockId(2)
        ));

        // Positive 4: 7 > rhs -> cmp rhs, #7; b.lo
        let (cmp, term) = run_case(
            7,
            None,
            Term::ConditionalBranchU64GreaterThan {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64GreaterThan),
                when_greater: s1.clone(),
                when_less_or_equal: s2.clone(),
            },
        );
        assert_eq!(
            cmp.kind,
            Op::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(7)
            }
        );
        assert!(matches!(
            term,
            Term::ConditionalBranchU64LessThan {
                ref when_less,
                ref when_not_less,
                ..
            } if when_less.block == SelectedBlockId(1)
                && when_not_less.block == SelectedBlockId(2)
        ));

        // Positive 5: equality branch is symmetric.
        let (cmp, term) = run_case(
            7,
            None,
            Term::ConditionalBranchZero {
                instruction: mk_branch_inst(2, Op::ConditionalBranchZero),
                when_zero: s1.clone(),
                when_nonzero: s2.clone(),
            },
        );
        assert_eq!(
            cmp.kind,
            Op::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(7)
            }
        );
        assert!(matches!(term, Term::ConditionalBranchZero { .. }));

        // Negative 1: signed ordering branch must fail closed.
        let (cmp, term) = run_case(
            7,
            None,
            Term::ConditionalBranchI64LessThan {
                instruction: mk_branch_inst(2, Op::ConditionalBranchI64LessThan),
                when_less: s1.clone(),
                when_not_less: s2.clone(),
            },
        );
        assert_eq!(cmp.kind, Op::CompareI64);
        assert!(matches!(term, Term::ConditionalBranchI64LessThan { .. }));

        // Negative 2: intervening flag-touching instruction must fail closed.
        let clobber = SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: Op::CompareI64Zero,
            constraint: keys.compare_i64_zero,
            operands: (super::cleanup::make_operands(cmp0_row, &[VirtualRegisterId(0)])).into(),
            implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
            implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
            clobbers: (cmp0_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let (cmp, term) = run_case(
            7,
            Some(clobber),
            Term::ConditionalBranchU64LessThan {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                when_less: s1.clone(),
                when_not_less: s2.clone(),
            },
        );
        assert_eq!(cmp.kind, Op::CompareI64);
        assert!(matches!(term, Term::ConditionalBranchU64LessThan { .. }));

        // Negative 3: CaseDispatchContinuation successor must fail closed.
        let s_case = mk_succ(2, 3, SelectedSuccessorRole::CaseDispatchContinuation);
        let (cmp, term) = run_case(
            7,
            None,
            Term::ConditionalBranchU64LessThan {
                instruction: mk_branch_inst(2, Op::ConditionalBranchU64LessThan),
                when_less: s1.clone(),
                when_not_less: s_case,
            },
        );
        assert_eq!(cmp.kind, Op::CompareI64);
        assert!(matches!(term, Term::ConditionalBranchU64LessThan { .. }));
    }
}
