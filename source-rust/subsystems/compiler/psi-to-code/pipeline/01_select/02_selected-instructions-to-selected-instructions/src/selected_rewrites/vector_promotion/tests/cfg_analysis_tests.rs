// Focused CFG, chunk-liveness, `VZeroUpper`, and movemask-fusion unit tests
// for `vector_promotion`.

use super::{propagate_dirty_ymm_backward_bfs, propagate_foreign_returns_forward_bfs};

#[test]
fn interprocedural_ymm_and_tail_return_bfs_match_reachability() {
    // Call graph: 0 -> 1 -> 2 <-> 3; 4 -> 5 (clean island).
    // Function 3 directly dirties YMM => {0, 1, 2, 3} dirty, {4, 5} clean.
    let direct_offsets = [0, 1, 2, 3, 4, 5, 5];
    let direct_targets = [1, 2, 3, 2, 5];
    let mut may_dirty = [false, false, false, true, false, false];
    propagate_dirty_ymm_backward_bfs(6, &direct_offsets, &direct_targets, &mut may_dirty);
    assert_eq!(may_dirty, [true, true, true, true, false, false]);

    // Tail-call graph: 0 -tail-> 1 -tail-> 2 <-> 3; 4 -tail-> 5.
    // Function 0 returns to foreign => {0, 1, 2, 3} return to foreign, {4, 5} stay internal.
    let mut returns_to_foreign = [true, false, false, false, false, false];
    propagate_foreign_returns_forward_bfs(
        6,
        &direct_offsets,
        &direct_targets,
        &mut returns_to_foreign,
    );
    assert_eq!(returns_to_foreign, [true, true, true, true, false, false]);
}

#[test]
fn insert_late_vzeroupper_shifts_boundary_settlements() {
    use super::*;
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let vzeroupper_key = keys.vzeroupper.expect("x86_64 vzeroupper constraint");
    let vzeroupper_row = env.constraint(vzeroupper_key).expect("vzeroupper row");
    let op_id = semantic_vocabulary::OperationId::new(7).unwrap();
    let make_settlement = |block: SelectedBlockId, instruction_index: u32| {
        selected_instructions::SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
        }
    };

    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![
                make_settlement(SelectedBlockId(0), 1),
                make_settlement(SelectedBlockId(0), 2),
                make_settlement(SelectedBlockId(1), 0),
            ],
            structural_block_parameters: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(
                    semantic_vocabulary::BlockId::new(1).unwrap(),
                ),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::SaveFloatingControl {
                            slot: LocalStorageSlotId::Boundary { operation: op_id },
                        },
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::NormalizedForeignCall {
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            ordinal: 0,
                        },
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: {
                            let mut prov = SelectedInstructionProvenance::default();
                            prov.operations.push(op_id);
                            prov
                        },
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: selected_instructions::SelectedBlockOrigin::Source(
                    semantic_vocabulary::BlockId::new(2).unwrap(),
                ),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: selected_instructions::SelectedBlockOrigin::Source(
                    semantic_vocabulary::BlockId::new(3).unwrap(),
                ),
                instructions: vec![],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::BranchIfNonZeroI64,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(0),
                        source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            },
        ]
        .into(),
    };
    func.entry_block = SelectedBlockId(2);
    let vec256_class = keys
        .packed_copy_256_reg
        .and_then(|key| env.constraint(key))
        .and_then(|row| row.operands.first())
        .map(|op| op.class)
        .expect("x86_64 vec256 register class");

    assert!(insert_late_vzeroupper(
        &mut func,
        UpperYmmState::Dirty,
        VZeroUpperTarget {
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            jump_key: keys.jump,
        },
        true,
        &|_| false,
        &needs_vzeroupper_before_inst,
    ));
    assert_eq!(
        verify_path_sensitive_vzeroupper(
            &func,
            UpperYmmState::Dirty,
            vec256_class,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ),
        Ok(())
    );
    assert_eq!(func.blocks[0].instructions.len(), 4);
    assert_eq!(
        func.blocks[0].instructions[0].kind,
        SelectedInstructionKind::VZeroUpper
    );
    assert_eq!(
        func.blocks[0].instructions[2].id,
        SelectedInstructionId(2),
        "NormalizedForeignCall should shift from index 1 to index 2"
    );
    assert_eq!(
        func.blocks[0].instructions[3].kind,
        SelectedInstructionKind::VZeroUpper
    );
    assert_eq!(func.boundary_settlements[0].instruction_index, 2);
    assert_eq!(func.boundary_settlements[1].instruction_index, 4);
    assert_eq!(func.blocks[1].instructions.len(), 1);
    assert_eq!(func.boundary_settlements[2].instruction_index, 1);
}

#[test]
fn path_sensitive_vzeroupper_never_runs_on_non_avx_paths_and_splits_mixed_merges() {
    use super::*;
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let vzeroupper_key = keys.vzeroupper.expect("x86_64 vzeroupper constraint");
    let vzeroupper_row = env.constraint(vzeroupper_key).expect("vzeroupper row");
    let vec256_class = keys
        .packed_copy_256_reg
        .and_then(|key| env.constraint(key))
        .and_then(|row| row.operands.first())
        .map(|op| op.class)
        .expect("x86_64 vec256 register class");
    let zero_key = keys.zero_bytes.expect("x86_64 zero_bytes");

    let make_succ =
        |block_id: u32, edge_id: u64, target_id: u64| selected_instructions::SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(semantic_vocabulary::EdgeId::new(edge_id).unwrap()),
            block: SelectedBlockId(block_id),
            source_target: semantic_vocabulary::BlockId::new(target_id).unwrap(),
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        };
    let make_inst = |id: u32, kind: SelectedInstructionKind, constraint| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let make_return = |id: u32, edge_id: u64| SelectedTerminator::Return {
        instruction: make_inst(id, SelectedInstructionKind::ReturnUnit, keys.return_unit),
        psi_return_edge: semantic_vocabulary::EdgeId::new(edge_id).unwrap(),
    };
    let make_jump_term =
        |id: u32, block_id: u32, edge_id: u64, target_id: u64| SelectedTerminator::Jump {
            instruction: make_inst(id, SelectedInstructionKind::Jump, keys.jump),
            successor: make_succ(block_id, edge_id, target_id),
        };
    let make_branch_term = |id: u32, t_blk: u32, t_edge: u64, f_blk: u32, f_edge: u64| {
        SelectedTerminator::ConditionalBranch {
            instruction: make_inst(id, SelectedInstructionKind::BranchIfNonZeroI64, keys.jump),
            when_nonzero: make_succ(t_blk, t_edge, u64::from(t_blk) + 1),
            when_zero: make_succ(f_blk, f_edge, u64::from(f_blk) + 1),
        }
    };
    let base_contracts = || {
        std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            structural_block_parameters: vec![],
            virtual_registers: vec![],
        })
    };

    // Case 1: Multiversioned function with shared merge return block:
    //   entry(0) -> avx_block(1, VectorZeroBytes, Jump(3))
    //            -> sse_block(2, clean, Jump(3))
    //   merge(3, Return)
    // Expected: VZeroUpper inserted at end of avx_block(1); ZERO VZeroUpper
    // in sse_block(2) or merge(3).
    let mut shared_merge = SelectedFunction {
        contracts: base_contracts(),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: make_branch_term(1, 1, 1, 2, 2),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![make_inst(
                    2,
                    SelectedInstructionKind::VectorZeroBytes,
                    zero_key,
                )],
                terminator: make_jump_term(3, 3, 3, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: make_jump_term(4, 3, 4, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: vec![],
                terminator: make_return(5, 5),
            },
        ]
        .into(),
    };
    // A ZMM-only path has no YMM virtual register to trigger cleanup.
    let mut zmm_merge = shared_merge.clone();
    zmm_merge.blocks[1].instructions[0] = make_inst(
        2,
        SelectedInstructionKind::PackedLoadInteger512 { lane_bytes: 1 },
        keys.packed_load_512.unwrap(),
    );
    insert_module_late_vzeroupper(
        std::slice::from_mut(&mut zmm_merge),
        &[PromotionFacts::default()],
        None,
        &env,
        &keys,
    );
    assert_eq!(
        zmm_merge.blocks[1].instructions.last().unwrap().kind,
        SelectedInstructionKind::VZeroUpper
    );
    assert!(zmm_merge.blocks[2].instructions.is_empty());
    assert!(zmm_merge.blocks[3].instructions.is_empty());

    assert!(insert_late_vzeroupper(
        &mut shared_merge,
        UpperYmmState::Clean,
        VZeroUpperTarget {
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            jump_key: keys.jump,
        },
        true,
        &|_| false,
        &needs_vzeroupper_before_inst,
    ));
    assert_eq!(
        verify_path_sensitive_vzeroupper(
            &shared_merge,
            UpperYmmState::Clean,
            vec256_class,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ),
        Ok(())
    );
    assert_eq!(
        shared_merge.blocks[1].instructions.last().map(|i| i.kind),
        Some(SelectedInstructionKind::VZeroUpper),
        "AVX branch must clean upper YMM before joining shared merge"
    );
    assert!(
        shared_merge.blocks[2].instructions.is_empty(),
        "non-AVX branch must not emit VZeroUpper"
    );
    assert!(
        shared_merge.blocks[3].instructions.is_empty(),
        "shared merge reachable from non-AVX branch must not emit VZeroUpper"
    );

    // Case 2: Critical edge from AVX loop back to itself or to shared merge:
    //   entry(0) -> avx_loop(1, VectorZeroBytes, Branch(1, 3))
    //            -> sse_block(2, clean, Jump(3))
    //   merge(3, Return)
    // Expected: avx_loop(1) stays free of VZeroUpper; edge 1->3 is split
    // with a trampoline block(4) holding VZeroUpper -> Jump(3).
    let mut critical_edge = SelectedFunction {
        contracts: base_contracts(),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: make_branch_term(1, 1, 1, 2, 2),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![make_inst(
                    2,
                    SelectedInstructionKind::VectorZeroBytes,
                    zero_key,
                )],
                terminator: make_branch_term(3, 1, 3, 3, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: make_jump_term(4, 3, 5, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: vec![],
                terminator: make_return(5, 6),
            },
        ]
        .into(),
    };
    assert!(insert_late_vzeroupper(
        &mut critical_edge,
        UpperYmmState::Clean,
        VZeroUpperTarget {
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            jump_key: keys.jump,
        },
        true,
        &|_| false,
        &needs_vzeroupper_before_inst,
    ));
    assert_eq!(
        verify_path_sensitive_vzeroupper(
            &critical_edge,
            UpperYmmState::Clean,
            vec256_class,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ),
        Ok(())
    );
    assert!(
        !critical_edge.blocks[1]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
        "AVX loop body must not contain VZeroUpper"
    );
    assert_eq!(critical_edge.blocks.len(), 5, "critical edge must be split");
    assert_eq!(
        critical_edge.blocks[4].instructions.len(),
        1,
        "trampoline must hold VZeroUpper"
    );
    assert_eq!(
        critical_edge.blocks[4].instructions[0].kind,
        SelectedInstructionKind::VZeroUpper
    );
    assert!(critical_edge.blocks[2].instructions.is_empty());
    assert!(critical_edge.blocks[3].instructions.is_empty());

    // Case 3: Negative verifier checks.
    // 3a. Placing VZeroUpper in the shared merge block (reachable from Clean
    //     sse_block) must be rejected as VZeroUpperOnNonAvxPath.
    let mut bad_merge = shared_merge.clone();
    bad_merge.blocks[1].instructions.pop();
    bad_merge.blocks[3].instructions.push(make_inst(
        99,
        SelectedInstructionKind::VZeroUpper,
        vzeroupper_key,
    ));
    assert!(matches!(
        verify_path_sensitive_vzeroupper(
            &bad_merge,
            UpperYmmState::Clean,
            vec256_class,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ),
        Err(VZeroUpperVerificationError::VZeroUpperOnNonAvxPath {
            block: SelectedBlockId(3),
            ..
        })
    ));

    // 3b. Returning with dirty upper YMM must be rejected.
    let mut bad_dirty_return = shared_merge.clone();
    bad_dirty_return.blocks[1].instructions.pop();
    assert!(matches!(
        verify_path_sensitive_vzeroupper(
            &bad_dirty_return,
            UpperYmmState::Clean,
            vec256_class,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ),
        Err(VZeroUpperVerificationError::DirtyUpperYmmAtReturn {
            block: SelectedBlockId(3),
        })
    ));
}

#[test]
fn fuse_movemask_bitwise_ops_guards_settlements_flags_and_origins() {
    use super::*;
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let mm_key = packed_keys.movemask_u8x16_reg.expect("movemask_u8x16_reg");
    let mm_row = env.constraint(mm_key).unwrap();
    let or_key = keys.add_i64;
    let or_row = env.constraint(or_key).unwrap();
    let vec128_class = mm_row.operands[0].class;
    let gpr_class = mm_row.operands[1].class;
    let flag_units = env
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let vec_ty = packed_vector_scalar_type();

    let make_func = |with_settlement: bool, flag_reader: bool, observe_mm0: bool| {
        let mut vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                class: vec128_class,
                scalar_type: vec_ty,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                class: vec128_class,
                scalar_type: vec_ty,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                constraint: mm_key,
                operands: make_operands(mm_row, &[VirtualRegisterId(0), VirtualRegisterId(2)])
                    .into(),
                implicit_uses: (mm_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mm_row.implicit_defs.as_slice()).into(),
                clobbers: (mm_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                constraint: mm_key,
                operands: make_operands(mm_row, &[VirtualRegisterId(1), VirtualRegisterId(3)])
                    .into(),
                implicit_uses: (mm_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mm_row.implicit_defs.as_slice()).into(),
                clobbers: (mm_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::BitwiseOrI64,
                constraint: or_key,
                operands: make_operands(
                    or_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                )
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: (if flag_reader {
                    flag_units.clone()
                } else {
                    or_row.implicit_defs.clone()
                })
                .into(),
                clobbers: (or_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        if flag_reader {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(5),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(5),
                    access: RegisterOperandAccess::Def,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (flag_units.clone()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        if observe_mm0 {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(6),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(6),
                        access: RegisterOperandAccess::Use,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(6),
                        access: RegisterOperandAccess::Def,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: if with_settlement {
                    vec![selected_instructions::SelectedBoundarySettlement {
                        block: SelectedBlockId(0),
                        instruction_index: 3,
                        settlement:
                            selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                                execution:
                                    target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                                    ),
                                boundary: semantic_vocabulary::BoundaryMachineId::new(1)
                                    .unwrap(),
                                source: semantic_vocabulary::ValueId::new(1).unwrap(),
                            },
                    }]
                } else {
                    vec![]
                },
                structural_block_parameters: vec![],
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(
                    semantic_vocabulary::BlockId::new(1).unwrap(),
                ),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(9),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    let multi_def = VregSet::new();
    let mut plain = make_func(false, false, false);
    assert!(fuse_movemask_bitwise_ops(
        &mut plain,
        &env,
        &packed_keys,
        vec128_class,
        &multi_def,
    ));
    assert_eq!(plain.blocks[0].instructions.len(), 2);
    assert_eq!(
        plain.blocks[0].instructions[0].kind,
        SelectedInstructionKind::PackedBitOrU8x16Reg
    );

    for (label, settled, flags, observed) in [
        ("block has boundary settlements", true, false, false),
        ("bitwise op flags are read downstream", false, true, false),
        (
            "movemask has StructuralObservation dependent",
            false,
            false,
            true,
        ),
    ] {
        let mut func = make_func(settled, flags, observed);
        assert!(
            !fuse_movemask_bitwise_ops(&mut func, &env, &packed_keys, vec128_class, &multi_def,),
            "must not fuse movemask bitwise ops when {label}"
        );
    }
}
