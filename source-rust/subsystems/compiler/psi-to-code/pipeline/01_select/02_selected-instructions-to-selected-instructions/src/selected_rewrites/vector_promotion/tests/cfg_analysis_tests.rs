// Focused CFG, chunk-liveness, `VZeroUpper`, and movemask-fusion unit tests
// for `vector_promotion`.

use super::fixtures::*;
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
            boundary_settlements: vec![
                make_settlement(SelectedBlockId(0), 1),
                make_settlement(SelectedBlockId(0), 2),
                make_settlement(SelectedBlockId(1), 0),
            ],
            ..empty_contracts(semantic_vocabulary::MachineId::new(1).unwrap(), vec![])
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    instruction_without_operands(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::SaveFloatingControl {
                            slot: LocalStorageSlotId::Boundary { operation: op_id }.into(),
                        },
                        keys.return_unit,
                    ),
                    instruction_with_provenance(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::NormalizedForeignCall {
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            ordinal: 0,
                        },
                        keys.return_unit,
                        Default::default(),
                        {
                            let mut prov = SelectedInstructionProvenance::default();
                            prov.push_operation(op_id);
                            prov
                        },
                    ),
                ],
                return_unit_terminator(3, keys.return_unit, 1),
            ),
            block_from_raw_ids(1, 2, vec![], return_unit_terminator(4, keys.return_unit, 2)),
            block_from_raw_ids(
                2,
                3,
                vec![],
                SelectedTerminator::ConditionalBranch {
                    instruction: instruction_without_operands(
                        SelectedInstructionId(5),
                        SelectedInstructionKind::BranchIfNonZeroI64,
                        keys.jump,
                    ),
                    when_nonzero: successor_from_raw_ids(0, 1, 3),
                    when_zero: successor_from_raw_ids(1, 2, 4),
                },
            ),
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

    let make_succ = |block_id: u32, edge_id: u64, target_id: u64| {
        successor_from_raw_ids(block_id, target_id, edge_id)
    };
    let make_inst = |id: u32, kind: SelectedInstructionKind, constraint| {
        instruction_without_operands(SelectedInstructionId(id), kind, constraint)
    };
    let make_return = |id: u32, edge_id: u64| {
        return_terminator(
            make_inst(id, SelectedInstructionKind::ReturnUnit, keys.return_unit),
            edge_id,
        )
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
        std::sync::Arc::new(empty_contracts(
            semantic_vocabulary::MachineId::new(1).unwrap(),
            vec![],
        ))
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
            block_from_raw_ids(0, 1, vec![], make_branch_term(1, 1, 1, 2, 2)),
            block_from_raw_ids(
                1,
                2,
                vec![make_inst(
                    2,
                    SelectedInstructionKind::VectorZeroBytes,
                    zero_key,
                )],
                make_jump_term(3, 3, 3, 4),
            ),
            block_from_raw_ids(2, 3, vec![], make_jump_term(4, 3, 4, 4)),
            block_from_raw_ids(3, 4, vec![], make_return(5, 5)),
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
            block_from_raw_ids(0, 1, vec![], make_branch_term(1, 1, 1, 2, 2)),
            block_from_raw_ids(
                1,
                2,
                vec![make_inst(
                    2,
                    SelectedInstructionKind::VectorZeroBytes,
                    zero_key,
                )],
                make_branch_term(3, 1, 3, 3, 4),
            ),
            block_from_raw_ids(2, 3, vec![], make_jump_term(4, 3, 5, 4)),
            block_from_raw_ids(3, 4, vec![], make_return(5, 6)),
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
    let vec_type = packed_vector_scalar_type();

    let make_func = |with_settlement: bool, flag_reader: bool, observe_mm0: bool| {
        let mut vregs = vec![
            plain_virtual_register(
                VirtualRegisterId(0),
                vec128_class,
                vec_type,
                entry_origin(0, 1),
            ),
            plain_virtual_register(
                VirtualRegisterId(1),
                vec128_class,
                vec_type,
                entry_origin(1, 2),
            ),
            plain_virtual_register(
                VirtualRegisterId(2),
                gpr_class,
                u64_ty,
                scratch_origin(1, 1),
            ),
            plain_virtual_register(
                VirtualRegisterId(3),
                gpr_class,
                u64_ty,
                scratch_origin(2, 1),
            ),
            plain_virtual_register(
                VirtualRegisterId(4),
                gpr_class,
                u64_ty,
                scratch_origin(3, 2),
            ),
        ];
        let mut instructions = vec![
            instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::PackedMovemaskU8x16Reg,
                mm_key,
                make_operands(mm_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]).into(),
                mm_row,
            ),
            instruction_from_constraint_row(
                SelectedInstructionId(2),
                SelectedInstructionKind::PackedMovemaskU8x16Reg,
                mm_key,
                make_operands(mm_row, &[VirtualRegisterId(1), VirtualRegisterId(3)]).into(),
                mm_row,
            ),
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
            vregs.push(plain_virtual_register(
                VirtualRegisterId(5),
                gpr_class,
                u64_ty,
                scratch_origin(4, 0),
            ));
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(5),
                    RegisterOperandAccess::Def,
                    gpr_class,
                )])
                .into(),
                implicit_uses: (flag_units.clone()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        if observe_mm0 {
            vregs.push(plain_virtual_register(
                VirtualRegisterId(6),
                gpr_class,
                u64_ty,
                VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
            ));
            instructions.push(plain_instruction(
                SelectedInstructionId(5),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                (vec![
                    plain_register_operand(
                        0,
                        VirtualRegisterId(6),
                        RegisterOperandAccess::Use,
                        gpr_class,
                    ),
                    plain_register_operand(
                        1,
                        VirtualRegisterId(6),
                        RegisterOperandAccess::Def,
                        gpr_class,
                    ),
                ])
                .into(),
            ));
        }
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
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
                ..empty_contracts(semantic_vocabulary::MachineId::new(1).unwrap(), vregs)
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(9, keys.return_unit, 1),
            )]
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
