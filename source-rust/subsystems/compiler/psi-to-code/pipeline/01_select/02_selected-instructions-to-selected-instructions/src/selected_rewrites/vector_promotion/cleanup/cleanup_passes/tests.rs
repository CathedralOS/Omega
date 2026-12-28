// Unit tests for post-promotion peephole and CFG cleanup passes.
// Mirrors `source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/cleanup-passes/cleanup_passes_test.omg`.

use super::super::fixtures::*;
use super::*;
use register_environment::baseline_target_register_environment;
use selected_instructions::{SelectedFunctionContracts, SelectedSuccessor};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
use target::NativeTarget;

#[test]
fn fuse_compare_zero_branches_respects_cross_block_flag_readers() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let flag_units = env
        .constraint(keys.compare_i64)
        .unwrap()
        .implicit_defs
        .clone();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let integer_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let make_func = |succ_reads_flags: bool| {
        let b0 = block_from_raw_ids(
            0,
            1,
            vec![instruction_with_implicit_effects(
                SelectedInstructionId(1),
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(0),
                    RegisterOperandAccess::Use,
                    gpr,
                )])
                .into(),
                Default::default(),
                (flag_units.clone()).into(),
                Default::default(),
            )],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_with_implicit_effects(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let block_1 = block_from_raw_ids(
            1,
            2,
            vec![if succ_reads_flags {
                instruction_with_implicit_effects(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(1),
                        RegisterOperandAccess::Def,
                        gpr,
                    )])
                    .into(),
                    (flag_units.clone()).into(),
                    Default::default(),
                    Default::default(),
                )
            } else {
                instruction_with_implicit_effects(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                )
            }],
            return_unit_terminator(4, keys.return_unit, 3),
        );
        let block_2 =
            block_from_raw_ids(2, 3, vec![], return_unit_terminator(5, keys.return_unit, 4));
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    entry_virtual_register(
                        VirtualRegisterId(0),
                        gpr,
                        integer_type,
                        ValueId::new(1).unwrap(),
                        0,
                    ),
                    scratch_virtual_register(
                        VirtualRegisterId(1),
                        gpr,
                        integer_type,
                        SelectedInstructionId(3),
                        0,
                    ),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, block_1, block_2].into(),
        }
    };

    let mut func_live = make_func(true);
    assert!(
        !fuse_compare_zero_branches(&mut func_live, &env, &keys),
        "must not fuse CompareI64Zero into cbnz when a successor reads NZCV on entry"
    );
    assert_eq!(func_live.blocks[0].instructions.len(), 1);

    let mut func_dead = make_func(false);
    assert!(
        fuse_compare_zero_branches(&mut func_dead, &env, &keys),
        "should fuse CompareI64Zero into cbnz when successors do not read NZCV"
    );
    assert!(func_dead.blocks[0].instructions.is_empty());
}

#[test]
fn fold_constant_branches_keeps_compare_when_live_successor_reads_flags() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let flag_units = env
        .constraint(keys.compare_i64)
        .unwrap()
        .implicit_defs
        .clone();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let integer_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let make_func = |live_succ_reads_flags: bool| {
        let b0 = block_from_raw_ids(
            0,
            1,
            vec![
                plain_instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    keys.materialize_i64,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Def,
                        gpr,
                    )])
                    .into(),
                ),
                instruction_with_implicit_effects(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                ),
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_with_implicit_effects(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let block_1 = block_from_raw_ids(
            1,
            2,
            vec![if live_succ_reads_flags {
                instruction_with_implicit_effects(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(1),
                        RegisterOperandAccess::Def,
                        gpr,
                    )])
                    .into(),
                    (flag_units.clone()).into(),
                    Default::default(),
                    Default::default(),
                )
            } else {
                instruction_with_implicit_effects(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                )
            }],
            return_unit_terminator(5, keys.return_unit, 3),
        );
        let block_2 =
            block_from_raw_ids(2, 3, vec![], return_unit_terminator(6, keys.return_unit, 4));
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    scratch_virtual_register(
                        VirtualRegisterId(0),
                        gpr,
                        integer_type,
                        SelectedInstructionId(1),
                        0,
                    ),
                    scratch_virtual_register(
                        VirtualRegisterId(1),
                        gpr,
                        integer_type,
                        SelectedInstructionId(4),
                        0,
                    ),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, block_1, block_2].into(),
        }
    };

    let mut func_live = make_func(true);
    assert!(fold_constant_branches(
        &mut func_live,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert!(
        func_live.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
        "must preserve constant compare when the surviving successor reads flags on entry"
    );

    let mut func_dead = make_func(false);
    assert!(fold_constant_branches(
        &mut func_dead,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert!(
        !func_dead.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
        "should remove constant compare when the surviving successor overwrites flags first"
    );
}

#[test]
fn forward_split_store32_to_load64_enforces_x86_flags_constraint_and_obligation_reads() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
    let flag_units = env
        .constraint(keys.compare_i64)
        .unwrap()
        .implicit_defs
        .clone();
    let integer_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let local_place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: local_place,
    };
    let frame_address_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let load64_key = keys.load64.unwrap();

    let build_fn = |with_live_flags: bool, with_obligation_read: bool| {
        let v_lo = VirtualRegisterId(0);
        let v_hi = VirtualRegisterId(1);
        let v_ptr = VirtualRegisterId(2);
        let v_dst = VirtualRegisterId(3);
        let mut instructions = vec![
            instruction_with_implicit_effects(
                SelectedInstructionId(1),
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                frame_address_key,
                make_operands(env.constraint(frame_address_key).unwrap(), &[v_ptr]).into(),
                (env.constraint(frame_address_key)
                    .unwrap()
                    .implicit_uses
                    .clone())
                .into(),
                Default::default(),
                Default::default(),
            ),
            plain_instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::Store {
                    byte_size: 4,
                    byte_offset: 0,
                },
                store_key,
                make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_lo]).into(),
            ),
            plain_instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::Store {
                    byte_size: 4,
                    byte_offset: 4,
                },
                store_key,
                make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_hi]).into(),
            ),
        ];
        if with_live_flags {
            instructions.push(instruction_with_implicit_effects(
                SelectedInstructionId(4),
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                make_operands(env.constraint(keys.compare_i64_zero).unwrap(), &[v_lo]).into(),
                Default::default(),
                (flag_units.clone()).into(),
                Default::default(),
            ));
        }
        instructions.push(plain_instruction(
            SelectedInstructionId(5),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            make_operands(env.constraint(load64_key).unwrap(), &[v_ptr, v_dst]).into(),
        ));
        let (blocks, terminator_block0) = if with_live_flags {
            let term = SelectedTerminator::ConditionalBranch {
                instruction: instruction_with_implicit_effects(
                    SelectedInstructionId(6),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    (flag_units.clone()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(1, 2, 2),
            };
            let block_1 =
                block_from_raw_ids(1, 2, vec![], return_unit_terminator(7, keys.return_unit, 3));
            (vec![block_1], term)
        } else {
            let term = return_unit_terminator(6, keys.return_unit, 1);
            (vec![], term)
        };
        let mut all_blocks = vec![block_from_raw_ids(0, 1, instructions, terminator_block0)];
        all_blocks.extend(blocks);
        let memory_accesses = if with_obligation_read {
            vec![selected_instructions::SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: selected_instructions::SelectedMemoryAccessOrigin::Block(
                    BlockId::new(1).unwrap(),
                ),
                place: local_place,
                byte_offset: 0,
                byte_count: 8,
                role: SelectedMemoryAccessRole::ReadByteSpan {
                    length: ValueId::new(1).unwrap(),
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [1; 32],
                    ),
                },
            }]
        } else {
            vec![]
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                memory_accesses,
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        entry_virtual_register(
                            v_lo,
                            gpr,
                            integer_type,
                            ValueId::new(1).unwrap(),
                            0,
                        ),
                        entry_virtual_register(
                            v_hi,
                            gpr,
                            integer_type,
                            ValueId::new(2).unwrap(),
                            1,
                        ),
                        scratch_virtual_register(
                            v_ptr,
                            gpr,
                            integer_type,
                            SelectedInstructionId(1),
                            0,
                        ),
                        scratch_virtual_register(
                            v_dst,
                            gpr,
                            integer_type,
                            SelectedInstructionId(5),
                            1,
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: all_blocks.into(),
        }
    };

    // 1. Dead flags: forwards cleanly and uses keys.copy_i64 for ZeroExtendU32
    //    (matching `keys.for_semantic(MachineSemanticKind::ZeroExtendU32)`).
    let target = SplitStoreTarget {
        environment: &env,
        keys: &keys,
        packed_keys: &packed_keys,
        vec128_class: vec128,
        gpr64_class: gpr,
    };
    let mut func_ok = build_fn(false, false);
    let mut next_inst = 20;
    let mut next_vreg = 20;
    let mut deleted = Vec::new();
    let forwarded = forward_split_store32_to_load64(
        &mut func_ok,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted.push(id),
    );
    assert_eq!(forwarded, vec![local_slot]);
    assert_eq!(deleted, vec![SelectedInstructionId(5)]);
    let zext = func_ok.blocks[0]
        .instructions
        .iter()
        .find(|i| i.kind == SelectedInstructionKind::ZeroExtendU32)
        .expect("ZeroExtendU32 should be emitted");
    assert_eq!(
        zext.constraint, keys.copy_i64,
        "ZeroExtendU32 must use copy_i64 to match the ISA machine-effect catalog"
    );
    assert_eq!(
        keys.for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU32),
        Some(zext.constraint)
    );
    let catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        env.target(),
        env.constraints(),
    )
    .unwrap();
    assert!(
        catalog
            .catalog()
            .declarations
            .iter()
            .any(
                |decl| decl.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                    && decl.constraint == zext.constraint
            ),
        "machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zext.constraint
    );
    assert_eq!(
        zext.clobbers,
        env.constraint(keys.copy_i64).unwrap().clobbers
    );

    // 2. Live condition_flags across Load64 on x86-64: must refuse forwarding.
    let mut func_flags = build_fn(true, false);
    let mut next_inst = 20;
    let mut next_vreg = 20;
    let mut deleted = Vec::new();
    let forwarded = forward_split_store32_to_load64(
        &mut func_flags,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted.push(id),
    );
    assert!(
        forwarded.is_empty() && deleted.is_empty(),
        "must refuse split store32->load64 forwarding when replacement clobbers live flags"
    );
    assert!(
        func_flags.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
    );

    // 3. Obligation read: must refuse deleting the Load64.
    let mut func_obligation = build_fn(false, true);
    let mut next_inst = 20;
    let mut next_vreg = 20;
    let mut deleted = Vec::new();
    let forwarded = forward_split_store32_to_load64(
        &mut func_obligation,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted.push(id),
    );
    assert!(
        forwarded.is_empty() && deleted.is_empty(),
        "must refuse forwarding obligation-bearing Load64"
    );
}

#[test]
fn pair_aarch64_packed_128_frame_transfers_rejects_offset_saturation_and_used_scratch() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let load_key = keys.packed_load_128_frame.unwrap();
    let load_row = env.constraint(load_key).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let vec_class = load_row.operands[0].class;
    let gpr = load_row.operands[1].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot = FrameStorageSlotId::Local(local_slot);

    let build_loads = |off0: u32, off1: u32, use_scratch1: bool| {
        let d0 = VirtualRegisterId(0);
        let virtual_register_0 = VirtualRegisterId(1);
        let d1 = VirtualRegisterId(2);
        let s1 = VirtualRegisterId(3);
        let s1_copy = VirtualRegisterId(4);
        let mut instructions = vec![
            instruction_with_implicit_effects(
                SelectedInstructionId(1),
                SelectedInstructionKind::PackedLoad128Frame {
                    slot,
                    byte_offset: off0,
                },
                load_key,
                make_operands(load_row, &[d0, virtual_register_0]).into(),
                (load_row.implicit_uses.as_slice()).into(),
                Default::default(),
                Default::default(),
            ),
            instruction_with_implicit_effects(
                SelectedInstructionId(2),
                SelectedInstructionKind::PackedLoad128Frame {
                    slot,
                    byte_offset: off1,
                },
                load_key,
                make_operands(load_row, &[d1, s1]).into(),
                (load_row.implicit_uses.as_slice()).into(),
                Default::default(),
                Default::default(),
            ),
        ];
        let mut virtual_registers = vec![
            scratch_virtual_register(
                d0,
                vec_class,
                packed_vector_scalar_type(),
                SelectedInstructionId(1),
                0,
            ),
            scratch_virtual_register(virtual_register_0, gpr, u64_ty, SelectedInstructionId(1), 1),
            scratch_virtual_register(
                d1,
                vec_class,
                packed_vector_scalar_type(),
                SelectedInstructionId(2),
                0,
            ),
            scratch_virtual_register(s1, gpr, u64_ty, SelectedInstructionId(2), 1),
        ];
        if use_scratch1 {
            instructions.push(plain_instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                make_operands(copy_row, &[s1, s1_copy]).into(),
            ));
            virtual_registers.push(scratch_virtual_register(
                s1_copy,
                gpr,
                u64_ty,
                SelectedInstructionId(3),
                1,
            ));
        }
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 32,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(10, keys.return_unit, 1),
            )]
            .into(),
        }
    };

    // 1. Offset saturation near u32::MAX must not falsely pair identical/overlapping offsets.
    let mut func_sat = build_loads(u32::MAX, u32::MAX, false);
    assert!(
        pair_aarch64_packed_128_frame_transfers(&mut func_sat, &env, &keys).is_empty(),
        "must not pair u32::MAX with u32::MAX via saturating_add(16)"
    );
    let mut func_sat_overlap = build_loads(u32::MAX - 8, u32::MAX, false);
    assert!(
        pair_aarch64_packed_128_frame_transfers(&mut func_sat_overlap, &env, &keys).is_empty(),
        "must not pair overlapping u32::MAX - 8 and u32::MAX via saturating_add(16)"
    );

    // 2. Live scratch1 on removed load must block pairing.
    let mut func_used_scratch = build_loads(0, 16, true);
    assert!(
        pair_aarch64_packed_128_frame_transfers(&mut func_used_scratch, &env, &keys).is_empty(),
        "must refuse pairing when the removed load's scratch register has downstream uses"
    );

    // 3. Valid adjacent loads with unused scratch1 pair cleanly and drop dead scratch1.
    let mut func_ok = build_loads(0, 16, false);
    let remaps = pair_aarch64_packed_128_frame_transfers(&mut func_ok, &env, &keys);
    assert_eq!(
        remaps,
        vec![(SelectedInstructionId(2), (true, SelectedInstructionId(1)))]
    );
    assert_eq!(func_ok.blocks[0].instructions.len(), 1);
    assert!(matches!(
        func_ok.blocks[0].instructions[0].kind,
        SelectedInstructionKind::PackedLoad128FramePair { byte_offset: 0, .. }
    ));
    assert!(
        !func_ok
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(3)),
        "removed load's dead scratch vreg should be dropped rather than left with a stale origin"
    );
}

#[test]
fn pair_aarch64_packed_128_frame_transfers_preserves_inlined_obligations_coalesces_work_and_respects_barriers()
 {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let load_key = keys.packed_load_128_frame.unwrap();
    let load_row = env.constraint(load_key).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let vec_class = load_row.operands[0].class;
    let gpr = load_row.operands[1].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot = FrameStorageSlotId::Local(local_slot);
    let op1 = semantic_vocabulary::OperationId::new(10).unwrap();
    let ob1 = semantic_vocabulary::ObligationId::new(1).unwrap();
    let ob2 = semantic_vocabulary::ObligationId::new(2).unwrap();
    let callee = MachineId::new(7).unwrap();

    let make_func = |intervening_obligation: bool| {
        let mut prov0 = SelectedInstructionProvenance::default();
        prov0.operations.push(op1);
        prov0
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                units: 3,
            });
        prov0.push_inlined_obligation(callee, ob1);

        let mut prov1 = SelectedInstructionProvenance::default();
        prov1.operations.push(op1);
        prov1.values.push(ValueId::new(9).unwrap());
        prov1
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                units: 3,
            });
        prov1.push_inlined_obligation(callee, ob2);

        let mut instructions = vec![SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedLoad128Frame {
                slot,
                byte_offset: 0,
            },
            constraint: load_key,
            operands: make_operands(load_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]).into(),
            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: prov0,
        }];
        if intervening_obligation {
            let mut mid_prov = SelectedInstructionProvenance::default();
            mid_prov.push_inlined_obligation(
                callee,
                semantic_vocabulary::ObligationId::new(3).unwrap(),
            );
            instructions.push(instruction_with_provenance(
                SelectedInstructionId(3),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                make_operands(copy_row, &[VirtualRegisterId(4), VirtualRegisterId(5)]).into(),
                mid_prov,
            ));
        }
        instructions.push(SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedLoad128Frame {
                slot,
                byte_offset: 16,
            },
            constraint: load_key,
            operands: make_operands(load_row, &[VirtualRegisterId(2), VirtualRegisterId(3)]).into(),
            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: prov1,
        });

        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 32,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        scratch_virtual_register(
                            VirtualRegisterId(0),
                            vec_class,
                            packed_vector_scalar_type(),
                            SelectedInstructionId(1),
                            0,
                        ),
                        scratch_virtual_register(
                            VirtualRegisterId(1),
                            gpr,
                            u64_ty,
                            SelectedInstructionId(1),
                            1,
                        ),
                        scratch_virtual_register(
                            VirtualRegisterId(2),
                            vec_class,
                            packed_vector_scalar_type(),
                            SelectedInstructionId(2),
                            0,
                        ),
                        scratch_virtual_register(
                            VirtualRegisterId(3),
                            gpr,
                            u64_ty,
                            SelectedInstructionId(2),
                            1,
                        ),
                        entry_virtual_register(
                            VirtualRegisterId(4),
                            gpr,
                            u64_ty,
                            ValueId::new(1).unwrap(),
                            0,
                        ),
                        scratch_virtual_register(
                            VirtualRegisterId(5),
                            gpr,
                            u64_ty,
                            SelectedInstructionId(3),
                            1,
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(10, keys.return_unit, 1),
            )]
            .into(),
        }
    };

    // Adjacent loads pair cleanly: work units for op1 coalesce (3 + 3 = 6),
    // inlined_obligations from both loads survive, and values survive.
    let mut func_ok = make_func(false);
    let remaps = pair_aarch64_packed_128_frame_transfers(&mut func_ok, &env, &keys);
    assert_eq!(remaps.len(), 1);
    let paired = &func_ok.blocks[0].instructions[0];
    assert!(matches!(
        paired.kind,
        SelectedInstructionKind::PackedLoad128FramePair { byte_offset: 0, .. }
    ));
    assert!(paired.provenance.work_settles_only_claimed_sites());
    assert_eq!(paired.provenance.work.len(), 1);
    assert_eq!(paired.provenance.work[0].units, 6);
    assert!(
        paired
            .provenance
            .inlined_obligations()
            .contains(&(callee, ob1))
    );
    assert!(
        paired
            .provenance
            .inlined_obligations()
            .contains(&(callee, ob2))
    );
    assert!(paired.provenance.values.contains(&ValueId::new(9).unwrap()));

    // Intervening obligation-bearing instruction must block hoisting load 2 past it.
    let mut func_barrier = make_func(true);
    assert!(
        pair_aarch64_packed_128_frame_transfers(&mut func_barrier, &env, &keys).is_empty(),
        "must not hoist obligation/work-bearing load past an intervening obligation"
    );
}

#[test]
fn fuse_packed_reg_ops_and_bitops_pack_respect_settlements_obligations_barriers_and_pins() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let xor_key = packed_keys.bit_xor_u32x4_reg.unwrap();
    let and_key = packed_keys.bit_and_i16x8_reg;
    let xor_row = env.constraint(xor_key).unwrap();
    let and_row = env.constraint(and_key).unwrap();
    let vec_class = xor_row.operands[0].class;
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let vec_view = env
        .physical()
        .model()
        .classes
        .iter()
        .find(|c| c.id == vec_class)
        .unwrap()
        .views[0];
    let op1 = semantic_vocabulary::OperationId::new(5).unwrap();
    let callee = MachineId::new(3).unwrap();
    let ob1 = semantic_vocabulary::ObligationId::new(1).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let build = |settled: bool,
                 producer_inlined_ob: bool,
                 work_across_barrier: bool,
                 pin_consumer: bool| {
        let v_a = VirtualRegisterId(0);
        let v_b = VirtualRegisterId(1);
        let v_m = VirtualRegisterId(2);
        let v_diff = VirtualRegisterId(3);
        let v_masked = VirtualRegisterId(4);
        let v_out = VirtualRegisterId(5);
        let v_g0 = VirtualRegisterId(6);
        let v_g1 = VirtualRegisterId(7);

        let mut xor_prov = SelectedInstructionProvenance::default();
        if producer_inlined_ob {
            xor_prov.push_inlined_obligation(callee, ob1);
        }
        if work_across_barrier {
            xor_prov.operations.push(op1);
            xor_prov
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op1),
                    units: 2,
                });
        }

        let mut instructions = vec![
            instruction_with_provenance(
                SelectedInstructionId(1),
                SelectedInstructionKind::PackedBitXorU32x4Reg,
                xor_key,
                make_operands(xor_row, &[v_a, v_b, v_diff]).into(),
                xor_prov,
            ),
            plain_instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::PackedBitAndI16x8Reg,
                and_key,
                make_operands(and_row, &[v_diff, v_m, v_masked]).into(),
            ),
        ];
        if work_across_barrier {
            let mut barrier_prov = SelectedInstructionProvenance::default();
            barrier_prov.push_inlined_obligation(callee, ob1);
            instructions.push(instruction_with_provenance(
                SelectedInstructionId(3),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                make_operands(copy_row, &[v_g0, v_g1]).into(),
                barrier_prov,
            ));
        }
        let mut consumer_ops = make_operands(xor_row, &[v_masked, v_b, v_out]);
        if pin_consumer {
            consumer_ops[2].fixed_view = Some(vec_view);
        }
        instructions.push(plain_instruction(
            SelectedInstructionId(4),
            SelectedInstructionKind::PackedBitXorU32x4Reg,
            xor_key,
            (consumer_ops).into(),
        ));

        let boundary_settlements = if settled {
            vec![selected_instructions::SelectedBoundarySettlement {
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
            }]
        } else {
            vec![]
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                boundary_settlements,
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        entry_virtual_register(
                            v_a,
                            vec_class,
                            packed_vector_scalar_type(),
                            ValueId::new(1).unwrap(),
                            0,
                        ),
                        entry_virtual_register(
                            v_b,
                            vec_class,
                            packed_vector_scalar_type(),
                            ValueId::new(2).unwrap(),
                            1,
                        ),
                        entry_virtual_register(
                            v_m,
                            vec_class,
                            packed_vector_scalar_type(),
                            ValueId::new(3).unwrap(),
                            2,
                        ),
                        scratch_virtual_register(
                            v_diff,
                            vec_class,
                            packed_vector_scalar_type(),
                            SelectedInstructionId(1),
                            2,
                        ),
                        scratch_virtual_register(
                            v_masked,
                            vec_class,
                            packed_vector_scalar_type(),
                            SelectedInstructionId(2),
                            2,
                        ),
                        scratch_virtual_register(
                            v_out,
                            vec_class,
                            packed_vector_scalar_type(),
                            SelectedInstructionId(4),
                            2,
                        ),
                        entry_virtual_register(
                            v_g0,
                            gpr_class,
                            u64_ty,
                            ValueId::new(4).unwrap(),
                            3,
                        ),
                        scratch_virtual_register(
                            v_g1,
                            gpr_class,
                            u64_ty,
                            SelectedInstructionId(3),
                            1,
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_unit_terminator(10, keys.return_unit, 1),
            )]
            .into(),
        }
    };

    // Positive case: fuses cleanly to PackedBitSelectI16x8Reg and rehomes
    // destination InstructionScratch operand index from 2 to 3.
    let mut func_ok = build(false, false, false, false);
    assert!(fuse_packed_reg_ops(
        &mut func_ok,
        &env,
        &packed_keys,
        |_| false
    ));
    assert_eq!(
        func_ok.blocks[0].instructions.last().unwrap().kind,
        SelectedInstructionKind::PackedBitSelectI16x8Reg
    );
    assert_eq!(
        func_ok
            .virtual_registers
            .iter()
            .find(|v| v.id == VirtualRegisterId(5))
            .unwrap()
            .origin,
        scratch_origin(4, 3)
    );

    // Negative cases: settled block, producer with inlined obligations,
    // work moving across an obligation barrier, and fixed_view consumer.
    for (label, settled, ob, barrier, pin) in [
        ("settled block", true, false, false, false),
        ("producer has inlined obligation", false, true, false, false),
        ("work crosses obligation barrier", false, false, true, false),
        ("consumer operand has fixed_view", false, false, false, true),
    ] {
        let mut func = build(settled, ob, barrier, pin);
        assert!(
            !fuse_packed_reg_ops(&mut func, &env, &packed_keys, |_| false),
            "must refuse packed bitops fusion when {label}"
        );
        assert_eq!(
            func.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::PackedBitXorU32x4Reg,
            "consumer kind must remain unchanged when {label}"
        );
    }

    // Negative: work must not cross an AtomicFence barrier in aarch64_bitops_pack.
    let mut func_fence = build(false, false, true, false);
    func_fence.blocks[0].instructions[2] = instruction_without_operands(
        SelectedInstructionId(3),
        SelectedInstructionKind::AtomicFence,
        keys.jump,
    );
    assert!(
        !fuse_packed_reg_ops(&mut func_fence, &env, &packed_keys, |_| false),
        "bitops pack must not move work settlements across AtomicFence"
    );

    // Negative: early_clobber on consumer operand blocks fusion.
    let mut func_ec = build(false, false, false, false);
    func_ec.blocks[0].instructions.last_mut().unwrap().operands[2].early_clobber = true;
    assert!(
        !fuse_packed_reg_ops(&mut func_ec, &env, &packed_keys, |_| false),
        "bitops pack must refuse early_clobber consumer operand"
    );

    // Negative: another referenced vreg anchored on the 3-op consumer blocks 3->4 rewrite.
    let mut func_other = build(false, false, false, false);
    std::sync::Arc::make_mut(&mut func_other.contracts).virtual_registers[0].origin =
        scratch_origin(4, 0);
    assert!(
        !fuse_packed_reg_ops(&mut func_other, &env, &packed_keys, |_| false),
        "bitops pack must refuse 3-op -> 4-op rewrite when another vreg is anchored on consumer"
    );
}

#[test]
fn fuse_packed_reg_ops_mul_add_rehomes_scratch_origin_and_guards_early_clobber() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let mul_key = packed_keys.mul_i32x4_reg.unwrap();
    let add_key = packed_keys.add_u32x4_reg.unwrap();
    let fma_key = packed_keys.fma_f32x4_reg.unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let fma_row = env.constraint(fma_key).unwrap();
    let vec_class = mul_row.operands[0].class;

    let build = |anchor_other: bool, early_clobber_consumer: bool| {
        let v_a = VirtualRegisterId(0);
        let v_b = VirtualRegisterId(1);
        let v_c = VirtualRegisterId(2);
        let v_prod = VirtualRegisterId(3);
        let v_out = VirtualRegisterId(4);
        let mut add_ops = make_operands(add_row, &[v_c, v_prod, v_out]);
        if early_clobber_consumer {
            add_ops[2].early_clobber = true;
        }
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    plain_virtual_register(
                        v_a,
                        vec_class,
                        packed_vector_scalar_type(),
                        if anchor_other {
                            scratch_origin(2, 0)
                        } else {
                            entry_origin(0, 1)
                        },
                    ),
                    entry_virtual_register(
                        v_b,
                        vec_class,
                        packed_vector_scalar_type(),
                        ValueId::new(2).unwrap(),
                        1,
                    ),
                    entry_virtual_register(
                        v_c,
                        vec_class,
                        packed_vector_scalar_type(),
                        ValueId::new(3).unwrap(),
                        2,
                    ),
                    scratch_virtual_register(
                        v_prod,
                        vec_class,
                        packed_vector_scalar_type(),
                        SelectedInstructionId(1),
                        2,
                    ),
                    scratch_virtual_register(
                        v_out,
                        vec_class,
                        packed_vector_scalar_type(),
                        SelectedInstructionId(2),
                        2,
                    ),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                vec![
                    plain_instruction(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::PackedMulI32x4Reg,
                        mul_key,
                        make_operands(mul_row, &[v_a, v_b, v_prod]).into(),
                    ),
                    instruction_with_implicit_effects(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::PackedAddU32x4Reg,
                        add_key,
                        (add_ops).into(),
                        (add_row.implicit_uses.as_slice()).into(),
                        (add_row.implicit_defs.as_slice()).into(),
                        (fma_row.clobbers.as_slice()).into(),
                    ),
                ],
                return_unit_terminator(3, keys.return_unit, 1),
            )]
            .into(),
        }
    };

    let mut ok = build(false, false);
    assert!(fuse_packed_reg_ops(&mut ok, &env, &packed_keys, |_| false));
    assert_eq!(
        ok.blocks[0].instructions[1].kind,
        SelectedInstructionKind::PackedMulAddI32x4Reg
    );
    assert_eq!(
        ok.virtual_registers[4].origin,
        scratch_origin(2, 3),
        "3-op -> 4-op PackedMulAddI32x4Reg fusion must rehome dst InstructionScratch operand 2 -> 3"
    );

    let mut anchored = build(true, false);
    assert!(
        !fuse_packed_reg_ops(&mut anchored, &env, &packed_keys, |_| false),
        "must refuse 3-op -> 4-op fusion when another vreg is anchored on consumer"
    );

    let mut ec = build(false, true);
    assert!(
        !fuse_packed_reg_ops(&mut ec, &env, &packed_keys, |_| false),
        "must refuse fusion when consumer operand has early_clobber"
    );
}

#[test]
fn fold_constant_branches_protects_spill_slot_vregs_and_inlined_obligations() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let gpr = mat_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let callee = MachineId::new(2).unwrap();
    let ob = semantic_vocabulary::ObligationId::new(1).unwrap();

    let make_func = |cmp_has_inlined_ob: bool, dead_vreg_in_spill_slot: bool| {
        let mut cmp_prov = SelectedInstructionProvenance::default();
        if cmp_has_inlined_ob {
            cmp_prov.push_inlined_obligation(callee, ob);
        }
        let block_0 = block_from_raw_ids(
            0,
            1,
            vec![
                plain_instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    keys.materialize_i64,
                    make_operands(mat_row, &[VirtualRegisterId(0)]).into(),
                ),
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: Default::default(),
                    provenance: cmp_prov,
                },
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_with_implicit_effects(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    (cmp_row.implicit_defs.as_slice()).into(),
                    Default::default(),
                    Default::default(),
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let block_1 =
            block_from_raw_ids(1, 2, vec![], return_unit_terminator(4, keys.return_unit, 3));
        let block_2 = block_from_raw_ids(
            2,
            3,
            vec![plain_instruction(
                SelectedInstructionId(5),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(99),
                },
                keys.materialize_i64,
                make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
            )],
            return_unit_terminator(6, keys.return_unit, 4),
        );
        let local_storage_slots = if dead_vreg_in_spill_slot {
            vec![selected_instructions::SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(1),
                },
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(
                    LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(1),
                    },
                ),
            }]
        } else {
            vec![]
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots,
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        scratch_virtual_register(
                            VirtualRegisterId(0),
                            gpr,
                            u64_ty,
                            SelectedInstructionId(1),
                            0,
                        ),
                        scratch_virtual_register(
                            VirtualRegisterId(1),
                            gpr,
                            u64_ty,
                            SelectedInstructionId(5),
                            0,
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_0, block_1, block_2].into(),
        }
    };

    // Positive case: folds branch, removes compare, prunes dead block & dead vreg.
    let mut func_ok = make_func(false, false);
    assert!(fold_constant_branches(
        &mut func_ok,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert_eq!(func_ok.blocks.len(), 2);
    assert_eq!(func_ok.blocks[0].instructions.len(), 1);

    // Compare carrying an inlined obligation must NOT be removed (branch still folds to Jump).
    let mut func_ob = make_func(true, false);
    assert!(fold_constant_branches(
        &mut func_ob,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert!(matches!(
        func_ob.blocks[0].terminator,
        SelectedTerminator::Jump { .. }
    ));
    assert!(
        func_ob.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
        "must not remove CompareI64Zero that carries inlined_obligations"
    );

    // Dead block defining a vreg referenced by LocalStorageSlotId::Spill must NOT be pruned.
    let mut func_spill = make_func(false, true);
    assert!(fold_constant_branches(
        &mut func_spill,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert!(
        func_spill
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(1)),
        "must not drop virtual register referenced by LocalStorageSlotId::Spill"
    );

    // fuse_compare_zero_branches must also refuse CompareI64Zero with inlined_obligations,
    // while fusing the clean twin into BranchIfNonZeroI64.
    let mut func_cbnz_ob = make_func(true, false);
    assert!(
        !fuse_compare_zero_branches(&mut func_cbnz_ob, &env, &keys),
        "must not fuse CompareI64Zero that carries inlined_obligations"
    );
    let mut func_cbnz_ok = make_func(false, false);
    assert!(
        fuse_compare_zero_branches(&mut func_cbnz_ok, &env, &keys),
        "clean CompareI64Zero should fuse into BranchIfNonZeroI64"
    );

    // Negative: CompareI64Zero with implicit_uses or early_clobber Use must not fuse.
    let mut func_cbnz_imp_use = make_func(false, false);
    func_cbnz_imp_use.blocks[0].instructions[1]
        .implicit_uses
        .push(env.constraint(keys.compare_i64).unwrap().implicit_defs[0]);
    assert!(
        !fuse_compare_zero_branches(&mut func_cbnz_imp_use, &env, &keys),
        "must not drop implicit_uses when fusing CompareI64Zero into BranchIfNonZeroI64"
    );
    let mut func_cbnz_early = make_func(false, false);
    func_cbnz_early.blocks[0].instructions[1].operands[0].early_clobber = true;
    assert!(
        !fuse_compare_zero_branches(&mut func_cbnz_early, &env, &keys),
        "must not fuse CompareI64Zero with early_clobber Use operand"
    );

    // Negative: work on CompareI64Zero must not cross an intervening AtomicFence barrier
    // when fold_constant_branches folds the branch into Jump.
    let mut func_work_fence = make_func(false, false);
    let op_id = semantic_vocabulary::OperationId::new(7).unwrap();
    func_work_fence.blocks[0].instructions[1]
        .provenance
        .operations
        .push(op_id);
    func_work_fence.blocks[0].instructions[1]
        .provenance
        .work
        .push(operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
            units: 1,
        });
    func_work_fence.blocks[0]
        .instructions
        .push(instruction_without_operands(
            SelectedInstructionId(99),
            SelectedInstructionKind::AtomicFence,
            keys.jump,
        ));
    assert!(fold_constant_branches(
        &mut func_work_fence,
        &env,
        &keys,
        |_| false,
        false
    ));
    assert!(
        func_work_fence.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
        "CompareI64Zero carrying work must not be deleted across AtomicFence"
    );
}

#[test]
fn fold_known_widths_elides_zero_extend_u32_after_rotate_and_swap_bytes() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();
    let gpr = copy_row.operands[0].class;
    let integer_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let v_src = VirtualRegisterId(0);
    let v_rot = VirtualRegisterId(1);
    let v_rot_zext = VirtualRegisterId(2);
    let v_swap = VirtualRegisterId(3);
    let v_swap_zext = VirtualRegisterId(4);
    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(
            MachineId::new(1).unwrap(),
            vec![
                entry_virtual_register(v_src, gpr, integer_type, ValueId::new(1).unwrap(), 0),
                scratch_virtual_register(v_rot, gpr, integer_type, SelectedInstructionId(1), 1),
                scratch_virtual_register(
                    v_rot_zext,
                    gpr,
                    integer_type,
                    SelectedInstructionId(2),
                    1,
                ),
                scratch_virtual_register(v_swap, gpr, integer_type, SelectedInstructionId(3), 1),
                scratch_virtual_register(
                    v_swap_zext,
                    gpr,
                    integer_type,
                    SelectedInstructionId(4),
                    1,
                ),
            ],
        )),
        entry_block: SelectedBlockId(0),
        blocks: vec![block_from_raw_ids(
            0,
            1,
            vec![
                plain_instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::RotateRightI32Immediate { shift: 7 },
                    keys.extend_integer_word,
                    make_operands(ext_row, &[v_src, v_rot]).into(),
                ),
                plain_instruction(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ZeroExtendU32,
                    keys.copy_i64,
                    make_operands(copy_row, &[v_rot, v_rot_zext]).into(),
                ),
                plain_instruction(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::SwapBytesU32,
                    keys.extend_integer_word,
                    make_operands(ext_row, &[v_src, v_swap]).into(),
                ),
                plain_instruction(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::ZeroExtendU32,
                    keys.copy_i64,
                    make_operands(copy_row, &[v_swap, v_swap_zext]).into(),
                ),
            ],
            return_unit_terminator(5, keys.return_unit, 1),
        )]
        .into(),
    };

    assert!(fold_known_widths(
        &mut function,
        &env,
        &keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        function.blocks[0].instructions[1].kind,
        SelectedInstructionKind::CopyI64,
        "ZeroExtendU32 after RotateRightI32Immediate must fold to CopyI64"
    );
    assert_eq!(
        function.blocks[0].instructions[3].kind,
        SelectedInstructionKind::CopyI64,
        "ZeroExtendU32 after SwapBytesU32 must fold to CopyI64"
    );
}

#[test]
fn selected_width_proofs_respect_block_scope_multiple_definitions_and_abi_normalization() {
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::{SelectedInstructionKind as Kind, SelectedValueRanges};

    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = environment.selected_keys();
    let row = environment.constraint(keys.copy_i64).unwrap();
    let class = row.operands[0].class;
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let source = VirtualRegisterId(0);
    let raw = VirtualRegisterId(1);
    let mut carrier = entry_virtual_register(raw, class, byte, ValueId::new(2).unwrap(), 1);
    carrier.entry_fixed_view = Some(register_model::RegisterViewId(0));
    let mut registers = vec![
        entry_virtual_register(source, class, word, ValueId::new(1).unwrap(), 0),
        carrier,
    ];
    let mut extend = |input, kind, instruction| {
        let result = VirtualRegisterId(registers.len() as u32);
        let id = SelectedInstructionId(instruction);
        registers.push(scratch_virtual_register(result, class, word, id, 1));
        plain_instruction(
            id,
            kind,
            keys.copy_i64,
            make_operands(row, &[input, result]).into(),
        )
    };
    let blocks = vec![
        block_from_raw_ids(
            0,
            1,
            vec![
                extend(raw, Kind::ZeroExtendU8, 0),
                extend(source, Kind::SignExtendI8, 1),
            ],
            return_unit_terminator(2, keys.return_unit, 1),
        ),
        block_from_raw_ids(
            1,
            2,
            vec![
                extend(source, Kind::SignExtendI8, 3),
                extend(source, Kind::ZeroExtendU8, 4),
            ],
            return_unit_terminator(5, keys.return_unit, 2),
        ),
    ];
    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(empty_contracts(MachineId::new(1).unwrap(), registers)),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    };
    let selected = SelectedValueRanges {
        register_ranges: [(source, ValueRange::new(0, 255).unwrap())].into(),
        block_offsets: [0, 1, 1].into(),
        block_entries: [(source, ValueRange::new(0, 127).unwrap())].into(),
    };
    let proofs = Some(crate::aegraph::EntryRanges::with_selected(&selected));
    assert!(!fold_known_widths(
        &mut function,
        &environment,
        &keys,
        |register| register == source,
        proofs,
        false
    ));
    assert!(fold_known_widths(
        &mut function,
        &environment,
        &keys,
        |_| false,
        proofs,
        false
    ));
    assert_eq!(function.blocks[0].instructions[0].kind, Kind::ZeroExtendU8);
    assert_eq!(function.blocks[0].instructions[1].kind, Kind::CopyI64);
    assert_eq!(function.blocks[1].instructions[0].kind, Kind::SignExtendI8);
    assert_eq!(function.blocks[1].instructions[1].kind, Kind::CopyI64);
}

#[test]
fn fold_known_widths_propagates_block_parameter_widths_and_fails_closed() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let gpr = copy_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

    let build = |right_is_u64: bool| {
        let v_cond = VirtualRegisterId(0);
        let v_u32 = VirtualRegisterId(1);
        let v_other = VirtualRegisterId(2);
        let v_param = VirtualRegisterId(3);
        let v_zext = VirtualRegisterId(4);
        let binding = |argument: VirtualRegisterId| selected_instructions::SelectedValueBinding {
            semantic: operation_operands::values::ValueBinding {
                parameter: ValueId::new(9).unwrap(),
                argument: ValueId::new(10).unwrap(),
                scalar_type: u64_ty,
            },
            transport: selected_instructions::SelectedValueTransport::Registers {
                argument,
                parameter: v_param,
            },
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    entry_virtual_register(v_cond, gpr, u64_ty, ValueId::new(1).unwrap(), 0),
                    entry_virtual_register(v_u32, gpr, u32_ty, ValueId::new(2).unwrap(), 1),
                    plain_virtual_register(
                        v_other,
                        gpr,
                        if right_is_u64 { u64_ty } else { u32_ty },
                        if right_is_u64 {
                            entry_origin(2, 3)
                        } else {
                            scratch_origin(1, 0)
                        },
                    ),
                    plain_virtual_register(
                        v_param,
                        gpr,
                        u64_ty,
                        VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(1),
                            source_value: ValueId::new(9).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    scratch_virtual_register(v_zext, gpr, u64_ty, SelectedInstructionId(2), 1),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                block_from_raw_ids(
                    0,
                    1,
                    if right_is_u64 {
                        vec![]
                    } else {
                        vec![plain_instruction(
                            SelectedInstructionId(1),
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(42),
                            },
                            keys.materialize_i64,
                            make_operands(mat_row, &[v_other]).into(),
                        )]
                    },
                    SelectedTerminator::ConditionalBranch {
                        instruction: plain_instruction(
                            SelectedInstructionId(10),
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                            vec![plain_register_operand(
                                0,
                                v_cond,
                                RegisterOperandAccess::Use,
                                gpr,
                            )]
                            .into(),
                        ),
                        when_nonzero: SelectedSuccessor {
                            bindings: vec![binding(v_u32)],
                            ..successor_from_raw_ids(1, 2, 1)
                        },
                        when_zero: SelectedSuccessor {
                            bindings: vec![binding(v_other)],
                            ..successor_from_raw_ids(1, 2, 2)
                        },
                    },
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![plain_instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ZeroExtendU32,
                        keys.copy_i64,
                        make_operands(copy_row, &[v_param, v_zext]).into(),
                    )],
                    return_unit_terminator(3, keys.return_unit, 3),
                ),
            ]
            .into(),
        }
    };

    let mut narrow = build(false);
    assert!(fold_known_widths(
        &mut narrow,
        &env,
        &keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        narrow.blocks[1].instructions[0].kind,
        SelectedInstructionKind::CopyI64,
        "BlockParameter with all <=32-bit unsigned incoming args must fold ZeroExtendU32"
    );

    let mut wide = build(true);
    assert!(!fold_known_widths(
        &mut wide,
        &env,
        &keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        wide.blocks[1].instructions[0].kind,
        SelectedInstructionKind::ZeroExtendU32,
        "BlockParameter with an unknown u64 incoming arg must keep ZeroExtendU32"
    );
}

#[test]
fn forward_split_store32_to_load64_forwards_edge_only_escaped_and_across_jump_edge() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
    let integer_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let local_place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: local_place,
    };
    let frame_address_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let load64_key = keys.load64.unwrap();

    let make_func = |with_unknown_store: bool, split_across_jump: bool| {
        let v_zero = VirtualRegisterId(0);
        let v_tag = VirtualRegisterId(1);
        let v_ptr = VirtualRegisterId(2);
        let v_dst = VirtualRegisterId(3);
        let v_ext = VirtualRegisterId(4);
        let mut b0_insts = vec![
            plain_instruction(
                SelectedInstructionId(1),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                keys.materialize_i64,
                make_operands(env.constraint(keys.materialize_i64).unwrap(), &[v_zero]).into(),
            ),
            instruction_with_implicit_effects(
                SelectedInstructionId(2),
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                frame_address_key,
                make_operands(env.constraint(frame_address_key).unwrap(), &[v_ptr]).into(),
                (env.constraint(frame_address_key)
                    .unwrap()
                    .implicit_uses
                    .clone())
                .into(),
                Default::default(),
                Default::default(),
            ),
            plain_instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::Store {
                    byte_size: 8,
                    byte_offset: 0,
                },
                store_key,
                make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_zero]).into(),
            ),
            plain_instruction(
                SelectedInstructionId(4),
                SelectedInstructionKind::Store {
                    byte_size: 4,
                    byte_offset: 0,
                },
                store_key,
                make_operands(env.constraint(store_key).unwrap(), &[v_ptr, v_tag]).into(),
            ),
        ];
        let load_instruction = plain_instruction(
            SelectedInstructionId(6),
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            load64_key,
            vec![plain_register_operand(
                0,
                v_dst,
                RegisterOperandAccess::Def,
                gpr,
            )]
            .into(),
        );
        if with_unknown_store {
            b0_insts.push(plain_instruction(
                SelectedInstructionId(5),
                SelectedInstructionKind::Store {
                    byte_size: 8,
                    byte_offset: 0,
                },
                store_key,
                make_operands(env.constraint(store_key).unwrap(), &[v_ext, v_zero]).into(),
            ));
        }
        let unit_return = return_unit_terminator(7, keys.return_unit, 2);
        let blocks = if split_across_jump {
            let b0 = block_from_raw_ids(
                0,
                1,
                b0_insts,
                SelectedTerminator::Jump {
                    instruction: instruction_without_operands(
                        SelectedInstructionId(8),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                            source: selected_instructions::SelectedCaseDispatchSource::Local {
                                slot: local_slot,
                            },
                            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                            case_tag: 1,
                            payloads: vec![],
                            cleanup_actions: vec![],
                        }),
                        work: vec![],
                    },
                },
            );
            let b1 = selected_block(
                SelectedBlockId(1),
                SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                vec![load_instruction],
                unit_return,
            );
            vec![b0, b1]
        } else {
            b0_insts.push(load_instruction);
            let b0 = block_from_raw_ids(
                0,
                1,
                b0_insts,
                SelectedTerminator::Jump {
                    instruction: instruction_without_operands(
                        SelectedInstructionId(8),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                    ),
                    successor: SelectedSuccessor {
                        structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                            source: selected_instructions::SelectedCaseDispatchSource::Local {
                                slot: local_slot,
                            },
                            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                            case_tag: 1,
                            payloads: vec![],
                            cleanup_actions: vec![],
                        }),
                        ..successor_from_raw_ids(1, 2, 1)
                    },
                },
            );
            let b1 = block_from_raw_ids(1, 2, vec![], unit_return);
            vec![b0, b1]
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 16,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        scratch_virtual_register(
                            v_zero,
                            gpr,
                            integer_type,
                            SelectedInstructionId(1),
                            0,
                        ),
                        entry_virtual_register(
                            v_tag,
                            gpr,
                            integer_type,
                            ValueId::new(1).unwrap(),
                            0,
                        ),
                        scratch_virtual_register(
                            v_ptr,
                            gpr,
                            integer_type,
                            SelectedInstructionId(2),
                            0,
                        ),
                        scratch_virtual_register(
                            v_dst,
                            gpr,
                            integer_type,
                            SelectedInstructionId(6),
                            0,
                        ),
                        entry_virtual_register(
                            v_ext,
                            gpr,
                            integer_type,
                            ValueId::new(2).unwrap(),
                            1,
                        ),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        }
    };

    // 1. Same-block forwarding on an edge_only_escaped slot succeeds but does NOT return it for DSE.
    let target = SplitStoreTarget {
        environment: &env,
        keys: &keys,
        packed_keys: &packed_keys,
        vec128_class: vec128,
        gpr64_class: gpr,
    };
    let mut func_same = make_func(false, false);
    let mut next_inst = 100;
    let mut next_vreg = 100;
    let mut deleted = Vec::new();
    let dse_slots = forward_split_store32_to_load64(
        &mut func_same,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted.push(id),
    );
    assert!(
        dse_slots.is_empty(),
        "edge_only_escaped slot must not be returned for DSE"
    );
    assert_eq!(deleted, vec![SelectedInstructionId(6)]);
    assert!(
        func_same.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32)
    );

    // 2. Negative: unrelated non-local pointer store invalidates the edge_only_escaped slot.
    let mut func_clob = make_func(true, false);
    let mut deleted_clob = Vec::new();
    let _ = forward_split_store32_to_load64(
        &mut func_clob,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted_clob.push(id),
    );
    assert!(
        deleted_clob.is_empty(),
        "unrelated pointer store must invalidate edge_only_escaped slot"
    );

    // 3. Single-predecessor Jump edge carries stores32 into EdgeTransfer block.
    let mut func_edge = make_func(false, true);
    let mut deleted_edge = Vec::new();
    let dse_edge = forward_split_store32_to_load64(
        &mut func_edge,
        target,
        |_| false,
        &mut next_inst,
        &mut next_vreg,
        |id| deleted_edge.push(id),
    );
    assert_eq!(
        dse_edge,
        vec![local_slot],
        "EdgeTransferContinuation slot has materialized loads so it is eligible for DSE"
    );
    assert_eq!(deleted_edge, vec![SelectedInstructionId(6)]);
    assert_eq!(
        func_edge.blocks[1].instructions[0].kind,
        SelectedInstructionKind::ZeroExtendU32,
        "single-predecessor Jump edge must forward split stores into EdgeTransfer load"
    );
}

#[test]
fn forward_local_store32_and_packed_stores_to_scalar_loads_on_aarch64() {
    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec128 = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let vec_type = packed_vector_scalar_type();
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let frame_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let load32_key = keys.load32.unwrap();
    let load64_key = keys.load64.unwrap();
    let pstore64_key = keys.packed_store_64.unwrap();
    let pstore32_key = keys.packed_store_32.unwrap();
    let ret_key = keys.return_unit;

    let make_func = |store_inst: SelectedInstruction, load_inst: SelectedInstruction| {
        let v_ptr = VirtualRegisterId(0);
        let v_gpr_in = VirtualRegisterId(1);
        let v_vec_in = VirtualRegisterId(2);
        let v_dst = VirtualRegisterId(3);
        let block = block_from_raw_ids(
            0,
            1,
            vec![
                instruction_with_implicit_effects(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot),
                        byte_offset: 0,
                    },
                    frame_key,
                    make_operands(env.constraint(frame_key).unwrap(), &[v_ptr]).into(),
                    (env.constraint(frame_key).unwrap().implicit_uses.clone()).into(),
                    Default::default(),
                    Default::default(),
                ),
                store_inst,
                load_inst,
            ],
            return_unit_terminator(4, ret_key, 1),
        );
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 16,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    vec![
                        scratch_virtual_register(v_ptr, gpr, u64_ty, SelectedInstructionId(1), 0),
                        entry_virtual_register(v_gpr_in, gpr, u64_ty, ValueId::new(1).unwrap(), 0),
                        entry_virtual_register(
                            v_vec_in,
                            vec128,
                            vec_type,
                            ValueId::new(2).unwrap(),
                            1,
                        ),
                        scratch_virtual_register(v_dst, gpr, u64_ty, SelectedInstructionId(3), 1),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        }
    };

    // 1. Store(4) -> Load32 forwards directly to ZeroExtendU32.
    let mut f_s32 = make_func(
        plain_instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            make_operands(
                env.constraint(store_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            )
            .into(),
        ),
        plain_instruction(
            SelectedInstructionId(3),
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            load32_key,
            make_operands(
                env.constraint(load32_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(3)],
            )
            .into(),
        ),
    );
    let target = SplitStoreTarget {
        environment: &env,
        keys: &keys,
        packed_keys: &packed_keys,
        vec128_class: vec128,
        gpr64_class: gpr,
    };
    let (mut next_i, mut next_v) = (10u32, 10u32);
    let fwd = forward_split_store32_to_load64(
        &mut f_s32,
        target,
        |_| false,
        &mut next_i,
        &mut next_v,
        |_| {},
    );
    assert_eq!(fwd, vec![local_slot]);
    assert!(
        f_s32.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32),
        "Store(4) -> Load32 must forward to ZeroExtendU32"
    );

    // 2. PackedStore64 -> Load64 forwards directly to PackedToGpr64 on AArch64.
    let mut f_p64 = make_func(
        plain_instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
            pstore64_key,
            make_operands(
                env.constraint(pstore64_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
            )
            .into(),
        ),
        plain_instruction(
            SelectedInstructionId(3),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            make_operands(
                env.constraint(load64_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(3)],
            )
            .into(),
        ),
    );
    let fwd64 = forward_split_store32_to_load64(
        &mut f_p64,
        target,
        |_| false,
        &mut next_i,
        &mut next_v,
        |_| {},
    );
    assert_eq!(fwd64, vec![local_slot]);
    assert!(
        f_p64.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedToGpr64),
        "PackedStore64 -> Load64 must forward to PackedToGpr64 on AArch64"
    );

    // 3. PackedStore32 -> Load32 forwards to PackedToGpr64 + ZeroExtendU32 on AArch64.
    let mut f_p32 = make_func(
        plain_instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            pstore32_key,
            make_operands(
                env.constraint(pstore32_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
            )
            .into(),
        ),
        plain_instruction(
            SelectedInstructionId(3),
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            load32_key,
            make_operands(
                env.constraint(load32_key).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(3)],
            )
            .into(),
        ),
    );
    let fwd32 = forward_split_store32_to_load64(
        &mut f_p32,
        target,
        |_| false,
        &mut next_i,
        &mut next_v,
        |_| {},
    );
    assert_eq!(fwd32, vec![local_slot]);
    assert!(
        f_p32.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedToGpr64)
            && f_p32.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::ZeroExtendU32),
        "PackedStore32 -> Load32 must forward to PackedToGpr64 + ZeroExtendU32 on AArch64"
    );
}

#[test]
fn fuse_compare_zero_branches_collapses_cset_cbnz_pair_and_respects_multi_use() {
    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let cset_row = env.constraint(keys.materialize_boolean).unwrap();
    let cbz_key = keys.branch_if_zero.unwrap();
    let cbz_row = env.constraint(cbz_key).unwrap();

    let make_func = |extra_use_in_succ: bool| {
        let v_in = VirtualRegisterId(0);
        let v_bool = VirtualRegisterId(1);
        let v_out = VirtualRegisterId(2);
        let succ_insts = if extra_use_in_succ {
            vec![plain_instruction(
                SelectedInstructionId(10),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                make_operands(env.constraint(keys.copy_i64).unwrap(), &[v_bool, v_out]).into(),
            )]
        } else {
            vec![]
        };
        let block_0 = block_from_raw_ids(
            0,
            1,
            vec![
                instruction_from_constraint_row(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    make_operands(cmp_row, &[v_in]).into(),
                    cmp_row,
                ),
                instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    make_operands(cset_row, &[v_bool]).into(),
                    cset_row,
                ),
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::BranchIfNonZeroI64,
                    cbz_key,
                    make_operands(cbz_row, &[v_bool]).into(),
                    cbz_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let ret_block = |id: u32, src: u64, inst_id: u32, edge: u64, insts| {
            block_from_raw_ids(
                id,
                src,
                insts,
                return_unit_terminator(inst_id, keys.return_unit, edge),
            )
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                MachineId::new(1).unwrap(),
                vec![
                    entry_virtual_register(v_in, gpr, u64_ty, ValueId::new(1).unwrap(), 0),
                    scratch_virtual_register(v_bool, gpr, u64_ty, SelectedInstructionId(2), 0),
                    scratch_virtual_register(v_out, gpr, u64_ty, SelectedInstructionId(10), 1),
                ],
            )),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                block_0,
                ret_block(1, 2, 4, 3, succ_insts),
                ret_block(2, 3, 5, 4, vec![]),
            ]
            .into(),
        }
    };

    // Positive: single-use `cmp0 + cset eq + cbnz` collapses to `cbz` on `v_in` with swapped targets.
    let mut f_ok = make_func(false);
    assert!(fuse_compare_zero_branches(&mut f_ok, &env, &keys));
    assert!(f_ok.blocks[0].instructions.is_empty());
    assert!(matches!(
        &f_ok.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
            && instruction.operands[0].virtual_register == VirtualRegisterId(0)
            && when_zero.block == SelectedBlockId(1)
            && when_nonzero.block == SelectedBlockId(2)
    ));

    // Negative: when `v_bool` is also read in a successor, do not delete `cset`.
    let mut f_multi = make_func(true);
    assert!(!fuse_compare_zero_branches(&mut f_multi, &env, &keys));
    assert_eq!(f_multi.blocks[0].instructions.len(), 2);
}
