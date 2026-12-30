// Unit tests for post-promotion peephole and CFG cleanup passes.
// Mirrors `source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/cleanup-passes/cleanup_passes_test.omg`.

use super::super::fixtures::*;
use super::*;
use selected_instructions::{
    SelectedFunctionContracts, SelectedInstructionKind as Kind, SelectedSuccessor,
};
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, ValueId,
};

fn split_store_target<'a>(
    fixture: &'a SelectedIrFixture,
    packed_keys: &'a PackedRegKeys,
) -> SplitStoreTarget<'a> {
    SplitStoreTarget {
        environment: &fixture.environment,
        keys: &fixture.keys,
        packed_keys,
        vec128_class: fixture.row(packed_keys.shuffle_reg).operands[0].class,
        gpr64_class: fixture.gpr_class,
    }
}

fn run_split_store_forwarding(
    function: &mut SelectedFunction,
    target: SplitStoreTarget<'_>,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> (Vec<LocalStorageSlotId>, Vec<SelectedInstructionId>) {
    let mut deleted = Vec::new();
    let forwarded = forward_split_store32_to_load64(
        function,
        target,
        |_| false,
        next_instruction,
        next_register,
        |id| deleted.push(id),
    );
    (forwarded, deleted)
}

fn provenance_with_operation_work(
    operation: OperationId,
    units: u64,
    inlined: Option<(MachineId, ObligationId)>,
) -> SelectedInstructionProvenance {
    let mut provenance = SelectedInstructionProvenance::default();
    provenance.push_operation(operation);
    provenance.push_work(operation_evidence::provenance::WorkSettlement {
        site: operation_evidence::provenance::PsiProvenance::Operation(operation),
        units,
    });
    if let Some((callee, obligation)) = inlined {
        provenance.push_inlined_obligation(callee, obligation);
    }
    provenance
}

fn provenance_with_inlined_obligation(
    callee: MachineId,
    obligation: ObligationId,
) -> SelectedInstructionProvenance {
    let mut provenance = SelectedInstructionProvenance::default();
    provenance.push_inlined_obligation(callee, obligation);
    provenance
}

fn flag_reader_or_overwrite_instruction(
    fixture: &SelectedIrFixture,
    instruction_id: u32,
    reads_flags: bool,
) -> SelectedInstruction {
    if reads_flags {
        fixture.full_instruction(
            instruction_id,
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[1],
        )
    } else {
        fixture.compare_zero(instruction_id, 0)
    }
}

#[test]
fn fuse_compare_zero_branches_respects_cross_block_flag_readers() {
    let fixture = SelectedIrFixture::linux_arm64();
    let make_function = |successor_reads_flags: bool| {
        fixture.function(
            fixture.u64_registers(&[(0, entry_origin(0, 1)), (1, scratch_origin(3, 0))]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_zero(1, 0)],
                    fixture.branch_nonzero(
                        2,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![flag_reader_or_overwrite_instruction(
                        &fixture,
                        3,
                        successor_reads_flags,
                    )],
                    fixture.return_unit(4, 3),
                ),
                block_from_raw_ids(2, 3, vec![], fixture.return_unit(5, 4)),
            ],
        )
    };

    let mut live_flags = make_function(true);
    assert!(
        !fuse_compare_zero_branches(&mut live_flags, &fixture.environment, &fixture.keys),
        "must not fuse CompareI64Zero into cbnz when a successor reads NZCV on entry"
    );
    assert_eq!(live_flags.blocks[0].instructions.len(), 1);

    let mut dead_flags = make_function(false);
    assert!(
        fuse_compare_zero_branches(&mut dead_flags, &fixture.environment, &fixture.keys),
        "should fuse CompareI64Zero into cbnz when successors do not read NZCV"
    );
    assert!(dead_flags.blocks[0].instructions.is_empty());
}

#[test]
fn fold_constant_branches_keeps_compare_when_live_successor_reads_flags() {
    let fixture = SelectedIrFixture::linux_arm64();
    let make_function = |live_successor_reads_flags: bool| {
        fixture.function(
            fixture.u64_registers(&[(0, scratch_origin(1, 0)), (1, scratch_origin(4, 0))]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.materialize_u64(1, 1, 0), fixture.compare_zero(2, 0)],
                    fixture.branch_nonzero(
                        3,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![flag_reader_or_overwrite_instruction(
                        &fixture,
                        4,
                        live_successor_reads_flags,
                    )],
                    fixture.return_unit(5, 3),
                ),
                block_from_raw_ids(2, 3, vec![], fixture.return_unit(6, 4)),
            ],
        )
    };

    let mut live_flags = make_function(true);
    assert!(fold_constant_branches(
        &mut live_flags,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert!(
        live_flags.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::CompareI64Zero),
        "must preserve constant compare when the surviving successor reads flags on entry"
    );

    let mut dead_flags = make_function(false);
    assert!(fold_constant_branches(
        &mut dead_flags,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert!(
        !dead_flags.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::CompareI64Zero),
        "should remove constant compare when the surviving successor overwrites flags first"
    );
}

#[test]
fn forward_split_store32_to_load64_enforces_x86_flags_constraint_and_obligation_reads() {
    let fixture = SelectedIrFixture::linux_x64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let local_place = PlaceId::new(1).unwrap();
    let local_slot = structural_slot(1, 1);
    let frame_address_key = fixture.keys.frame_address.unwrap();
    let store_key = fixture.keys.store.unwrap();
    let load64_key = fixture.keys.load64.unwrap();

    let build_function = |with_live_flags: bool, with_obligation_read: bool| {
        let mut instructions = vec![
            fixture.full_instruction(
                1,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot).into(),
                    byte_offset: 0,
                },
                frame_address_key,
                &[2],
            ),
            fixture.full_instruction(
                2,
                Kind::Store {
                    byte_size: 4,
                    byte_offset: 0,
                },
                store_key,
                &[2, 0],
            ),
            fixture.full_instruction(
                3,
                Kind::Store {
                    byte_size: 4,
                    byte_offset: 4,
                },
                store_key,
                &[2, 1],
            ),
        ];
        if with_live_flags {
            instructions.push(fixture.compare_zero(4, 0));
        }
        instructions.push(fixture.full_instruction(
            5,
            Kind::Load64 { byte_offset: 0 },
            load64_key,
            &[2, 3],
        ));
        let (extra_blocks, entry_terminator) = if with_live_flags {
            (
                vec![block_from_raw_ids(1, 2, vec![], fixture.return_unit(7, 3))],
                fixture.branch_nonzero(
                    6,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(1, 2, 2),
                ),
            )
        } else {
            (vec![], fixture.return_unit(6, 1))
        };
        let mut blocks = vec![block_from_raw_ids(0, 1, instructions, entry_terminator)];
        blocks.extend(extra_blocks);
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
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [1; 32],
                    ),
                },
            }]
        } else {
            vec![]
        };
        fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 8, 8)],
            memory_accesses,
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(1, 0)),
                (3, scratch_origin(5, 1)),
            ]),
            blocks,
        )
    };

    // 1. Dead flags: forwards cleanly and uses keys.copy_i64 for ZeroExtendU32
    //    (matching `keys.for_semantic(MachineSemanticKind::ZeroExtendU32)`).
    let target = split_store_target(&fixture, &packed_keys);
    let mut function_ok = build_function(false, false);
    let (mut next_inst, mut next_vreg) = (20, 20);
    let (forwarded, deleted) =
        run_split_store_forwarding(&mut function_ok, target, &mut next_inst, &mut next_vreg);
    assert_eq!(forwarded, vec![local_slot]);
    assert_eq!(deleted, vec![SelectedInstructionId(5)]);
    let zero_extend = function_ok.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == Kind::ZeroExtendU32)
        .expect("ZeroExtendU32 should be emitted");
    assert_eq!(
        zero_extend.constraint, fixture.keys.copy_i64,
        "ZeroExtendU32 must use copy_i64 to match the ISA machine-effect catalog"
    );
    assert_eq!(
        fixture
            .keys
            .for_semantic(selected_instructions::MachineSemanticKind::ZeroExtendU32),
        Some(zero_extend.constraint)
    );
    let catalog = selected_instruction_analyses::prepared_machine_effect_catalog(
        fixture.environment.target(),
        fixture.environment.constraints(),
    )
    .unwrap();
    assert!(
        catalog.catalog().declarations.iter().any(|declaration| {
            declaration.semantic == selected_instructions::MachineSemanticKind::ZeroExtendU32
                && declaration.constraint == zero_extend.constraint
        }),
        "machine-effect catalog must declare (ZeroExtendU32, {:?})",
        zero_extend.constraint
    );
    assert_eq!(
        zero_extend.clobbers,
        fixture.row(fixture.keys.copy_i64).clobbers
    );

    // 2. Live condition_flags across Load64 on x86-64: must refuse forwarding.
    let mut function_flags = build_function(true, false);
    let (mut next_inst, mut next_vreg) = (20, 20);
    let (forwarded, deleted) =
        run_split_store_forwarding(&mut function_flags, target, &mut next_inst, &mut next_vreg);
    assert!(
        forwarded.is_empty() && deleted.is_empty(),
        "must refuse split store32->load64 forwarding when replacement clobbers live flags"
    );
    assert!(
        function_flags.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::Load64 { .. }))
    );

    // 3. Obligation read: must refuse deleting the Load64.
    let mut function_obligation = build_function(false, true);
    let (mut next_inst, mut next_vreg) = (20, 20);
    let (forwarded, deleted) = run_split_store_forwarding(
        &mut function_obligation,
        target,
        &mut next_inst,
        &mut next_vreg,
    );
    assert!(
        forwarded.is_empty() && deleted.is_empty(),
        "must refuse forwarding obligation-bearing Load64"
    );
}

#[test]
fn pair_aarch64_packed_128_frame_transfers_rejects_offset_saturation_and_used_scratch() {
    let fixture = SelectedIrFixture::linux_arm64();
    let load_key = fixture.keys.packed_load_128_frame.unwrap();
    let local_slot = structural_slot(1, 1);
    let slot = FrameStorageSlotId::Local(local_slot);

    let build_loads = |offset_0: u32, offset_1: u32, use_scratch_1: bool| {
        let mut instructions = vec![
            fixture.full_instruction(
                1,
                Kind::PackedLoad128Frame {
                    slot: slot.into(),
                    byte_offset: offset_0,
                },
                load_key,
                &[0, 1],
            ),
            fixture.full_instruction(
                2,
                Kind::PackedLoad128Frame {
                    slot: slot.into(),
                    byte_offset: offset_1,
                },
                load_key,
                &[2, 3],
            ),
        ];
        let mut virtual_registers = vec![
            fixture.vector_register(0, scratch_origin(1, 0)),
            fixture.u64_register(1, scratch_origin(1, 1)),
            fixture.vector_register(2, scratch_origin(2, 0)),
            fixture.u64_register(3, scratch_origin(2, 1)),
        ];
        if use_scratch_1 {
            instructions.push(fixture.copy_i64(3, 3, 4));
            virtual_registers.push(fixture.u64_register(4, scratch_origin(3, 1)));
        }
        fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 32, 16)],
            Vec::new(),
            virtual_registers,
            vec![block_from_raw_ids(
                0,
                1,
                instructions,
                fixture.return_unit(10, 1),
            )],
        )
    };

    // 1. Offset saturation near u32::MAX must not falsely pair identical/overlapping offsets.
    let mut saturated = build_loads(u32::MAX, u32::MAX, false);
    assert!(
        pair_aarch64_packed_128_frame_transfers(
            &mut saturated,
            &fixture.environment,
            &fixture.keys
        )
        .is_empty(),
        "must not pair u32::MAX with u32::MAX via saturating_add(16)"
    );
    let mut saturated_overlap = build_loads(u32::MAX - 8, u32::MAX, false);
    assert!(
        pair_aarch64_packed_128_frame_transfers(
            &mut saturated_overlap,
            &fixture.environment,
            &fixture.keys
        )
        .is_empty(),
        "must not pair overlapping u32::MAX - 8 and u32::MAX via saturating_add(16)"
    );

    // 2. Live scratch1 on removed load must block pairing.
    let mut used_scratch = build_loads(0, 16, true);
    assert!(
        pair_aarch64_packed_128_frame_transfers(
            &mut used_scratch,
            &fixture.environment,
            &fixture.keys
        )
        .is_empty(),
        "must refuse pairing when the removed load's scratch register has downstream uses"
    );

    // 3. Valid adjacent loads with unused scratch1 pair cleanly and drop dead scratch1.
    let mut paired_function = build_loads(0, 16, false);
    let remaps = pair_aarch64_packed_128_frame_transfers(
        &mut paired_function,
        &fixture.environment,
        &fixture.keys,
    );
    assert_eq!(
        remaps,
        vec![(SelectedInstructionId(2), (true, SelectedInstructionId(1)))]
    );
    assert_eq!(paired_function.blocks[0].instructions.len(), 1);
    assert!(matches!(
        paired_function.blocks[0].instructions[0].kind,
        Kind::PackedLoad128FramePair { byte_offset: 0, .. }
    ));
    assert!(
        !paired_function
            .virtual_registers
            .iter()
            .any(|register| register.id == VirtualRegisterId(3)),
        "removed load's dead scratch vreg should be dropped rather than left with a stale origin"
    );
}

#[test]
fn pair_aarch64_packed_128_frame_transfers_preserves_inlined_obligations_coalesces_work_and_respects_barriers()
 {
    let fixture = SelectedIrFixture::linux_arm64();
    let load_key = fixture.keys.packed_load_128_frame.unwrap();
    let local_slot = structural_slot(1, 1);
    let slot = FrameStorageSlotId::Local(local_slot);
    let operation_1 = OperationId::new(10).unwrap();
    let obligation_1 = ObligationId::new(1).unwrap();
    let obligation_2 = ObligationId::new(2).unwrap();
    let callee = MachineId::new(7).unwrap();

    let make_function = |intervening_obligation: bool| {
        let mut load_0 = fixture.full_instruction(
            1,
            Kind::PackedLoad128Frame {
                slot: slot.into(),
                byte_offset: 0,
            },
            load_key,
            &[0, 1],
        );
        load_0.provenance =
            provenance_with_operation_work(operation_1, 3, Some((callee, obligation_1)));

        let mut load_1 = fixture.full_instruction(
            2,
            Kind::PackedLoad128Frame {
                slot: slot.into(),
                byte_offset: 16,
            },
            load_key,
            &[2, 3],
        );
        load_1.provenance =
            provenance_with_operation_work(operation_1, 3, Some((callee, obligation_2)));
        load_1.provenance.push_value(ValueId::new(9).unwrap());

        let mut instructions = vec![load_0];
        if intervening_obligation {
            instructions.push(fixture.instruction_with_provenance(
                3,
                Kind::CopyI64,
                fixture.keys.copy_i64,
                &[4, 5],
                provenance_with_inlined_obligation(callee, ObligationId::new(3).unwrap()),
            ));
        }
        instructions.push(load_1);

        fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 32, 16)],
            Vec::new(),
            vec![
                fixture.vector_register(0, scratch_origin(1, 0)),
                fixture.u64_register(1, scratch_origin(1, 1)),
                fixture.vector_register(2, scratch_origin(2, 0)),
                fixture.u64_register(3, scratch_origin(2, 1)),
                fixture.u64_register(4, entry_origin(0, 1)),
                fixture.u64_register(5, scratch_origin(3, 1)),
            ],
            vec![block_from_raw_ids(
                0,
                1,
                instructions,
                fixture.return_unit(10, 1),
            )],
        )
    };

    // Adjacent loads pair cleanly: work units for operation_1 coalesce (3 + 3 = 6),
    // inlined_obligations from both loads survive, and values survive.
    let mut function_ok = make_function(false);
    let remaps = pair_aarch64_packed_128_frame_transfers(
        &mut function_ok,
        &fixture.environment,
        &fixture.keys,
    );
    assert_eq!(remaps.len(), 1);
    let paired = &function_ok.blocks[0].instructions[0];
    assert!(matches!(
        paired.kind,
        Kind::PackedLoad128FramePair { byte_offset: 0, .. }
    ));
    assert!(paired.provenance.work_settles_only_claimed_sites());
    assert_eq!(paired.provenance.work_slice().len(), 1);
    assert_eq!(paired.provenance.work_slice()[0].units, 6);
    assert!(
        paired
            .provenance
            .inlined_obligations()
            .contains(&(callee, obligation_1))
    );
    assert!(
        paired
            .provenance
            .inlined_obligations()
            .contains(&(callee, obligation_2))
    );
    assert!(
        paired
            .provenance
            .values_slice()
            .contains(&ValueId::new(9).unwrap())
    );

    // Intervening obligation-bearing instruction must block hoisting load 2 past it.
    let mut function_barrier = make_function(true);
    assert!(
        pair_aarch64_packed_128_frame_transfers(
            &mut function_barrier,
            &fixture.environment,
            &fixture.keys
        )
        .is_empty(),
        "must not hoist obligation/work-bearing load past an intervening obligation"
    );
}

#[test]
fn fuse_packed_reg_ops_and_bitops_pack_respect_settlements_obligations_barriers_and_pins() {
    let fixture = SelectedIrFixture::linux_arm64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let xor_key = packed_keys.bit_xor_u32x4_reg.unwrap();
    let and_key = packed_keys.bit_and_i16x8_reg;
    let vector_class = fixture.row(xor_key).operands[0].class;
    let vector_view = fixture
        .environment
        .physical()
        .model()
        .classes
        .iter()
        .find(|class| class.id == vector_class)
        .unwrap()
        .views[0];
    let operation_1 = OperationId::new(5).unwrap();
    let callee = MachineId::new(3).unwrap();
    let obligation_1 = ObligationId::new(1).unwrap();

    let build = |settled: bool,
                 producer_inlined_obligation: bool,
                 work_across_barrier: bool,
                 pin_consumer: bool| {
        let mut xor_provenance = if work_across_barrier {
            provenance_with_operation_work(operation_1, 2, None)
        } else {
            SelectedInstructionProvenance::default()
        };
        if producer_inlined_obligation {
            xor_provenance.push_inlined_obligation(callee, obligation_1);
        }

        let mut instructions = vec![
            fixture.instruction_with_provenance(
                1,
                Kind::PackedBitXorU32x4Reg,
                xor_key,
                &[0, 1, 3],
                xor_provenance,
            ),
            fixture.full_instruction(2, Kind::PackedBitAndI16x8Reg, and_key, &[3, 2, 4]),
        ];
        if work_across_barrier {
            instructions.push(fixture.instruction_with_provenance(
                3,
                Kind::CopyI64,
                fixture.keys.copy_i64,
                &[6, 7],
                provenance_with_inlined_obligation(callee, obligation_1),
            ));
        }
        let mut consumer =
            fixture.full_instruction(4, Kind::PackedBitXorU32x4Reg, xor_key, &[4, 1, 5]);
        if pin_consumer {
            consumer.operands[2].fixed_view = Some(vector_view);
        }
        instructions.push(consumer);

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
                        fixture.vector_register(0, entry_origin(0, 1)),
                        fixture.vector_register(1, entry_origin(1, 2)),
                        fixture.vector_register(2, entry_origin(2, 3)),
                        fixture.vector_register(3, scratch_origin(1, 2)),
                        fixture.vector_register(4, scratch_origin(2, 2)),
                        fixture.vector_register(5, scratch_origin(4, 2)),
                        fixture.u64_register(6, entry_origin(3, 4)),
                        fixture.u64_register(7, scratch_origin(3, 1)),
                    ],
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block_from_raw_ids(
                0,
                1,
                instructions,
                fixture.return_unit(10, 1),
            )]
            .into(),
        }
    };

    // Positive case: fuses cleanly to PackedBitSelectI16x8Reg and rehomes
    // destination InstructionScratch operand index from 2 to 3.
    let mut function_ok = build(false, false, false, false);
    assert!(fuse_packed_reg_ops(
        &mut function_ok,
        &fixture.environment,
        &packed_keys,
        |_| false
    ));
    assert_eq!(
        function_ok.blocks[0].instructions.last().unwrap().kind,
        Kind::PackedBitSelectI16x8Reg
    );
    assert_eq!(
        function_ok
            .virtual_registers
            .iter()
            .find(|register| register.id == VirtualRegisterId(5))
            .unwrap()
            .origin,
        scratch_origin(4, 3)
    );

    // Negative cases: settled block, producer with inlined obligations,
    // work moving across an obligation barrier, and fixed_view consumer.
    for (label, settled, obligation, barrier, pin) in [
        ("settled block", true, false, false, false),
        ("producer has inlined obligation", false, true, false, false),
        ("work crosses obligation barrier", false, false, true, false),
        ("consumer operand has fixed_view", false, false, false, true),
    ] {
        let mut function = build(settled, obligation, barrier, pin);
        assert!(
            !fuse_packed_reg_ops(&mut function, &fixture.environment, &packed_keys, |_| false),
            "must refuse packed bitops fusion when {label}"
        );
        assert_eq!(
            function.blocks[0].instructions.last().unwrap().kind,
            Kind::PackedBitXorU32x4Reg,
            "consumer kind must remain unchanged when {label}"
        );
    }

    // Negative: work must not cross an AtomicFence barrier in aarch64_bitops_pack.
    let mut function_fence = build(false, false, true, false);
    function_fence.blocks[0].instructions[2] = instruction_without_operands(
        SelectedInstructionId(3),
        Kind::AtomicFence,
        fixture.keys.jump,
    );
    assert!(
        !fuse_packed_reg_ops(
            &mut function_fence,
            &fixture.environment,
            &packed_keys,
            |_| false
        ),
        "bitops pack must not move work settlements across AtomicFence"
    );

    // Negative: early_clobber on consumer operand blocks fusion.
    let mut function_early_clobber = build(false, false, false, false);
    function_early_clobber.blocks[0]
        .instructions
        .last_mut()
        .unwrap()
        .operands[2]
        .early_clobber = true;
    assert!(
        !fuse_packed_reg_ops(
            &mut function_early_clobber,
            &fixture.environment,
            &packed_keys,
            |_| false
        ),
        "bitops pack must refuse early_clobber consumer operand"
    );

    // Negative: another referenced vreg anchored on the 3-op consumer blocks 3->4 rewrite.
    let mut function_anchored = build(false, false, false, false);
    std::sync::Arc::make_mut(&mut function_anchored.contracts).virtual_registers[0].origin =
        scratch_origin(4, 0);
    assert!(
        !fuse_packed_reg_ops(
            &mut function_anchored,
            &fixture.environment,
            &packed_keys,
            |_| false
        ),
        "bitops pack must refuse 3-op -> 4-op rewrite when another vreg is anchored on consumer"
    );
}

#[test]
fn fuse_packed_reg_ops_mul_add_rehomes_scratch_origin_and_guards_early_clobber() {
    let fixture = SelectedIrFixture::linux_arm64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let mul_key = packed_keys.mul_i32x4_reg.unwrap();
    let add_key = packed_keys.add_u32x4_reg.unwrap();
    let fma_row = fixture.row(packed_keys.fma_f32x4_reg.unwrap());

    let build = |anchor_other: bool, early_clobber_consumer: bool| {
        let mut add_instruction =
            fixture.full_instruction(2, Kind::PackedAddU32x4Reg, add_key, &[2, 3, 4]);
        add_instruction.clobbers = fma_row.clobbers.as_slice().into();
        if early_clobber_consumer {
            add_instruction.operands[2].early_clobber = true;
        }
        fixture.function(
            vec![
                fixture.vector_register(
                    0,
                    if anchor_other {
                        scratch_origin(2, 0)
                    } else {
                        entry_origin(0, 1)
                    },
                ),
                fixture.vector_register(1, entry_origin(1, 2)),
                fixture.vector_register(2, entry_origin(2, 3)),
                fixture.vector_register(3, scratch_origin(1, 2)),
                fixture.vector_register(4, scratch_origin(2, 2)),
            ],
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.full_instruction(1, Kind::PackedMulI32x4Reg, mul_key, &[0, 1, 3]),
                    add_instruction,
                ],
                fixture.return_unit(3, 1),
            )],
        )
    };

    let mut function_ok = build(false, false);
    assert!(fuse_packed_reg_ops(
        &mut function_ok,
        &fixture.environment,
        &packed_keys,
        |_| false
    ));
    assert_eq!(
        function_ok.blocks[0].instructions[1].kind,
        Kind::PackedMulAddI32x4Reg
    );
    assert_eq!(
        function_ok.virtual_registers[4].origin,
        scratch_origin(2, 3),
        "3-op -> 4-op PackedMulAddI32x4Reg fusion must rehome dst InstructionScratch operand 2 -> 3"
    );

    let mut anchored = build(true, false);
    assert!(
        !fuse_packed_reg_ops(&mut anchored, &fixture.environment, &packed_keys, |_| false),
        "must refuse 3-op -> 4-op fusion when another vreg is anchored on consumer"
    );

    let mut early_clobber = build(false, true);
    assert!(
        !fuse_packed_reg_ops(
            &mut early_clobber,
            &fixture.environment,
            &packed_keys,
            |_| false
        ),
        "must refuse fusion when consumer operand has early_clobber"
    );
}

#[test]
fn fold_constant_branches_protects_spill_slot_vregs_and_inlined_obligations() {
    let fixture = SelectedIrFixture::linux_arm64();
    let callee = MachineId::new(2).unwrap();
    let obligation = ObligationId::new(1).unwrap();

    let make_function = |compare_has_inlined_obligation: bool,
                         dead_register_in_spill_slot: bool| {
        let mut compare = fixture.compare_zero(2, 0);
        if compare_has_inlined_obligation {
            compare.provenance = provenance_with_inlined_obligation(callee, obligation);
        }
        let local_storage_slots = if dead_register_in_spill_slot {
            vec![local_storage_slot(
                LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(1),
                },
                8,
                8,
            )]
        } else {
            vec![]
        };
        fixture.function_with_slots(
            local_storage_slots,
            Vec::new(),
            fixture.u64_registers(&[(0, scratch_origin(1, 0)), (1, scratch_origin(5, 0))]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.materialize_u64(1, 1, 0), compare],
                    fixture.branch_nonzero(
                        3,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(1, 2, vec![], fixture.return_unit(4, 3)),
                block_from_raw_ids(
                    2,
                    3,
                    vec![fixture.materialize_u64(5, 99, 1)],
                    fixture.return_unit(6, 4),
                ),
            ],
        )
    };

    // Positive case: folds branch, removes compare, prunes dead block & dead vreg.
    let mut function_ok = make_function(false, false);
    assert!(fold_constant_branches(
        &mut function_ok,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert_eq!(function_ok.blocks.len(), 2);
    assert_eq!(function_ok.blocks[0].instructions.len(), 1);

    // Compare carrying an inlined obligation must NOT be removed (branch still folds to Jump).
    let mut function_obligation = make_function(true, false);
    assert!(fold_constant_branches(
        &mut function_obligation,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert!(matches!(
        function_obligation.blocks[0].terminator,
        SelectedTerminator::Jump { .. }
    ));
    assert!(
        function_obligation.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::CompareI64Zero),
        "must not remove CompareI64Zero that carries inlined_obligations"
    );

    // Dead block defining a vreg referenced by LocalStorageSlotId::Spill must NOT be pruned.
    let mut function_spill = make_function(false, true);
    assert!(fold_constant_branches(
        &mut function_spill,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert!(
        function_spill
            .virtual_registers
            .iter()
            .any(|register| register.id == VirtualRegisterId(1)),
        "must not drop virtual register referenced by LocalStorageSlotId::Spill"
    );

    // fuse_compare_zero_branches must also refuse CompareI64Zero with inlined_obligations,
    // while fusing the clean twin into BranchIfNonZeroI64.
    let mut cbnz_obligation = make_function(true, false);
    assert!(
        !fuse_compare_zero_branches(&mut cbnz_obligation, &fixture.environment, &fixture.keys),
        "must not fuse CompareI64Zero that carries inlined_obligations"
    );
    let mut cbnz_ok = make_function(false, false);
    assert!(
        fuse_compare_zero_branches(&mut cbnz_ok, &fixture.environment, &fixture.keys),
        "clean CompareI64Zero should fuse into BranchIfNonZeroI64"
    );

    // Negative: CompareI64Zero with implicit_uses or early_clobber Use must not fuse.
    let mut cbnz_implicit_use = make_function(false, false);
    cbnz_implicit_use.blocks[0].instructions[1]
        .implicit_uses
        .push(fixture.row(fixture.keys.compare_i64).implicit_defs[0]);
    assert!(
        !fuse_compare_zero_branches(&mut cbnz_implicit_use, &fixture.environment, &fixture.keys),
        "must not drop implicit_uses when fusing CompareI64Zero into BranchIfNonZeroI64"
    );
    let mut cbnz_early_clobber = make_function(false, false);
    cbnz_early_clobber.blocks[0].instructions[1].operands[0].early_clobber = true;
    assert!(
        !fuse_compare_zero_branches(&mut cbnz_early_clobber, &fixture.environment, &fixture.keys),
        "must not fuse CompareI64Zero with early_clobber Use operand"
    );

    // Negative: work on CompareI64Zero must not cross an intervening AtomicFence barrier
    // when fold_constant_branches folds the branch into Jump.
    let mut work_fence = make_function(false, false);
    work_fence.blocks[0].instructions[1].provenance =
        provenance_with_operation_work(OperationId::new(7).unwrap(), 1, None);
    work_fence.blocks[0]
        .instructions
        .push(instruction_without_operands(
            SelectedInstructionId(99),
            Kind::AtomicFence,
            fixture.keys.jump,
        ));
    assert!(fold_constant_branches(
        &mut work_fence,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        false
    ));
    assert!(
        work_fence.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::CompareI64Zero),
        "CompareI64Zero carrying work must not be deleted across AtomicFence"
    );
}

#[test]
fn fold_known_widths_elides_zero_extend_u32_after_rotate_and_swap_bytes() {
    let fixture = SelectedIrFixture::linux_arm64();
    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(1, 1)),
            (2, scratch_origin(2, 1)),
            (3, scratch_origin(3, 1)),
            (4, scratch_origin(4, 1)),
        ]),
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                fixture.full_instruction(
                    1,
                    Kind::RotateRightI32Immediate { shift: 7 },
                    fixture.keys.extend_integer_word,
                    &[0, 1],
                ),
                fixture.full_instruction(2, Kind::ZeroExtendU32, fixture.keys.copy_i64, &[1, 2]),
                fixture.full_instruction(
                    3,
                    Kind::SwapBytesU32,
                    fixture.keys.extend_integer_word,
                    &[0, 3],
                ),
                fixture.full_instruction(4, Kind::ZeroExtendU32, fixture.keys.copy_i64, &[3, 4]),
            ],
            fixture.return_unit(5, 1),
        )],
    );

    assert!(fold_known_widths(
        &mut function,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        function.blocks[0].instructions[1].kind,
        Kind::CopyI64,
        "ZeroExtendU32 after RotateRightI32Immediate must fold to CopyI64"
    );
    assert_eq!(
        function.blocks[0].instructions[3].kind,
        Kind::CopyI64,
        "ZeroExtendU32 after SwapBytesU32 must fold to CopyI64"
    );
}

#[test]
fn selected_width_proofs_respect_block_scope_multiple_definitions_and_abi_normalization() {
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::SelectedValueRanges;

    let fixture = SelectedIrFixture::linux_arm64();
    let byte_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let source = VirtualRegisterId(0);
    let mut carrier = fixture.gpr_register(1, byte_type, entry_origin(1, 2));
    carrier.entry_fixed_view = Some(register_model::RegisterViewId(0));
    let mut registers = vec![fixture.u64_register(0, entry_origin(0, 1)), carrier];
    let mut extend = |input: u32, kind: Kind, instruction: u32| {
        let result = registers.len() as u32;
        registers.push(fixture.u64_register(result, scratch_origin(instruction, 1)));
        fixture.full_instruction(instruction, kind, fixture.keys.copy_i64, &[input, result])
    };
    let blocks = vec![
        block_from_raw_ids(
            0,
            1,
            vec![
                extend(1, Kind::ZeroExtendU8, 0),
                extend(0, Kind::SignExtendI8, 1),
            ],
            fixture.return_unit(2, 1),
        ),
        block_from_raw_ids(
            1,
            2,
            vec![
                extend(0, Kind::SignExtendI8, 3),
                extend(0, Kind::ZeroExtendU8, 4),
            ],
            fixture.return_unit(5, 2),
        ),
    ];
    let mut function = fixture.function(registers, blocks);
    let selected = SelectedValueRanges {
        register_ranges: [(source, ValueRange::new(0, 255).unwrap())].into(),
        block_offsets: [0, 1, 1].into(),
        block_entries: [(source, ValueRange::new(0, 127).unwrap())].into(),
    };
    let proofs = Some(crate::aegraph::EntryRanges::with_selected(&selected));
    assert!(!fold_known_widths(
        &mut function,
        &fixture.environment,
        &fixture.keys,
        |register| register == source,
        proofs,
        false
    ));
    assert!(fold_known_widths(
        &mut function,
        &fixture.environment,
        &fixture.keys,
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
    let fixture = SelectedIrFixture::linux_arm64();
    let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

    let build = |right_is_u64: bool| {
        let edge_binding =
            |argument: u32| register_value_binding_values(argument, 10, 3, 9, unsigned_u64());
        fixture.function(
            vec![
                fixture.u64_register(0, entry_origin(0, 1)),
                fixture.gpr_register(1, u32_type, entry_origin(1, 2)),
                fixture.gpr_register(
                    2,
                    if right_is_u64 {
                        unsigned_u64()
                    } else {
                        u32_type
                    },
                    if right_is_u64 {
                        entry_origin(2, 3)
                    } else {
                        scratch_origin(1, 0)
                    },
                ),
                fixture.u64_register(3, block_parameter_origin(1, 0, 9)),
                fixture.u64_register(4, scratch_origin(2, 1)),
            ],
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    if right_is_u64 {
                        vec![]
                    } else {
                        vec![fixture.materialize_u64(1, 42, 2)]
                    },
                    SelectedTerminator::ConditionalBranch {
                        instruction: plain_instruction(
                            SelectedInstructionId(10),
                            Kind::ConditionalBranchNonZero,
                            fixture.keys.conditional_branch,
                            vec![plain_register_operand(
                                0,
                                VirtualRegisterId(0),
                                RegisterOperandAccess::Use,
                                fixture.gpr_class,
                            )]
                            .into(),
                        ),
                        when_nonzero: successor_with_bindings(1, 2, 1, vec![edge_binding(1)]),
                        when_zero: successor_with_bindings(1, 2, 2, vec![edge_binding(2)]),
                    },
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.full_instruction(
                        2,
                        Kind::ZeroExtendU32,
                        fixture.keys.copy_i64,
                        &[3, 4],
                    )],
                    fixture.return_unit(3, 3),
                ),
            ],
        )
    };

    let mut narrow = build(false);
    assert!(fold_known_widths(
        &mut narrow,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        narrow.blocks[1].instructions[0].kind,
        Kind::CopyI64,
        "BlockParameter with all <=32-bit unsigned incoming args must fold ZeroExtendU32"
    );

    let mut wide = build(true);
    assert!(!fold_known_widths(
        &mut wide,
        &fixture.environment,
        &fixture.keys,
        |_| false,
        None,
        false,
    ));
    assert_eq!(
        wide.blocks[1].instructions[0].kind,
        Kind::ZeroExtendU32,
        "BlockParameter with an unknown u64 incoming arg must keep ZeroExtendU32"
    );
}

#[test]
fn forward_split_store32_to_load64_forwards_edge_only_escaped_and_across_jump_edge() {
    let fixture = SelectedIrFixture::linux_x64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let local_slot = structural_slot(1, 1);
    let frame_address_key = fixture.keys.frame_address.unwrap();
    let store_key = fixture.keys.store.unwrap();
    let load64_key = fixture.keys.load64.unwrap();

    let make_function = |with_unknown_store: bool, split_across_jump: bool| {
        let mut entry_instructions = vec![
            fixture.materialize_u64(1, 0, 0),
            fixture.full_instruction(
                2,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot).into(),
                    byte_offset: 0,
                },
                frame_address_key,
                &[2],
            ),
            fixture.full_instruction(
                3,
                Kind::Store {
                    byte_size: 8,
                    byte_offset: 0,
                },
                store_key,
                &[2, 0],
            ),
            fixture.full_instruction(
                4,
                Kind::Store {
                    byte_size: 4,
                    byte_offset: 0,
                },
                store_key,
                &[2, 1],
            ),
        ];
        if with_unknown_store {
            entry_instructions.push(fixture.full_instruction(
                5,
                Kind::Store {
                    byte_size: 8,
                    byte_offset: 0,
                },
                store_key,
                &[4, 0],
            ));
        }
        let load_instruction = plain_instruction(
            SelectedInstructionId(6),
            Kind::Load64Frame {
                slot: FrameStorageSlotId::Local(local_slot).into(),
                byte_offset: 0,
            },
            load64_key,
            vec![plain_register_operand(
                0,
                VirtualRegisterId(3),
                RegisterOperandAccess::Def,
                fixture.gpr_class,
            )]
            .into(),
        );
        let case_edge = Some(selected_instructions::SelectedStructuralCaseEdge {
            source: selected_instructions::SelectedCaseDispatchSource::Local { slot: local_slot },
            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            case_tag: 1,
            payloads: vec![],
            cleanup_actions: vec![],
        });
        let unit_return = fixture.return_unit(7, 2);
        let mut successor = SelectedSuccessor {
            structural_case: case_edge,
            ..successor_from_raw_ids(1, 2, 1)
        };
        let blocks = if split_across_jump {
            successor.role = SelectedSuccessorRole::EdgeTransferContinuation;
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    entry_instructions,
                    SelectedTerminator::Jump {
                        instruction: instruction_without_operands(
                            SelectedInstructionId(8),
                            Kind::Jump,
                            fixture.keys.jump,
                        ),
                        successor,
                    },
                ),
                selected_block(
                    SelectedBlockId(1),
                    SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: BlockId::new(2).unwrap(),
                    },
                    vec![load_instruction],
                    unit_return,
                ),
            ]
        } else {
            entry_instructions.push(load_instruction);
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    entry_instructions,
                    SelectedTerminator::Jump {
                        instruction: instruction_without_operands(
                            SelectedInstructionId(8),
                            Kind::Jump,
                            fixture.keys.jump,
                        ),
                        successor,
                    },
                ),
                block_from_raw_ids(1, 2, vec![], unit_return),
            ]
        };
        fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 16, 8)],
            Vec::new(),
            fixture.u64_registers(&[
                (0, scratch_origin(1, 0)),
                (1, entry_origin(0, 1)),
                (2, scratch_origin(2, 0)),
                (3, scratch_origin(6, 0)),
                (4, entry_origin(1, 2)),
            ]),
            blocks,
        )
    };

    // 1. Same-block forwarding on an edge_only_escaped slot succeeds but does NOT return it for DSE.
    let target = split_store_target(&fixture, &packed_keys);
    let mut function_same = make_function(false, false);
    let (mut next_inst, mut next_vreg) = (100, 100);
    let (dse_slots, deleted) =
        run_split_store_forwarding(&mut function_same, target, &mut next_inst, &mut next_vreg);
    assert!(
        dse_slots.is_empty(),
        "edge_only_escaped slot must not be returned for DSE"
    );
    assert_eq!(deleted, vec![SelectedInstructionId(6)]);
    assert!(
        function_same.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::ZeroExtendU32)
    );

    // 2. Negative: unrelated non-local pointer store invalidates the edge_only_escaped slot.
    let mut function_clobbered = make_function(true, false);
    let (_, deleted_clobbered) = run_split_store_forwarding(
        &mut function_clobbered,
        target,
        &mut next_inst,
        &mut next_vreg,
    );
    assert!(
        deleted_clobbered.is_empty(),
        "unrelated pointer store must invalidate edge_only_escaped slot"
    );

    // 3. Single-predecessor Jump edge carries stores32 into EdgeTransfer block.
    let mut function_edge = make_function(false, true);
    let (dse_edge, deleted_edge) =
        run_split_store_forwarding(&mut function_edge, target, &mut next_inst, &mut next_vreg);
    assert_eq!(
        dse_edge,
        vec![local_slot],
        "EdgeTransferContinuation slot has materialized loads so it is eligible for DSE"
    );
    assert_eq!(deleted_edge, vec![SelectedInstructionId(6)]);
    assert_eq!(
        function_edge.blocks[1].instructions[0].kind,
        Kind::ZeroExtendU32,
        "single-predecessor Jump edge must forward split stores into EdgeTransfer load"
    );
}

#[test]
fn forward_local_store32_and_packed_stores_to_scalar_loads_on_aarch64() {
    let fixture = SelectedIrFixture::macos_arm64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let local_slot = structural_slot(1, 1);
    let target = split_store_target(&fixture, &packed_keys);
    let (mut next_inst, mut next_vreg) = (10u32, 10u32);

    let mut run_pair = |store_instruction: SelectedInstruction,
                        load_instruction: SelectedInstruction| {
        let mut function = fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 16, 16)],
            Vec::new(),
            vec![
                fixture.u64_register(0, scratch_origin(1, 0)),
                fixture.u64_register(1, entry_origin(0, 1)),
                fixture.vector_register(2, entry_origin(1, 2)),
                fixture.u64_register(3, scratch_origin(3, 1)),
            ],
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.full_instruction(
                        1,
                        Kind::FrameAddress {
                            slot: FrameStorageSlotId::Local(local_slot).into(),
                            byte_offset: 0,
                        },
                        fixture.keys.frame_address.unwrap(),
                        &[0],
                    ),
                    store_instruction,
                    load_instruction,
                ],
                fixture.return_unit(4, 1),
            )],
        );
        let (forwarded, _) =
            run_split_store_forwarding(&mut function, target, &mut next_inst, &mut next_vreg);
        (function, forwarded)
    };

    // 1. Store(4) -> Load32 forwards directly to ZeroExtendU32.
    let (function_s32, forwarded) = run_pair(
        fixture.full_instruction(
            2,
            Kind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            fixture.keys.store.unwrap(),
            &[0, 1],
        ),
        fixture.full_instruction(
            3,
            Kind::Load32 { byte_offset: 0 },
            fixture.keys.load32.unwrap(),
            &[0, 3],
        ),
    );
    assert_eq!(forwarded, vec![local_slot]);
    assert!(
        function_s32.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::ZeroExtendU32),
        "Store(4) -> Load32 must forward to ZeroExtendU32"
    );

    // 2. PackedStore64 -> Load64 forwards directly to PackedToGpr64 on AArch64.
    let (function_p64, forwarded_64) = run_pair(
        fixture.full_instruction(
            2,
            Kind::PackedStore64 { byte_offset: 0 },
            fixture.keys.packed_store_64.unwrap(),
            &[0, 2],
        ),
        fixture.full_instruction(
            3,
            Kind::Load64 { byte_offset: 0 },
            fixture.keys.load64.unwrap(),
            &[0, 3],
        ),
    );
    assert_eq!(forwarded_64, vec![local_slot]);
    assert!(
        function_p64.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::PackedToGpr64),
        "PackedStore64 -> Load64 must forward to PackedToGpr64 on AArch64"
    );

    // 3. PackedStore32 -> Load32 forwards to PackedToGpr64 + ZeroExtendU32 on AArch64.
    let (function_p32, forwarded_32) = run_pair(
        fixture.full_instruction(
            2,
            Kind::PackedStore32 { byte_offset: 0 },
            fixture.keys.packed_store_32.unwrap(),
            &[0, 2],
        ),
        fixture.full_instruction(
            3,
            Kind::Load32 { byte_offset: 0 },
            fixture.keys.load32.unwrap(),
            &[0, 3],
        ),
    );
    assert_eq!(forwarded_32, vec![local_slot]);
    assert!(
        function_p32.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::PackedToGpr64)
            && function_p32.blocks[0]
                .instructions
                .iter()
                .any(|instruction| instruction.kind == Kind::ZeroExtendU32),
        "PackedStore32 -> Load32 must forward to PackedToGpr64 + ZeroExtendU32 on AArch64"
    );
}

#[test]
fn fuse_compare_zero_branches_collapses_cset_cbnz_pair_and_respects_multi_use() {
    let fixture = SelectedIrFixture::macos_arm64();
    let cbz_key = fixture.keys.branch_if_zero.unwrap();

    let make_function = |extra_use_in_successor: bool| {
        let successor_instructions = if extra_use_in_successor {
            vec![fixture.copy_i64(10, 1, 2)]
        } else {
            vec![]
        };
        fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(2, 0)),
                (2, scratch_origin(10, 1)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.compare_zero(1, 0),
                        fixture.full_instruction(
                            2,
                            Kind::MaterializeBooleanEqual,
                            fixture.keys.materialize_boolean,
                            &[1],
                        ),
                    ],
                    SelectedTerminator::ConditionalBranch {
                        instruction: fixture.full_instruction(
                            3,
                            Kind::BranchIfNonZeroI64,
                            cbz_key,
                            &[1],
                        ),
                        when_nonzero: successor_from_raw_ids(1, 2, 1),
                        when_zero: successor_from_raw_ids(2, 3, 2),
                    },
                ),
                block_from_raw_ids(1, 2, successor_instructions, fixture.return_unit(4, 3)),
                block_from_raw_ids(2, 3, vec![], fixture.return_unit(5, 4)),
            ],
        )
    };

    // Positive: single-use `cmp0 + cset eq + cbnz` collapses to `cbz` on `v_in` with swapped targets.
    let mut function_ok = make_function(false);
    assert!(fuse_compare_zero_branches(
        &mut function_ok,
        &fixture.environment,
        &fixture.keys
    ));
    assert!(function_ok.blocks[0].instructions.is_empty());
    assert!(matches!(
        &function_ok.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == Kind::BranchIfZeroI64
            && instruction.operands[0].virtual_register == VirtualRegisterId(0)
            && when_zero.block == SelectedBlockId(1)
            && when_nonzero.block == SelectedBlockId(2)
    ));

    // Negative: when `v_bool` is also read in a successor, do not delete `cset`.
    let mut function_multi_use = make_function(true);
    assert!(!fuse_compare_zero_branches(
        &mut function_multi_use,
        &fixture.environment,
        &fixture.keys
    ));
    assert_eq!(function_multi_use.blocks[0].instructions.len(), 2);
}
