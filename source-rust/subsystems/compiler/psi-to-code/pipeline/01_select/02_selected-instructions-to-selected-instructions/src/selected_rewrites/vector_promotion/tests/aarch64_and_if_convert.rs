// Unit tests for AArch64-specific rewrites (packed shift/narrowing fusion,
// addressing-mode folding, large-offset splitting, load/store pairing, shifted
// ALU/compare/test fusion) plus cross-target if-conversion, ccmp chains, flag
// reuse, strength reduction, range-check folding, and tiny loop unrolling.

use super::super::fixtures::*;
use super::*;

fn run_empty_dce(function: &mut SelectedFunction) {
    super::cleanup::dce_and_copy_prop(
        function,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );
}

#[test]
fn dce_eliminates_dead_pure_alu_and_frame_address_chains_with_obligations() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let obligation_1 = semantic_vocabulary::ObligationId::new(1).unwrap();
    let obligation_2 = semantic_vocabulary::ObligationId::new(2).unwrap();
    let obligation_3 = semantic_vocabulary::ObligationId::new(3).unwrap();
    let accepted_fact =
        optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"test");
    let operation_id = semantic_vocabulary::OperationId::new(1).unwrap();
    let work_settlement = operation_evidence::provenance::WorkSettlement {
        site: operation_evidence::provenance::PsiProvenance::Operation(operation_id),
        units: 1,
    };
    let make_provenance = |obligation: semantic_vocabulary::ObligationId| {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation_id],
                obligations: vec![obligation],
                work: vec![work_settlement],
                ..Default::default()
            },
        )
    };

    let instructions = vec![
        fixture.plain_with_provenance(
            0,
            Kind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(48),
                obligation: obligation_1,
                accepted_fact,
            },
            keys.add_i64_immediate,
            &[0, 1],
            make_provenance(obligation_1),
        ),
        fixture.plain_with_provenance(
            1,
            Kind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(96),
                obligation: obligation_2,
                accepted_fact,
            },
            keys.add_i64_immediate,
            &[0, 2],
            make_provenance(obligation_2),
        ),
        fixture.plain_with_provenance(
            2,
            Kind::ExactSubtractI64 {
                obligation: obligation_3,
                accepted_fact,
            },
            keys.subtract_i64,
            &[2, 1, 3],
            make_provenance(obligation_3),
        ),
        fixture.plain_with_provenance(
            3,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(inlined_slot(0, 0)),
                byte_offset: 16,
            },
            keys.frame_address.unwrap(),
            &[4],
            make_provenance(obligation_1),
        ),
        fixture.plain_with_provenance(
            4,
            Kind::CopyI64,
            keys.copy_i64,
            &[4, 5],
            make_provenance(obligation_2),
        ),
    ];

    let virtual_registers: Vec<VirtualRegister> = (0..=5_u32)
        .map(|register_id| {
            fixture.u64_register(
                register_id,
                if register_id == 0 {
                    entry_origin(0, 1)
                } else {
                    scratch_origin(register_id - 1, 0)
                },
            )
        })
        .collect();
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(5, 1),
        )],
    );

    run_empty_dce(&mut function);

    assert!(
        function.blocks[0].instructions.is_empty(),
        "dead sub-slice ExactAdd/ExactSub and FrameAddress/CopyI64 chains must be iteratively eliminated, left: {:?}",
        function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| &instruction.kind)
            .collect::<Vec<_>>()
    );
    let terminator_provenance =
        &selected_instructions::terminator_instruction(&function.blocks[0].terminator).provenance;
    assert_eq!(
        terminator_provenance.obligations.as_slice(),
        &[obligation_1, obligation_2, obligation_3],
        "eliminated instructions' obligations must be preserved on the block terminator"
    );
    assert!(
        !terminator_provenance.work.is_empty(),
        "eliminated instructions' work provenance must be preserved on the block terminator"
    );
}

#[test]
fn dce_keeps_obligations_off_conditional_branch_when_host_instruction_survives() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let inlined_obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let inlined_machine = semantic_vocabulary::MachineId::new(9).unwrap();
    let accepted_fact =
        optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"ct");
    let mut dead_provenance = SelectedInstructionProvenance::default();
    dead_provenance.push_inlined_obligation(inlined_machine, inlined_obligation);

    let make_return_block = |block_id: u32,
                             source_block: u64,
                             materialize_id: u32,
                             return_id: u32,
                             destination: u32,
                             value: u128,
                             edge: u64| {
        block_from_raw_ids(
            block_id,
            source_block,
            vec![fixture.plain_only_instruction(
                materialize_id,
                Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(value),
                },
                keys.materialize_i64,
                &[destination],
            )],
            fixture.return_unit(return_id, edge),
        )
    };
    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(0, 1)),
            (2, scratch_origin(1, 1)),
            (3, scratch_origin(4, 0)),
            (4, scratch_origin(6, 0)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.plain_with_provenance(
                        0,
                        Kind::ExactAddI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                            obligation: inlined_obligation,
                            accepted_fact,
                        },
                        keys.add_i64_immediate,
                        &[0, 1],
                        dead_provenance,
                    ),
                    fixture.plain_only_instruction(
                        1,
                        Kind::BitwiseAndI64Immediate { mask: 255 },
                        keys.extend_integer_word,
                        &[0, 2],
                    ),
                    fixture.compare_zero(2, 2),
                ],
                fixture.branch_zero(
                    3,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            make_return_block(1, 2, 4, 5, 3, 255, 3),
            make_return_block(2, 3, 6, 7, 4, 0, 4),
        ],
    );

    run_empty_dce(&mut function);

    let terminator_provenance =
        &selected_instructions::terminator_instruction(&function.blocks[0].terminator).provenance;
    assert!(
        !terminator_provenance.has_any_obligations(),
        "DCE must keep dead-instruction obligations off conditional-branch terminators when a surviving host exists"
    );
    assert!(
        function.blocks[0].instructions.iter().any(|instruction| {
            !instruction.kind.is_pure_flag_setter()
                && instruction.provenance.inlined_obligations()
                    == [(inlined_machine, inlined_obligation)]
        }),
        "dead-instruction obligation must be preserved on a surviving non-flag-setter host instruction"
    );
    assert!(
        super::if_convert::if_convert_diamonds(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "downstream if_convert must remain enabled after DCE transfers dead obligations to a surviving host"
    );
}

#[test]
fn dce_does_not_attach_dead_provenance_to_frame_address_instruction() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };
    let dead_obligation = semantic_vocabulary::ObligationId::new(2).unwrap();
    let dead_operation = semantic_vocabulary::OperationId::new(2).unwrap();
    let accepted_fact =
        optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"fa");
    let mut dead_provenance = SelectedInstructionProvenance::default();
    dead_provenance.operations.push(dead_operation);
    dead_provenance.obligations.push(dead_obligation);

    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(0, 1)),
            (
                2,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(1),
                    place: semantic_vocabulary::PlaceId::new(2).unwrap(),
                    byte_offset: 0,
                },
            ),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.plain_with_provenance(
                        0,
                        Kind::ExactAddI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                            obligation: dead_obligation,
                            accepted_fact,
                        },
                        keys.add_i64_immediate,
                        &[0, 1],
                        dead_provenance,
                    ),
                    fixture.instruction(
                        1,
                        Kind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        keys.frame_address.unwrap(),
                        &[2],
                    ),
                ],
                fixture.branch_zero(
                    2,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(1, 2, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                Vec::new(),
                return_terminator(
                    plain_instruction(
                        SelectedInstructionId(3),
                        Kind::ReturnUnit,
                        keys.return_unit,
                        vec![plain_register_operand(
                            0,
                            VirtualRegisterId(2),
                            RegisterOperandAccess::Use,
                            fixture.gpr_class,
                        )]
                        .into(),
                    ),
                    3,
                ),
            ),
        ],
    );

    run_empty_dce(&mut function);

    let frame_address = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| matches!(instruction.kind, Kind::FrameAddress { .. }))
        .expect("FrameAddress anchor must survive DCE");
    assert_eq!(
        frame_address.provenance,
        SelectedInstructionProvenance::default(),
        "DCE must never attach dead-instruction provenance onto a FrameAddress custody anchor"
    );
    let terminator_provenance =
        &selected_instructions::terminator_instruction(&function.blocks[0].terminator).provenance;
    assert_eq!(
        terminator_provenance.obligations.as_slice(),
        &[dead_obligation],
        "dead-instruction obligation must fall back to the terminator when only FrameAddress survives"
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_sshr_i16x8_and_sqxtun_into_sqshrun() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let packed_keys = super::PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let vector_class = fixture.row(packed_keys.shift_right_reg).operands[0].class;
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg.unwrap();

    // v0, v1, v2 are entry inputs; v3 = sshr(v0, 5), v4 = sshr(v1, 5),
    // v5 = narrow_pair(v3, v4) -> fuses to sqshrun.8b + sqshrun2.16b.
    // v6 = sshr(v2, 5), v7 = narrow_u8x8(v6) -> fuses to sqshrun.8b.
    // Negative cases in the same block:
    // - v8 = sshr(v0, 9), v9 = narrow_u8x8(v8) -> count > 8, must NOT fuse.
    // - v10 = sshr(v0, 5), v11 = sshr(v1, 6), v12 = narrow_pair(v10, v11) -> mismatched count, must NOT fuse.
    // - v13 = sshr(v2, 5) used by both v14 = narrow_u8x8(v13) and v15 = narrow_u8x8(v13) -> multi-use, must NOT fuse.
    let virtual_registers: Vec<VirtualRegister> = (0..=15_u32)
        .map(|register_id| {
            plain_virtual_register(
                VirtualRegisterId(register_id),
                vector_class,
                unsigned_u128(),
                if register_id <= 2 {
                    entry_origin(register_id as usize, u64::from(register_id) + 1)
                } else {
                    scratch_origin(register_id - 3, 0)
                },
            )
        })
        .collect();
    let make_shift_right = |id: u32, source: u32, destination: u32, count: u8| {
        fixture.plain_only_instruction(
            id,
            Kind::PackedShiftRightArithmeticI16x8Reg { count },
            packed_keys.shift_right_reg,
            &[source, destination],
        )
    };
    let make_narrow_pair = |id: u32, low: u32, high: u32, destination: u32| {
        fixture.instruction(
            id,
            Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            narrow_pair_key,
            &[low, high, destination],
        )
    };
    let make_narrow_u8x8 = |id: u32, source: u32, destination: u32| {
        fixture.plain_only_instruction(
            id,
            Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
            packed_keys.narrow_u8x8_reg,
            &[source, destination],
        )
    };

    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                make_shift_right(0, 0, 3, 5),
                make_shift_right(1, 1, 4, 5),
                make_narrow_pair(2, 3, 4, 5),
                make_shift_right(3, 2, 6, 5),
                make_narrow_u8x8(4, 6, 7),
                // Negative 1: count = 9 (> 8)
                make_shift_right(5, 0, 8, 9),
                make_narrow_u8x8(6, 8, 9),
                // Negative 2: mismatched counts 5 vs 6
                make_shift_right(7, 0, 10, 5),
                make_shift_right(8, 1, 11, 6),
                make_narrow_pair(9, 10, 11, 12),
                // Negative 3: multi-use sshr result v13
                make_shift_right(10, 2, 13, 5),
                make_narrow_u8x8(11, 13, 14),
                make_narrow_u8x8(12, 13, 15),
            ],
            fixture.return_unit(13, 1),
        )],
    );

    let changed = super::cleanup::fuse_packed_reg_ops(
        &mut function,
        &fixture.environment,
        &packed_keys,
        |_| false,
    );
    assert!(
        changed,
        "fuse_packed_reg_ops should fuse pair and unary sqshrun"
    );

    let instructions = &function.blocks[0].instructions;
    assert_eq!(
        instructions[2].kind,
        Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count: 5 }
    );
    assert_eq!(
        instructions[2]
            .operands
            .iter()
            .map(|operand| operand.virtual_register.0)
            .collect::<Vec<_>>(),
        vec![0, 1, 5]
    );
    assert_eq!(
        instructions[4].kind,
        Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count: 5 }
    );
    assert_eq!(
        instructions[4]
            .operands
            .iter()
            .map(|operand| operand.virtual_register.0)
            .collect::<Vec<_>>(),
        vec![2, 7]
    );

    // Negative cases must remain unfused.
    assert_eq!(
        instructions[6].kind,
        Kind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
    assert_eq!(
        instructions[9].kind,
        Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
    );
    assert_eq!(
        instructions[11].kind,
        Kind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
    assert_eq!(
        instructions[12].kind,
        Kind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_sqrshrun_pair_on_aarch64() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let packed_keys = super::PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg.unwrap();
    let concat_key = fixture.keys.packed_concat_u8x8_reg.unwrap();
    let vector_class = fixture.row(packed_keys.narrow_u8x8_reg).operands[0].class;

    let virtual_registers: Vec<VirtualRegister> = (0..=11_u32)
        .map(|register_id| {
            plain_virtual_register(
                VirtualRegisterId(register_id),
                vector_class,
                unsigned_u128(),
                if register_id <= 1 {
                    entry_origin(register_id as usize, u64::from(register_id) + 1)
                } else {
                    scratch_origin(register_id - 2, 0)
                },
            )
        })
        .collect();
    let make_sqrshrun = |id: u32, source: u32, destination: u32, count: u8| {
        fixture.instruction(
            id,
            Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count },
            packed_keys.narrow_u8x8_reg,
            &[source, destination],
        )
    };
    let make_concat = |id: u32, low: u32, high: u32, destination: u32| {
        fixture.instruction(
            id,
            Kind::PackedConcatU8x8Reg,
            concat_key,
            &[low, high, destination],
        )
    };
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                // Positive: matching count 5 fuses to paired sqrshrun.8b + sqrshrun2.16b.
                make_sqrshrun(0, 0, 2, 5),
                make_sqrshrun(1, 1, 3, 5),
                make_concat(2, 2, 3, 4),
                // Negative 1: mismatched counts 5 vs 6 must remain unfused.
                make_sqrshrun(3, 0, 5, 5),
                make_sqrshrun(4, 1, 6, 6),
                make_concat(5, 5, 6, 7),
                // Negative 2: identical operand (left == right) must remain unfused.
                make_sqrshrun(6, 0, 8, 5),
                make_concat(7, 8, 8, 9),
                // Negative 3: count > 8 must remain unfused.
                make_sqrshrun(8, 0, 10, 9),
                make_sqrshrun(9, 1, 11, 9),
                make_concat(10, 10, 11, 4),
            ],
            fixture.return_unit(11, 1),
        )],
    );

    let changed = super::cleanup::fuse_packed_reg_ops(
        &mut function,
        &fixture.environment,
        &packed_keys,
        |_| false,
    );
    assert!(changed, "expected paired sqrshrun fusion");
    let fused = &function.blocks[0].instructions[2];
    assert_eq!(
        fused.kind,
        Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count: 5 }
    );
    assert_eq!(fused.constraint, narrow_pair_key);
    assert_eq!(
        fused
            .operands
            .iter()
            .map(|operand| operand.virtual_register.0)
            .collect::<Vec<_>>(),
        vec![0, 1, 4]
    );
    for unfused_index in [5, 7, 10] {
        assert_eq!(
            function.blocks[0].instructions[unfused_index].kind,
            Kind::PackedConcatU8x8Reg
        );
    }
}

#[test]
fn if_convert_diamond_emits_select_i64_and_removes_conditional_branch() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        check_scalar_diamonds(target);
    }
}

fn check_scalar_diamonds(target: NativeTarget) {
    use SelectedInstructionKind as Kind;
    use selected_instructions::compaction::prune_dead_metadata;
    use selected_instructions::{SelectI64Condition, SelectedBlocks};

    let fixture = SelectedIrFixture::for_target(target);
    let keys = &fixture.keys;
    let binding =
        |argument: u32, parameter: u32| register_value_binding(argument, parameter, unsigned_u64());

    // Header (b0): cmp x, y; b.lt Then (b1) else Else (b2)
    // Then (b1): t = x + 7; jump Join(p = t)
    // Else (b2): e = 42; jump Join(p = e)
    // Join (b3): return p
    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, scratch_origin(10, 1)),
            (3, scratch_origin(20, 0)),
            (4, block_parameter_origin(3, 0, 5)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_i64(1, 0, 1)],
                fixture.branch_i64_less_than(
                    2,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.instruction(10, Kind::WrappingAddI64, keys.add_i64, &[0, 1, 2])],
                fixture.jump_with_bindings(11, 3, 4, 3, vec![binding(2, 4)]),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![fixture.materialize_u64(20, 42, 3)],
                fixture.jump_with_bindings(21, 3, 4, 4, vec![binding(3, 4)]),
            ),
            block_from_raw_ids(3, 4, vec![], fixture.return_scalar(30, 4, 5)),
        ],
    );

    let convert = |candidate: &mut SelectedFunction| {
        super::if_convert::if_convert_diamonds(
            candidate,
            &fixture.environment,
            keys,
            fixture.gpr_class,
        )
    };
    let check_selects = |candidate: &SelectedFunction, expected: &[(u32, u32)]| {
        assert!(candidate.blocks.iter().all(|block| matches!(
            block.terminator,
            SelectedTerminator::Jump { .. } | SelectedTerminator::Return { .. }
        )));
        let pairs: Vec<_> = candidate.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction.kind,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::I64LessThan
                    }
                )
            })
            .map(|instruction| {
                (
                    instruction.operands[0].virtual_register.0,
                    instruction.operands[1].virtual_register.0,
                )
            })
            .collect();
        assert_eq!(pairs, expected, "{target:?}");
    };

    // A direct false edge carries the old value. On x86 the subtraction
    // clobbers flags and must precede the comparison.
    let mut update = function.clone();
    let mut header = update.blocks[0].clone();
    let SelectedTerminator::ConditionalBranchI64LessThan { when_not_less, .. } =
        &mut header.terminator
    else {
        unreachable!()
    };
    *when_not_less = successor_with_bindings(3, 4, 2, vec![binding(0, 4)]);
    let mut subtract = update.blocks[1].clone();
    subtract.instructions[0].kind = Kind::WrappingSubtractI64;
    update.blocks =
        SelectedBlocks::from(vec![header.clone(), subtract, function.blocks[3].clone()]);
    update
        .virtual_registers
        .retain(|register| register.id != VirtualRegisterId(3));
    assert!(convert(&mut update));
    check_selects(&update, &[(2, 0)]);
    assert!(matches!(
        update.blocks[0].instructions[0].kind,
        Kind::WrappingSubtractI64
    ));

    // Both arms have collapsed to argument lists, including a parallel swap.
    let mut direct = function.clone();
    direct
        .virtual_registers
        .retain(|register| !matches!(register.id.0, 2 | 3));
    for count in 1..=5 {
        let SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } = &mut header.terminator
        else {
            unreachable!()
        };
        if count > 1 {
            let parameter = count + 3;
            direct.virtual_registers.push(fixture.u64_register(
                parameter,
                block_parameter_origin(3, (count - 1) as _, u64::from(parameter) + 1),
            ));
            when_less.bindings.push(binding(1 - count % 2, parameter));
            when_not_less.bindings.push(binding(count % 2, parameter));
        } else {
            *when_less = successor_with_bindings(3, 4, 1, vec![binding(0, 4)]);
            when_not_less.bindings[0] = binding(1, 4);
        }
        let mut candidate = direct.clone();
        candidate.blocks = SelectedBlocks::from(vec![header.clone(), function.blocks[3].clone()]);
        assert_eq!(convert(&mut candidate), count <= 4);
        if count <= 4 {
            check_selects(
                &candidate,
                &[(0, 1), (1, 0), (0, 1), (1, 0)][..count as usize],
            );
        }
    }

    // Keep both results live after the join.
    let mut pair = function.clone();
    pair.virtual_registers
        .push(fixture.u64_register(5, block_parameter_origin(3, 1, 6)));
    for (block, argument) in [(1, 1), (2, 0)] {
        let SelectedTerminator::Jump { successor, .. } = &mut pair.blocks[block].terminator else {
            unreachable!()
        };
        successor.bindings.push(binding(argument, 5));
    }
    pair.virtual_registers
        .push(fixture.u64_register(6, scratch_origin(29, 2)));
    pair.blocks[3].instructions.push(fixture.instruction(
        29,
        Kind::WrappingAddI64,
        keys.add_i64,
        &[4, 5, 6],
    ));
    let SelectedTerminator::Return { instruction, .. } = &mut pair.blocks[3].terminator else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = VirtualRegisterId(6);
    assert!(convert(&mut pair));
    check_selects(&pair, &[(2, 3), (1, 0)]);

    // Count work on both sides, even when every instruction is pure (MAX_TOTAL_NON_COPY = 4).
    let mut costly = function.clone();
    for extra in 0..3 {
        let register = 5 + extra;
        costly
            .virtual_registers
            .push(fixture.u64_register(register, scratch_origin(40 + extra, 0)));
        costly.blocks[1]
            .instructions
            .push(fixture.materialize_u64(40 + extra, 7, register));
        let mut candidate = costly.clone();
        assert_eq!(convert(&mut candidate), extra < 2);
        if extra == 2 {
            assert!(matches!(
                candidate.blocks[0].terminator,
                SelectedTerminator::ConditionalBranchI64LessThan { .. }
            ));
        }
    }

    assert!(
        convert(&mut function),
        "pure diamond must be if-converted to SelectI64"
    );
    prune_dead_metadata(&mut function);
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut function);

    assert_eq!(
        function.blocks.len(),
        1,
        "diamond + join must collapse to 1 block"
    );
    let selects: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                Kind::SelectI64 {
                    condition: SelectI64Condition::I64LessThan
                }
            )
        })
        .collect();
    assert_eq!(
        selects.len(),
        1,
        "must emit exactly one SelectI64(I64LessThan)"
    );
    assert!(
        matches!(
            function.blocks[0].terminator,
            SelectedTerminator::Return { .. }
        ),
        "collapsed block must end directly in Return with 0 conditional branches"
    );
}

#[test]
fn if_convert_refuses_load_store_call_and_division_arms() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let binding =
        |argument: u32, parameter: u32| register_value_binding(argument, parameter, unsigned_u64());
    let cases = [
        (
            "store",
            fixture.instruction(
                10,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[0, 1],
            ),
        ),
        (
            "call",
            fixture.instruction(
                10,
                Kind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(9).unwrap(),
                    ),
                },
                keys.call_unit[0],
                &[],
            ),
        ),
        (
            "division",
            fixture.instruction(
                10,
                Kind::ExactDivideU64 {
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [7; 32],
                    ),
                },
                keys.divide_u64,
                &[0, 1, 2],
            ),
        ),
        (
            "Load64",
            fixture.instruction(
                10,
                Kind::Load64 { byte_offset: 0 },
                keys.load64.unwrap(),
                &[0, 2],
            ),
        ),
        (
            "Load8",
            fixture.instruction(
                10,
                Kind::Load8 { byte_offset: 0 },
                keys.load8.unwrap(),
                &[0, 2],
            ),
        ),
    ];
    for (label, impure_instruction) in cases {
        let needs_copy = matches!(
            impure_instruction.kind,
            Kind::Store { .. } | Kind::CallUnit { .. }
        );
        let scratch_operand = if matches!(impure_instruction.kind, Kind::ExactDivideU64 { .. }) {
            2
        } else {
            1
        };
        let arm_instructions = if needs_copy {
            vec![impure_instruction, fixture.copy_i64(12, 0, 2)]
        } else {
            vec![impure_instruction]
        };
        let mut function = fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (
                    2,
                    scratch_origin(if needs_copy { 12 } else { 10 }, scratch_operand),
                ),
                (3, block_parameter_origin(2, 0, 4)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_i64(1, 0, 1)],
                    fixture.branch_nonzero(
                        2,
                        successor_from_raw_ids(1, 2, 1),
                        successor_with_bindings(2, 3, 2, vec![binding(1, 3)]),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    arm_instructions,
                    fixture.jump_with_bindings(11, 2, 3, 3, vec![binding(2, 3)]),
                ),
                block_from_raw_ids(2, 3, vec![], fixture.return_scalar(20, 3, 4)),
            ],
        );

        let changed = super::if_convert::if_convert_diamonds(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class,
        );
        assert!(
            !changed,
            "impure {label} arm must never be speculatively if-converted"
        );
        assert!(
            matches!(
                function.blocks[0].terminator,
                SelectedTerminator::ConditionalBranch { .. }
            ),
            "branch must remain intact for {label}"
        );
    }
}

#[test]
fn licm_caps_cheap_address_offset_hoisting_under_high_gpr_pressure() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let vector_class = fixture.row(keys.packed_add_i16x8_reg.unwrap()).operands[2].class;
    let address_key = keys.address_offset.unwrap();

    let build_loop_function = |live_gpr_count: u32| -> SelectedFunction {
        let mut virtual_registers: Vec<VirtualRegister> = (0..live_gpr_count)
            .map(|register_id| {
                fixture.u64_register(
                    register_id,
                    entry_origin(register_id as usize, u64::from(register_id) + 1),
                )
            })
            .collect();
        let offset_register = live_gpr_count;
        let sum_register = live_gpr_count + 1;
        virtual_registers.push(fixture.u64_register(offset_register, scratch_origin(10, 1)));
        virtual_registers.push(fixture.u64_register(sum_register, scratch_origin(11, 2)));

        let mut loop_instructions = vec![fixture.instruction(
            10,
            Kind::AddressOffset { byte_offset: 32 },
            address_key,
            &[0, offset_register],
        )];
        let mut accumulator = offset_register;
        let mut next_instruction_id = 11_u32;
        for index in 1..live_gpr_count {
            let destination = if index + 1 == live_gpr_count {
                sum_register
            } else {
                let temporary = live_gpr_count + 1 + index;
                virtual_registers
                    .push(fixture.u64_register(temporary, scratch_origin(next_instruction_id, 2)));
                temporary
            };
            loop_instructions.push(fixture.instruction(
                next_instruction_id,
                Kind::WrappingAddI64,
                keys.add_i64,
                &[accumulator, index, destination],
            ));
            accumulator = destination;
            next_instruction_id += 1;
        }
        loop_instructions.push(fixture.compare_zero(next_instruction_id, accumulator));

        fixture.function(
            virtual_registers,
            vec![
                block_from_raw_ids(0, 1, vec![], fixture.jump(1, 1, 2, 1)),
                block_from_raw_ids(
                    1,
                    2,
                    loop_instructions,
                    fixture.branch_nonzero(
                        200,
                        successor_from_raw_ids(1, 2, 2),
                        successor_from_raw_ids(2, 3, 3),
                    ),
                ),
                block_from_raw_ids(2, 3, vec![], fixture.return_unit(201, 4)),
            ],
        )
    };

    let empty_slots: std::collections::HashMap<LocalStorageSlotId, usize> =
        std::collections::HashMap::new();
    let empty_multi_def: std::collections::HashSet<VirtualRegisterId> =
        std::collections::HashSet::new();

    // Positive: low GPR pressure (3 live GPRs) -> AddressOffset hoists to preheader.
    let mut low_pressure = build_loop_function(3);
    let hoisted_low = super::licm::hoist_loop_invariants(
        &mut low_pressure,
        &fixture.environment,
        vector_class,
        |slot| empty_slots.get(&slot).copied().unwrap_or(0),
        |register| empty_multi_def.contains(&register),
    );
    assert!(hoisted_low, "low-pressure loop must hoist AddressOffset");
    assert!(
        low_pressure.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::AddressOffset { byte_offset: 32 })),
        "preheader must receive hoisted AddressOffset under low GPR pressure"
    );

    // Negative: high GPR pressure (22 live GPRs) -> cheap AddressOffset stays in loop.
    let mut high_pressure = build_loop_function(22);
    let hoisted_high = super::licm::hoist_loop_invariants(
        &mut high_pressure,
        &fixture.environment,
        vector_class,
        |slot| empty_slots.get(&slot).copied().unwrap_or(0),
        |register| empty_multi_def.contains(&register),
    );
    assert!(
        !hoisted_high,
        "high-pressure loop must not hoist cheap AddressOffset and force stack spills"
    );
    assert!(
        high_pressure.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::AddressOffset { byte_offset: 32 })),
        "AddressOffset must remain in loop body under high GPR pressure"
    );
}

#[test]
fn fold_addressing_modes_folds_frame_address_address_offset_and_indexed_load_on_aarch64() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let vector_class = fixture.vector_register_class();
    let slot = structural_slot(1, 1);
    let store_key = keys.store.unwrap();
    let load64_key = keys.load64.unwrap();
    let address_key = keys.address_offset.unwrap();

    let instructions = vec![
        // 1. FrameAddress + Store(8) & Store(4) & Load64 & PackedLoad128 & PackedStore128 -> direct frame forms
        fixture.full_instruction(
            0,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[3],
        ),
        fixture.full_instruction(
            1,
            Kind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            store_key,
            &[3, 2],
        ),
        fixture.full_instruction(
            2,
            Kind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            store_key,
            &[3, 2],
        ),
        fixture.full_instruction(3, Kind::Load64 { byte_offset: 8 }, load64_key, &[3, 4]),
        fixture.full_instruction(
            4,
            Kind::PackedLoad128 { byte_offset: 16 },
            keys.packed_load_128.unwrap(),
            &[3, 5],
        ),
        fixture.full_instruction(
            5,
            Kind::PackedStore128 { byte_offset: 32 },
            keys.packed_store_128.unwrap(),
            &[3, 5],
        ),
        // 2. AddressOffset + Load64 (aligned in-range -> folds; unaligned -> stays; out-of-range -> stays)
        fixture.full_instruction(
            6,
            Kind::AddressOffset { byte_offset: 16 },
            address_key,
            &[0, 6],
        ),
        fixture.full_instruction(7, Kind::Load64 { byte_offset: 8 }, load64_key, &[6, 7]),
        fixture.full_instruction(
            8,
            Kind::AddressOffset { byte_offset: 3 },
            address_key,
            &[0, 8],
        ),
        fixture.full_instruction(9, Kind::Load64 { byte_offset: 0 }, load64_key, &[8, 9]),
        fixture.full_instruction(
            10,
            Kind::AddressOffset { byte_offset: 40000 },
            address_key,
            &[0, 10],
        ),
        fixture.full_instruction(11, Kind::Load64 { byte_offset: 0 }, load64_key, &[10, 11]),
        // 3. ShiftLeftI64Immediate(2) + WrappingAddI64 + Load32 { byte_offset: 0 } -> Load32Indexed
        fixture.full_instruction(
            12,
            Kind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[1, 12],
        ),
        fixture.full_instruction(13, Kind::WrappingAddI64, keys.add_i64, &[0, 12, 13]),
        fixture.full_instruction(
            14,
            Kind::Load32 { byte_offset: 0 },
            keys.load32.unwrap(),
            &[13, 14],
        ),
        // Combine results so none of the loads are dead
        fixture.full_instruction(15, Kind::WrappingAddI64, keys.add_i64, &[4, 7, 15]),
        fixture.full_instruction(16, Kind::WrappingAddI64, keys.add_i64, &[9, 11, 16]),
        fixture.full_instruction(17, Kind::WrappingAddI64, keys.add_i64, &[15, 16, 17]),
        fixture.full_instruction(18, Kind::WrappingAddI64, keys.add_i64, &[17, 14, 18]),
        fixture.full_instruction(
            19,
            Kind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            &[0, 18],
        ),
    ];

    let virtual_registers: Vec<VirtualRegister> = (0..=18_u32)
        .map(|register_id| {
            let origin = if register_id <= 2 {
                entry_origin(register_id as usize, u64::from(register_id) + 1)
            } else {
                result_origin(register_id, u64::from(register_id) + 1)
            };
            if register_id == 5 {
                plain_virtual_register(
                    VirtualRegisterId(register_id),
                    vector_class,
                    unsigned_u128(),
                    origin,
                )
            } else {
                fixture.u64_register(register_id, origin)
            }
        })
        .collect();
    let mut function = fixture.function_with_slots(
        vec![local_storage_slot(slot, 64, 16)],
        Vec::new(),
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(20, 1),
        )],
    );

    let multi_def = super::collect_multi_def_vregs(&function);
    let folded = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |register| multi_def.contains(&register),
    );
    assert!(folded, "expected addressing modes to fold");

    let slot_sizes: super::SlotMap<usize> = [(slot, 64)].into_iter().collect();
    let empty_non_escaping = super::FlatSet::new();
    let empty_edge_reads = super::FlatMap::new();
    let post_multi_def = super::collect_multi_def_vregs(&function);
    super::dce_and_copy_prop(
        &mut function,
        &slot_sizes,
        &empty_non_escaping,
        &empty_edge_reads,
        |register| post_multi_def.contains(&register),
        |_| false,
    );

    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();

    // FrameAddress must be completely eliminated by DCE after folding!
    assert!(
        !kinds
            .iter()
            .any(|kind| matches!(kind, Kind::FrameAddress { .. })),
        "dead FrameAddress must vanish after folding: {kinds:?}"
    );
    for expected in [
        Kind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 8,
        },
        Kind::Store32Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 4,
        },
        Kind::Load64Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 8,
        },
        Kind::PackedLoad128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 16,
        },
        Kind::PackedStore128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 32,
        },
        // Aligned in-range AddressOffset(16) + Load64(8) folded into Load64(24).
        Kind::Load64 { byte_offset: 24 },
        // Unaligned (3) and out-of-range (40000) AddressOffsets stay unfolded safely.
        Kind::AddressOffset { byte_offset: 3 },
        Kind::AddressOffset { byte_offset: 40000 },
        // ShiftLeft(2) + WrappingAdd + Load32(0) folded into Load32Indexed.
        Kind::Load32Indexed,
    ] {
        assert!(
            kinds.contains(&expected),
            "expected {expected:?} in {kinds:?}"
        );
    }
    assert!(!kinds.contains(&Kind::AddressOffset { byte_offset: 16 }));
    assert!(
        !kinds
            .iter()
            .any(|kind| matches!(kind, Kind::ShiftLeftI64Immediate { .. })),
        "dead ShiftLeftI64Immediate must vanish after folding to Load32Indexed: {kinds:?}"
    );
}

#[test]
fn fold_addressing_modes_folds_add_shifted_exact_add_and_packed_f32_indexed_on_aarch64() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let vector_class = fixture
        .row(keys.packed_load_32_zero_extend.unwrap())
        .operands[1]
        .class;
    let virtual_registers: Vec<VirtualRegister> = (0..=10_u32)
        .map(|register_id| {
            let origin = scratch_origin(register_id, 0);
            if register_id == 9 {
                plain_virtual_register(
                    VirtualRegisterId(register_id),
                    vector_class,
                    unsigned_u128(),
                    origin,
                )
            } else {
                fixture.u64_register(register_id, origin)
            }
        })
        .collect();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([0_u8; 32]);
    let load32_key = keys.load32.unwrap();
    let instructions = vec![
        // 1. AddShiftedLeftI64(2) + Load32(0) -> Load32Indexed
        fixture.full_instruction(
            0,
            Kind::AddShiftedLeftI64 { shift: 2 },
            keys.add_i64,
            &[0, 1, 2],
        ),
        fixture.full_instruction(1, Kind::Load32 { byte_offset: 0 }, load32_key, &[2, 3]),
        // 2. ShiftLeftI64Immediate(2) + ExactAddI64 + Load32(0) -> Load32Indexed
        fixture.full_instruction(
            2,
            Kind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[1, 4],
        ),
        fixture.full_instruction(
            3,
            Kind::ExactAddI64 {
                obligation,
                accepted_fact,
            },
            keys.add_i64,
            &[0, 4, 5],
        ),
        fixture.full_instruction(4, Kind::Load32 { byte_offset: 0 }, load32_key, &[5, 6]),
        // 3. ShiftLeftI64Immediate(2) + ByteViewAddress + PackedLoad32ZeroExtend(0) -> PackedLoad32ZeroExtendIndexed
        fixture.full_instruction(
            5,
            Kind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[1, 7],
        ),
        fixture.full_instruction(6, Kind::ByteViewAddress, keys.add_i64, &[0, 7, 8]),
        fixture.full_instruction(
            7,
            Kind::PackedLoad32ZeroExtend { byte_offset: 0 },
            keys.packed_load_32_zero_extend.unwrap(),
            &[8, 9],
        ),
        // 4. ShiftLeftI64Immediate(2) + WrappingAddI64 + PackedStore32(0) -> PackedStore32Indexed
        fixture.full_instruction(8, Kind::WrappingAddI64, keys.add_i64, &[0, 7, 10]),
        fixture.full_instruction(
            9,
            Kind::PackedStore32 { byte_offset: 0 },
            keys.packed_store_32.unwrap(),
            &[10, 9],
        ),
    ];

    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(10, 1),
        )],
    );
    let multi_def = super::collect_multi_def_vregs(&function);
    let folded = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |register| multi_def.contains(&register),
    );
    assert!(folded, "expected addressing-mode folding to fire");

    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds
            .iter()
            .filter(|kind| matches!(kind, Kind::Load32Indexed))
            .count(),
        2,
        "both AddShiftedLeftI64 and ExactAddI64 slice loads must fold to Load32Indexed: {kinds:?}"
    );
    assert!(
        kinds.contains(&Kind::PackedLoad32ZeroExtendIndexed),
        "PackedLoad32ZeroExtend must fold to PackedLoad32ZeroExtendIndexed: {kinds:?}"
    );
    assert!(
        kinds.contains(&Kind::PackedStore32Indexed),
        "PackedStore32 must fold to PackedStore32Indexed: {kinds:?}"
    );
}

#[test]
fn if_convert_handles_empty_trampoline_arms_and_bool_structural_case() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::compaction::prune_dead_metadata;
    use selected_instructions::{
        SelectI64Condition, SelectedCaseDispatchSource, SelectedStructuralCaseEdge,
        SelectedSuccessor,
    };

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let empty_bool_case = |tag: u64| {
        Some(SelectedStructuralCaseEdge {
            source: SelectedCaseDispatchSource::Borrowed {
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                pointer: VirtualRegisterId(0),
                byte_size: 1,
            },
            case: semantic_vocabulary::StructuralCaseId::new(tag + 1).unwrap(),
            case_tag: tag,
            payloads: Vec::new(),
            cleanup_actions: Vec::new(),
        })
    };
    let join_binding = |argument: u32| {
        vec![register_value_binding_values(
            argument,
            1,
            3,
            10,
            unsigned_u64(),
        )]
    };

    // Header(0) -> Then(1) -> Tramp(2) -> Join(4), Header(0) -> Else(3) -> Join(4),
    // with unit-payload bool `structural_case` on the branch arms.
    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, scratch_origin(10, 2)),
            (3, block_parameter_origin(4, 0, 10)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_i64(1, 0, 1)],
                fixture.branch_u64_greater_or_equal(
                    2,
                    SelectedSuccessor {
                        structural_case: empty_bool_case(1),
                        ..successor_from_raw_ids(1, 2, 1)
                    },
                    SelectedSuccessor {
                        structural_case: empty_bool_case(0),
                        ..successor_from_raw_ids(3, 4, 2)
                    },
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.instruction(10, Kind::WrappingSubtractI64, keys.add_i64, &[0, 1, 2])],
                fixture.jump(11, 2, 3, 3),
            ),
            block_from_raw_ids(
                2,
                3,
                Vec::new(),
                fixture.jump_with_bindings(12, 4, 5, 4, join_binding(2)),
            ),
            block_from_raw_ids(
                3,
                4,
                Vec::new(),
                fixture.jump_with_bindings(20, 4, 5, 5, join_binding(0)),
            ),
            block_from_raw_ids(4, 5, Vec::new(), fixture.return_scalar(30, 3, 6)),
        ],
    );

    let changed = super::if_convert::if_convert_diamonds(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
    );
    assert!(
        changed,
        "diamond with empty jump trampoline and bool structural_case must if-convert"
    );
    prune_dead_metadata(&mut function);
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut function);

    assert_eq!(function.blocks.len(), 1, "must collapse to 1 block");
    assert_eq!(
        function.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| matches!(
                instruction.kind,
                Kind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual
                }
            ))
            .count(),
        1,
        "must emit exactly one SelectI64(U64GreaterOrEqual)"
    );
}

#[test]
fn fold_select_flag_reuse_elides_cset_and_redundant_cmp_zero() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let select_key = keys.select_i64.unwrap();
    let defining_instructions = [2_u32, 3, 5, 7, 8];
    let virtual_registers: Vec<VirtualRegister> = (0..9_u32)
        .map(|register_id| {
            fixture.u64_register(
                register_id,
                if register_id < 4 {
                    entry_origin(register_id as usize, u64::from(register_id) + 1)
                } else {
                    scratch_origin(defining_instructions[(register_id - 4) as usize], 0)
                },
            )
        })
        .collect();

    // cmp off, rng; cset v_bool, lo; sub v_sub, off, rng;
    // cmp v_bool, #0; csel v_sel1, v_off, v_sub, ne;
    // cmp v_bool, #0; csel v_sel2, v_neg, v_pos, eq; add v_out, v_sel1, v_sel2
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                fixture.compare_i64(1, 0, 1),
                fixture.instruction(
                    2,
                    Kind::MaterializeBooleanU64LessThan,
                    keys.materialize_boolean,
                    &[4],
                ),
                fixture.instruction(3, Kind::WrappingSubtractI64, keys.add_i64, &[0, 1, 5]),
                fixture.compare_zero(4, 4),
                fixture.instruction(
                    5,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::NotEqual,
                    },
                    select_key,
                    &[0, 5, 6],
                ),
                fixture.compare_zero(6, 4),
                fixture.instruction(
                    7,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::Equal,
                    },
                    select_key,
                    &[3, 2, 7],
                ),
                fixture.instruction(8, Kind::WrappingAddI64, keys.add_i64, &[6, 7, 8]),
            ],
            fixture.return_scalar(9, 8, 1),
        )],
    );

    let changed =
        super::if_convert::fold_select_flag_reuse(&mut function, &fixture.environment, keys);
    assert!(changed, "must fold cset + cmp #0 + csel flag reuse");
    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::CompareI64,
            Kind::WrappingSubtractI64,
            Kind::SelectI64 {
                condition: SelectI64Condition::U64LessThan,
            },
            Kind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            Kind::WrappingAddI64,
        ],
        "must emit 1 cmp + 1 sub + 2 csel + 1 add with 0 cset and 0 redundant cmp #0"
    );
}

#[test]
fn fold_select_flag_reuse_sinks_compare_across_x86_flag_clobber_and_respects_redef() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    let fixture = SelectedIrFixture::linux_x64();
    let keys = &fixture.keys;
    let select_key = keys.select_i64.unwrap();

    let build = |redefine_compare_operand: bool| {
        let alu_destination = if redefine_compare_operand { 0 } else { 4 };
        let virtual_registers: Vec<VirtualRegister> = (0..6_u32)
            .map(|register_id| {
                fixture.u64_register(
                    register_id,
                    if register_id < 3 {
                        entry_origin(register_id as usize, u64::from(register_id) + 1)
                    } else {
                        scratch_origin(register_id + 1, 0)
                    },
                )
            })
            .collect();
        fixture.function(
            virtual_registers,
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.compare_immediate(1, 0, IntegerValue::Unsigned(1)),
                    fixture.instruction(
                        2,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[3],
                    ),
                    fixture.instruction(
                        3,
                        Kind::WrappingSubtractI64,
                        keys.subtract_i64,
                        &[1, 2, alu_destination],
                    ),
                    fixture.compare_zero(4, 3),
                    fixture.instruction(
                        5,
                        Kind::SelectI64 {
                            condition: SelectI64Condition::Equal,
                        },
                        select_key,
                        &[alu_destination, 2, 5],
                    ),
                ],
                fixture.return_scalar(6, 5, 1),
            )],
        )
    };

    // Positive: x86-64 WrappingSubtractI64 clobbers RFLAGS, but v0 is unchanged -> sink compare & drop setcc/test.
    let mut positive = build(false);
    assert!(
        super::if_convert::fold_select_flag_reuse(&mut positive, &fixture.environment, keys),
        "must sink compare across flag-clobbering ALU and eliminate MaterializeBooleanEqual + CompareI64Zero"
    );
    let kinds: Vec<_> = positive.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::WrappingSubtractI64,
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(1),
            },
            Kind::SelectI64 {
                condition: SelectI64Condition::NotEqual,
            },
        ]
    );

    // Negative control: intervening ALU redefines v0 -> must NOT sink compare.
    let mut negative = build(true);
    assert!(
        !super::if_convert::fold_select_flag_reuse(&mut negative, &fixture.environment, keys),
        "must not sink compare when its operand is redefined before the select"
    );
}

#[test]
fn fold_select_flag_reuse_collapses_double_materialize_equal_to_not_equal() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let mut function = fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(2, 0)),
                (2, scratch_origin(4, 0)),
            ]),
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.compare_zero(1, 0),
                    fixture.instruction(
                        2,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[1],
                    ),
                    fixture.compare_zero(3, 1),
                    fixture.instruction(
                        4,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[2],
                    ),
                ],
                fixture.return_scalar(5, 2, 1),
            )],
        );

        assert!(
            super::if_convert::fold_select_flag_reuse(&mut function, &fixture.environment, keys),
            "{target:?}: must collapse double MaterializeBooleanEqual to MaterializeBooleanNotEqual"
        );
        let kinds: Vec<_> = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert_eq!(
            kinds,
            vec![Kind::CompareI64Zero, Kind::MaterializeBooleanNotEqual],
            "{target:?}: expected CompareI64Zero + MaterializeBooleanNotEqual"
        );
    }
}

#[test]
fn fuse_compare_zero_branches_fuses_cmp_imm_zero_and_skips_nonzero_lt_and_x86() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let edge = |target_block: u32| {
        successor_from_raw_ids(
            target_block,
            u64::from(target_block) + 1,
            u64::from(target_block) + 1,
        )
    };
    let build_case = |compare: SelectedInstruction, terminator: SelectedTerminator| {
        fixture.function(
            fixture.u64_registers(&[(0, entry_origin(0, 1))]),
            vec![
                block_from_raw_ids(0, 1, vec![compare], terminator),
                block_from_raw_ids(1, 2, Vec::new(), fixture.return_scalar(2, 0, 11)),
                block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(3, 0, 12)),
            ],
        )
    };

    // Case 1: CompareI64Immediate(0) + ConditionalBranch (b.ne) -> BranchIfNonZeroI64 (cbnz)
    let mut fused_cbnz = build_case(
        fixture.compare_immediate(0, 0, IntegerValue::Unsigned(0)),
        fixture.branch_nonzero(1, edge(1), edge(2)),
    );
    assert!(super::cleanup::fuse_compare_zero_branches(
        &mut fused_cbnz,
        &fixture.environment,
        keys
    ));
    assert!(fused_cbnz.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranch { instruction, .. } =
        &fused_cbnz.blocks[0].terminator
    else {
        panic!("expected ConditionalBranch");
    };
    assert_eq!(instruction.kind, Kind::BranchIfNonZeroI64);
    assert_eq!(instruction.operands.len(), 1);
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );

    // Case 2: CompareI64Immediate(0) + ConditionalBranchZero (b.eq) -> BranchIfZeroI64 (cbz)
    let mut fused_cbz = build_case(
        fixture.compare_immediate(0, 0, IntegerValue::Signed(0)),
        fixture.branch_zero(1, edge(1), edge(2)),
    );
    assert!(super::cleanup::fuse_compare_zero_branches(
        &mut fused_cbz,
        &fixture.environment,
        keys
    ));
    assert!(fused_cbz.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranchZero { instruction, .. } =
        &fused_cbz.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero");
    };
    assert_eq!(instruction.kind, Kind::BranchIfZeroI64);

    // Case 3 (negative): CompareI64Immediate(0) + ConditionalBranchI64LessThan MUST NOT fuse
    // because b.lt reads N/V flags from nzcv, which cbz/cbnz cannot represent.
    let mut less_than_case = build_case(
        fixture.compare_immediate(0, 0, IntegerValue::Unsigned(0)),
        fixture.branch_i64_less_than(1, edge(1), edge(2)),
    );
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut less_than_case,
        &fixture.environment,
        keys
    ));
    assert_eq!(less_than_case.blocks[0].instructions.len(), 1);

    // Case 4 (negative): CompareI64Immediate(1) MUST NOT fuse
    let mut immediate_one_case = build_case(
        fixture.compare_immediate(0, 0, IntegerValue::Unsigned(1)),
        fixture.branch_nonzero(1, edge(1), edge(2)),
    );
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut immediate_one_case,
        &fixture.environment,
        keys
    ));
    assert_eq!(immediate_one_case.blocks[0].instructions.len(), 1);

    // Case 5 (negative): x86-64 has branch_if_zero = None -> MUST NOT fuse
    let x86_fixture = SelectedIrFixture::linux_x64();
    let mut x86_case = build_case(
        fixture.compare_zero(0, 0),
        fixture.branch_nonzero(1, edge(1), edge(2)),
    );
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut x86_case,
        &x86_fixture.environment,
        &x86_fixture.keys
    ));
}

#[test]
fn fold_addressing_modes_folds_x86_64_frame_forms_unless_condition_flags_live() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::for_target(NativeTarget::macos_x64());
    let keys = &fixture.keys;
    let local_slot = structural_slot(1, 1);

    let build_function = |flags_live_across_load: bool| -> SelectedFunction {
        let mut instructions = vec![
            fixture.instruction(
                1,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[1],
            ),
            fixture.instruction(
                2,
                Kind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                keys.store.unwrap(),
                &[1, 0],
            ),
        ];
        if flags_live_across_load {
            instructions.push(fixture.compare_zero(3, 0));
        }
        instructions.push(fixture.instruction(
            4,
            Kind::Load64 { byte_offset: 0 },
            keys.load64.unwrap(),
            &[1, 2],
        ));
        let terminator = if flags_live_across_load {
            fixture.branch_nonzero(
                5,
                successor_from_raw_ids(1, 2, 1),
                successor_from_raw_ids(1, 2, 2),
            )
        } else {
            fixture.return_scalar(5, 2, 1)
        };
        let mut blocks = vec![block_from_raw_ids(0, 1, instructions, terminator)];
        if flags_live_across_load {
            blocks.push(block_from_raw_ids(
                1,
                2,
                vec![],
                fixture.return_scalar(6, 2, 3),
            ));
        }
        fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 16, 8)],
            Vec::new(),
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(1, 0)),
                (2, scratch_origin(4, 1)),
            ]),
            blocks,
        )
    };

    // Positive: dead condition_flags allows folding both Store(4) -> Store32Frame and Load64 -> Load64Frame.
    let mut dead_flags = build_function(false);
    assert!(super::address_mode_fold::fold_load_store_addressing_modes(
        &mut dead_flags,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |_| false,
    ));
    let dead_kinds: Vec<_> = dead_flags.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        dead_kinds,
        vec![
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            Kind::Store32Frame {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 8,
            },
            Kind::Load64Frame {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
        ]
    );

    // Negative twin: live condition_flags between CompareI64Zero and ConditionalBranchNonZero
    // blocks folding Load64 -> Load64Frame while still allowing Store32Frame before CompareI64Zero.
    let mut live_flags = build_function(true);
    assert!(super::address_mode_fold::fold_load_store_addressing_modes(
        &mut live_flags,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |_| false,
    ));
    let live_kinds: Vec<_> = live_flags.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        live_kinds,
        vec![
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            Kind::Store32Frame {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 8,
            },
            Kind::CompareI64Zero,
            Kind::Load64 { byte_offset: 0 },
        ]
    );
}

#[test]
fn if_convert_diamonds_rehomes_origin_of_elided_shared_mdef_copy_before_compaction() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;
    use selected_instructions::compaction::{prune_dead_metadata, renumber_function};

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;

    // v_shared is defined by CopyI64(id=10) in then_block and CopyI64(id=20) in else_block,
    // and its VirtualRegisterOrigin points to CopyI64(id=10). Both copies are elided by
    // lower_arm_shared_defs; if_convert_diamonds must rehome v_shared's origin to the new
    // SelectI64 instruction so prune_dead_metadata + renumber_function succeed without panicking.
    let mut function = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(10, 3)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_i64(0, 0, 1)],
                fixture.branch_u64_less_than(
                    1,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.copy_i64(10, 0, 2)],
                fixture.jump(11, 3, 4, 3),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![fixture.copy_i64(20, 1, 2)],
                fixture.jump(21, 3, 4, 4),
            ),
            block_from_raw_ids(3, 4, Vec::new(), fixture.return_scalar(30, 2, 5)),
        ],
    );

    assert!(super::if_convert::if_convert_diamonds(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class
    ));
    prune_dead_metadata(&mut function);
    renumber_function(&mut function);

    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::SelectI64 {
                    condition: SelectI64Condition::U64LessThan
                }
            )),
        "must emit SelectI64(U64LessThan) defining v_shared"
    );
}

#[test]
fn if_convert_diamonds_preserves_semantic_role_and_edge_arg_origin_for_multi_pred_join() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::SelectedSuccessor;
    use selected_instructions::compaction::{prune_dead_metadata, renumber_function};

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let join_source_block = BlockId::new(5).unwrap();
    let join_binding = |argument: u32, argument_value: u64| {
        vec![register_value_binding_values(
            argument,
            argument_value,
            2,
            3,
            unsigned_u64(),
        )]
    };

    // Block 0 (entry) branches to Block 1 (header) or Block 4 (join) so Block 4 has 3
    // incoming edges (pred_counts[join] == 3 > 2). Block 1 branches to EdgeTransfer Block 2
    // (EdgeTransferContinuation -> Block 4 with arg v_a) or Block 3 (-> Block 4 with arg v_b).
    let mut join_register = fixture.u64_register(2, block_parameter_origin(4, 0, 3));
    join_register.definition_site = Some(ValueDefinitionSite::BlockParameter {
        block: join_source_block,
        position: 0,
    });
    let mut function = fixture.function(
        vec![
            fixture.u64_register(0, entry_origin(0, 1)),
            fixture.u64_register(1, entry_origin(1, 2)),
            join_register,
        ],
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_i64(0, 0, 1)],
                fixture.branch_u64_less_than(
                    1,
                    successor_from_raw_ids(1, 2, 1),
                    successor_with_bindings(4, 5, 2, join_binding(0, 1)),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.compare_i64(10, 1, 0)],
                fixture.branch_u64_less_than(
                    11,
                    successor_from_raw_ids(2, 5, 3),
                    successor_from_raw_ids(3, 4, 4),
                ),
            ),
            selected_block(
                SelectedBlockId(2),
                SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(3).unwrap(),
                    target: join_source_block,
                },
                Vec::new(),
                SelectedTerminator::Jump {
                    instruction: fixture.instruction(
                        20,
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        ..successor_with_bindings(4, 5, 3, join_binding(0, 1))
                    },
                },
            ),
            block_from_raw_ids(
                3,
                4,
                Vec::new(),
                fixture.jump_with_bindings(30, 4, 5, 5, join_binding(1, 2)),
            ),
            block_from_raw_ids(4, 5, Vec::new(), fixture.return_scalar(40, 2, 6)),
        ],
    );

    assert!(super::if_convert::if_convert_diamonds(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class
    ));
    prune_dead_metadata(&mut function);
    renumber_function(&mut function);

    let SelectedTerminator::Jump { successor, .. } = &function.blocks[1].terminator else {
        panic!("header must become Jump after if-conversion");
    };
    assert_eq!(
        successor.role,
        SelectedSuccessorRole::Semantic,
        "header Jump must use Semantic role, not EdgeTransferContinuation"
    );
    let SelectedValueTransport::Registers { argument, .. } = successor.bindings[0].transport else {
        panic!("multi-pred join binding must remain Registers");
    };
    let argument_register = function
        .virtual_registers
        .iter()
        .find(|register| register.id == argument)
        .expect("select argument register must exist");
    assert!(
        matches!(
            argument_register.origin,
            VirtualRegisterOrigin::InstructionResult { source_value, .. }
                if source_value == successor.bindings[0].semantic.argument
        ),
        "SelectI64 binding argument must carry InstructionResult matching semantic.argument, got {:?}",
        argument_register.origin
    );
}

#[test]
fn address_mode_fold_preserves_structural_observation_loads() {
    use SelectedInstructionKind as Kind;
    use semantic_vocabulary::PlaceId;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let slot = structural_slot(1, 1);
    let signed_i32 = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());

    let mut function = fixture.function_with_slots(
        vec![local_storage_slot(slot, 16, 8)],
        Vec::new(),
        vec![
            fixture.u64_register(0, scratch_origin(0, 0)),
            fixture.gpr_register(
                1,
                signed_i32,
                VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
            ),
        ],
        vec![selected_block(
            SelectedBlockId(0),
            SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(2).unwrap(),
            },
            vec![
                fixture.instruction(
                    0,
                    Kind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    keys.frame_address.unwrap(),
                    &[0],
                ),
                fixture.instruction(
                    1,
                    Kind::Load32 { byte_offset: 0 },
                    keys.load32.unwrap(),
                    &[0, 1],
                ),
            ],
            fixture.return_scalar(2, 1, 2),
        )],
    );

    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |_| false,
    );
    assert!(
        !changed,
        "StructuralObservation Load32 must not be folded into Load32Frame"
    );
    assert_eq!(
        function.blocks[0].instructions[1].kind,
        Kind::Load32 { byte_offset: 0 }
    );
}

#[test]
fn if_convert_diamonds_handles_branch_if_zero_and_operation_join() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::{SelectI64Condition, SelectedSuccessor};
    use semantic_vocabulary::OperationId;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let branch_zero_key = keys.branch_if_zero.expect("arm64 branch_if_zero");

    // Sub-case A: BranchIfNonZeroI64 (cbnz) diamond reconverging at an Operation join block.
    let source_block = BlockId::new(1).unwrap();
    let operation_id = OperationId::new(1).unwrap();
    let operation_provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![operation_id],
            ..Default::default()
        },
    );
    let operation_edge = |target_block: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::OperationContinuation {
            operation: operation_id,
        },
        psi_edge: None,
        block: SelectedBlockId(target_block),
        source_target: source_block,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let operation_block =
        |block_id: u32, instructions: Vec<SelectedInstruction>, terminator: SelectedTerminator| {
            selected_block(
                SelectedBlockId(block_id),
                SelectedBlockOrigin::Operation {
                    source: source_block,
                    operation: operation_id,
                },
                instructions,
                terminator,
            )
        };
    let jump_with_operation = |instruction_id: u32, target_block: u32| SelectedTerminator::Jump {
        instruction: fixture.instruction_with_provenance(
            instruction_id,
            Kind::Jump,
            keys.jump,
            &[],
            operation_provenance.clone(),
        ),
        successor: operation_edge(target_block),
    };

    let mut function = fixture.function(
        fixture.u64_registers(&[(0, entry_origin(0, 1)), (1, scratch_origin(1, 0))]),
        vec![
            block_from_raw_ids(
                0,
                1,
                Vec::new(),
                SelectedTerminator::ConditionalBranch {
                    instruction: fixture.instruction_with_provenance(
                        0,
                        Kind::BranchIfNonZeroI64,
                        branch_zero_key,
                        &[0],
                        operation_provenance.clone(),
                    ),
                    when_nonzero: operation_edge(1),
                    when_zero: operation_edge(2),
                },
            ),
            operation_block(
                1,
                vec![fixture.materialize_u64(1, 10, 1)],
                jump_with_operation(2, 3),
            ),
            operation_block(
                2,
                vec![fixture.materialize_u64(3, 20, 1)],
                jump_with_operation(4, 3),
            ),
            operation_block(3, Vec::new(), fixture.return_scalar(5, 1, 1)),
        ],
    );

    assert!(
        super::if_convert::if_convert_diamonds(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "BranchIfNonZeroI64 diamond with Operation join must if-convert to SelectI64"
    );
    selected_instructions::compaction::prune_dead_metadata(&mut function);
    selected_instructions::compaction::renumber_function(&mut function);

    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        kinds.contains(&Kind::CompareI64Zero),
        "expected CompareI64Zero before SelectI64, got {kinds:?}"
    );
    assert!(
        kinds.contains(&Kind::SelectI64 {
            condition: SelectI64Condition::NotEqual
        }),
        "expected SelectI64(NotEqual), got {kinds:?}"
    );
    let SelectedTerminator::Jump { successor, .. } = &function.blocks[0].terminator else {
        panic!("expected Jump terminator after if-conversion");
    };
    assert_eq!(
        successor.role,
        SelectedSuccessorRole::OperationContinuation {
            operation: operation_id
        }
    );
    assert_eq!(successor.psi_edge, None);

    // Sub-case B: fold_boolean_branches folds [CompareI64, MaterializeBooleanI64LessThan] +
    // BranchIfNonZeroI64 into CompareI64 + ConditionalBranchI64LessThan.
    let mut folded_branch = fixture.function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, scratch_origin(1, 0)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.compare_i64(0, 0, 1),
                    fixture.instruction(
                        1,
                        Kind::MaterializeBooleanI64LessThan,
                        keys.materialize_boolean,
                        &[2],
                    ),
                ],
                SelectedTerminator::ConditionalBranch {
                    instruction: fixture.instruction(
                        2,
                        Kind::BranchIfNonZeroI64,
                        branch_zero_key,
                        &[2],
                    ),
                    when_nonzero: successor_from_raw_ids(1, 2, 2),
                    when_zero: successor_from_raw_ids(2, 3, 3),
                },
            ),
            block_from_raw_ids(1, 2, Vec::new(), fixture.return_scalar(3, 0, 10)),
            block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(4, 1, 11)),
        ],
    );
    assert!(
        super::cleanup::fold_boolean_branches(&mut folded_branch, &fixture.environment, |_| false),
        "fold_boolean_branches must fold CompareI64 + MaterializeBooleanI64LessThan + BranchIfNonZeroI64"
    );
    assert_eq!(folded_branch.blocks[0].instructions.len(), 1);
    assert_eq!(
        folded_branch.blocks[0].instructions[0].kind,
        Kind::CompareI64
    );
    let SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. } =
        &folded_branch.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchI64LessThan");
    };
    assert_eq!(instruction.constraint, keys.conditional_branch);
    assert!(instruction.operands.is_empty());
}

fn common_base_fixture(
    accesses: &[(u32, SelectedInstructionKind)],
    return_first_index: bool,
) -> (SelectedFunction, bool) {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let mut instructions = Vec::new();
    let mut virtual_registers =
        fixture.i64_registers(&[(0, entry_origin(0, 1)), (1, entry_origin(1, 2))]);
    for (access_index, &(offset, kind)) in accesses.iter().enumerate() {
        let instruction_id = 2 * access_index as u32;
        let index_register = 2 + instruction_id;
        let (add_kind, add_key) = if offset <= 4095 {
            (
                Kind::ExactAddI64Immediate {
                    immediate: IntegerValue::Unsigned(u128::from(offset)),
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [0; 32],
                    ),
                },
                keys.add_i64_immediate,
            )
        } else {
            (
                Kind::AddressOffset {
                    byte_offset: offset,
                },
                keys.address_offset.unwrap(),
            )
        };
        instructions.push(fixture.instruction(
            instruction_id,
            add_kind,
            add_key,
            &[1, index_register],
        ));
        virtual_registers
            .push(fixture.i64_register(index_register, scratch_origin(instruction_id, 1)));
        #[allow(clippy::wildcard_enum_match_arm)] // The fixture takes only scalar indexed accesses.
        let (access_key, value_register) = match kind {
            Kind::Load8Indexed => (keys.load8_indexed.unwrap(), index_register + 1),
            Kind::Load16Indexed => (keys.scaled_indexed_load.unwrap(), index_register + 1),
            Kind::LoadIndexed { .. } => (keys.load_indexed.unwrap(), index_register + 1),
            Kind::StoreIndexed { .. } => (keys.store_indexed.unwrap(), 1),
            _ => unreachable!("expected an indexed scalar access"),
        };
        let access = fixture.instruction(
            instruction_id + 1,
            kind,
            access_key,
            &[0, index_register, value_register],
        );
        if access.operands[2].access == RegisterOperandAccess::Def {
            virtual_registers
                .push(fixture.i64_register(value_register, scratch_origin(access.id.0, 2)));
        }
        instructions.push(access);
    }
    let terminator_id = instructions.len() as u32;
    let terminator = if return_first_index {
        fixture.return_scalar(terminator_id, 2, 1)
    } else {
        fixture.return_unit(terminator_id, 1)
    };
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(0, 1, instructions, terminator)],
    );
    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |_| false,
    );
    super::run_baseline_dce(&mut function);
    (function, changed)
}

#[test]
fn aarch64_common_base_folds_five_byte_loads() {
    let offsets = [1, 12, 13, 2, 24];
    let accesses = offsets.map(|offset| (offset, SelectedInstructionKind::Load8Indexed));
    let (function, changed) = common_base_fixture(&accesses, false);
    assert!(changed);
    let [add, loads @ ..] = function.blocks[0].instructions.as_slice() else {
        panic!("expected one shared ADD followed by the loads");
    };
    assert_eq!(add.kind, SelectedInstructionKind::WrappingAddI64);
    assert_eq!(add.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(add.operands[1].virtual_register, VirtualRegisterId(1));
    assert_eq!(loads.len(), offsets.len());
    for (load, byte_offset) in loads.iter().zip(offsets) {
        assert_eq!(load.kind, SelectedInstructionKind::Load8 { byte_offset });
        assert_eq!(
            load.operands[0].virtual_register,
            add.operands[2].virtual_register
        );
    }
}

#[test]
fn aarch64_common_base_checks_scaled_offset_range_and_alignment() {
    use SelectedInstructionKind as Kind;
    let unscaled_load = Kind::LoadIndexed {
        byte_size: 2,
        scale: 1,
        byte_offset: 0,
        signed: false,
    };
    let scaled_store = Kind::StoreIndexed {
        byte_size: 2,
        scale: 2,
        byte_offset: 0,
    };
    let accesses = [
        (1, Kind::Load16Indexed),
        (4095, scaled_store),
        (4096, Kind::Load16Indexed),
        (2, unscaled_load),
        (4, unscaled_load),
        (3, unscaled_load),
    ];
    let (function, changed) = common_base_fixture(&accesses, false);
    assert!(changed);
    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(kinds.contains(&Kind::AddShiftedLeftI64 { shift: 1 }));
    let memory: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            instruction.id.0 < 2 * accesses.len() as u32 && instruction.id.0 % 2 == 1
        })
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        memory,
        [
            Kind::Load16 { byte_offset: 2 },
            Kind::Store {
                byte_size: 2,
                byte_offset: 8190
            },
            Kind::Load16Indexed,
            Kind::Load16 { byte_offset: 2 },
            Kind::Load16 { byte_offset: 4 },
            unscaled_load,
        ]
    );
}

#[test]
fn aarch64_common_base_preserves_index_add_used_by_return() {
    let accesses = [1, 12].map(|offset| (offset, SelectedInstructionKind::Load8Indexed));
    let (function, changed) = common_base_fixture(&accesses, true);
    assert!(changed);
    let [original_add, shared_add, first, second] = function.blocks[0].instructions.as_slice()
    else {
        panic!("expected the live index add, shared add, and folded loads");
    };
    assert!(matches!(
        original_add.kind,
        SelectedInstructionKind::ExactAddI64Immediate {
            immediate: IntegerValue::Unsigned(1),
            ..
        }
    ));
    assert_eq!(shared_add.kind, SelectedInstructionKind::WrappingAddI64);
    assert_eq!(
        first.kind,
        SelectedInstructionKind::Load8 { byte_offset: 1 }
    );
    assert_eq!(
        second.kind,
        SelectedInstructionKind::Load8 { byte_offset: 12 }
    );
    assert_eq!(
        terminator_instruction(&function.blocks[0].terminator).operands[0].virtual_register,
        original_add.operands[1].virtual_register,
    );
}

#[test]
fn address_mode_fold_aarch64_indexed_stores_unscaled_loads_and_shifted_alu() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let store_key = keys.store.unwrap();
    let virtual_registers: Vec<VirtualRegister> = (0..=6_u32)
        .map(|register_id| fixture.u64_register(register_id, scratch_origin(0, register_id as u16)))
        .collect();
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                fixture.instruction(0, Kind::WrappingAddI64, keys.add_i64, &[0, 1, 3]),
                fixture.instruction(
                    1,
                    Kind::ShiftedAluI64 {
                        op: ShiftedAluOp::Add,
                        shift_kind: ShiftDirection::Left,
                        shift: 3,
                    },
                    keys.add_i64,
                    &[0, 1, 4],
                ),
                fixture.instruction(
                    2,
                    Kind::ShiftedAluI64 {
                        op: ShiftedAluOp::Add,
                        shift_kind: ShiftDirection::Left,
                        shift: 2,
                    },
                    keys.add_i64,
                    &[0, 1, 5],
                ),
                // Positive: unscaled byte store -> StoreIndexed { 0, 1, 1 }
                fixture.instruction(
                    3,
                    Kind::Store {
                        byte_offset: 0,
                        byte_size: 1,
                    },
                    store_key,
                    &[3, 2],
                ),
                // Positive: scaled 8-byte store via ShiftedAluI64 -> StoreIndexed { 0, 8, 8 }
                fixture.instruction(
                    4,
                    Kind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    &[4, 2],
                ),
                // Positive: unscaled 8-byte load -> LoadIndexed { 0, 8, 1 }
                fixture.instruction(
                    5,
                    Kind::Load64 { byte_offset: 0 },
                    keys.load64.unwrap(),
                    &[3, 6],
                ),
                // Negative: nonzero byte_offset must stay Store on AArch64
                fixture.instruction(
                    6,
                    Kind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    &[3, 2],
                ),
                // Negative: scale 4 != byte_size 8 must stay Store on AArch64
                fixture.instruction(
                    7,
                    Kind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    &[5, 2],
                ),
            ],
            fixture.return_scalar(8, 6, 1),
        )],
    );

    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &fixture.environment,
        keys,
        fixture.gpr_class,
        |_| false,
    );
    assert!(changed);
    let instructions = &function.blocks[0].instructions;
    assert_eq!(
        instructions[3].kind,
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size: 1,
            scale: 1,
        }
    );
    assert_eq!(
        instructions[4].kind,
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size: 8,
            scale: 8,
        }
    );
    assert_eq!(
        instructions[5].kind,
        Kind::LoadIndexed {
            byte_offset: 0,
            byte_size: 8,
            scale: 1,
            signed: false,
        }
    );
    assert_eq!(
        instructions[6].kind,
        Kind::Store {
            byte_offset: 8,
            byte_size: 8,
        }
    );
    assert_eq!(
        instructions[7].kind,
        Kind::Store {
            byte_offset: 0,
            byte_size: 8,
        }
    );
}

#[test]
fn fuse_compare_zero_branches_skips_operation_continuation_with_work_and_fuses_semantic() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let work_operation = semantic_vocabulary::OperationId::new(105).unwrap();
    let continuation_operation = semantic_vocabulary::OperationId::new(114).unwrap();

    let build_function = |operation_continuation: bool| {
        let compare_provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![work_operation],
                work: vec![operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(work_operation),
                    units: 1,
                }],
                ..Default::default()
            },
        );
        let terminator_provenance = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![continuation_operation],
                ..Default::default()
            },
        );
        let (role, psi_edge) = if operation_continuation {
            (
                SelectedSuccessorRole::OperationContinuation {
                    operation: continuation_operation,
                },
                None,
            )
        } else {
            (
                SelectedSuccessorRole::Semantic,
                Some(EdgeId::new(1).unwrap()),
            )
        };
        let target_edge = || selected_instructions::SelectedSuccessor {
            role,
            psi_edge,
            block: SelectedBlockId(1),
            source_target: BlockId::new(1).unwrap(),
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        };
        let block_1_origin = if operation_continuation {
            SelectedBlockOrigin::Operation {
                source: BlockId::new(1).unwrap(),
                operation: continuation_operation,
            }
        } else {
            SelectedBlockOrigin::Source(BlockId::new(2).unwrap())
        };
        fixture.function(
            fixture.u64_registers(&[(0, entry_origin(0, 1))]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.instruction_with_provenance(
                        0,
                        Kind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[0],
                        compare_provenance,
                    )],
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: fixture.instruction_with_provenance(
                            1,
                            Kind::ConditionalBranchZero,
                            keys.conditional_branch,
                            &[],
                            terminator_provenance,
                        ),
                        when_zero: target_edge(),
                        when_nonzero: target_edge(),
                    },
                ),
                selected_block(
                    SelectedBlockId(1),
                    block_1_origin,
                    vec![],
                    return_terminator(
                        fixture.instruction(2, Kind::ReturnUnit, keys.return_unit, &[]),
                        2,
                    ),
                ),
            ],
        )
    };

    // Negative twin: OperationContinuation terminator must never absorb work provenance.
    let mut operation_continuation_fn = build_function(true);
    assert!(
        !super::cleanup::fuse_compare_zero_branches(
            &mut operation_continuation_fn,
            &fixture.environment,
            keys
        ),
        "OperationContinuation terminator must not fuse CompareI64Zero carrying work"
    );
    assert_eq!(operation_continuation_fn.blocks[0].instructions.len(), 1);
    assert!(
        selected_instructions::terminator_instruction(
            &operation_continuation_fn.blocks[0].terminator
        )
        .provenance
        .work
        .is_empty(),
        "OperationContinuation terminator must keep empty work provenance"
    );

    // Positive twin: ordinary Semantic branch still fuses into BranchIfZeroI64.
    let mut semantic_fn = build_function(false);
    assert!(
        super::cleanup::fuse_compare_zero_branches(&mut semantic_fn, &fixture.environment, keys),
        "Semantic ConditionalBranchZero should still fuse into BranchIfZeroI64"
    );
    assert!(semantic_fn.blocks[0].instructions.is_empty());
    assert_eq!(
        selected_instructions::terminator_instruction(&semantic_fn.blocks[0].terminator).kind,
        Kind::BranchIfZeroI64
    );
}

#[test]
fn folds_wrapping_subtract_u12_immediate_and_rejects_out_of_range() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;

    let build = |immediate: u64| {
        fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 0)),
                (2, scratch_origin(1, 2)),
            ]),
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.materialize_u64(0, u128::from(immediate), 1),
                    fixture.instruction(
                        1,
                        Kind::WrappingSubtractI64,
                        keys.subtract_i64,
                        &[0, 1, 2],
                    ),
                ],
                fixture.return_scalar(2, 2, 1),
            )],
        )
    };

    // Positive: u12 immediate (55 == 0x37) folds to WrappingSubtractI64Immediate(55)
    // and DCE removes the dead MaterializeI64(55).
    let mut folded = build(55);
    promote_and_simplify(std::slice::from_mut(&mut folded), &fixture.environment).unwrap();
    assert!(
        folded.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::WrappingSubtractI64Immediate {
                    immediate: IntegerValue::Unsigned(55)
                }
            )),
        "expected WrappingSubtractI64(x, 55) to fold to WrappingSubtractI64Immediate(55), got {:?}",
        folded.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect::<Vec<_>>()
    );
    assert!(
        !folded.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::MaterializeI64 { .. })),
        "dead MaterializeI64(55) should be eliminated after folding"
    );

    for factor in [4096, 42 << 12, 4095 << 12] {
        let mut shifted = build(factor);
        promote_and_simplify(std::slice::from_mut(&mut shifted), &fixture.environment).unwrap();
        assert!(matches!(
            shifted.blocks[0].instructions.as_slice(),
            [SelectedInstruction {
                kind: Kind::WrappingSubtractI64Immediate {
                    immediate: IntegerValue::Unsigned(bits),
                },
                ..
            }] if *bits == u128::from(factor)
        ));
    }

    // A mixed high and low immediate still needs a register.
    let mut unsplit = build(5000);
    promote_and_simplify(std::slice::from_mut(&mut unsplit), &fixture.environment).unwrap();
    assert!(
        unsplit.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::WrappingSubtractI64)),
        "out-of-range immediate 5000 must stay WrappingSubtractI64"
    );
}

#[test]
fn elides_redundant_mod64_shift_count_mask_and_preserves_narrow_mask() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;

    let build = |mask_width: u8, shift_kind: Kind| {
        fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(0, 1)),
                (3, scratch_origin(1, 2)),
            ]),
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.instruction(
                        0,
                        Kind::BitwiseAndI64Mask { width: mask_width },
                        keys.copy_i64,
                        &[1, 2],
                    ),
                    fixture.instruction(1, shift_kind, keys.shift_i64, &[0, 2, 3]),
                ],
                fixture.return_scalar(2, 3, 1),
            )],
        )
    };

    // Positive: width == 6 (`& 63`) is redundant before 64-bit lsl/lsr/asr.
    for shift_kind in [
        Kind::WrappingShiftLeftI64,
        Kind::WrappingShiftRightU64,
        Kind::WrappingShiftRightI64,
    ] {
        let mut function = build(6, shift_kind);
        promote_and_simplify(std::slice::from_mut(&mut function), &fixture.environment).unwrap();
        assert!(
            !function.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::BitwiseAndI64Mask { .. })),
            "redundant & 63 mask before {shift_kind:?} must be eliminated"
        );
        let shift_instruction = function.blocks[0]
            .instructions
            .iter()
            .find(|instruction| instruction.kind == shift_kind)
            .expect("shift instruction must remain");
        assert_eq!(
            shift_instruction.operands[1].virtual_register,
            VirtualRegisterId(1),
            "shift count must bypass & 63 mask directly to original count vreg"
        );
    }

    // Negative twin: width == 5 (`& 31`) MUST NOT be elided before a 64-bit shift.
    let mut narrow = build(5, Kind::WrappingShiftLeftI64);
    promote_and_simplify(std::slice::from_mut(&mut narrow), &fixture.environment).unwrap();
    assert!(
        narrow.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::BitwiseAndI64Mask { width: 5 })),
        "narrow & 31 mask before 64-bit shift must be preserved"
    );
}

#[test]
fn licm_hoists_immutable_incoming_header_loads_and_cses_address_offset_while_refusing_mutated_slot()
{
    use SelectedInstructionKind as Kind;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::sync::Arc;
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::StructuralAccess;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let address_key = keys.address_offset.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let vector_class = fixture.row(keys.packed_add_i16x8_reg.unwrap()).operands[2].class;
    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };
    let context_place = PlaceId::new(1).unwrap();
    let context_type = StructuralTypeId::new(1).unwrap();

    let build_loop = |mutate_incoming: bool, external_unrostered_store: bool| {
        let base_origin = if external_unrostered_store {
            entry_origin(0, 1)
        } else {
            VirtualRegisterOrigin::StructuralParameter {
                place: context_place,
                parameter_index: 1,
            }
        };
        let mut loop_instructions = vec![
            fixture.instruction(2, Kind::Load64 { byte_offset: 0 }, load64_key, &[1, 2]),
            fixture.instruction(3, Kind::Load64 { byte_offset: 8 }, load64_key, &[1, 3]),
            fixture.instruction(
                4,
                Kind::AddressOffset { byte_offset: 0x20 },
                address_key,
                &[0, 4],
            ),
            fixture.instruction(
                5,
                Kind::AddressOffset { byte_offset: 0x20 },
                address_key,
                &[0, 5],
            ),
            fixture.instruction(6, Kind::WrappingAddI64, keys.add_i64, &[2, 3, 6]),
            // Store to an unrelated buffer (`ctx_a`) — proves incoming loads hoist even
            // when the loop mutates other memory.
            fixture.instruction(
                7,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                &[4, 6],
            ),
            fixture.instruction(
                8,
                Kind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                &[5, 6],
            ),
        ];
        if mutate_incoming {
            loop_instructions.push(fixture.instruction(
                9,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                &[1, 6],
            ));
        }
        loop_instructions.push(fixture.compare_zero(10, 6));

        let mut function = fixture.function(
            fixture.u64_registers(&[
                (0, base_origin),
                (1, scratch_origin(0, 0)),
                (2, scratch_origin(2, 1)),
                (3, scratch_origin(3, 1)),
                (4, scratch_origin(4, 1)),
                (5, scratch_origin(5, 1)),
                (6, scratch_origin(6, 2)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.instruction(
                        0,
                        Kind::FrameAddress {
                            slot: incoming_slot,
                            byte_offset: 0,
                        },
                        keys.frame_address.unwrap(),
                        &[1],
                    )],
                    fixture.jump(1, 1, 2, 1),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    loop_instructions,
                    fixture.branch_nonzero(
                        11,
                        successor_from_raw_ids(1, 2, 2),
                        successor_from_raw_ids(2, 3, 3),
                    ),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![],
                    return_terminator(
                        fixture.instruction(12, Kind::ReturnUnit, keys.return_unit, &[]),
                        4,
                    ),
                ),
            ],
        );
        if !external_unrostered_store {
            Arc::make_mut(&mut function.contracts).structural = Some(LegalizedStructuralContract {
                result: None,
                structural_types: Default::default(),
                parameters: Arc::from([legalized_structural_parameter(
                    context_place,
                    1,
                    context_type,
                    StructuralAccess::MutableBorrow,
                )]),
                structural_places: Arc::from([]),
                entry_claims: Arc::from([]),
                block_entry_claims: Arc::from([]),
                published_service_ceiling: Arc::from([]),
            });
        }
        function
    };

    let count_loads = |function: &SelectedFunction, block_index: usize| {
        function.blocks[block_index]
            .instructions
            .iter()
            .filter(|instruction| matches!(instruction.kind, Kind::Load64 { .. }))
            .count()
    };
    let count_address_offsets = |function: &SelectedFunction, block_index: usize| {
        function.blocks[block_index]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(instruction.kind, Kind::AddressOffset { byte_offset: 0x20 })
            })
            .count()
    };
    let run_hoist = |function: &mut SelectedFunction| {
        super::licm::hoist_loop_invariants(
            function,
            &fixture.environment,
            vector_class,
            |_| 0,
            |_| false,
        )
    };

    // Positive: immutable Incoming header loads hoist to preheader across stores to
    // an unrelated MutableBorrow structural parameter, and duplicate
    // `AddressOffset { byte_offset: 0x20 }` CSEs into a single hoisted instruction.
    let mut immutable = build_loop(false, false);
    assert!(run_hoist(&mut immutable));
    assert_eq!(
        count_loads(&immutable, 0),
        2,
        "both immutable Incoming header loads (0 and 8) must hoist to preheader"
    );
    assert_eq!(
        count_address_offsets(&immutable, 0),
        1,
        "duplicate AddressOffset(base, 0x20) must CSE into a single hoisted preheader op"
    );
    assert!(
        !immutable.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::AddressOffset { .. })),
        "no AddressOffset should remain in loop body"
    );

    // Negative twin 1: mutated Incoming slot must NOT hoist its Load64s.
    let mut mutated = build_loop(true, false);
    run_hoist(&mut mutated);
    assert_eq!(
        count_loads(&mutated, 0),
        0,
        "mutated Incoming slot must not hoist Load64 out of loop"
    );
    assert_eq!(
        count_loads(&mutated, 1),
        2,
        "mutated Incoming slot loads must remain in loop body"
    );

    // Negative twin 2: unrostered stores through an External pointer set
    // `has_unknown_ptr_write` and must NOT hoist Incoming Load64s (while pure
    // AddressOffset CSE still hoists).
    let mut external_write = build_loop(false, true);
    assert!(run_hoist(&mut external_write));
    assert_eq!(
        count_loads(&external_write, 0),
        0,
        "unrostered External pointer store must block hoisting Incoming Load64s"
    );
    assert_eq!(
        count_loads(&external_write, 1),
        2,
        "Incoming Load64s must remain in loop body across unrostered External pointer stores"
    );
    assert_eq!(
        count_address_offsets(&external_write, 0),
        1,
        "pure AddressOffset(base, 0x20) must still hoist and CSE across unrostered stores"
    );
}

#[test]
fn if_convert_collapses_return_diamond_flag_chain_and_total_imm_shift_across_targets() {
    use SelectedInstructionKind as Kind;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use operation_evidence::value_ranges::ValueRange;
    use selected_instructions::{
        SelectI64Condition, SelectedInstructionProvenanceData, SelectedSuccessor,
    };
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;

        // 1. Chained return diamond (`b == 13 || b == 9`) with a self-contained
        //    `CompareI64Immediate` + `MaterializeBooleanEqual` arm collapses to
        //    a single branchless block with `SelectI64` + `Return`.
        let edge_then = EdgeId::new(1).unwrap();
        let edge_else = EdgeId::new(2).unwrap();
        let return_edge_then = EdgeId::new(3).unwrap();
        let return_edge_else = EdgeId::new(4).unwrap();
        let return_with_work = |instruction_id: u32, register: u32, edge: EdgeId, units: u64| {
            SelectedTerminator::Return {
                instruction: fixture.instruction_with_provenance(
                    instruction_id,
                    Kind::ReturnScalar,
                    keys.return_i64,
                    &[register],
                    SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                        edges: vec![edge],
                        work: vec![WorkSettlement {
                            site: PsiProvenance::Edge(edge),
                            units,
                        }],
                        ..Default::default()
                    }),
                ),
                psi_return_edge: edge,
            }
        };

        let mut function = fixture.function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, result_origin(2, 2)),
                (2, result_origin(4, 3)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_immediate(0, 0, IntegerValue::Unsigned(13))],
                    fixture.branch_zero(
                        1,
                        SelectedSuccessor {
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(edge_then),
                                units: 1,
                            }],
                            ..successor_with_edge_id(1, 2, edge_then)
                        },
                        SelectedSuccessor {
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(edge_else),
                                units: 1,
                            }],
                            ..successor_with_edge_id(2, 3, edge_else)
                        },
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.materialize_u64(2, 1, 1)],
                    return_with_work(10, 1, return_edge_then, 1),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![
                        fixture.compare_immediate(3, 0, IntegerValue::Unsigned(9)),
                        fixture.instruction(
                            4,
                            Kind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            &[2],
                        ),
                    ],
                    return_with_work(11, 2, return_edge_else, 2),
                ),
            ],
        );

        assert!(
            super::if_convert::if_convert_diamonds(
                &mut function,
                &fixture.environment,
                keys,
                fixture.gpr_class
            ),
            "{target:?}: return diamond with self-contained compare+cset arm must collapse"
        );
        assert_eq!(
            function.blocks.len(),
            1,
            "{target:?}: expected single return block"
        );
        assert!(
            function.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::Equal
                    }
                )),
            "{target:?}: expected SelectI64(Equal)"
        );
        let SelectedTerminator::Return { instruction, .. } = &function.blocks[0].terminator else {
            panic!("{target:?}: expected Return terminator");
        };
        assert!(
            instruction.provenance.work_settles_only_claimed_sites(),
            "{target:?}: merged return provenance must satisfy work_settles_only_claimed_sites"
        );

        // 2. Unconditionally-total `ShiftRightU64Immediate` with a discharged obligation
        //    is if-convert-safe and retains its obligation; a branch-guarded `ExactAddI64`
        //    with an obligation must still be refused.
        let obligation = ObligationId::new(7).unwrap();
        let build_obligated_return_diamond = |use_shift: bool| {
            let provenance =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    obligations: vec![obligation],
                    ..Default::default()
                });
            let arm_instruction = if use_shift {
                fixture.instruction_with_provenance(
                    2,
                    Kind::ShiftRightU64Immediate { shift: 8 },
                    keys.extend_integer_word,
                    &[0, 1],
                    provenance,
                )
            } else {
                fixture.instruction_with_provenance(
                    2,
                    Kind::ExactAddI64 {
                        obligation,
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                    keys.add_i64,
                    &[0, 0, 1],
                    provenance,
                )
            };
            fixture.function_for_machine(
                2,
                fixture.u64_registers(&[(0, entry_origin(0, 1)), (1, result_origin(2, 2))]),
                vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![fixture.compare_immediate(0, 0, IntegerValue::Unsigned(0))],
                        fixture.branch_zero(
                            1,
                            successor_with_edge_id(1, 2, edge_then),
                            successor_with_edge_id(2, 3, edge_else),
                        ),
                    ),
                    block_from_raw_ids(
                        1,
                        2,
                        vec![arm_instruction],
                        fixture.return_scalar(10, 1, 3),
                    ),
                    block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(11, 0, 4)),
                ],
            )
        };

        let mut shift_fn = build_obligated_return_diamond(true);
        assert!(
            super::if_convert::if_convert_diamonds(
                &mut shift_fn,
                &fixture.environment,
                keys,
                fixture.gpr_class
            ),
            "{target:?}: constant ShiftRightU64Immediate arm must if-convert"
        );
        assert!(
            shift_fn.blocks[0].instructions.iter().any(|instruction| {
                matches!(instruction.kind, Kind::ShiftRightU64Immediate { shift: 8 })
                    && instruction.provenance.obligations == [obligation]
            }),
            "{target:?}: hoisted shift must preserve its proof obligation"
        );

        // On the zero edge, (input >> 8) | input equals input. The result
        // of that shift is zero only where originally defined. Its own
        // interval cannot justify using the shifted expression elsewhere.
        // Also test (input & 256) ^ input on the equality edge. At 255
        // it returns input. At 256 it returns zero and the choice matters.
        for (masked, upper) in [(false, 255), (false, 256), (true, 255), (true, 256)] {
            let mut guarded = build_obligated_return_diamond(true);
            if masked {
                guarded.blocks[0].instructions[0].kind = Kind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(upper as u128),
                };
                guarded.blocks[1].instructions[0] = fixture.instruction(
                    2,
                    Kind::BitwiseAndI64Immediate { mask: 256 },
                    keys.extend_integer_word,
                    &[0, 1],
                );
            }
            guarded
                .virtual_registers
                .push(fixture.u64_register(2, result_origin(3, 3)));
            guarded.blocks[1].instructions.push(fixture.instruction(
                3,
                if masked {
                    Kind::BitwiseXorI64
                } else {
                    Kind::BitwiseOrI64
                },
                keys.subtract_i64,
                &[1, 0, 2],
            ));
            let SelectedTerminator::Return { instruction, .. } = &mut guarded.blocks[1].terminator
            else {
                unreachable!()
            };
            instruction.operands[0].virtual_register = VirtualRegisterId(2);
            let ranges = selected_instructions::SelectedValueRanges {
                register_ranges: if masked {
                    Default::default()
                } else {
                    [(VirtualRegisterId(1), ValueRange::new(0, 0).unwrap())].into()
                },
                block_offsets: [0, 0, 1, 1].into(),
                block_entries: [(VirtualRegisterId(0), ValueRange::new(0, upper).unwrap())].into(),
            };
            ranges.verify_for_function(&guarded).unwrap();
            assert!(super::if_convert::if_convert_diamonds_in(
                &mut guarded,
                &fixture.environment,
                keys,
                fixture.gpr_class,
                super::if_convert::IfConvertOptions {
                    ranges: Some(&ranges),
                    ..Default::default()
                },
            ));
            let header = &guarded.blocks[0];
            assert_eq!(
                header
                    .instructions
                    .iter()
                    .any(|row| row.kind.is_pure_flag_setter()),
                upper == 256
            );
            let SelectedTerminator::Return { instruction, .. } = &header.terminator else {
                unreachable!()
            };
            assert_eq!(
                instruction.operands[0].virtual_register == VirtualRegisterId(0),
                upper == 255
            );
            assert_eq!(
                header
                    .instructions
                    .iter()
                    .any(|row| matches!(row.kind, Kind::SelectI64 { .. })),
                upper == 256
            );
        }

        // The other arm returns word. The select must survive even when
        // (word & (salt << 8)) ^ salt reduces to salt on its own edge.
        for (upper, opposite_only) in [(255, false), (256, false), (255, true)] {
            let mut guarded = build_obligated_return_diamond(true);
            let [word, _shifted, _intersection, combined, salt] =
                [0, 1, 2, 3, 4].map(VirtualRegisterId);
            guarded.blocks[0].instructions[0].kind = Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(if opposite_only { 256 } else { upper as u128 }),
            };
            guarded
                .virtual_registers
                .push(fixture.u64_register(4, entry_origin(1, 5)));
            let shift = &mut guarded.blocks[1].instructions[0];
            shift.kind = Kind::ShiftLeftI64Immediate { shift: 8 };
            shift.operands[0].virtual_register = salt;
            for (instruction_id, kind, operands) in [
                (3_u32, Kind::BitwiseAndI64, [0_u32, 1, 2]),
                (4, Kind::BitwiseXorI64, [2, 4, 3]),
            ] {
                guarded.virtual_registers.insert(
                    (instruction_id - 1) as usize,
                    fixture.u64_register(
                        instruction_id - 1,
                        result_origin(instruction_id, u64::from(instruction_id)),
                    ),
                );
                guarded.blocks[1].instructions.push(fixture.instruction(
                    instruction_id,
                    kind,
                    keys.subtract_i64,
                    &operands,
                ));
            }
            let SelectedTerminator::Return { instruction, .. } = &mut guarded.blocks[1].terminator
            else {
                unreachable!()
            };
            instruction.operands[0].virtual_register = combined;
            let ranges = selected_instructions::SelectedValueRanges {
                register_ranges: [(word, ValueRange::new(0, 256).unwrap())].into(),
                block_offsets: [0, 0, u32::from(!opposite_only), 1].into(),
                block_entries: [(word, ValueRange::new(0, upper).unwrap())].into(),
            };
            ranges.verify_for_function(&guarded).unwrap();
            assert!(super::if_convert::if_convert_diamonds_in(
                &mut guarded,
                &fixture.environment,
                keys,
                fixture.gpr_class,
                super::if_convert::IfConvertOptions {
                    ranges: Some(&ranges),
                    ..Default::default()
                },
            ));
            let select = guarded.blocks[0]
                .instructions
                .iter()
                .find(|row| matches!(row.kind, Kind::SelectI64 { .. }))
                .unwrap();
            assert_eq!(
                select.operands[0].virtual_register,
                if upper == 255 && !opposite_only {
                    salt
                } else {
                    combined
                }
            );
            assert_eq!(select.operands[1].virtual_register, word);
        }

        let mut add_fn = build_obligated_return_diamond(false);
        assert!(
            !super::if_convert::if_convert_diamonds(
                &mut add_fn,
                &fixture.environment,
                keys,
                fixture.gpr_class
            ),
            "{target:?}: branch-guarded ExactAddI64 with obligation must stay un-hoisted"
        );
    }
}

#[test]
fn fold_select_chains_to_ccmp_collapses_or_and_chains_and_respects_guards() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    let build_whitespace_chain = |target: NativeTarget| {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let select_key = keys.select_i64.unwrap();

        // `b == 32 || b == 10 || b == 13 || b == 9`:
        // tests both Case A (13, 10 <= 31) and Case B (hoisting 32 > 31 before 9).
        let function = fixture.function_for_machine(
            201,
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(1, 0)),
                (2, scratch_origin(2, 0)),
                (3, scratch_origin(3, 0)),
                (4, scratch_origin(5, 0)),
                (5, scratch_origin(7, 2)),
                (6, scratch_origin(9, 2)),
                (7, scratch_origin(11, 2)),
            ]),
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.full_instruction(
                        1,
                        Kind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[1],
                    ),
                    fixture.full_instruction(
                        2,
                        Kind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[2],
                    ),
                    fixture.full_instruction(
                        3,
                        Kind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[3],
                    ),
                    fixture.full_instruction(
                        4,
                        Kind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(9),
                        },
                        keys.compare_i64_immediate,
                        &[0],
                    ),
                    fixture.full_instruction(
                        5,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[4],
                    ),
                    fixture.full_instruction(
                        6,
                        Kind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(13),
                        },
                        keys.compare_i64_immediate,
                        &[0],
                    ),
                    fixture.full_instruction(
                        7,
                        Kind::SelectI64 {
                            condition: SelectI64Condition::Equal,
                        },
                        select_key,
                        &[3, 4, 5],
                    ),
                    fixture.full_instruction(
                        8,
                        Kind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(10),
                        },
                        keys.compare_i64_immediate,
                        &[0],
                    ),
                    fixture.full_instruction(
                        9,
                        Kind::SelectI64 {
                            condition: SelectI64Condition::Equal,
                        },
                        select_key,
                        &[2, 5, 6],
                    ),
                    fixture.full_instruction(
                        10,
                        Kind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(32),
                        },
                        keys.compare_i64_immediate,
                        &[0],
                    ),
                    fixture.full_instruction(
                        11,
                        Kind::SelectI64 {
                            condition: SelectI64Condition::Equal,
                        },
                        select_key,
                        &[1, 6, 7],
                    ),
                ],
                fixture.full_return_scalar(12, 7, 1),
            )],
        );
        (function, fixture)
    };

    // Positive (AArch64): folds into `cmp #32; ccmp #9; ccmp #13; ccmp #10; cset eq`,
    // eliminating all three `mov #1` and `csel` instructions and rehoming v7's scratch operand.
    let (mut arm_fn, arm_fixture) = build_whitespace_chain(NativeTarget::macos_arm64());
    assert!(super::ccmp::fold_select_chains_to_ccmp(
        &mut arm_fn,
        &arm_fixture.environment,
        &arm_fixture.keys
    ));
    let kinds: Vec<_> = arm_fn.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(32),
            },
            Kind::ConditionalCompareI64Immediate {
                immediate: 9,
                condition: SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            Kind::ConditionalCompareI64Immediate {
                immediate: 13,
                condition: SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            Kind::ConditionalCompareI64Immediate {
                immediate: 10,
                condition: SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            Kind::MaterializeBooleanEqual,
        ]
    );
    let result_register = arm_fn
        .virtual_registers
        .iter()
        .find(|register| register.id == VirtualRegisterId(7))
        .unwrap();
    assert_eq!(result_register.origin, scratch_origin(11, 0));

    // Negative 1 (x86-64): no ccmp keys -> unchanged.
    let (mut x86_fn, x86_fixture) = build_whitespace_chain(NativeTarget::linux_x64());
    assert!(!super::ccmp::fold_select_chains_to_ccmp(
        &mut x86_fn,
        &x86_fixture.environment,
        &x86_fixture.keys
    ));

    // Negative 2 (AArch64): mixed `(b == 9 && b == 13) || (b == 32)` must NOT hoist
    // `cmp #32` before the AND chain, because `ccmp #13, #0, eq` would clobber the
    // short-circuited `true` result of `b == 32`.
    let (mut mixed_fn, mixed_fixture) = build_whitespace_chain(NativeTarget::macos_arm64());
    // Change `v3` (id 3) from `1` to `0` and swap `sel(id 7)` operands so id 7 computes AND:
    // `(b == 13) ? (b == 9) : 0`, then id 11 computes `(b == 32) ? 1 : (AND result)`.
    mixed_fn.blocks[0].instructions[2].kind = Kind::MaterializeI64 {
        value: IntegerValue::Unsigned(0),
    };
    mixed_fn.blocks[0].instructions[6].operands[0].virtual_register = VirtualRegisterId(4);
    mixed_fn.blocks[0].instructions[6].operands[1].virtual_register = VirtualRegisterId(3);
    // Remove the middle `b == 10` step (id 8, 9) and wire id 11 to consume v5 directly.
    mixed_fn.blocks[0].instructions.remove(8);
    mixed_fn.blocks[0].instructions.remove(7);
    mixed_fn.blocks[0].instructions[8].operands[1].virtual_register = VirtualRegisterId(5);
    assert!(super::ccmp::fold_select_chains_to_ccmp(
        &mut mixed_fn,
        &mixed_fixture.environment,
        &mixed_fixture.keys
    ));
    // The inner AND (`b == 9 && b == 13`) folds into `cmp #9; ccmp #13, #0, eq; cset eq`,
    // while the outer `|| (b == 32)` stays a `SelectI64` because `32 > 31` cannot fold via
    // Case A and hoisting via Case B across an AND chain is forbidden.
    assert!(
        mixed_fn.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::SelectI64 { .. })),
        "mixed AND-inside-OR must refuse unsound Case B hoist of imm > 31"
    );
    assert_eq!(
        mixed_fn.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| matches!(
                instruction.kind,
                Kind::ConditionalCompareI64Immediate {
                    immediate: 13,
                    condition: SelectI64Condition::Equal,
                    nzcv: 0,
                }
            ))
            .count(),
        1
    );
}

#[test]
fn aarch64_page_split_and_same_block_address_immediate_cse_preserve_guards() {
    use SelectedInstructionKind as Kind;

    let build_function =
        |target: NativeTarget, offset_a: u32, offset_b: u32, insert_call_between: bool| {
            let fixture = SelectedIrFixture::for_target(target);
            let keys = &fixture.keys;
            let address_key = keys.address_offset.unwrap();
            let mut instructions = vec![
                fixture.full_instruction(
                    1,
                    Kind::AddressOffset {
                        byte_offset: offset_a,
                    },
                    address_key,
                    &[0, 1],
                ),
                fixture.full_instruction(
                    2,
                    Kind::Load64 { byte_offset: 0 },
                    keys.load64.unwrap(),
                    &[1, 2],
                ),
                fixture.full_instruction(
                    3,
                    Kind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    keys.materialize_i64,
                    &[3],
                ),
            ];
            if insert_call_between {
                instructions.push(fixture.full_instruction(
                    4,
                    Kind::CallUnit {
                        target: selected_instructions::SelectedCallTarget::Machine(
                            MachineId::new(9).unwrap(),
                        ),
                    },
                    keys.call_unit[0],
                    &[],
                ));
            }
            instructions.extend([
                fixture.full_instruction(
                    5,
                    Kind::AddressOffset {
                        byte_offset: offset_b,
                    },
                    address_key,
                    &[0, 4],
                ),
                fixture.full_instruction(
                    6,
                    Kind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    keys.materialize_i64,
                    &[5],
                ),
                fixture.full_instruction(
                    7,
                    Kind::Store {
                        byte_offset: 0,
                        byte_size: 1,
                    },
                    keys.store.unwrap(),
                    &[4, 5],
                ),
            ]);
            let function = fixture.function_for_machine(
                202,
                fixture.u64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, scratch_origin(1, 1)),
                    (2, scratch_origin(2, 1)),
                    (3, scratch_origin(3, 0)),
                    (4, scratch_origin(5, 1)),
                    (5, scratch_origin(6, 0)),
                    (6, scratch_origin(4, 1)),
                ]),
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.full_return_scalar(8, 3, 1),
                )],
            );
            (function, fixture)
        };

    // Positive (AArch64): `0x18008` (Load64) and `0x18010` (Store 1) both split to page
    // `0x18000` with low offsets `8` and `16`, and CSE then collapses both `AddressOffset(0x18000)`
    // and both `MaterializeI64(1)` into single definitions.
    let (mut arm_fn, arm_fixture) =
        build_function(NativeTarget::macos_arm64(), 0x18008, 0x18010, false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut arm_fn,
        &arm_fixture.environment
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut arm_fn));
    let kinds: Vec<_> = arm_fn.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::AddressOffset {
                byte_offset: 0x18000,
            },
            Kind::Load64 { byte_offset: 8 },
            Kind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            Kind::Store {
                byte_offset: 16,
                byte_size: 1,
            },
        ]
    );
    // Store now reuses v1 (the single page base) and v3 (the single MaterializeI64(1)).
    assert_eq!(
        arm_fn.blocks[0].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        arm_fn.blocks[0].instructions[3].operands[1].virtual_register,
        VirtualRegisterId(3)
    );

    // Negative 1 (AArch64): unaligned `0x18004` for `Load64` (scale 8) refuses page split,
    // while `0x18010` for `Store(1)` still splits cleanly.
    let (mut unaligned_fn, unaligned_fixture) =
        build_function(NativeTarget::macos_arm64(), 0x18004, 0x18010, false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut unaligned_fn,
        &unaligned_fixture.environment
    ));
    assert_eq!(
        unaligned_fn.blocks[0].instructions[0].kind,
        Kind::AddressOffset {
            byte_offset: 0x18004,
        }
    );
    assert_eq!(
        unaligned_fn.blocks[0].instructions[1].kind,
        Kind::Load64 { byte_offset: 0 }
    );

    // Negative 2 (AArch64): intervening call clears the CSE table so neither `AddressOffset`
    // nor `MaterializeI64` is extended across the call boundary.
    let (mut call_fn, call_fixture) =
        build_function(NativeTarget::macos_arm64(), 0x18008, 0x18010, true);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut call_fn,
        &call_fixture.environment
    ));
    assert!(!super::address_cse::cse_same_block_address_offsets_and_immediates(&mut call_fn));

    // Negative 3 (x86-64): page split is AArch64-only; same-block CSE still deduplicates `MaterializeI64(1)`.
    let (mut x86_fn, x86_fixture) =
        build_function(NativeTarget::linux_x64(), 0x18008, 0x18010, false);
    assert!(!super::address_cse::split_aarch64_large_address_offsets(
        &mut x86_fn,
        &x86_fixture.environment
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut x86_fn));
    assert_eq!(
        x86_fn.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| matches!(instruction.kind, Kind::MaterializeI64 { .. }))
            .count(),
        1
    );
}

#[test]
fn fold_constant_branches_prunes_dead_outgoing_arguments_even_when_tail_call_shares_owner() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let call_key = keys.call_unit[0];
        let owner_operation = semantic_vocabulary::OperationId::new(7).unwrap();
        let outgoing_slot = selected_instructions::OutgoingArgumentSlotId {
            invocation_site: semantic_vocabulary::InvocationSite::Operation(owner_operation),
            argument_index: 1,
            role: selected_instructions::OutgoingArgumentSlotRole::ValueCopy,
        };
        let outgoing_slot_description = selected_instructions::SelectedOutgoingArgumentSlot {
            id: outgoing_slot,
            byte_size: 48,
            alignment: 8,
            abi_stack_byte_offset: 0,
        };
        let make_contract =
            |instruction_id: u32, callee: u64| selected_instructions::SelectedCallContract {
                instruction: SelectedInstructionId(instruction_id),
                owner: target_vocabulary::CallSiteOwner::Operation(owner_operation),
                call: std::sync::Arc::new(target_vocabulary::LegalizedScalarCall {
                    suspension_crossing: None,
                    descriptor_origins: std::sync::Arc::from([]),
                    access_bindings: std::sync::Arc::from([]),
                    source: target_vocabulary::NativeCallOrigin::Authored,
                    target: target_vocabulary::NativeCallTarget::Machine(
                        MachineId::new(callee).unwrap(),
                    ),
                    call_plan: calling_conventions::CallPlan {
                        policy: calling_conventions::CallingPolicy::MicrosoftX64,
                        parameters: Vec::new(),
                        result: None,
                        callback_materializations: Vec::new(),
                        ordinary_clobbers: Default::default(),
                        stack_alignment: 16,
                        shadow_bytes: 0,
                        entry_control: calling_conventions::EntryControl::CallReturn,
                    },
                    arguments: std::sync::Arc::from([]),
                    result_placement: None,
                    structural_result: None,
                    claim_transfers: std::sync::Arc::from([]),
                    requirement_obligations: std::sync::Arc::from([]),
                    crash_continuations: std::sync::Arc::from([]),
                }),
                effect: operation_evidence::provenance::EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: std::sync::Arc::from([]),
                inline_path: selected_instructions::InlineCallPath::default().through(
                    MachineId::new(1).unwrap(),
                    semantic_vocabulary::OperationId::new(u64::from(instruction_id) + 1).unwrap(),
                    &Default::default(),
                ),
            };

        let build_case = |frame_address_in_entry: bool| {
            let frame_address = fixture.instruction(
                4,
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Outgoing(outgoing_slot),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[1],
            );
            let mut entry_instructions = Vec::new();
            let mut dead_instructions = Vec::new();
            if frame_address_in_entry {
                entry_instructions.push(frame_address);
            } else {
                dead_instructions.push(frame_address);
            }
            entry_instructions.push(fixture.materialize_u64(0, 0, 0));
            entry_instructions.push(fixture.compare_immediate(1, 0, IntegerValue::Unsigned(0)));
            dead_instructions.push(fixture.instruction(
                5,
                Kind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(4).unwrap(),
                    ),
                },
                call_key,
                &[],
            ));
            let mut function = fixture.function_for_machine(
                2,
                fixture.u64_registers(&[(0, result_origin(0, 1)), (1, result_origin(4, 2))]),
                vec![
                    block_from_raw_ids(
                        0,
                        1,
                        entry_instructions,
                        fixture.branch_zero(
                            2,
                            successor_from_raw_ids(1, 2, 1),
                            successor_from_raw_ids(2, 3, 2),
                        ),
                    ),
                    block_from_raw_ids(
                        1,
                        2,
                        Vec::new(),
                        SelectedTerminator::TailCall {
                            instruction: fixture.instruction(
                                3,
                                Kind::TailCall {
                                    target: selected_instructions::SelectedCallTarget::Machine(
                                        MachineId::new(3).unwrap(),
                                    ),
                                },
                                call_key,
                                &[],
                            ),
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    ),
                    block_from_raw_ids(
                        2,
                        3,
                        dead_instructions,
                        return_terminator(
                            fixture.instruction(6, Kind::ReturnUnit, keys.return_unit, &[]),
                            4,
                        ),
                    ),
                ],
            );
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            contracts.outgoing_arguments = vec![outgoing_slot_description.clone()];
            contracts.calls = vec![make_contract(3, 3), make_contract(5, 4)];
            function
        };

        // Positive: dead block holds both FrameAddress(Outgoing) and CallUnit; surviving TailCall
        // shares the remapped Operation(7) owner. Folding must prune the dead block AND its
        // orphaned outgoing_arguments slot so frame layout does not reject !contains_call.
        let mut dead_in_branch = build_case(false);
        assert!(
            super::cleanup::fold_constant_branches(
                &mut dead_in_branch,
                &fixture.environment,
                keys,
                |_| false,
                false,
            ),
            "{target:?}: constant branch must fold"
        );
        assert_eq!(
            dead_in_branch.blocks.len(),
            2,
            "{target:?}: unreachable call block must be pruned"
        );
        assert_eq!(
            dead_in_branch.calls.len(),
            1,
            "{target:?}: only surviving TailCall contract should remain"
        );
        assert!(
            dead_in_branch.outgoing_arguments.is_empty(),
            "{target:?}: orphaned outgoing_arguments from pruned call must be removed even when a surviving TailCall shares its Operation owner"
        );

        // Negative guard: if a surviving block still references Outgoing(slot) and pruning the
        // dead block would leave zero non-tail calls, keep the dead block so frame layout stays valid.
        let mut escaped_outgoing = build_case(true);
        assert!(
            super::cleanup::fold_constant_branches(
                &mut escaped_outgoing,
                &fixture.environment,
                keys,
                |_| false,
                false,
            ),
            "{target:?}: branch still folds to jump"
        );
        assert_eq!(
            escaped_outgoing.blocks.len(),
            3,
            "{target:?}: must not drop sole non-tail call while a surviving block still addresses an outgoing slot"
        );
        assert_eq!(
            escaped_outgoing.outgoing_arguments.len(),
            1,
            "{target:?}: outgoing_arguments must remain intact when call block is retained"
        );
    }
}

#[test]
fn if_convert_local_slot_diamonds_emit_cset_csel_and_eliminate_stack_stlf_across_targets() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::{SelectI64Condition, SelectedInstructionProvenanceData};
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let slot_a = structural_slot(1, 1);
        let slot_b = structural_slot(2, 2);
        let store64_has_scratch = fixture.row(keys.store64.unwrap()).operands.len() == 2;
        let store32_has_scratch = fixture.row(keys.store32_frame.unwrap()).operands.len() == 2;

        let make_diamond = |slots: Vec<SelectedLocalStorageSlot>,
                            accesses: Vec<selected_instructions::SelectedMemoryAccess>,
                            virtual_registers: Vec<VirtualRegister>,
                            header_compare: SelectedInstruction,
                            header_branch: SelectedTerminator,
                            then_instructions: Vec<SelectedInstruction>,
                            else_instructions: Vec<SelectedInstruction>,
                            join_instructions: Vec<SelectedInstruction>,
                            return_register: u32| {
            fixture.function_with_slots(
                slots,
                accesses,
                virtual_registers,
                vec![
                    block_from_raw_ids(0, 1, vec![header_compare], header_branch),
                    block_from_raw_ids(1, 2, then_instructions, fixture.jump(10, 3, 4, 3)),
                    block_from_raw_ids(2, 3, else_instructions, fixture.jump(11, 3, 4, 4)),
                    block_from_raw_ids(
                        3,
                        4,
                        join_instructions,
                        fixture.return_scalar(12, return_register, 5),
                    ),
                ],
            )
        };
        let branch_lt = || {
            fixture.branch_i64_less_than(
                1,
                successor_from_raw_ids(1, 2, 1),
                successor_from_raw_ids(2, 3, 2),
            )
        };

        // 1. Positive (cset): `0`/`1` local-slot Store64 diamond collapses to
        //    `MaterializeBooleanI64LessThan` with 0 branches, 0 Store64, 0 Load64Frame.
        let mut cset_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(2, 3)),
            (3, result_origin(4, 4)),
            (4, result_origin(6, 5)),
        ]);
        if store64_has_scratch {
            cset_registers.push(fixture.u64_register(5, scratch_origin(3, 1)));
            cset_registers.push(fixture.u64_register(6, scratch_origin(5, 1)));
        }
        let mut cset_function = make_diamond(
            vec![local_storage_slot(slot_a, 8, 8)],
            vec![
                local_memory_access(3, 1, 1, slot_a, true, 0, 8),
                local_memory_access(5, 1, 1, slot_a, true, 0, 8),
                local_memory_access(6, 1, 1, slot_a, false, 0, 8),
            ],
            cset_registers,
            fixture.compare_i64(0, 0, 1),
            branch_lt(),
            vec![
                fixture.materialize_u64(2, 1, 2),
                fixture.store64_local(3, slot_a, 0, 2, 5),
            ],
            vec![
                fixture.materialize_u64(4, 0, 3),
                fixture.store64_local(5, slot_a, 0, 3, 6),
            ],
            vec![fixture.load64_local(6, slot_a, 0, 4)],
            4,
        );
        assert!(
            fixture.run_if_convert_and_cleanup(&mut cset_function),
            "{target:?}: 0/1 local-slot diamond must if-convert"
        );
        assert_eq!(
            cset_function.blocks.len(),
            1,
            "{target:?}: 0/1 local-slot diamond must collapse to a single block"
        );
        let cset_kinds: Vec<_> = cset_function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            cset_kinds.contains(&Kind::MaterializeBooleanI64LessThan),
            "{target:?}: 0/1 local-slot diamond must emit MaterializeBooleanI64LessThan (cset), got {cset_kinds:?}"
        );
        assert!(
            !cset_kinds.iter().any(|kind| matches!(
                kind,
                Kind::Store64 { .. } | Kind::Load64Frame { .. } | Kind::MaterializeI64 { .. }
            )),
            "{target:?}: 0/1 local-slot diamond must eliminate stack store, load, and 0/1 constants, got {cset_kinds:?}"
        );

        // 2. Positive (csel): general `a`/`b` local-slot Store64 diamond collapses
        //    to `SelectI64(I64GreaterOrEqual)` with 0 branches, 0 Store64, 0 Load64Frame.
        let mut csel_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(4, 3)),
        ]);
        if store64_has_scratch {
            csel_registers.push(fixture.u64_register(3, scratch_origin(2, 1)));
            csel_registers.push(fixture.u64_register(4, scratch_origin(3, 1)));
        }
        let mut csel_function = make_diamond(
            vec![local_storage_slot(slot_a, 8, 8)],
            vec![
                local_memory_access(2, 1, 1, slot_a, true, 0, 8),
                local_memory_access(3, 1, 1, slot_a, true, 0, 8),
                local_memory_access(4, 1, 1, slot_a, false, 0, 8),
            ],
            csel_registers,
            fixture.compare_immediate(0, 0, IntegerValue::Signed(0x800)),
            fixture.branch_i64_greater_or_equal(
                1,
                successor_from_raw_ids(1, 2, 1),
                successor_from_raw_ids(2, 3, 2),
            ),
            vec![fixture.store64_local(2, slot_a, 0, 1, 3)],
            vec![fixture.store64_local(3, slot_a, 0, 0, 4)],
            vec![fixture.load64_local(4, slot_a, 0, 2)],
            2,
        );
        assert!(
            fixture.run_if_convert_and_cleanup(&mut csel_function),
            "{target:?}: general a/b local-slot diamond must if-convert"
        );
        assert_eq!(
            csel_function.blocks.len(),
            1,
            "{target:?}: general a/b local-slot diamond must collapse to a single block"
        );
        let csel_kinds: Vec<_> = csel_function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            csel_kinds.contains(&Kind::SelectI64 {
                condition: SelectI64Condition::I64GreaterOrEqual
            }),
            "{target:?}: general a/b local-slot diamond must emit SelectI64(I64GreaterOrEqual), got {csel_kinds:?}"
        );
        assert!(
            !csel_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store64 { .. } | Kind::Load64Frame { .. })),
            "{target:?}: general a/b local-slot diamond must eliminate stack store and load, got {csel_kinds:?}"
        );

        // 3. Positive (Store32Frame): matching narrow local-slot store sinks past
        //    the join with SelectI64 and 0 branches, preserving Load32Frame zero-extension.
        let mut store32_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(4, 3)),
        ]);
        if store32_has_scratch {
            store32_registers.push(fixture.u64_register(3, scratch_origin(2, 1)));
            store32_registers.push(fixture.u64_register(4, scratch_origin(3, 1)));
        }
        let mut store32_function = make_diamond(
            vec![local_storage_slot(slot_a, 4, 4)],
            vec![
                local_memory_access(2, 1, 1, slot_a, true, 0, 4),
                local_memory_access(3, 1, 1, slot_a, true, 0, 4),
                local_memory_access(4, 1, 1, slot_a, false, 0, 4),
            ],
            store32_registers,
            fixture.compare_i64(0, 0, 1),
            branch_lt(),
            vec![fixture.store32_local(2, slot_a, 0, 0, 3)],
            vec![fixture.store32_local(3, slot_a, 0, 1, 4)],
            vec![fixture.load32_local(4, slot_a, 0, 2)],
            2,
        );
        assert!(
            fixture.run_if_convert_and_cleanup(&mut store32_function),
            "{target:?}: Store32Frame local-slot diamond must if-convert"
        );
        assert_eq!(store32_function.blocks.len(), 1);
        let store32_kinds: Vec<_> = store32_function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            store32_kinds.contains(&Kind::SelectI64 {
                condition: SelectI64Condition::I64LessThan
            }),
            "{target:?}: Store32Frame diamond must emit SelectI64, got {store32_kinds:?}"
        );
        assert_eq!(
            store32_kinds
                .iter()
                .filter(|kind| matches!(kind, Kind::Store32Frame { .. }))
                .count(),
            1,
            "{target:?}: Store32Frame diamond must sink to a single Store32Frame, got {store32_kinds:?}"
        );

        // 4. Negative twin 1: arms storing to DIFFERENT local slots must NOT if-convert.
        let mut diff_slot_registers =
            fixture.u64_registers(&[(0, entry_origin(0, 1)), (1, entry_origin(1, 2))]);
        if store64_has_scratch {
            diff_slot_registers.push(fixture.u64_register(3, scratch_origin(2, 1)));
            diff_slot_registers.push(fixture.u64_register(4, scratch_origin(3, 1)));
        }
        let mut diff_slot_function = make_diamond(
            vec![
                local_storage_slot(slot_a, 8, 8),
                local_storage_slot(slot_b, 8, 8),
            ],
            vec![
                local_memory_access(2, 1, 1, slot_a, true, 0, 8),
                local_memory_access(3, 1, 1, slot_b, true, 0, 8),
            ],
            diff_slot_registers,
            fixture.compare_i64(0, 0, 1),
            branch_lt(),
            vec![fixture.store64_local(2, slot_a, 0, 0, 3)],
            vec![fixture.store64_local(3, slot_b, 0, 1, 4)],
            Vec::new(),
            0,
        );
        assert!(
            !super::if_convert::if_convert_diamonds(
                &mut diff_slot_function,
                &fixture.environment,
                keys,
                fixture.gpr_class
            ),
            "{target:?}: arms storing to different local slots must NOT if-convert"
        );

        // 5. Negative twin 2: arm containing an obligated/trapping op before Store64
        //    must NOT if-convert.
        let obligation = ObligationId::new(1).unwrap();
        let trap_add = fixture.instruction_with_provenance(
            2,
            Kind::ExactAddI64 {
                obligation,
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            keys.add_i64,
            &[0, 1, 2],
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                obligations: vec![obligation],
                ..Default::default()
            }),
        );
        let mut trap_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(2, 3)),
        ]);
        if store64_has_scratch {
            trap_registers.push(fixture.u64_register(3, scratch_origin(3, 1)));
            trap_registers.push(fixture.u64_register(4, scratch_origin(4, 1)));
        }
        let mut trap_function = make_diamond(
            vec![local_storage_slot(slot_a, 8, 8)],
            vec![
                local_memory_access(3, 1, 1, slot_a, true, 0, 8),
                local_memory_access(4, 1, 1, slot_a, true, 0, 8),
            ],
            trap_registers,
            fixture.compare_i64(0, 0, 1),
            branch_lt(),
            vec![trap_add, fixture.store64_local(3, slot_a, 0, 2, 3)],
            vec![fixture.store64_local(4, slot_a, 0, 1, 4)],
            Vec::new(),
            0,
        );
        assert!(
            !super::if_convert::if_convert_diamonds(
                &mut trap_function,
                &fixture.environment,
                keys,
                fixture.gpr_class
            ),
            "{target:?}: arm with obligated/trapping ExactAddI64 before Store64 must NOT if-convert"
        );
    }
}

#[test]
fn if_convert_local_slot_bool_chain_to_ccmp_and_flag_reuse_imm1_across_targets() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let slot_a = structural_slot(10, 10);
        let slot_b = structural_slot(11, 11);
        let store64_has_scratch = fixture.row(keys.store64.unwrap()).operands.len() == 2;

        // 1. Positive: 4-condition short-circuit OR chain (`x == 32 || x == 9 || x == 13 || x == 10`)
        //    storing `1`/`0` to `slot_a`, where `Join` first reads an unrelated `slot_b` and then
        //    reloads `slot_a`. Iterated `if_convert_diamonds` + `ccmp::fold_select_chains_to_ccmp`
        //    + `dce_and_copy_prop` collapses all 10 blocks into 1 block, forwards `slot_a`'s reload
        //    past `slot_b`'s load, deletes `Store64(slot_a)`, and on AArch64 emits
        //    `cmp #32; ccmp #9; ccmp #13; ccmp #10; cset eq` (after hoisting 32 > 31).
        let build_chain = |clobber_in_join: bool| {
            let mut virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, result_origin(10, 3)),
                (3, result_origin(12, 4)),
                (4, result_origin(14, 5)),
                (5, result_origin(16, 6)),
                (6, result_origin(18, 7)),
                (7, result_origin(20, 8)),
                (8, result_origin(21, 9)),
                (9, result_origin(22, 10)),
            ]);
            let accesses = vec![
                local_memory_access(11, 10, 10, slot_a, true, 0, 8),
                local_memory_access(13, 10, 10, slot_a, true, 0, 8),
                local_memory_access(15, 10, 10, slot_a, true, 0, 8),
                local_memory_access(17, 10, 10, slot_a, true, 0, 8),
                local_memory_access(19, 10, 10, slot_a, true, 0, 8),
                local_memory_access(
                    20,
                    10,
                    10,
                    if clobber_in_join { slot_a } else { slot_b },
                    clobber_in_join,
                    0,
                    8,
                ),
                local_memory_access(21, 10, 10, slot_a, false, 0, 8),
            ];
            if store64_has_scratch {
                for (id, store_inst) in [(100, 11), (101, 13), (102, 15), (103, 17), (104, 19)] {
                    virtual_registers.push(fixture.u64_register(id, scratch_origin(store_inst, 1)));
                }
                if clobber_in_join {
                    virtual_registers.push(fixture.u64_register(105, scratch_origin(20, 1)));
                }
            }
            let join_instructions = if clobber_in_join {
                vec![
                    fixture.store64_local(20, slot_a, 0, 1, 105),
                    fixture.load64_local(21, slot_a, 0, 8),
                    fixture.instruction(22, Kind::WrappingAddI64, keys.add_i64, &[8, 1, 9]),
                ]
            } else {
                vec![
                    fixture.load64_local(20, slot_b, 0, 7),
                    fixture.load64_local(21, slot_a, 0, 8),
                    fixture.instruction(22, Kind::WrappingAddI64, keys.add_i64, &[8, 7, 9]),
                ]
            };
            let compare_block = |block_id: u32,
                                 compare_id: u32,
                                 branch_id: u32,
                                 immediate: u128,
                                 true_block: u32,
                                 false_block: u32,
                                 true_edge: u64,
                                 false_edge: u64| {
                block_from_raw_ids(
                    block_id,
                    u64::from(block_id) + 1,
                    vec![fixture.compare_immediate(
                        compare_id,
                        0,
                        IntegerValue::Unsigned(immediate),
                    )],
                    fixture.branch_zero(
                        branch_id,
                        successor_from_raw_ids(true_block, u64::from(true_block) + 1, true_edge),
                        successor_from_raw_ids(false_block, u64::from(false_block) + 1, false_edge),
                    ),
                )
            };
            let store_const_block = |block_id: u32,
                                     mat_id: u32,
                                     store_id: u32,
                                     jump_id: u32,
                                     value: u128,
                                     destination: u32,
                                     scratch: u32,
                                     edge_id: u64| {
                block_from_raw_ids(
                    block_id,
                    u64::from(block_id) + 1,
                    vec![
                        fixture.materialize_u64(mat_id, value, destination),
                        fixture.store64_local(store_id, slot_a, 0, destination, scratch),
                    ],
                    fixture.jump(jump_id, 9, 10, edge_id),
                )
            };
            fixture.function_with_slots(
                vec![
                    local_storage_slot(slot_a, 8, 8),
                    local_storage_slot(slot_b, 8, 8),
                ],
                accesses,
                virtual_registers,
                vec![
                    compare_block(0, 0, 1, 32, 4, 1, 1, 2),
                    compare_block(1, 2, 3, 9, 5, 2, 3, 4),
                    compare_block(2, 4, 5, 13, 6, 3, 5, 6),
                    compare_block(3, 6, 7, 10, 7, 8, 7, 8),
                    store_const_block(4, 10, 11, 30, 1, 2, 100, 9),
                    store_const_block(5, 12, 13, 31, 1, 3, 101, 10),
                    store_const_block(6, 14, 15, 32, 1, 4, 102, 11),
                    store_const_block(7, 16, 17, 33, 1, 5, 103, 12),
                    store_const_block(8, 18, 19, 34, 0, 6, 104, 13),
                    block_from_raw_ids(9, 10, join_instructions, fixture.return_scalar(23, 9, 14)),
                ],
            )
        };

        let run_full_chain = |function: &mut SelectedFunction| {
            for _ in 0..6 {
                if !super::if_convert::if_convert_diamonds(
                    function,
                    &fixture.environment,
                    keys,
                    fixture.gpr_class,
                ) {
                    break;
                }
                super::prune_dead_metadata(function);
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(function);
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(function);
            }
            super::if_convert::fold_select_flag_reuse(function, &fixture.environment, keys);
            if super::ccmp::fold_select_chains_to_ccmp(function, &fixture.environment, keys) {
                super::if_convert::fold_select_flag_reuse(function, &fixture.environment, keys);
            }
            let slot_sizes: super::SlotMap<usize> = function
                .local_storage_slots
                .iter()
                .map(|slot| (slot.id, slot.byte_size as usize))
                .collect();
            let multi_def = super::collect_multi_def_vregs(function);
            let slot_analysis =
                super::analyze_non_escaping_slots(function, &slot_sizes, &multi_def);
            super::dce_and_copy_prop(
                function,
                &slot_sizes,
                &slot_analysis.non_escaping_slots,
                &slot_analysis.structural_edge_read_slots,
                |register| multi_def.contains(&register),
                |_| false,
            );
            super::reconcile_memory_accesses_with(function, |_| None, |_| false);
            super::prune_dead_metadata(function);
            super::renumber_function(function);
        };

        let mut chain_function = build_chain(false);
        run_full_chain(&mut chain_function);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&chain_function),
            Ok(())
        );
        assert_eq!(
            chain_function.blocks.len(),
            1,
            "{target:?}: 4-condition local-slot OR chain must collapse to 1 branchless block"
        );
        let chain_kinds: Vec<_> = chain_function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            !chain_kinds
                .iter()
                .any(|kind| matches!(kind, Kind::Store64 { .. })),
            "{target:?}: dead local Store64(slot_a) must be eliminated after forwarding past Load64Frame(slot_b), got {chain_kinds:?}"
        );
        assert_eq!(
            chain_kinds
                .iter()
                .filter(|kind| matches!(kind, Kind::Load64Frame { .. }))
                .count(),
            1,
            "{target:?}: only unrelated Load64Frame(slot_b) should remain, got {chain_kinds:?}"
        );
        if target == NativeTarget::macos_arm64() {
            assert_eq!(
                chain_kinds
                    .iter()
                    .filter(|kind| matches!(kind, Kind::ConditionalCompareI64Immediate { .. }))
                    .count(),
                3,
                "macos_arm64: 4-condition OR slot chain must collapse to cmp + 3 ccmp + cset, got {chain_kinds:?}"
            );
            assert!(
                chain_kinds.contains(&Kind::MaterializeBooleanEqual),
                "macos_arm64: collapsed ccmp slot chain must end with cset eq, got {chain_kinds:?}"
            );
        }

        // 2. Negative twin: if Join writes Store64(slot_a, v1) BEFORE Load64Frame(slot_a),
        //    if_convert must NOT forward Load64Frame(slot_a) to the cset/SelectI64 value;
        //    instead `dce_and_copy_prop` forwards it to `v1` and eliminates the dead store.
        let mut clobber_function = build_chain(true);
        run_full_chain(&mut clobber_function);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&clobber_function),
            Ok(())
        );
        let add_instruction = clobber_function.blocks[0]
            .instructions
            .iter()
            .find(|instruction| matches!(instruction.kind, Kind::WrappingAddI64))
            .expect("WrappingAddI64 must remain");
        assert_eq!(
            add_instruction.operands[0].virtual_register,
            VirtualRegisterId(1),
            "{target:?}: Load64Frame(slot_a) after Store64(slot_a, v1) must forward to v1, never the diamond cset/csel value"
        );

        // 3. `fold_select_flag_reuse` with `CompareI64Immediate(1)` on a materialized boolean:
        //    `cmp x0, x1; cset b, lo; cmp b, #1; b.eq L1` -> folds to `cmp x0, x1; b.lo L1`,
        //    removing `cmp b, #1` and dead `cset b, lo`.
        //    Negative twin: `cmp x0, #1; b.eq L1` on untracked `EntryParameter` stays unchanged.
        let build_compare_one = |use_bool: bool| {
            let condition_register = if use_bool { 2 } else { 0 };
            let virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(1, 0)),
            ]);
            fixture.function_for_machine(
                2,
                virtual_registers,
                vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![
                            fixture.compare_i64(0, 0, 1),
                            fixture.instruction(
                                1,
                                Kind::MaterializeBooleanU64LessThan,
                                keys.materialize_boolean,
                                &[2],
                            ),
                            fixture.compare_immediate(
                                2,
                                condition_register,
                                IntegerValue::Unsigned(1),
                            ),
                        ],
                        fixture.branch_zero(
                            3,
                            successor_from_raw_ids(1, 2, 1),
                            successor_from_raw_ids(2, 3, 2),
                        ),
                    ),
                    block_from_raw_ids(1, 2, Vec::new(), fixture.return_scalar(4, 0, 3)),
                    block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(5, 1, 4)),
                ],
            )
        };

        let mut positive_compare = build_compare_one(true);
        assert!(
            super::if_convert::fold_select_flag_reuse(
                &mut positive_compare,
                &fixture.environment,
                keys
            ),
            "{target:?}: CompareI64Immediate(1) on live MaterializeBoolean must fold"
        );
        super::prune_dead_metadata(&mut positive_compare);
        super::renumber_function(&mut positive_compare);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&positive_compare),
            Ok(())
        );
        assert_eq!(positive_compare.blocks[0].instructions.len(), 1);
        assert_eq!(
            positive_compare.blocks[0].instructions[0].kind,
            Kind::CompareI64
        );
        assert!(matches!(
            positive_compare.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));

        let mut negative_compare = build_compare_one(false);
        assert!(
            !super::if_convert::fold_select_flag_reuse(
                &mut negative_compare,
                &fixture.environment,
                keys
            ),
            "{target:?}: CompareI64Immediate(1) on non-boolean EntryParameter must NOT fold"
        );
    }
}

#[test]
fn strength_reduce_constant_multiplies_handles_madd_and_mul_and_respects_shift_limits() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let reduce = |function: &mut SelectedFunction| {
            super::strength_reduce::strength_reduce_constant_multiplies(
                function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            )
        };

        if let Some(madd_key) = keys.multiply_add_i64 {
            let build_madd = |stride: u64| {
                let virtual_registers = fixture.u64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, entry_origin(1, 2)),
                    (2, scratch_origin(0, 0)),
                    (3, result_origin(1, 3)),
                ]);
                fixture.function_for_machine(
                    10,
                    virtual_registers,
                    vec![block_from_raw_ids(
                        0,
                        1,
                        vec![
                            fixture.full_instruction(
                                0,
                                Kind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(stride)),
                                },
                                keys.materialize_i64,
                                &[2],
                            ),
                            fixture.full_instruction(
                                1,
                                Kind::MultiplyAddI64,
                                madd_key,
                                &[0, 2, 1, 3],
                            ),
                        ],
                        fixture.full_return_scalar(2, 3, 1),
                    )],
                )
            };

            let mut stride24 = build_madd(24);
            assert!(
                reduce(&mut stride24),
                "{target:?}: madd by 24 must strength-reduce"
            );
            let kinds24: Vec<_> = stride24.blocks[0]
                .instructions
                .iter()
                .map(|instruction| instruction.kind)
                .collect();
            assert!(
                kinds24.contains(&Kind::AddShiftedLeftI64 { shift: 1 })
                    && kinds24.contains(&Kind::AddShiftedLeftI64 { shift: 3 })
                    && !kinds24.contains(&Kind::MultiplyAddI64),
                "{target:?}: expected AddShiftedLeftI64(1) + AddShiftedLeftI64(3), got {kinds24:?}"
            );

            let mut stride48 = build_madd(48);
            assert!(
                reduce(&mut stride48),
                "{target:?}: madd by 48 must strength-reduce"
            );
            assert!(
                stride48.blocks[0]
                    .instructions
                    .iter()
                    .any(|instruction| instruction.kind == Kind::AddShiftedLeftI64 { shift: 4 })
            );

            let mut stride200 = build_madd(200);
            assert!(
                !reduce(&mut stride200),
                "{target:?}: non-decomposable constant 200 must stay MultiplyAddI64"
            );
        }

        // Arm64 uses a scaled add and a shift for 48. x86-64 has a four-byte IMUL.
        let mut mul48 = fixture.function_for_machine(
            11,
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 0)),
                (2, result_origin(1, 2)),
            ]),
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.full_instruction(
                        0,
                        Kind::MaterializeI64 {
                            value: IntegerValue::Unsigned(48),
                        },
                        keys.materialize_i64,
                        &[1],
                    ),
                    fixture.full_instruction(
                        1,
                        Kind::WrappingMultiplyI64,
                        keys.multiply_i64,
                        &[0, 1, 2],
                    ),
                ],
                fixture.full_return_scalar(2, 2, 1),
            )],
        );
        if target == NativeTarget::linux_x64() {
            check_immediate_products(&mul48, &fixture.environment, keys, fixture.gpr_class);
        } else {
            assert!(keys.multiply_i64_immediate.is_none());
        }
        let mul48_changed = reduce(&mut mul48);
        let mul_kinds: Vec<_> = mul48.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        if target == NativeTarget::macos_arm64() {
            assert!(
                mul48_changed
                    && mul_kinds.contains(&Kind::AddShiftedLeftI64 { shift: 1 })
                    && mul_kinds.contains(&Kind::ShiftLeftI64Immediate { shift: 4 }),
                "{target:?}: expected AddShiftedLeftI64(1) + ShiftLeftI64Immediate(4), got {mul_kinds:?}"
            );
        } else {
            assert!(
                mul48_changed
                    && mul_kinds.contains(&Kind::WrappingMultiplyI64Immediate { immediate: 48 }),
                "{target:?}: expected a single immediate multiply, got {mul_kinds:?}"
            );
        }
    }
}

fn check_immediate_products(
    original: &SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    keys: &selected_instructions::SelectedConstraintKeys,
    class: register_model::RegisterClassId,
) {
    use selected_instructions::SelectedInstructionKind as Kind;
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([27; 32]);
    let reduce = |function: &mut SelectedFunction| {
        super::strength_reduce::strength_reduce_constant_multiplies(
            function,
            environment,
            keys,
            class,
        )
    };
    for factor in [
        -2_147_483_649i64,
        i64::from(i32::MIN),
        -129,
        -128,
        -1,
        17,
        127,
        129,
        i64::from(i32::MAX),
        2_147_483_649,
        4_294_967_295,
    ] {
        for constant_first in [false, true] {
            for product in [
                Kind::WrappingMultiplyI64,
                Kind::ExactMultiplyI64 {
                    obligation,
                    accepted_fact,
                },
            ] {
                let mut function = original.clone();
                let instructions = &mut function.blocks[0].instructions;
                instructions[0].kind = Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(factor as u64)),
                };
                instructions[1].kind = product;
                if constant_first {
                    instructions[1].operands[0].virtual_register = VirtualRegisterId(1);
                    instructions[1].operands[1].virtual_register = VirtualRegisterId(0);
                }
                // Preserve the original product through the pre-DAG constant pass.
                super::cleanup::fold_scalar_immediates(&mut function, environment, keys, |_| false);
                assert_eq!(function.blocks[0].instructions[1].kind, product);
                let changed = reduce(&mut function);
                let Ok(immediate) = i32::try_from(factor) else {
                    assert!(!changed);
                    assert_eq!(function.blocks[0].instructions[1].kind, product);
                    continue;
                };
                assert!(changed);
                super::run_baseline_dce(&mut function);
                let [selected] = function.blocks[0].instructions.as_slice() else {
                    panic!("single-use materialization survived for {factor}");
                };
                let expected = if product == Kind::WrappingMultiplyI64 {
                    Kind::WrappingMultiplyI64Immediate { immediate }
                } else {
                    Kind::ExactMultiplyI64Immediate {
                        immediate,
                        obligation,
                        accepted_fact,
                    }
                };
                assert_eq!(selected.kind, expected);
                assert_eq!(selected.constraint, keys.multiply_i64_immediate.unwrap());
                assert_eq!(selected.operands.len(), 2);
                assert_eq!(selected.operands[0].virtual_register, VirtualRegisterId(0));
                assert_eq!(selected.operands[1].virtual_register, VirtualRegisterId(2));
                assert_eq!(
                    selected.clobbers,
                    original.blocks[0].instructions[1].clobbers
                );
            }
        }
    }
    // The factor is known only along this incoming edge. A wrapping
    // product can use IMUL imm32. The exact product must retain the
    // parameter identity its accepted fact names.
    let ranges = selected_instructions::SelectedValueRanges {
        register_ranges: Default::default(),
        block_offsets: [0, 1].into(),
        block_entries: [(
            VirtualRegisterId(1),
            operation_evidence::value_ranges::ValueRange::new(17, 17).unwrap(),
        )]
        .into(),
    };
    for product in [
        Kind::WrappingMultiplyI64,
        Kind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        },
    ] {
        let mut function = original.clone();
        function.virtual_registers[1].origin = entry_origin(1, 3);
        function.blocks[0].instructions.remove(0);
        function.blocks[0].instructions[0].kind = product;
        ranges.verify_for_function(&function).unwrap();
        let changed = super::strength_reduce::reduce_products_with_ranges(
            &mut function,
            environment,
            keys,
            class,
            Some(&ranges),
        );
        let result = &function.blocks[0].instructions[0];
        if product == Kind::WrappingMultiplyI64 {
            assert!(changed);
            assert_eq!(
                result.kind,
                Kind::WrappingMultiplyI64Immediate { immediate: 17 }
            );
        } else {
            assert!(!changed);
            assert_eq!(result.kind, product);
            assert_eq!(result.operands[1].virtual_register, VirtualRegisterId(1));
        }
    }
    for tied in [false, true] {
        let mut function = original.clone();
        let instructions = &mut function.blocks[0].instructions;
        instructions[0].kind = Kind::MaterializeI64 {
            value: IntegerValue::Unsigned(17),
        };
        if tied {
            instructions[1].operands[2].tied_to = Some(0);
        } else {
            instructions[1].clobbers.clear();
        }
        assert!(!reduce(&mut function));
        assert_eq!(
            function.blocks[0].instructions[1].kind,
            Kind::WrappingMultiplyI64
        );
    }
}

#[test]
fn fold_range_checks_collapses_branch_and_select_ranges_with_negative_guards() {
    use SelectedInstructionKind as Kind;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{SelectI64Condition, SelectedSuccessor};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let select_key = keys.select_i64.expect("target has select_i64");
        let fold = |function: &mut SelectedFunction| {
            super::strength_reduce::fold_range_checks(
                function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            )
        };
        let work_successor =
            |block: u32, source: u64, edge: u64, bindings: Vec<SelectedValueBinding>| {
                let psi_edge = EdgeId::new(edge).unwrap();
                SelectedSuccessor {
                    bindings,
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Edge(psi_edge),
                        units: 1,
                    }],
                    ..successor_with_edge_id(block, source, psi_edge)
                }
            };

        let build_branch_range = |low: u64, high_exclusive: u64, mismatch_binding: bool| {
            let binding_one = register_value_binding_values(0, 1, 1, 10, unsigned_u64());
            let binding_two = register_value_binding_values(
                if mismatch_binding { 2 } else { 0 },
                2,
                1,
                10,
                unsigned_u64(),
            );
            fixture.function_for_machine(
                20,
                fixture.u64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, block_parameter_origin(2, 0, 10)),
                    (2, entry_origin(1, 2)),
                ]),
                vec![
                    block_from_raw_ids(
                        0,
                        1,
                        vec![fixture.full_instruction(
                            0,
                            Kind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(low)),
                            },
                            keys.compare_i64_immediate,
                            &[0],
                        )],
                        fixture.branch_u64_less_than(
                            1,
                            work_successor(2, 3, 1, vec![binding_one]),
                            work_successor(1, 2, 2, Vec::new()),
                        ),
                    ),
                    block_from_raw_ids(
                        1,
                        2,
                        vec![fixture.full_instruction(
                            2,
                            Kind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(high_exclusive)),
                            },
                            keys.compare_i64_immediate,
                            &[0],
                        )],
                        fixture.branch_u64_greater_or_equal(
                            3,
                            work_successor(2, 3, 3, vec![binding_two]),
                            work_successor(3, 4, 4, Vec::new()),
                        ),
                    ),
                    block_from_raw_ids(2, 3, Vec::new(), fixture.full_return_scalar(4, 1, 5)),
                    block_from_raw_ids(3, 4, Vec::new(), fixture.full_return_scalar(5, 0, 6)),
                ],
            )
        };

        // Positive branch range fold: `0x61 <= x < 0x7b` collapses into `sub #0x61; cmp #0x1a; b.hs`.
        let mut branch_ok = build_branch_range(0x61, 0x7b, false);
        assert!(
            fold(&mut branch_ok),
            "{target:?}: two-block range guard must fold"
        );
        assert_eq!(
            branch_ok.blocks.len(),
            3,
            "{target:?}: intermediate check block must be eliminated"
        );
        assert!(
            branch_ok.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(
                    instruction.kind,
                    Kind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(0x61)
                    }
                ))
                && branch_ok.blocks[0]
                    .instructions
                    .iter()
                    .any(|instruction| matches!(
                        instruction.kind,
                        Kind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(0x1a)
                        }
                    )),
            "{target:?}: expected sub #0x61 + cmp #0x1a"
        );
        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction: branch_instruction,
            when_not_less,
            when_less,
        } = &branch_ok.blocks[0].terminator
        else {
            panic!("{target:?}: expected ConditionalBranchU64GreaterOrEqual");
        };
        assert_eq!(when_not_less.block, SelectedBlockId(2));
        assert_eq!(when_less.block, SelectedBlockId(3));
        assert!(
            branch_instruction
                .provenance
                .work_settles_only_claimed_sites(),
            "{target:?}: folded branch provenance must settle only claimed sites"
        );

        // Negative branch guards: mismatched edge transport, lo == 0, and width > 4095.
        for (low, high_exclusive, mismatch, reason) in [
            (
                0x61,
                0x7b,
                true,
                "mismatched shared-edge register transport",
            ),
            (0, 0x10, false, "lo == 0 must not emit redundant sub #0"),
            (0x10, 0x10 + 5000, false, "width > 4095"),
        ] {
            let mut branch_case = build_branch_range(low, high_exclusive, mismatch);
            assert!(
                !fold(&mut branch_case),
                "{target:?}: {reason} must not fold"
            );
        }

        // Select range check (`is_digit`: 0x30 <= x && x <= 0x39).
        let build_select_range = |flags_live_after: bool| {
            let mut instructions = vec![
                fixture.full_instruction(
                    0,
                    Kind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    keys.materialize_i64,
                    &[1],
                ),
                fixture.full_instruction(
                    1,
                    Kind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0x39),
                    },
                    keys.compare_i64_immediate,
                    &[0],
                ),
                fixture.full_instruction(
                    2,
                    Kind::MaterializeBooleanU64LessOrEqual,
                    keys.materialize_boolean,
                    &[2],
                ),
                fixture.full_instruction(
                    3,
                    Kind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0x30),
                    },
                    keys.compare_i64_immediate,
                    &[0],
                ),
                fixture.full_instruction(
                    4,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::U64LessThan,
                    },
                    select_key,
                    &[1, 2, 3],
                ),
            ];
            if flags_live_after {
                instructions.push(fixture.full_instruction(
                    5,
                    Kind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    &[3],
                ));
            }
            fixture.function_for_machine(
                21,
                fixture.u64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, scratch_origin(0, 0)),
                    (2, scratch_origin(2, 0)),
                    (3, result_origin(4, 2)),
                ]),
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.full_return_scalar(6, 3, 1),
                )],
            )
        };

        let mut select_ok = build_select_range(false);
        assert!(
            fold(&mut select_ok),
            "{target:?}: is_digit select range check must fold"
        );
        let select_kinds: Vec<_> = select_ok.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        assert!(
            select_kinds.contains(&Kind::WrappingSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(0x30)
            }) && select_kinds.contains(&Kind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0x9)
            }) && select_kinds.contains(&Kind::MaterializeBooleanU64LessOrEqual)
                && !select_kinds
                    .iter()
                    .any(|kind| matches!(kind, Kind::SelectI64 { .. })),
            "{target:?}: expected sub #0x30 + cmp #0x9 + cset ls, got {select_kinds:?}"
        );

        let mut select_live_flags = build_select_range(true);
        assert!(
            !fold(&mut select_live_flags),
            "{target:?}: select range check must not fold when flags are live afterward"
        );
    }
}

#[test]
fn fold_range_checks_preserves_unique_acyclic_fallthrough_chains() {
    use SelectedInstructionKind as Kind;

    let assert_valid_fallthrough_forest = |function: &SelectedFunction, context: &str| {
        let count = function.blocks.len();
        let mut positions: Vec<_> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.id, index))
            .collect();
        positions.sort_unstable_by_key(|(id, _)| *id);
        let position_of = |id: SelectedBlockId| -> Option<usize> {
            positions
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|position| positions[position].1)
        };
        let entry_index = position_of(function.entry_block).expect("entry block must exist");
        let mut following = vec![None; count];
        let mut preceding = vec![None; count];
        for (source_index, block) in function.blocks.iter().enumerate() {
            let fallthrough = match &block.terminator {
                SelectedTerminator::ConditionalBranch { when_zero, .. } => Some(when_zero.block),
                SelectedTerminator::ConditionalBranchZero { when_nonzero, .. } => {
                    Some(when_nonzero.block)
                }
                SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { when_not_less, .. } => {
                    Some(when_not_less.block)
                }
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { when_less, .. } => {
                    Some(when_less.block)
                }
                SelectedTerminator::ConditionalBranchU64LessOrEqual { when_greater, .. } => {
                    Some(when_greater.block)
                }
                SelectedTerminator::ConditionalBranchU64GreaterThan {
                    when_less_or_equal, ..
                } => Some(when_less_or_equal.block),
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => None,
            };
            if let Some(target_block) = fallthrough {
                let destination = position_of(target_block).expect("fallthrough target must exist");
                assert_ne!(
                    destination, source_index,
                    "{context}: self-fallthrough on block {:?}",
                    block.id
                );
                assert!(
                    preceding[destination].replace(source_index).is_none(),
                    "{context}: duplicate fallthrough predecessor into block {:?}",
                    target_block
                );
                following[source_index] = Some(destination);
            }
        }
        assert!(
            preceding[entry_index].is_none(),
            "{context}: conditional branch falls through into entry block"
        );
        let mut visited = vec![false; count];
        let mut order_len = 0usize;
        for root in (0..count).filter(|&index| preceding[index].is_none()) {
            let mut current = Some(root);
            while let Some(index) = current {
                assert!(
                    !std::mem::replace(&mut visited[index], true),
                    "{context}: fallthrough cycle through block {:?}",
                    function.blocks[index].id
                );
                order_len += 1;
                current = following[index];
            }
        }
        assert_eq!(
            order_len, count,
            "{context}: fallthrough graph contains an unreachable cycle"
        );
    };

    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let fold = |function: &mut SelectedFunction| {
            super::strength_reduce::fold_range_checks(
                function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            )
        };
        let compare_branch_block = |block_id: u32,
                                    compare_id: u32,
                                    immediate: u128,
                                    is_ge: bool,
                                    taken: (u32, u64),
                                    fallthrough: (u32, u64)| {
            let taken_successor = successor_from_raw_ids(taken.0, u64::from(taken.0) + 1, taken.1);
            let fallthrough_successor =
                successor_from_raw_ids(fallthrough.0, u64::from(fallthrough.0) + 1, fallthrough.1);
            let terminator = if is_ge {
                fixture.branch_u64_greater_or_equal(
                    compare_id + 1,
                    taken_successor,
                    fallthrough_successor,
                )
            } else {
                fixture.branch_u64_less_than(compare_id + 1, taken_successor, fallthrough_successor)
            };
            block_from_raw_ids(
                block_id,
                u64::from(block_id) + 1,
                vec![fixture.full_instruction(
                    compare_id,
                    Kind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(immediate),
                    },
                    keys.compare_i64_immediate,
                    &[0],
                )],
                terminator,
            )
        };
        let return_block = |block_id: u32, inst_id: u32, edge: u64| {
            block_from_raw_ids(
                block_id,
                u64::from(block_id) + 1,
                Vec::new(),
                fixture.full_return_scalar(inst_id, 0, edge),
            )
        };
        let make_chain = |machine: u64, blocks: Vec<SelectedBlock>| {
            fixture.function_for_machine(
                machine,
                fixture.u64_registers(&[(0, entry_origin(0, 1))]),
                blocks,
            )
        };

        // Case 1 (`resolve_val_scalar_ty` shape: `ty > 0 && (ty < 2000 || ty >= 3000)`):
        // B0 falls through to B4 (`arm2`), B1 falls through to B2, and B2 falls through to B3 (`arm1`)
        // while branching to B4 (`other2`). Folding B1+B2 must preserve the `B1 -> B3` fallthrough
        // chain (`ConditionalBranchU64LessThan`) instead of redirecting `B1`'s fallthrough to B4
        // (which already has B0 as its fallthrough predecessor).
        let mut shared_fallthrough = make_chain(
            30,
            vec![
                compare_branch_block(0, 0, 1, true, (1, 1), (4, 2)),
                compare_branch_block(1, 2, 2000, false, (3, 3), (2, 4)),
                compare_branch_block(2, 4, 3000, false, (4, 5), (3, 6)),
                return_block(3, 6, 7),
                return_block(4, 7, 8),
            ],
        );
        assert_valid_fallthrough_forest(&shared_fallthrough, "shared_ft before fold");
        assert!(
            fold(&mut shared_fallthrough),
            "{target:?}: shared-fallthrough range check should fold via inverted polarity"
        );
        assert_eq!(shared_fallthrough.blocks.len(), 4);
        assert!(
            matches!(
                &shared_fallthrough.blocks[1].terminator,
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } if when_less.block == SelectedBlockId(4) && when_not_less.block == SelectedBlockId(3)
            ),
            "{target:?}: expected B1 to branch to B4 and fall through to B3, got {:?}",
            shared_fallthrough.blocks[1].terminator
        );
        assert_valid_fallthrough_forest(&shared_fallthrough, "shared_ft after fold");

        // Case 2 (backedge into entry): B0 -> B1 -> B2 -> B3, where B2 branches back to B0 (`other2`).
        // Folding B1+B2 must keep B3 as fallthrough (`ConditionalBranchU64LessThan`) so B1 never
        // falls through into entry block B0 or closes a fallthrough cycle.
        let mut entry_backedge = make_chain(
            31,
            vec![
                compare_branch_block(0, 0, 1, false, (3, 1), (1, 2)),
                compare_branch_block(1, 2, 2000, false, (3, 3), (2, 4)),
                compare_branch_block(2, 4, 3000, false, (0, 5), (3, 6)),
                return_block(3, 6, 7),
            ],
        );
        assert_valid_fallthrough_forest(&entry_backedge, "entry_backedge before fold");
        assert!(
            fold(&mut entry_backedge),
            "{target:?}: entry-backedge range check should fold via inverted polarity"
        );
        assert_eq!(entry_backedge.blocks.len(), 3);
        assert!(
            matches!(
                &entry_backedge.blocks[1].terminator,
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } if when_less.block == SelectedBlockId(0) && when_not_less.block == SelectedBlockId(3)
            ),
            "{target:?}: expected B1 to branch to entry B0 and fall through to B3"
        );
        assert_valid_fallthrough_forest(&entry_backedge, "entry_backedge after fold");

        // Case 3 (negative guard): if neither successor can legally serve as B1's fallthrough
        // (`shared` is already claimed by B0, and `other2` is the entry block B0), do not fold.
        let mut blocked = make_chain(
            32,
            vec![
                compare_branch_block(0, 0, 1, true, (1, 1), (3, 2)),
                compare_branch_block(1, 2, 2000, false, (3, 3), (2, 4)),
                compare_branch_block(2, 4, 3000, true, (3, 5), (0, 6)),
                return_block(3, 6, 7),
            ],
        );
        assert!(
            !fold(&mut blocked),
            "{target:?}: fold must be skipped when neither successor can legally be B1's fallthrough"
        );
        assert_eq!(blocked.blocks.len(), 4);
    }
}

#[test]
fn strength_reduce_power_of_two_unsigned_div_and_rem_across_targets() {
    use SelectedInstructionKind as Kind;
    use optimization_core::AcceptedObligationFactIdentity;
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_x86 = target == NativeTarget::linux_x64();
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let reduce = |function: &mut SelectedFunction| {
            super::strength_reduce::strength_reduce_constant_multiplies(
                function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            )
        };

        let build_function = |is_rem: bool, divisor: u64| {
            let mut instructions = vec![
                fixture.full_instruction(
                    0,
                    Kind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(divisor)),
                    },
                    keys.materialize_i64,
                    &[1],
                ),
                // Exercise CopyI64 constant propagation (used by x86-64 fixed-reg copies).
                fixture.full_instruction(1, Kind::CopyI64, keys.copy_i64, &[1, 2]),
            ];
            let mut virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 0)),
                (2, scratch_origin(1, 1)),
                (3, result_origin(3, 2)),
            ]);
            let obligation = ObligationId::new(1).unwrap();
            let accepted_fact = AcceptedObligationFactIdentity::from_bytes([7u8; 32]);
            let (kind, key) = if is_rem {
                (
                    Kind::ExactRemainderU64 {
                        obligation,
                        accepted_fact,
                    },
                    keys.remainder_u64,
                )
            } else {
                (
                    Kind::ExactDivideU64 {
                        obligation,
                        accepted_fact,
                    },
                    keys.divide_u64,
                )
            };
            if is_x86 {
                virtual_registers.push(fixture.u64_register(4, scratch_origin(2, 0)));
                if !is_rem {
                    instructions.push(fixture.full_instruction(
                        2,
                        Kind::MaterializeI64 {
                            value: IntegerValue::Unsigned(0),
                        },
                        keys.materialize_i64,
                        &[4],
                    ));
                }
                instructions.push(fixture.full_instruction(3, kind, key, &[0, 2, 3, 4]));
            } else {
                instructions.push(fixture.full_instruction(3, kind, key, &[0, 2, 3]));
            }
            fixture.function(
                virtual_registers,
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.full_return_scalar(4, 3, 1),
                )],
            )
        };

        if !is_x86 {
            for divisor in [3, 6, 7, 12] {
                let mut predicate = build_function(true, divisor);
                let result = VirtualRegisterId(4);
                predicate
                    .virtual_registers
                    .push(fixture.u64_register(4, scratch_origin(6, 0)));
                predicate.blocks[0].instructions.extend([
                    fixture.full_instruction(5, Kind::CompareI64Zero, keys.compare_i64_zero, &[3]),
                    fixture.full_instruction(
                        6,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[4],
                    ),
                ]);
                // The return still reads the remainder. Replacing its value with
                // the inverse product would silently change the return value.
                let mut shared = predicate.clone();
                assert!(reduce(&mut shared));
                assert!(
                    shared.blocks[0]
                        .instructions
                        .iter()
                        .any(|instruction| instruction.kind == Kind::MultiplyHighU64)
                );
                assert_eq!(
                    shared.blocks[0].instructions.last().unwrap().kind,
                    Kind::MaterializeBooleanEqual
                );

                selected_instructions::terminator_instruction_mut(
                    &mut predicate.blocks[0].terminator,
                )
                .operands[0]
                    .virtual_register = result;
                let mut unequal = predicate.clone();
                unequal
                    .virtual_registers
                    .push(fixture.u64_register(5, scratch_origin(8, 0)));
                unequal.blocks[0].instructions.extend([
                    fixture.full_instruction(7, Kind::CompareI64Zero, keys.compare_i64_zero, &[4]),
                    fixture.full_instruction(
                        8,
                        Kind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[5],
                    ),
                ]);
                selected_instructions::terminator_instruction_mut(
                    &mut unequal.blocks[0].terminator,
                )
                .operands[0]
                    .virtual_register = VirtualRegisterId(5);
                assert!(reduce(&mut unequal));
                let unequal_ops = &unequal.blocks[0].instructions;
                let [.., limit, compare, cset] = unequal_ops.as_slice() else {
                    unreachable!()
                };
                assert_eq!(compare.kind, Kind::CompareI64);
                assert_eq!(
                    compare.operands[0].virtual_register,
                    limit.operands[0].virtual_register
                );
                assert_eq!(cset.kind, Kind::MaterializeBooleanU64LessThan);
                assert_eq!(
                    unequal_ops
                        .iter()
                        .filter(|instruction| {
                            matches!(instruction.kind, Kind::CompareI64 | Kind::CompareI64Zero)
                        })
                        .count(),
                    1
                );
                assert!(reduce(&mut predicate));
                let operations: Vec<_> = predicate.blocks[0]
                    .instructions
                    .iter()
                    .skip(2)
                    .map(|instruction| instruction.kind)
                    .collect();
                let [
                    Kind::MaterializeI64 { .. },
                    Kind::WrappingMultiplyI64,
                    tail @ ..,
                ] = operations.as_slice()
                else {
                    panic!("{operations:?}")
                };
                let tail = if divisor % 2 == 0 {
                    assert_eq!(
                        tail[0],
                        Kind::RotateRightI64Immediate {
                            shift: divisor.trailing_zeros() as u8
                        }
                    );
                    &tail[1..]
                } else {
                    tail
                };
                assert!(
                    matches!(
                        tail,
                        [
                            Kind::MaterializeI64 { .. },
                            Kind::CompareI64,
                            Kind::MaterializeBooleanU64LessOrEqual
                        ]
                    ),
                    "{operations:?}"
                );
            }
        }

        for (is_rem, divisor, expected_last, label) in [
            (
                false,
                1024,
                Kind::ShiftRightU64Immediate { shift: 10 },
                "u64 / 1024",
            ),
            (false, 1, Kind::CopyI64, "u64 / 1"),
            (
                true,
                1024,
                Kind::BitwiseAndI64Mask { width: 10 },
                "u64 % 1024",
            ),
            (
                true,
                1,
                Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                "u64 % 1",
            ),
            (
                true,
                1u64 << 32,
                if is_x86 {
                    Kind::ZeroExtendU32
                } else {
                    Kind::BitwiseAndI64Mask { width: 32 }
                },
                "u64 % 2^32",
            ),
        ] {
            let mut function = build_function(is_rem, divisor);
            assert!(reduce(&mut function), "{target:?}: {label} must reduce");
            assert_eq!(
                function.blocks[0].instructions.last().unwrap().kind,
                expected_last
            );
        }

        let mut rem_2p33 = build_function(true, 1u64 << 33);
        assert!(
            reduce(&mut rem_2p33),
            "{target:?}: u64 % 2^33 must reduce to mask/and without hardware divide"
        );
        assert_eq!(
            rem_2p33.blocks[0].instructions.last().unwrap().kind,
            if is_x86 {
                Kind::BitwiseAndI64
            } else {
                Kind::BitwiseAndI64Mask { width: 33 }
            }
        );
        if is_x86 {
            assert!(rem_2p33.blocks[0].instructions.iter().any(|instruction| {
                instruction.kind
                    == Kind::MaterializeI64 {
                        value: IntegerValue::Unsigned((1u128 << 33) - 1),
                    }
            }));
        }
        selected_instructions::verify_selected_function_invariants(&rem_2p33).unwrap();

        let mut div10 = build_function(false, 10);
        assert!(
            reduce(&mut div10),
            "{target:?}: non-power-of-two u64 / 10 must reduce via MultiplyHighU64"
        );
        assert!(
            div10.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::MultiplyHighU64)),
            "{target:?}: u64 / 10 must emit MultiplyHighU64"
        );
        assert!(
            !div10.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::ExactDivideU64 { .. })),
            "{target:?}: u64 / 10 must remove ExactDivideU64"
        );

        let mut rem10 = build_function(true, 10);
        assert!(
            reduce(&mut rem10),
            "{target:?}: non-power-of-two u64 % 10 must reduce via MultiplyHighU64"
        );
        assert!(
            rem10.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::MultiplyHighU64)),
            "{target:?}: u64 % 10 must emit MultiplyHighU64"
        );
        assert_eq!(
            rem10.blocks[0].instructions.last().unwrap().kind,
            Kind::WrappingSubtractI64,
            "{target:?}: u64 % 10 must end with WrappingSubtractI64"
        );

        let mut div7 = build_function(false, 7);
        assert!(
            reduce(&mut div7),
            "{target:?}: add-indicator u64 / 7 must reduce via MultiplyHighU64"
        );
        assert!(
            div7.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::WrappingAddI64)),
            "{target:?}: add-indicator u64 / 7 must emit WrappingAddI64"
        );

        let mut div0 = build_function(false, 0);
        assert!(
            !reduce(&mut div0),
            "{target:?}: u64 / 0 must stay untouched"
        );

        let build_signed = |is_rem: bool, divisor: i64| {
            let mut function = build_function(is_rem, divisor as u64);
            let last = function.blocks[0].instructions.last_mut().unwrap();
            let (obligation, accepted_fact) = if let Kind::ExactDivideU64 {
                obligation,
                accepted_fact,
            }
            | Kind::ExactRemainderU64 {
                obligation,
                accepted_fact,
            } = last.kind
            {
                (obligation, accepted_fact)
            } else {
                unreachable!()
            };
            last.kind = if is_rem {
                Kind::ExactRemainderI64 {
                    obligation,
                    accepted_fact,
                }
            } else {
                Kind::ExactDivideI64 {
                    obligation,
                    accepted_fact,
                }
            };
            function
        };

        let mut sdiv8 = build_signed(false, 8);
        assert!(
            reduce(&mut sdiv8),
            "{target:?}: signed i64 / 8 must reduce to shift-bias"
        );
        assert_eq!(
            sdiv8.blocks[0].instructions.last().unwrap().kind,
            Kind::ShiftRightI64Immediate { shift: 3 }
        );

        let mut sdiv10 = build_signed(false, 10);
        assert!(
            reduce(&mut sdiv10),
            "{target:?}: signed i64 / 10 must reduce via MultiplyHighI64"
        );
        assert!(
            sdiv10.blocks[0]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Kind::MultiplyHighI64)),
            "{target:?}: signed i64 / 10 must emit MultiplyHighI64"
        );

        let mut srem10 = build_signed(true, 10);
        assert!(
            reduce(&mut srem10),
            "{target:?}: signed i64 % 10 must reduce via MultiplyHighI64"
        );
        assert_eq!(
            srem10.blocks[0].instructions.last().unwrap().kind,
            Kind::WrappingSubtractI64
        );

        // Multi-instruction div/rem expansion must settle work once (only on the
        // final instruction) so AArch64 shifted-ALU fusion never produces
        // duplicate WorkSettlement sites (`WorkProvenanceMismatch`).
        let work_operation = semantic_vocabulary::OperationId::new(16).unwrap();
        let attach_work = |function: &mut SelectedFunction| {
            let last = function.blocks[0].instructions.last_mut().unwrap();
            last.provenance = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![work_operation],
                    work: vec![operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(
                            work_operation,
                        ),
                        units: 1,
                    }],
                    ..Default::default()
                },
            );
        };
        for mut function in [build_signed(true, 1024), build_function(true, 10)] {
            attach_work(&mut function);
            assert!(reduce(&mut function));
            super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            );
            let total_work: usize = function.blocks[0]
                .instructions
                .iter()
                .map(|instruction| instruction.provenance.work.len())
                .sum();
            assert_eq!(
                total_work, 1,
                "{target:?}: div/rem expansion must keep exactly one work settlement"
            );
            assert!(
                function.blocks[0]
                    .instructions
                    .iter()
                    .all(|instruction| instruction.provenance.work_settles_only_claimed_sites()),
                "{target:?}: every expanded/fused instruction must satisfy work_settles_only_claimed_sites"
            );
        }
    }
}

#[test]
fn fuse_shifted_alu_and_adds_across_targets() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let fuse = |function: &mut SelectedFunction| {
            super::strength_reduce::fuse_shifted_alu_and_adds(
                function,
                &fixture.environment,
                keys,
                fixture.gpr_class,
            )
        };
        let build_pair = |shift_kind: Kind,
                          alu_kind: Kind,
                          alu_key: register_model::RegisterConstraintKey,
                          shift_on_lhs: bool,
                          extra_use: bool| {
            let (left, right) = if shift_on_lhs { (2, 1) } else { (1, 2) };
            let mut instructions = vec![
                fixture.full_instruction(0, shift_kind, keys.extend_integer_word, &[0, 2]),
                fixture.full_instruction(1, alu_kind, alu_key, &[left, right, 3]),
            ];
            if extra_use {
                instructions.push(fixture.full_instruction(
                    2,
                    Kind::WrappingAddI64,
                    keys.add_i64,
                    &[3, 2, 3],
                ));
            }
            let virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(0, 1)),
                (3, result_origin(1, 3)),
            ]);
            fixture.function(
                virtual_registers,
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.full_return_scalar(4, 3, 1),
                )],
            )
        };

        // lsl #3 + add -> AddShiftedLeftI64(3) on both targets.
        let mut add3 = build_pair(
            Kind::ShiftLeftI64Immediate { shift: 3 },
            Kind::WrappingAddI64,
            keys.add_i64,
            false,
            false,
        );
        assert!(fuse(&mut add3));
        assert_eq!(add3.blocks[0].instructions.len(), 1);
        assert_eq!(
            add3.blocks[0].instructions[0].kind,
            Kind::AddShiftedLeftI64 { shift: 3 }
        );

        for (producer, direction) in [
            (
                Kind::ShiftRightU64Immediate { shift: 63 },
                ShiftDirection::RightUnsigned,
            ),
            (
                Kind::ShiftRightI64Immediate { shift: 63 },
                ShiftDirection::RightSigned,
            ),
        ] {
            for shifted_lhs in [false, true] {
                let mut pair = build_pair(
                    producer,
                    Kind::WrappingAddI64,
                    keys.add_i64,
                    shifted_lhs,
                    false,
                );
                assert_eq!(fuse(&mut pair), is_aarch64);
                if is_aarch64 {
                    assert_eq!(pair.blocks[0].instructions.len(), 1);
                    assert_eq!(
                        pair.blocks[0].instructions[0].kind,
                        Kind::ShiftedAluI64 {
                            op: ShiftedAluOp::Add,
                            shift_kind: direction,
                            shift: 63
                        }
                    );
                }
            }
        }

        // lsl #4 + ExactAddI64 -> AddShiftedLeftI64(4) on AArch64 only (exceeds x86-64 lea scale 8).
        let exact_add = Kind::ExactAddI64 {
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([9u8; 32]),
        };
        for (shift_kind, alu_kind, expected_aarch64) in [
            (
                Kind::ShiftLeftI64Immediate { shift: 4 },
                exact_add,
                Kind::AddShiftedLeftI64 { shift: 4 },
            ),
            (
                Kind::ShiftLeftI64Immediate { shift: 8 },
                Kind::BitwiseOrI64,
                Kind::ShiftedAluI64 {
                    op: ShiftedAluOp::BitwiseOr,
                    shift_kind: ShiftDirection::Left,
                    shift: 8,
                },
            ),
        ] {
            let mut pair = build_pair(shift_kind, alu_kind, keys.add_i64, true, false);
            assert_eq!(fuse(&mut pair), is_aarch64);
            if is_aarch64 {
                assert_eq!(pair.blocks[0].instructions.len(), 1);
                assert_eq!(pair.blocks[0].instructions[0].kind, expected_aarch64);
            }
        }

        // Non-commutative subtract: RHS lsr #7 fuses on AArch64, LHS must not fuse.
        let mut sub_rhs = build_pair(
            Kind::ShiftRightU64Immediate { shift: 7 },
            Kind::WrappingSubtractI64,
            keys.add_i64,
            false,
            false,
        );
        assert_eq!(fuse(&mut sub_rhs), is_aarch64);
        let mut sub_lhs = build_pair(
            Kind::ShiftRightU64Immediate { shift: 7 },
            Kind::WrappingSubtractI64,
            keys.add_i64,
            true,
            false,
        );
        assert!(
            !fuse(&mut sub_lhs),
            "{target:?}: non-commutative subtract must not fuse LHS shift"
        );

        for (shift, shifted_lhs, multi_use) in [
            (0, false, false),
            (31, false, false),
            (32, false, false),
            (63, false, false),
            (64, false, false),
            (7, true, false),
            (7, false, true),
        ] {
            let mut pair = build_pair(
                Kind::ShiftRightI64Immediate { shift },
                Kind::WrappingAddI64,
                keys.add_i64,
                shifted_lhs,
                multi_use,
            );
            let inputs = if shifted_lhs { [2, 1] } else { [1, 2] };
            let compare = fixture.full_instruction(1, Kind::CompareI64, keys.compare_i64, &inputs);
            let flags = compare.implicit_defs;
            pair.blocks[0].instructions[1] = compare;
            let fused = fuse(&mut pair);
            assert_eq!(
                fused,
                is_aarch64 && shift < 64 && !shifted_lhs && !multi_use
            );
            if fused {
                let [compare_instruction] = pair.blocks[0].instructions.as_slice() else {
                    panic!("expected only a compare")
                };
                assert_eq!(
                    compare_instruction.kind,
                    Kind::CompareShiftedI64 {
                        shift_kind: ShiftDirection::RightSigned,
                        shift
                    }
                );
                assert_eq!(
                    compare_instruction.operands[0].virtual_register,
                    VirtualRegisterId(1)
                );
                assert_eq!(
                    compare_instruction.operands[1].virtual_register,
                    VirtualRegisterId(0)
                );
                assert_eq!(compare_instruction.implicit_defs, flags);
            }
        }

        if is_aarch64 {
            for (reader, expect_tst) in [
                (Kind::MaterializeBooleanEqual, true),
                (Kind::MaterializeBooleanU64LessThan, false),
            ] {
                let mut pair = build_pair(
                    Kind::ShiftLeftI64Immediate { shift: 31 },
                    Kind::BitwiseAndI64,
                    keys.add_i64,
                    false,
                    false,
                );
                let block = &mut pair.blocks[0];
                block.instructions.extend([
                    fixture.full_instruction(2, Kind::CompareI64Zero, keys.compare_i64_zero, &[3]),
                    fixture.full_instruction(3, reader, keys.materialize_boolean, &[1]),
                ]);
                if let SelectedTerminator::Return { instruction, .. } = &mut block.terminator {
                    instruction.operands[0].virtual_register = VirtualRegisterId(1);
                }
                for immediate in [
                    IntegerValue::Signed(0),
                    IntegerValue::Unsigned(0),
                    IntegerValue::Unsigned(1),
                ] {
                    let mut modified = pair.clone();
                    modified.blocks[0].instructions[2] = fixture.full_instruction(
                        2,
                        Kind::CompareI64Immediate { immediate },
                        keys.compare_i64_immediate,
                        &[3],
                    );
                    fuse(&mut modified);
                    assert_eq!(
                        modified.blocks[0]
                            .instructions
                            .iter()
                            .any(|instruction| matches!(
                                instruction.kind,
                                Kind::TestShiftedI64 { .. }
                            )),
                        expect_tst && immediate != IntegerValue::Unsigned(1)
                    );
                }
                let mut cross_block = pair.clone();
                let predecessor = &mut cross_block.blocks[0];
                let reader_instruction = predecessor.instructions.pop().unwrap();
                let return_terminator =
                    std::mem::replace(&mut predecessor.terminator, fixture.jump(5, 1, 2, 2));
                cross_block.blocks.push(block_from_raw_ids(
                    1,
                    2,
                    vec![reader_instruction],
                    return_terminator,
                ));
                assert!(fuse(&mut cross_block));
                assert_eq!(
                    cross_block.blocks[0]
                        .instructions
                        .iter()
                        .any(|instruction| matches!(instruction.kind, Kind::TestShiftedI64 { .. })),
                    expect_tst
                );
                assert!(fuse(&mut pair));
                let instructions = &pair.blocks[0].instructions;
                assert_eq!(
                    instructions.iter().any(|instruction| {
                        instruction.kind
                            == Kind::TestShiftedI64 {
                                shift_kind: ShiftDirection::Left,
                                shift: 31,
                            }
                    }),
                    expect_tst
                );
                assert_eq!(instructions.len(), if expect_tst { 2 } else { 3 });
            }

            let extend = |id, kind, from, to| {
                fixture.full_instruction(id, kind, keys.extend_integer_word, &[from, to])
            };
            for (producer, direction, normalize) in [
                (
                    Kind::ShiftLeftI64Immediate { shift: 31 },
                    ShiftDirection::Left,
                    Kind::ZeroExtendU32,
                ),
                (
                    Kind::ShiftRightU64Immediate { shift: 31 },
                    ShiftDirection::RightUnsigned,
                    Kind::ZeroExtendU32,
                ),
                (
                    Kind::ShiftRightI64Immediate { shift: 31 },
                    ShiftDirection::RightSigned,
                    Kind::SignExtendI32,
                ),
            ] {
                for (alu, operation) in [
                    (Kind::WrappingAddI64, ShiftedAluOp::Add),
                    (Kind::WrappingSubtractI64, ShiftedAluOp::Subtract),
                    (Kind::BitwiseAndI64, ShiftedAluOp::BitwiseAnd),
                    (Kind::BitwiseOrI64, ShiftedAluOp::BitwiseOr),
                    (Kind::BitwiseXorI64, ShiftedAluOp::BitwiseXor),
                ] {
                    let mut pair = build_pair(producer, alu, keys.add_i64, false, false);
                    for id in 4..=8 {
                        Arc::make_mut(&mut pair.contracts)
                            .virtual_registers
                            .push(fixture.u64_register(id, scratch_origin(id, 1)));
                    }
                    let block = &mut pair.blocks[0];
                    block.instructions = vec![
                        extend(10, normalize, 1, 4),
                        extend(11, normalize, 0, 5),
                        extend(12, producer, 5, 2),
                        extend(13, normalize, 2, 6),
                        fixture.full_instruction(14, alu, keys.add_i64, &[4, 6, 3]),
                        extend(15, Kind::ZeroExtendU32, 3, 7),
                    ];
                    if let SelectedTerminator::Return { instruction, .. } = &mut block.terminator {
                        instruction.operands[0].virtual_register = VirtualRegisterId(7);
                    }
                    if operation == ShiftedAluOp::Subtract {
                        for negative in 0..3 {
                            let mut checked = pair.clone();
                            let entry = &mut checked.blocks[0];
                            match negative {
                                0 => entry
                                    .instructions
                                    .insert(5, extend(18, Kind::CopyI64, 6, 8)),
                                1 => {
                                    entry.instructions[4].operands[0].virtual_register =
                                        VirtualRegisterId(6);
                                    entry.instructions[4].operands[1].virtual_register =
                                        VirtualRegisterId(4);
                                }
                                _ if direction != ShiftDirection::Left => {
                                    entry.instructions[1].kind = Kind::CopyI64
                                }
                                _ => continue,
                            }
                            fuse(&mut checked);
                            assert!(!checked.blocks[0].instructions.iter().any(
                                |instruction| matches!(
                                    instruction.kind,
                                    Kind::ShiftedAluI32 { .. }
                                )
                            ));
                        }
                    }
                    let mut compare_case = pair.clone();
                    let mut test_case = pair.clone();
                    assert!(fuse(&mut pair));
                    let instructions = &pair.blocks[0].instructions;
                    assert_eq!(instructions.len(), 3);
                    assert_eq!(
                        instructions[2].kind,
                        Kind::ShiftedAluI32 {
                            op: operation,
                            shift_kind: direction,
                            shift: 31
                        }
                    );
                    assert_eq!(
                        instructions[2]
                            .operands
                            .iter()
                            .map(|operand| operand.virtual_register.0)
                            .collect::<Vec<_>>(),
                        [4, 5, 7]
                    );
                    if operation == ShiftedAluOp::BitwiseAnd {
                        let entry = &mut test_case.blocks[0];
                        entry.instructions.extend([
                            fixture.full_instruction(
                                16,
                                Kind::CompareI64Zero,
                                keys.compare_i64_zero,
                                &[7],
                            ),
                            fixture.full_instruction(
                                17,
                                Kind::MaterializeBooleanEqual,
                                keys.materialize_boolean,
                                &[8],
                            ),
                        ]);
                        if let SelectedTerminator::Return { instruction, .. } =
                            &mut entry.terminator
                        {
                            instruction.operands[0].virtual_register = VirtualRegisterId(8);
                        }
                        assert!(fuse(&mut test_case));
                        assert_eq!(
                            test_case.blocks[0].instructions[2].kind,
                            Kind::TestShiftedI32 {
                                shift_kind: direction,
                                shift: 31
                            }
                        );
                    }
                    if operation == ShiftedAluOp::Subtract {
                        let entry = &mut compare_case.blocks[0];
                        entry.instructions.truncate(4);
                        entry.instructions.extend([
                            fixture.full_instruction(
                                14,
                                Kind::CompareI64,
                                keys.compare_i64,
                                &[4, 6],
                            ),
                            fixture.full_instruction(
                                15,
                                Kind::MaterializeBooleanEqual,
                                keys.materialize_boolean,
                                &[7],
                            ),
                        ]);
                        for (replacement, reader, expected_fused) in [
                            (producer, Kind::MaterializeBooleanEqual, true),
                            (
                                Kind::ShiftLeftI64Immediate { shift: 32 },
                                Kind::MaterializeBooleanEqual,
                                false,
                            ),
                            (
                                producer,
                                Kind::MaterializeBooleanI64LessThan,
                                normalize == Kind::SignExtendI32,
                            ),
                        ] {
                            let mut checked = compare_case.clone();
                            checked.blocks[0].instructions[2].kind = replacement;
                            checked.blocks[0].instructions[5].kind = reader;
                            fuse(&mut checked);
                            assert_eq!(
                                checked.blocks[0]
                                    .instructions
                                    .iter()
                                    .any(|instruction| matches!(
                                        instruction.kind,
                                        Kind::CompareShiftedI32 { .. }
                                    )),
                                expected_fused
                            );
                        }
                    }
                }
            }
        }

        // Multi-use shift stays unfused.
        let mut multi_use = build_pair(
            Kind::ShiftLeftI64Immediate { shift: 3 },
            Kind::WrappingAddI64,
            keys.add_i64,
            false,
            true,
        );
        assert!(
            !fuse(&mut multi_use),
            "{target:?}: multi-use shift must not fuse"
        );

        // ShiftRightU64Immediate + BitwiseAndI64Mask / ZeroExtendU8 -> ExtractBitsU64 on AArch64 only.
        let build_extract = |shift_kind: Kind, mask_kind: Kind, extra_use: bool| {
            let mut instructions = vec![
                fixture.full_instruction(0, shift_kind, keys.extend_integer_word, &[0, 2]),
                fixture.full_instruction(1, mask_kind, keys.extend_integer_word, &[2, 3]),
            ];
            if extra_use {
                instructions.push(fixture.full_instruction(
                    2,
                    Kind::WrappingAddI64,
                    keys.add_i64,
                    &[3, 2, 3],
                ));
            }
            let virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(0, 1)),
                (3, result_origin(1, 3)),
            ]);
            fixture.function(
                virtual_registers,
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    fixture.full_return_scalar(4, 3, 1),
                )],
            )
        };

        for (shift_kind, mask_kind, expected_extract) in [
            (
                Kind::ShiftRightU64Immediate { shift: 10 },
                Kind::BitwiseAndI64Mask { width: 10 },
                Kind::ExtractBitsU64 {
                    shift: 10,
                    width: 10,
                },
            ),
            (
                Kind::ShiftRightU64Immediate { shift: 8 },
                Kind::ZeroExtendU8,
                Kind::ExtractBitsU64 { shift: 8, width: 8 },
            ),
        ] {
            let mut function = build_extract(shift_kind, mask_kind, false);
            assert_eq!(fuse(&mut function), is_aarch64);
            if is_aarch64 {
                assert_eq!(function.blocks[0].instructions.len(), 1);
                assert_eq!(function.blocks[0].instructions[0].kind, expected_extract);
            }
        }

        // Negative: shift + width > 64 or multi-use shift must not fuse.
        for (shift_kind, mask_kind, extra_use) in [
            (
                Kind::ShiftRightU64Immediate { shift: 60 },
                Kind::ZeroExtendU8,
                false,
            ),
            (
                Kind::ShiftRightU64Immediate { shift: 2 },
                Kind::BitwiseAndI64Mask { width: 2 },
                true,
            ),
        ] {
            let mut function = build_extract(shift_kind, mask_kind, extra_use);
            assert!(!fuse(&mut function));
        }

        for (shift, width, extra_use, legal_field) in [
            (12, 8, false, true),
            (48, 16, false, true),
            (63, 1, false, true),
            (49, 16, false, false),
            (12, 8, true, false),
        ] {
            let mut function = build_extract(
                Kind::ShiftRightI64Immediate { shift },
                Kind::BitwiseAndI64Mask { width },
                extra_use,
            );
            let changed = fuse(&mut function);
            assert_eq!(changed, is_aarch64 && legal_field);
            if changed {
                let instructions = &function.blocks[0].instructions;
                assert_eq!(instructions.len(), 1);
                assert_eq!(instructions[0].kind, Kind::ExtractBitsU64 { shift, width });
                assert_eq!(
                    instructions[0].operands[0].virtual_register,
                    VirtualRegisterId(0)
                );
                assert_eq!(
                    instructions[0].operands[1].virtual_register,
                    VirtualRegisterId(3)
                );
            }
        }
    }
}

#[test]
fn logical_immediates_fold_across_aarch64_and_x86_64() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let run_case = |operation: Kind, mask: u64| -> Kind {
            let virtual_registers = fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 0)),
                (2, result_origin(1, 2)),
            ]);
            let mut function = fixture.function(
                virtual_registers,
                vec![block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.full_instruction(
                            0,
                            Kind::MaterializeI64 {
                                value: IntegerValue::Unsigned(u128::from(mask)),
                            },
                            keys.materialize_i64,
                            &[1],
                        ),
                        fixture.full_instruction(1, operation, keys.subtract_i64, &[0, 1, 2]),
                    ],
                    fixture.full_return_scalar(2, 2, 1),
                )],
            );
            super::cleanup::fold_scalar_immediates(
                &mut function,
                &fixture.environment,
                keys,
                |_| false,
            );
            function.blocks[0].instructions.last().unwrap().kind
        };

        // 0x3c and 1 are valid logical immediates on both AArch64 and x86-64.
        assert_eq!(
            run_case(Kind::BitwiseOrI64, 1),
            Kind::BitwiseOrI64Immediate { mask: 1 }
        );
        assert_eq!(
            run_case(Kind::BitwiseXorI64, 0x3c),
            Kind::BitwiseXorI64Immediate { mask: 0x3c }
        );
        assert_eq!(
            run_case(Kind::BitwiseAndI64, 0x3c),
            Kind::BitwiseAndI64Immediate { mask: 0x3c }
        );

        // 0x8000_0000_0000_0000 fits AArch64 bitmask immediates, not x86-64 sign-extended i32.
        assert_eq!(
            run_case(Kind::BitwiseXorI64, 0x8000_0000_0000_0000),
            if is_aarch64 {
                Kind::BitwiseXorI64Immediate {
                    mask: 0x8000_0000_0000_0000,
                }
            } else {
                Kind::BitwiseXorI64
            }
        );

        // 0xa5 fits x86-64 imm8, not AArch64 bitmask immediates.
        assert_eq!(
            run_case(Kind::BitwiseXorI64, 0xa5),
            if is_aarch64 {
                Kind::BitwiseXorI64
            } else {
                Kind::BitwiseXorI64Immediate { mask: 0xa5 }
            }
        );
    }
}

#[test]
fn fold_packed_128_indexed_across_targets() {
    use SelectedInstructionKind as Kind;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let load128_key = keys.packed_load_128.expect("packed_load_128");
        let store128_key = keys.packed_store_128.expect("packed_store_128");

        let make_function = |instructions: Vec<SelectedInstruction>, gpr_count: u32| {
            let mut virtual_registers: Vec<VirtualRegister> = (0..gpr_count)
                .map(|id| fixture.u64_register(id, entry_origin(id as usize, u64::from(id) + 1)))
                .collect();
            virtual_registers.push(fixture.vector_register(10, scratch_origin(2, 1)));
            fixture.function(
                virtual_registers,
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    return_terminator(
                        fixture.full_instruction(99, Kind::ReturnUnit, keys.return_unit, &[]),
                        1,
                    ),
                )],
            )
        };

        // 1. Shift-by-4 + CopyI64 alias -> AArch64 folds scale=16; x86-64 falls back to scale=1.
        let mut function = if is_aarch64 {
            make_function(
                vec![
                    fixture.full_instruction(
                        0,
                        Kind::AddShiftedLeftI64 { shift: 4 },
                        keys.add_i64,
                        &[0, 1, 2],
                    ),
                    fixture.full_instruction(1, Kind::CopyI64, keys.copy_i64, &[2, 3]),
                    fixture.full_instruction(
                        2,
                        Kind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        &[3, 10],
                    ),
                    fixture.full_instruction(
                        3,
                        Kind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        &[2, 10],
                    ),
                ],
                4,
            )
        } else {
            make_function(
                vec![
                    fixture.full_instruction(
                        0,
                        Kind::ShiftLeftI64Immediate { shift: 4 },
                        keys.extend_integer_word,
                        &[1, 2],
                    ),
                    fixture.full_instruction(1, Kind::WrappingAddI64, keys.add_i64, &[0, 2, 3]),
                    fixture.full_instruction(
                        2,
                        Kind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        &[3, 10],
                    ),
                    fixture.full_instruction(
                        3,
                        Kind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        &[3, 10],
                    ),
                ],
                4,
            )
        };
        assert!(super::address_mode_fold::fold_load_store_addressing_modes(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class,
            |_| false,
        ));
        let expected_scale = if is_aarch64 { 16 } else { 1 };
        let load_instruction = &function.blocks[0].instructions[2];
        let store_instruction = &function.blocks[0].instructions[3];
        assert_eq!(
            load_instruction.kind,
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: expected_scale,
            }
        );
        assert_eq!(
            load_instruction.operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(
            load_instruction.operands[2].access,
            RegisterOperandAccess::Def
        );
        assert_eq!(
            store_instruction.kind,
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: expected_scale,
            }
        );

        // 2. Non-zero byte_offset + scale=8: x86-64 folds [base + idx*8 + 16]; AArch64 rejects.
        let mut displaced = make_function(
            vec![
                fixture.full_instruction(
                    0,
                    Kind::ShiftLeftI64Immediate { shift: 3 },
                    keys.extend_integer_word,
                    &[1, 2],
                ),
                fixture.full_instruction(1, Kind::WrappingAddI64, keys.add_i64, &[0, 2, 3]),
                fixture.full_instruction(
                    2,
                    Kind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    &[3, 10],
                ),
            ],
            4,
        );
        super::address_mode_fold::fold_load_store_addressing_modes(
            &mut displaced,
            &fixture.environment,
            keys,
            fixture.gpr_class,
            |_| false,
        );
        let displaced_load = &displaced.blocks[0].instructions[2];
        assert_eq!(
            displaced_load.kind,
            if is_aarch64 {
                Kind::PackedLoad128 { byte_offset: 16 }
            } else {
                Kind::PackedLoad128Indexed {
                    byte_offset: 16,
                    scale: 8,
                }
            }
        );
    }
}

#[test]
fn pairs_aarch64_adjacent_loads_and_stores_and_respects_hazards_and_target() {
    use SelectedInstructionKind as Kind;

    // Positive AArch64 case:
    // - Descending Load64(base, 16) + Load64(base, 8) -> Load64Pair(base, 8) with [base, dst_8, dst_16]
    // - Store64(out, 8, v1) + pure WrappingSubtractI64(v2 = dst_16 - dst_8) + Store64(out, 16, v2)
    //   -> WrappingSubtractI64 followed by Store64Pair(out, 8) with [out, v1, v2]
    // - Interleaved 32-byte copy from external `src` into non-escaping `Local` slot `local_slot`:
    //   PackedLoad128(src, 0); PackedStore128(local_ptr, 0); PackedLoad128(src, 16); PackedStore128(local_ptr, 16)
    //   -> PackedLoad128Pair(src, 0) + PackedStore128Pair(local_ptr, 0)
    // Negative cases:
    // - Intervening aliasing external Store blocks Load64 pairing
    // - Non-AArch64 target (linux_x64) is a complete no-op
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let keys = &fixture.keys;
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let frame_key = keys.frame_address.unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let store128_key = keys.packed_store_128.unwrap();

        let local_slot = structural_slot(1, 1);
        let local_frame = FrameStorageSlotId::Local(local_slot);
        let virtual_registers = vec![
            fixture.u64_register(0, entry_origin(0, 1)), // 0: base_in
            fixture.u64_register(1, entry_origin(1, 2)), // 1: out_ext
            fixture.u64_register(2, entry_origin(2, 3)), // 2: src_vec
            fixture.u64_register(3, entry_origin(3, 4)), // 3: alias_ptr
            fixture.u64_register(4, scratch_origin(0, 1)), // 4: dst_16
            fixture.u64_register(5, scratch_origin(1, 1)), // 5: dst_8
            fixture.u64_register(6, scratch_origin(3, 2)), // 6: diff = dst_16 - dst_8
            fixture.u64_register(7, scratch_origin(5, 0)), // 7: local_slot_ptr
            fixture.vector_register(8, scratch_origin(6, 1)), // 8: q0
            fixture.vector_register(9, scratch_origin(8, 1)), // 9: q1
            fixture.u64_register(10, scratch_origin(10, 1)), // 10: blocked_a
            fixture.u64_register(11, scratch_origin(12, 1)), // 11: blocked_b
        ];
        let mut function = fixture.function_with_slots(
            vec![local_storage_slot(local_slot, 32, 16)],
            Vec::new(),
            virtual_registers,
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    // Descending Load64 pair on base_in
                    fixture.full_instruction(
                        0,
                        Kind::Load64 { byte_offset: 16 },
                        load64_key,
                        &[0, 4],
                    ),
                    fixture.full_instruction(
                        1,
                        Kind::Load64 { byte_offset: 8 },
                        load64_key,
                        &[0, 5],
                    ),
                    // Pure-ALU-separated Store64 pair on out_ext
                    fixture.full_instruction(
                        2,
                        Kind::Store {
                            byte_offset: 8,
                            byte_size: 8,
                        },
                        store_key,
                        &[1, 5],
                    ),
                    fixture.full_instruction(
                        3,
                        Kind::WrappingSubtractI64,
                        keys.subtract_i64,
                        &[4, 5, 6],
                    ),
                    fixture.full_instruction(
                        4,
                        Kind::Store {
                            byte_offset: 16,
                            byte_size: 8,
                        },
                        store_key,
                        &[1, 6],
                    ),
                    // Disjoint 32-byte copy: src_vec -> non-escaping Local slot
                    fixture.full_instruction(
                        5,
                        Kind::FrameAddress {
                            slot: local_frame,
                            byte_offset: 0,
                        },
                        frame_key,
                        &[7],
                    ),
                    fixture.full_instruction(
                        6,
                        Kind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        &[2, 8],
                    ),
                    fixture.full_instruction(
                        7,
                        Kind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        &[7, 8],
                    ),
                    fixture.full_instruction(
                        8,
                        Kind::PackedLoad128 { byte_offset: 16 },
                        load128_key,
                        &[2, 9],
                    ),
                    fixture.full_instruction(
                        9,
                        Kind::PackedStore128 { byte_offset: 16 },
                        store128_key,
                        &[7, 9],
                    ),
                    // Negative: aliasing external store between two Load64s must block pairing
                    fixture.full_instruction(
                        10,
                        Kind::Load64 { byte_offset: 24 },
                        load64_key,
                        &[0, 10],
                    ),
                    fixture.full_instruction(
                        11,
                        Kind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        store_key,
                        &[3, 10],
                    ),
                    fixture.full_instruction(
                        12,
                        Kind::Load64 { byte_offset: 32 },
                        load64_key,
                        &[0, 11],
                    ),
                ],
                return_terminator(
                    fixture.full_instruction(13, Kind::ReturnUnit, keys.return_unit, &[]),
                    1,
                ),
            )],
        );

        let changed = super::pair_memory::pair_aarch64_loads_and_stores(
            &mut function,
            &fixture.environment,
            keys,
        );
        if target.architecture == target::Architecture::Aarch64 {
            assert!(changed);
            let instructions = &function.blocks[0].instructions;
            let regs_of = |index: usize| -> Vec<u32> {
                instructions[index]
                    .operands
                    .iter()
                    .map(|operand| operand.virtual_register.0)
                    .collect()
            };
            // 1. Descending Load64(16) + Load64(8) -> Load64Pair(8) with [base_in, dst_8(5), dst_16(4)]
            assert_eq!(instructions[0].kind, Kind::Load64Pair { byte_offset: 8 });
            assert_eq!(regs_of(0), [0, 5, 4]);
            // 2. Pure sub stays before Store64Pair(out_ext, 8) with [out_ext, dst_8(5), diff(6)]
            assert_eq!(instructions[1].kind, Kind::WrappingSubtractI64);
            assert_eq!(instructions[2].kind, Kind::Store64Pair { byte_offset: 8 });
            assert_eq!(regs_of(2), [1, 5, 6]);
            // 3. Disjoint 32-byte copy collapsed to FrameAddress + PackedLoad128Pair + PackedStore128Pair
            assert!(matches!(instructions[3].kind, Kind::FrameAddress { .. }));
            assert_eq!(
                instructions[4].kind,
                Kind::PackedLoad128Pair { byte_offset: 0 }
            );
            assert_eq!(
                instructions[5].kind,
                Kind::PackedStore128Pair {
                    byte_offset: 0,
                    streaming: false
                }
            );
            // 4. Aliasing external store prevented pairing of Load64(24) and Load64(32)
            assert_eq!(instructions[6].kind, Kind::Load64 { byte_offset: 24 });
            assert_eq!(
                instructions[7].kind,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8
                }
            );
            assert_eq!(instructions[8].kind, Kind::Load64 { byte_offset: 32 });
            // All surviving virtual register origins remain valid after compaction.
            prune_dead_metadata(&mut function);
            renumber_function(&mut function);
            selected_instructions::invariants::verify_selected_function_invariants(&function)
                .expect("paired function must satisfy all selected-function invariants");
        } else {
            assert!(!changed);
        }
    }
}

#[test]
fn aarch64_pairs_consecutive_128bit_loads_stores_and_frame_transfers_with_hazard_guards() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let load_key = keys.packed_load_128.unwrap();
    let store_key = keys.packed_store_128.unwrap();
    let frame_load_key = keys.packed_load_128_frame.unwrap();
    let frame_store_key = keys.packed_store_128_frame.unwrap();
    let slot = FrameStorageSlotId::Local(structural_slot(1, 1));

    // Positive:
    // 0, 1: reverse consecutive loads [base, #32] -> v1, [base, #16] -> v2 => ldp v2, v1, [base, #16]
    // 2, 3: consecutive same-source stores [base, #0] <- v1, [base, #16] <- v1 => stp v1, v1, [base, #0]
    // 4, 5: consecutive frame stores [slot, #0] <- v1, [slot, #16] <- v2 => frame stp v1, v2, [slot, #0]
    // 6, 7: non-consecutive loads [base, #64] -> v3, [base, #96] -> v4 => NOT paired
    // 8, 9: consecutive frame loads [slot, #0] -> v3, [slot, #16] -> v4 => frame ldp v3, v4, [slot, #0]
    let virtual_registers = vec![
        fixture.u64_register(0, entry_origin(0, 1)),
        fixture.vector_register(1, entry_origin(1, 2)),
        fixture.vector_register(2, entry_origin(2, 3)),
        fixture.vector_register(3, entry_origin(3, 4)),
        fixture.vector_register(4, entry_origin(4, 5)),
        fixture.u64_register(5, entry_origin(5, 6)),
        fixture.u64_register(6, entry_origin(6, 7)),
    ];
    let mut function = fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                fixture.full_instruction(
                    0,
                    Kind::PackedLoad128 { byte_offset: 32 },
                    load_key,
                    &[0, 1],
                ),
                fixture.full_instruction(
                    1,
                    Kind::PackedLoad128 { byte_offset: 16 },
                    load_key,
                    &[0, 2],
                ),
                fixture.full_instruction(
                    2,
                    Kind::PackedStore128 { byte_offset: 0 },
                    store_key,
                    &[0, 1],
                ),
                fixture.full_instruction(
                    3,
                    Kind::PackedStore128 { byte_offset: 16 },
                    store_key,
                    &[0, 1],
                ),
                fixture.full_instruction(
                    4,
                    Kind::PackedStore128Frame {
                        slot,
                        byte_offset: 0,
                    },
                    frame_store_key,
                    &[1, 5],
                ),
                fixture.full_instruction(
                    5,
                    Kind::PackedStore128Frame {
                        slot,
                        byte_offset: 16,
                    },
                    frame_store_key,
                    &[2, 6],
                ),
                fixture.full_instruction(
                    6,
                    Kind::PackedLoad128 { byte_offset: 64 },
                    load_key,
                    &[0, 3],
                ),
                fixture.full_instruction(
                    7,
                    Kind::PackedLoad128 { byte_offset: 96 },
                    load_key,
                    &[0, 4],
                ),
                fixture.full_instruction(
                    8,
                    Kind::PackedLoad128Frame {
                        slot,
                        byte_offset: 0,
                    },
                    frame_load_key,
                    &[3, 5],
                ),
                fixture.full_instruction(
                    9,
                    Kind::PackedLoad128Frame {
                        slot,
                        byte_offset: 16,
                    },
                    frame_load_key,
                    &[4, 6],
                ),
            ],
            return_terminator(
                fixture.full_instruction(10, Kind::ReturnUnit, keys.return_unit, &[]),
                1,
            ),
        )],
    );

    super::pair_memory::pair_aarch64_loads_and_stores(&mut function, &fixture.environment, keys);
    let mem_remap = super::cleanup::pair_aarch64_packed_128_frame_transfers(
        &mut function,
        &fixture.environment,
        keys,
    );
    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::PackedLoad128Pair { byte_offset: 16 },
            Kind::PackedStore128Pair {
                byte_offset: 0,
                streaming: false
            },
            Kind::PackedStore128FramePair {
                slot,
                byte_offset: 0,
            },
            Kind::PackedLoad128 { byte_offset: 64 },
            Kind::PackedLoad128 { byte_offset: 96 },
            Kind::PackedLoad128FramePair {
                slot,
                byte_offset: 0,
            },
        ]
    );
    // Reversed load offsets [base, #32]->v1 then [base, #16]->v2 must map v2 to low lane (op1) and v1 to high lane (op2).
    assert_eq!(
        function.blocks[0].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(2)
    );
    assert_eq!(
        function.blocks[0].instructions[0].operands[2].virtual_register,
        VirtualRegisterId(1)
    );
    // Same-source store pair keeps both vector operands as v1.
    assert_eq!(
        function.blocks[0].instructions[1].operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        function.blocks[0].instructions[1].operands[2].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(mem_remap.len(), 2);
}

#[test]
fn aarch64_pairs_adjacent_streaming_128_stores_into_stnp_q() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let stream_key = keys.packed_store_128_streaming.expect("streaming key");
    let stream_store = |id: u32, byte_offset: u32, value: u32| {
        fixture.instruction(
            id,
            Kind::PackedStore128Streaming { byte_offset },
            stream_key,
            &[0, value],
        )
    };
    let mut function = fixture.function(
        vec![
            fixture.u64_register(0, entry_origin(0, 1)),
            fixture.vector_register(1, entry_origin(1, 2)),
            fixture.vector_register(2, entry_origin(2, 3)),
        ],
        vec![block_from_raw_ids(
            0,
            1,
            vec![
                stream_store(0, 16, 2),
                stream_store(1, 0, 1),
                // Unpaired 16-byte streaming store at offset 64 stays streaming-single.
                stream_store(2, 64, 1),
            ],
            return_terminator(
                fixture.instruction(3, Kind::ReturnUnit, keys.return_unit, &[]),
                1,
            ),
        )],
    );

    assert!(!function.blocks[0].instructions[0].clobbers.is_empty());
    assert!(super::pair_memory::pair_aarch64_loads_and_stores(
        &mut function,
        &fixture.environment,
        keys
    ));
    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::PackedStore128Pair {
                byte_offset: 0,
                streaming: true,
            },
            Kind::PackedStore128Streaming { byte_offset: 64 },
        ]
    );
    // Low offset (0 -> v1) becomes operand 1, high offset (16 -> v2) becomes operand 2,
    // and pairing clears the q30/q31 scratch clobbers.
    assert_eq!(
        function.blocks[0].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        function.blocks[0].instructions[0].operands[2].virtual_register,
        VirtualRegisterId(2)
    );
    assert!(function.blocks[0].instructions[0].clobbers.is_empty());
    assert!(!function.blocks[0].instructions[1].clobbers.is_empty());
}

#[test]
fn x86_64_if_convert_hoists_flag_clobbering_arm_before_compare_plus_materialize_boolean() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::linux_x64();
    let keys = &fixture.keys;
    let build_function = |arm_uses_bool: bool| {
        let arm_rhs = if arm_uses_bool { 2 } else { 1 };
        let binding_for = |argument: u32| {
            vec![register_value_binding_values(
                argument,
                1,
                4,
                2,
                unsigned_u64(),
            )]
        };
        let virtual_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 10)),
            (1, entry_origin(1, 11)),
            (2, result_origin(1, 12)),
            (3, result_origin(3, 13)),
            (4, block_parameter_origin(2, 0, 2)),
        ]);
        fixture.function(
            virtual_registers,
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.compare_i64(0, 1, 0),
                        fixture.instruction(
                            1,
                            Kind::MaterializeBooleanU64LessOrEqual,
                            keys.materialize_boolean,
                            &[2],
                        ),
                    ],
                    fixture.branch_u64_less_or_equal(
                        2,
                        successor_from_raw_ids(1, 2, 1),
                        successor_with_bindings(2, 3, 2, binding_for(0)),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.instruction(
                        3,
                        Kind::WrappingSubtractI64,
                        keys.subtract_i64,
                        &[0, arm_rhs, 3],
                    )],
                    fixture.jump_with_bindings(4, 2, 3, 3, binding_for(3)),
                ),
                block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(5, 4, 4)),
            ],
        )
    };

    // Positive: arm (`low_s -% rng_s`, which clobbers RFLAGS on x86-64) does NOT read `v2`,
    // so `if_convert_diamonds` hoists it BEFORE `[CompareI64, MaterializeBoolean]` and emits `SelectI64`.
    let mut positive = build_function(false);
    assert!(super::if_convert::if_convert_diamonds(
        &mut positive,
        &fixture.environment,
        keys,
        fixture.gpr_class
    ));
    let kinds: Vec<_> = positive.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Kind::WrappingSubtractI64,
            Kind::CompareI64,
            Kind::MaterializeBooleanU64LessOrEqual,
            Kind::SelectI64 {
                condition: selected_instructions::SelectI64Condition::U64LessOrEqual,
            },
        ]
    );

    // Negative: arm reads `v2` (defined by `MaterializeBoolean` after `CompareI64`),
    // so it CANNOT be hoisted before `CompareI64` and must not if-convert.
    let mut negative = build_function(true);
    assert!(!super::if_convert::if_convert_diamonds(
        &mut negative,
        &fixture.environment,
        keys,
        fixture.gpr_class
    ));
}

#[test]
fn edge_register_completeness_and_deep_local_escape_chain_guards() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::{
        SelectedAddressBase, SelectedStructuralBinding, SelectedStructuralTransport,
        SelectedSuccessor,
    };
    use semantic_vocabulary::PlaceId;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let address_offset_key = keys.address_offset.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let frame_key = keys.frame_address.unwrap();
    let select_key = keys.select_i64.unwrap();

    let entry_reg =
        |id: u32| fixture.i64_register(id, entry_origin(id as usize, u64::from(id) + 1));
    let result_reg = |id: u32, instruction: u32| {
        fixture.i64_register(id, result_origin(instruction, u64::from(id) + 1))
    };
    let slot = structural_slot(1, 1);
    let structural_binding_for = |register: u32| SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: PlaceId::new(2).unwrap(),
            argument: terminal_psi::StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
        transport: SelectedStructuralTransport::Address {
            base: SelectedAddressBase::Register(VirtualRegisterId(register)),
            byte_offset: 0,
            byte_count: 8,
            destination: slot,
        },
        source_indices: Vec::new(),
    };
    let make_function = |machine_id: u64,
                         slot_size: u32,
                         virtual_registers: Vec<VirtualRegister>,
                         blocks: Vec<SelectedBlock>| {
        let mut function = fixture.function_with_slots(
            vec![local_storage_slot(slot, slot_size, 8)],
            Vec::new(),
            virtual_registers,
            blocks,
        );
        Arc::make_mut(&mut function.contracts).machine = MachineId::new(machine_id).unwrap();
        function
    };
    let jump_with_structural =
        |id: u32, structural_bindings: Vec<SelectedStructuralBinding>| SelectedTerminator::Jump {
            instruction: fixture.full_instruction(id, Kind::Jump, keys.jump, &[]),
            successor: SelectedSuccessor {
                structural_bindings,
                ..successor_from_raw_ids(1, 2, 1)
            },
        };
    let unit_return_block = |block_id: u32, source_id: u64, inst_id: u32, edge: u64| {
        block_from_raw_ids(
            block_id,
            source_id,
            Vec::new(),
            return_terminator(
                fixture.full_instruction(inst_id, Kind::ReturnUnit, keys.return_unit, &[]),
                edge,
            ),
        )
    };

    // 1. `address_cse` (both AArch64 page-split and same-block CSE) must treat
    //    `EdgeRegister::Structural` uses as escaping / nonlocal.
    let build_address_cse = |attach_structural_edge: bool| {
        let structural_bindings = if attach_structural_edge {
            vec![structural_binding_for(1), structural_binding_for(4)]
        } else {
            Vec::new()
        };
        make_function(
            1,
            8,
            vec![
                entry_reg(0),
                result_reg(1, 0),
                result_reg(2, 1),
                result_reg(3, 2),
                result_reg(4, 3),
            ],
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.full_instruction(
                            0,
                            Kind::AddressOffset {
                                byte_offset: 0x18008,
                            },
                            address_offset_key,
                            &[0, 1],
                        ),
                        fixture.full_instruction(
                            1,
                            Kind::Load64 { byte_offset: 0 },
                            load64_key,
                            &[1, 2],
                        ),
                        fixture.full_instruction(
                            2,
                            Kind::MaterializeI64 {
                                value: IntegerValue::Unsigned(7),
                            },
                            keys.materialize_i64,
                            &[3],
                        ),
                        fixture.full_instruction(
                            3,
                            Kind::MaterializeI64 {
                                value: IntegerValue::Unsigned(7),
                            },
                            keys.materialize_i64,
                            &[4],
                        ),
                        fixture.full_instruction(
                            4,
                            Kind::Store {
                                byte_offset: 0,
                                byte_size: 8,
                            },
                            store_key,
                            &[0, 4],
                        ),
                    ],
                    jump_with_structural(5, structural_bindings),
                ),
                unit_return_block(1, 2, 6, 2),
            ],
        )
    };
    let mut cse_positive = build_address_cse(false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut cse_positive,
        &fixture.environment
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut cse_positive));
    let mut cse_negative = build_address_cse(true);
    assert!(!super::address_cse::split_aarch64_large_address_offsets(
        &mut cse_negative,
        &fixture.environment
    ));
    assert!(!super::address_cse::cse_same_block_address_offsets_and_immediates(&mut cse_negative));

    // 2. `pair_memory` must propagate local-slot pointer escapes past 4 copy hops.
    let build_deep_escape = |escape_leaf: bool| {
        let mut instructions = vec![fixture.full_instruction(
            0,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            frame_key,
            &[2],
        )];
        for hop in 0..5u32 {
            instructions.push(fixture.full_instruction(
                hop + 1,
                Kind::CopyI64,
                keys.copy_i64,
                &[hop + 2, hop + 3],
            ));
        }
        if escape_leaf {
            instructions.push(fixture.full_instruction(
                6,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                &[0, 7],
            ));
        }
        instructions.extend([
            fixture.full_instruction(7, Kind::Load64 { byte_offset: 0 }, load64_key, &[2, 8]),
            fixture.full_instruction(
                8,
                Kind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                &[1, 8],
            ),
            fixture.full_instruction(9, Kind::Load64 { byte_offset: 8 }, load64_key, &[2, 9]),
            fixture.full_instruction(
                10,
                Kind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                &[0, 9],
            ),
        ]);
        make_function(
            2,
            16,
            vec![
                entry_reg(0),
                entry_reg(1),
                result_reg(2, 0),
                result_reg(3, 1),
                result_reg(4, 2),
                result_reg(5, 3),
                result_reg(6, 4),
                result_reg(7, 5),
                result_reg(8, 7),
                result_reg(9, 9),
            ],
            vec![block_from_raw_ids(
                0,
                1,
                instructions,
                return_terminator(
                    fixture.full_instruction(11, Kind::ReturnUnit, keys.return_unit, &[]),
                    1,
                ),
            )],
        )
    };
    let mut pair_positive = build_deep_escape(false);
    assert!(
        super::pair_memory::pair_aarch64_loads_and_stores(
            &mut pair_positive,
            &fixture.environment,
            keys
        ),
        "non-escaping 5-hop local slot should still pair across unrelated external store"
    );
    let mut pair_negative = build_deep_escape(true);
    assert!(
        !super::pair_memory::pair_aarch64_loads_and_stores(
            &mut pair_negative,
            &fixture.environment,
            keys
        ),
        "5-hop copy chain escape must mark local slot escaped and block pairing across external store"
    );

    // 3. `ccmp` must count `EdgeRegister::Structural` uses of intermediate booleans so it never
    //    eliminates a compare/materialize whose result is passed on a structural edge.
    let build_ccmp = |use_intermediate_on_structural_edge: bool| {
        let structural_bindings = if use_intermediate_on_structural_edge {
            vec![structural_binding_for(2)]
        } else {
            Vec::new()
        };
        make_function(
            3,
            8,
            vec![
                entry_reg(0),
                result_reg(1, 0),
                result_reg(2, 2),
                result_reg(3, 4),
            ],
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.full_instruction(
                            0,
                            Kind::MaterializeI64 {
                                value: IntegerValue::Unsigned(1),
                            },
                            keys.materialize_i64,
                            &[1],
                        ),
                        fixture.full_instruction(
                            1,
                            Kind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(10),
                            },
                            keys.compare_i64_immediate,
                            &[0],
                        ),
                        fixture.full_instruction(
                            2,
                            Kind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            &[2],
                        ),
                        fixture.full_instruction(
                            3,
                            Kind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(13),
                            },
                            keys.compare_i64_immediate,
                            &[0],
                        ),
                        fixture.full_instruction(
                            4,
                            Kind::SelectI64 {
                                condition: selected_instructions::SelectI64Condition::Equal,
                            },
                            select_key,
                            &[1, 2, 3],
                        ),
                    ],
                    jump_with_structural(6, structural_bindings),
                ),
                unit_return_block(1, 2, 7, 2),
            ],
        )
    };
    let mut ccmp_positive = build_ccmp(false);
    assert!(
        super::ccmp::fold_select_chains_to_ccmp(&mut ccmp_positive, &fixture.environment, keys),
        "single-use 2-condition OR chain should collapse to ccmp"
    );
    let mut ccmp_negative = build_ccmp(true);
    assert!(
        !super::ccmp::fold_select_chains_to_ccmp(&mut ccmp_negative, &fixture.environment, keys),
        "intermediate boolean referenced by EdgeRegister::Structural must block ccmp collapse"
    );
}

#[test]
fn if_convert_collapses_nested_sign_select_chain_and_reuses_zero_compare_flags() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let select_key = keys.select_i64.expect("aarch64 select_i64");
    let virtual_registers = fixture.i64_registers(&[
        (0, entry_origin(0, 1)),
        (1, scratch_origin(2, 0)),
        (2, scratch_origin(4, 0)),
        (3, scratch_origin(5, 0)),
        (4, scratch_origin(7, 2)),
        (5, block_parameter_origin(3, 0, 6)),
    ]);
    let mut function = fixture.function(
        virtual_registers,
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_immediate(1, 0, IntegerValue::Signed(1))],
                fixture.branch_i64_greater_or_equal(
                    10,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.materialize_i64(2, 1, 1)],
                fixture.jump_with_bindings(
                    3,
                    3,
                    4,
                    3,
                    vec![register_value_binding(1, 5, signed_i64())],
                ),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![
                    fixture.materialize_u64(4, u128::from(u64::MAX), 2),
                    fixture.materialize_i64(5, 0, 3),
                    fixture.compare_zero(6, 0),
                    fixture.instruction(
                        7,
                        Kind::SelectI64 {
                            condition: SelectI64Condition::I64LessThan,
                        },
                        select_key,
                        &[2, 3, 4],
                    ),
                ],
                fixture.jump_with_bindings(
                    8,
                    3,
                    4,
                    4,
                    vec![register_value_binding(4, 5, signed_i64())],
                ),
            ),
            block_from_raw_ids(3, 4, Vec::new(), fixture.return_scalar(9, 5, 5)),
        ],
    );

    assert!(
        super::if_convert::if_convert_diamonds(
            &mut function,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "outer sign(d) diamond with 4-inst csel else arm and -1 immediate should if-convert"
    );
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut function);
    assert_eq!(
        function.blocks.len(),
        1,
        "should collapse to single branchless block"
    );

    assert!(
        super::if_convert::fold_select_flag_reuse(&mut function, &fixture.environment, keys),
        "cmp v0, #1 followed by SelectI64(I64GreaterOrEqual) should reuse live cmp v0, #0 as I64GreaterThan"
    );
    let compare_immediate_count = function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::CompareI64Immediate { .. }))
        .count();
    assert_eq!(
        compare_immediate_count, 0,
        "redundant cmp v0, #1 should be elided"
    );
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::SelectI64 {
                    condition: SelectI64Condition::I64GreaterThan
                }
            )),
        "outer select should be rewritten to I64GreaterThan"
    );
}

#[test]
fn unroll_tiny_constant_loops_unrolls_small_counted_loop_and_skips_large() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::linux_arm64();
    let keys = &fixture.keys;
    let build_loop = |limit: u64| {
        let virtual_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(1, 0)),
            (2, block_parameter_origin(1, 0, 3)),
            (3, block_parameter_origin(1, 1, 4)),
            (4, scratch_origin(5, 2)),
            (5, scratch_origin(6, 2)),
            (6, scratch_origin(9, 0)),
        ]);
        fixture.function(
            virtual_registers,
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![
                        fixture.materialize_u64(1, 0, 1),
                        fixture.materialize_u64(9, 1, 6),
                    ],
                    fixture.jump_with_bindings(
                        2,
                        1,
                        2,
                        1,
                        vec![
                            register_value_binding(1, 2, unsigned_u64()),
                            register_value_binding(0, 3, unsigned_u64()),
                        ],
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.compare_immediate(
                        3,
                        2,
                        IntegerValue::Unsigned(u128::from(limit)),
                    )],
                    fixture.branch_u64_less_than(
                        4,
                        successor_from_raw_ids(2, 3, 2),
                        successor_from_raw_ids(3, 4, 3),
                    ),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![
                        fixture.instruction(5, Kind::WrappingAddI64, keys.add_i64, &[3, 2, 4]),
                        fixture.instruction(6, Kind::WrappingAddI64, keys.add_i64, &[2, 6, 5]),
                    ],
                    fixture.jump_with_bindings(
                        7,
                        1,
                        2,
                        4,
                        vec![
                            register_value_binding(5, 2, unsigned_u64()),
                            register_value_binding(4, 3, unsigned_u64()),
                        ],
                    ),
                ),
                block_from_raw_ids(3, 4, Vec::new(), fixture.return_scalar(8, 3, 5)),
            ],
        )
    };

    let mut small = build_loop(4);
    assert!(
        super::loop_unroll::unroll_tiny_constant_loops(
            &mut small,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "4-iteration counted loop should fully unroll"
    );
    assert_eq!(
        small.blocks.len(),
        2,
        "unrolled 4-iteration loop should collapse to preheader + straight-line body/exit"
    );
    let add_count = small
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter(|instruction| instruction.kind == Kind::WrappingAddI64)
        .count();
    assert_eq!(
        add_count, 8,
        "4-iteration loop should emit 4 accumulator adds + 4 iv adds before DCE"
    );

    let mut medium = build_loop(9);
    assert!(
        super::loop_unroll::unroll_tiny_constant_loops(
            &mut medium,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "9-iteration tiny loop fits within UNROLL_INSTRUCTION_BUDGET=192 and should unroll"
    );
    assert_eq!(medium.blocks.len(), 2);

    let mut large = build_loop(97);
    assert!(
        !super::loop_unroll::unroll_tiny_constant_loops(
            &mut large,
            &fixture.environment,
            keys,
            fixture.gpr_class
        ),
        "97-iteration loop exceeds UNROLL_INSTRUCTION_BUDGET=192 and must not unroll"
    );
    assert_eq!(large.blocks.len(), 4);
}

#[test]
fn address_cse_deduplicates_identical_byte_literals_by_content_and_preserves_alignment_and_owner() {
    use SelectedInstructionKind as Kind;
    use operation_evidence::provenance::PsiProvenance;
    use selected_instructions::SelectedImageAddressReference;
    use semantic_vocabulary::{OperationId, PlaceId};
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let image_address_key = keys.byte_literal_image_address.unwrap();
    let machine_id = MachineId::new(1).unwrap();
    let first_operation = OperationId::new(20).unwrap();
    let second_operation = OperationId::new(21).unwrap();
    let first_place = PlaceId::new(10).unwrap();
    let second_place = PlaceId::new(11).unwrap();

    let build_function = || {
        let provenance_for = |operation: OperationId| {
            let mut provenance = SelectedInstructionProvenance::default();
            provenance.operations.push(operation);
            provenance
        };
        let virtual_registers = fixture.i64_registers(&[
            (0, scratch_origin(0, 0)),
            (1, scratch_origin(1, 0)),
            (2, scratch_origin(2, 2)),
        ]);
        fixture.function(
            virtual_registers,
            vec![block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.plain_with_provenance(
                        0,
                        Kind::ImageAddress {
                            reference: SelectedImageAddressReference::ByteLiteral {
                                operation: first_operation,
                                place: first_place,
                            },
                        },
                        image_address_key,
                        &[0],
                        provenance_for(first_operation),
                    ),
                    fixture.plain_with_provenance(
                        1,
                        Kind::ImageAddress {
                            reference: SelectedImageAddressReference::ByteLiteral {
                                operation: second_operation,
                                place: second_place,
                            },
                        },
                        image_address_key,
                        &[1],
                        provenance_for(second_operation),
                    ),
                    fixture.plain_only_instruction(
                        2,
                        Kind::WrappingAddI64,
                        keys.add_i64,
                        &[0, 1, 2],
                    ),
                ],
                return_terminator(
                    fixture.plain_only_instruction(3, Kind::ReturnScalar, keys.return_i64, &[2]),
                    1,
                ),
            )],
        )
    };

    let build_publication = |second_bytes: [u8; 16], first_align: u8, second_align: u8| {
        NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                machine: machine_id,
                operation_count: 2,
                sites: vec![
                    (PsiProvenance::Operation(first_operation), 0),
                    (PsiProvenance::Operation(second_operation), 1),
                ],
                byte_literals: vec![
                    NativeByteLiteral {
                        operation: first_operation,
                        place: first_place,
                        alignment: first_align,
                        bytes: Arc::from(vec![29u8; 16]),
                    },
                    NativeByteLiteral {
                        operation: second_operation,
                        place: second_place,
                        alignment: second_align,
                        bytes: Arc::from(second_bytes.to_vec()),
                    },
                ],
                call_targets: Vec::new(),
            }],
            Default::default(),
        )
        .unwrap()
    };

    // Positive: identical bytes and equal alignment CSE cleanly, keeping owner `first_operation` last.
    let same_publication = build_publication([29u8; 16], 2, 2);
    let mut same_function = build_function();
    assert!(
        super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut same_function,
            Some(&same_publication),
        ),
        "identical byte literals with matching alignment must CSE"
    );
    let remaining_image_addresses: Vec<&SelectedInstruction> = same_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, Kind::ImageAddress { .. }))
        .collect();
    assert_eq!(remaining_image_addresses.len(), 1);
    assert_eq!(
        remaining_image_addresses[0]
            .provenance
            .operations
            .last()
            .copied(),
        Some(first_operation),
        "surviving ImageAddress must preserve its own owner operation at the tail"
    );

    // Negative 1: different alignments fail closed (do not weaken alignment).
    let misaligned_publication = build_publication([29u8; 16], 1, 4);
    let mut misaligned_function = build_function();
    assert!(
        !super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut misaligned_function,
            Some(&misaligned_publication),
        ),
        "byte literals with differing alignments must fail closed"
    );

    // Negative 2: different byte contents fail closed.
    let different_publication = build_publication([43u8; 16], 2, 2);
    let mut different_function = build_function();
    assert!(
        !super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut different_function,
            Some(&different_publication),
        ),
        "byte literals with distinct contents must not CSE"
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_aarch64_mla_mls_with_scratch_clobbers_and_multi_def_shared_splat() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let keys = &fixture.keys;
    let packed_keys = PackedRegKeys::from_keys(keys, &fixture.environment).unwrap();
    let mul16_key = keys.packed_mul_i16x8_reg.unwrap();
    let copy128_key = packed_keys.copy_128_reg.unwrap();

    let build_mla_mls_function = |redefine_splat_midway: bool, pin_q28_view: bool| {
        let mut instructions =
            vec![fixture.instruction(0, Kind::PackedMulI16x8Reg, mul16_key, &[0, 1, 3])];
        if redefine_splat_midway {
            instructions.push(fixture.plain_only_instruction(
                10,
                Kind::PackedCopy128Reg,
                copy128_key,
                &[0, 1],
            ));
        }
        instructions.push(fixture.instruction(
            1,
            Kind::PackedAddI16x8Reg,
            packed_keys.add_reg,
            &[2, 3, 4],
        ));
        instructions.push(fixture.instruction(2, Kind::PackedMulI16x8Reg, mul16_key, &[0, 1, 5]));
        if redefine_splat_midway {
            instructions.push(fixture.plain_only_instruction(
                11,
                Kind::PackedCopy128Reg,
                copy128_key,
                &[2, 1],
            ));
        }
        instructions.push(fixture.instruction(
            3,
            Kind::PackedSubI16x8Reg,
            packed_keys.sub_reg,
            &[4, 5, 6],
        ));

        let mut virtual_registers: Vec<VirtualRegister> = (0u32..7)
            .map(|index| {
                fixture.vector_register(index, entry_origin(index as usize, u64::from(index) + 1))
            })
            .collect();
        if pin_q28_view {
            let mut pinned = fixture.vector_register(7, entry_origin(7, 8));
            pinned.entry_fixed_view = Some(
                fixture
                    .environment
                    .physical()
                    .model()
                    .view_named("q28")
                    .unwrap()
                    .id,
            );
            virtual_registers.push(pinned);
        }
        fixture.function(
            virtual_registers,
            vec![block_from_raw_ids(
                0,
                1,
                instructions,
                fixture.return_unit(4, 1),
            )],
        )
    };

    // Positive: fuses both mla.8h and mls.8h even with multi-def shared_splat and q28..q31 scratch clobbers.
    let mut fused_function = build_mla_mls_function(false, false);
    assert!(super::cleanup::fuse_packed_reg_ops(
        &mut fused_function,
        &fixture.environment,
        &packed_keys,
        |register| register == VirtualRegisterId(1),
    ));
    let kinds: Vec<Kind> = fused_function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        kinds.contains(&Kind::PackedMulAddI16x8Reg),
        "expected PackedMulAddI16x8Reg (mla.8h), got {kinds:?}"
    );
    assert!(
        kinds.contains(&Kind::PackedMulSubI16x8Reg),
        "expected PackedMulSubI16x8Reg (mls.8h), got {kinds:?}"
    );

    // Negative 1: intervening redefinition of shared_splat must fail closed.
    let mut redefined_function = build_mla_mls_function(true, false);
    assert!(
        !super::cleanup::fuse_packed_reg_ops(
            &mut redefined_function,
            &fixture.environment,
            &packed_keys,
            |register| register == VirtualRegisterId(1),
        ),
        "redefining multi-def source between mul and add/sub must refuse fusion"
    );

    // Negative 2: entry_fixed_view pinned to q28 must fail closed on q28..q31 scratch clobber.
    let mut pinned_function = build_mla_mls_function(false, true);
    assert!(
        !super::cleanup::fuse_packed_reg_ops(
            &mut pinned_function,
            &fixture.environment,
            &packed_keys,
            |_| false,
        ),
        "fixed view pinned to clobbered scratch register q28 must refuse fusion"
    );
}

#[derive(Clone, Copy)]
enum MulSubI32x4Shape {
    /// `sub.4s(accumulator, mul.4s(input, factor))`: the fusable `mls.4s` form.
    ProductIsSubtrahend,
    /// `sub.4s(mul.4s(input, factor), accumulator)`: `mls` cannot express it.
    ProductIsMinuend,
    /// The product also feeds a second subtraction, so it must stay materialized.
    ProductHasTwoUses,
    /// A factor is redefined between the multiply and the subtraction.
    FactorRedefinedBetween,
}

fn build_mul_sub_i32x4_function(
    fixture: &SelectedIrFixture,
    shape: MulSubI32x4Shape,
) -> SelectedFunction {
    use SelectedInstructionKind as Kind;

    let keys = &fixture.keys;
    let mul_key = keys.packed_mul_i32x4_reg.unwrap();
    let sub_key = keys.packed_sub_i32x4_reg.unwrap();
    let copy_key = keys.packed_copy_128_reg.unwrap();
    let mut instructions =
        vec![fixture.instruction(0, Kind::PackedMulI32x4Reg, mul_key, &[0, 1, 3])];
    if matches!(shape, MulSubI32x4Shape::FactorRedefinedBetween) {
        instructions.push(fixture.instruction(10, Kind::PackedCopy128Reg, copy_key, &[2, 1]));
    }
    let (minuend, subtrahend) = match shape {
        MulSubI32x4Shape::ProductIsMinuend => (3, 2),
        MulSubI32x4Shape::ProductIsSubtrahend
        | MulSubI32x4Shape::ProductHasTwoUses
        | MulSubI32x4Shape::FactorRedefinedBetween => (2, 3),
    };
    instructions.push(fixture.instruction(
        1,
        Kind::PackedSubI32x4Reg,
        sub_key,
        &[minuend, subtrahend, 4],
    ));
    if matches!(shape, MulSubI32x4Shape::ProductHasTwoUses) {
        instructions.push(fixture.instruction(2, Kind::PackedSubI32x4Reg, sub_key, &[0, 3, 5]));
    }
    let virtual_registers: Vec<VirtualRegister> = (0u32..6)
        .map(|index| {
            fixture.vector_register(index, entry_origin(index as usize, u64::from(index) + 1))
        })
        .collect();
    fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(9, 1),
        )],
    )
}

#[test]
fn fuse_packed_reg_ops_fuses_aarch64_mls_4s_only_for_single_use_subtrahend_products() {
    use SelectedInstructionKind as Kind;

    let fixture = SelectedIrFixture::macos_arm64();
    let packed_keys = PackedRegKeys::from_keys(&fixture.keys, &fixture.environment).unwrap();
    let kinds_after = |shape: MulSubI32x4Shape| {
        let mut function = build_mul_sub_i32x4_function(&fixture, shape);
        let changed = super::cleanup::fuse_packed_reg_ops(
            &mut function,
            &fixture.environment,
            &packed_keys,
            |_| false,
        );
        let kinds: Vec<Kind> = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        (changed, kinds, function)
    };

    let (changed, kinds, function) = kinds_after(MulSubI32x4Shape::ProductIsSubtrahend);
    assert!(changed, "mul.4s + sub.4s must fuse: {kinds:?}");
    assert!(
        kinds.contains(&Kind::PackedMulSubI32x4Reg),
        "expected PackedMulSubI32x4Reg (mls.4s), got {kinds:?}"
    );
    let fused = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == Kind::PackedMulSubI32x4Reg)
        .unwrap();
    let fused_registers: Vec<VirtualRegisterId> = fused
        .operands
        .iter()
        .map(|operand| operand.virtual_register)
        .collect();
    // (lhs, rhs, minuend, destination) = (input, factor, accumulator, difference).
    assert_eq!(
        fused_registers,
        [
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(4)
        ]
    );

    for shape in [
        MulSubI32x4Shape::ProductIsMinuend,
        MulSubI32x4Shape::ProductHasTwoUses,
        MulSubI32x4Shape::FactorRedefinedBetween,
    ] {
        let (_, kinds, _) = kinds_after(shape);
        assert!(
            !kinds.contains(&Kind::PackedMulSubI32x4Reg),
            "fusion must fail closed, got {kinds:?}"
        );
        assert!(kinds.contains(&Kind::PackedMulI32x4Reg));
    }

    // x86-64 has no `mls.4s`; the pass leaves the pair untouched there.
    let x86_fixture = SelectedIrFixture::linux_x64();
    let x86_packed_keys =
        PackedRegKeys::from_keys(&x86_fixture.keys, &x86_fixture.environment).unwrap();
    let mut x86_function =
        build_mul_sub_i32x4_function(&x86_fixture, MulSubI32x4Shape::ProductIsSubtrahend);
    super::cleanup::fuse_packed_reg_ops(
        &mut x86_function,
        &x86_fixture.environment,
        &x86_packed_keys,
        |_| false,
    );
    assert!(
        x86_function.blocks[0]
            .instructions
            .iter()
            .all(|instruction| instruction.kind != Kind::PackedMulSubI32x4Reg)
    );
}
