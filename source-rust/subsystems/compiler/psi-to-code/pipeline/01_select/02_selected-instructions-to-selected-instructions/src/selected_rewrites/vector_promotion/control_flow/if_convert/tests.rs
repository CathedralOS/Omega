// Unit tests for diamond if-conversion and substitution target tracking.

use super::super::fixtures::*;
use super::arm_lowering_and_branch_extract::*;
use super::diamond_rewrite::*;
use super::*;
use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedSuccessor, SelectedValueRanges,
};
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId, PlaceId};

fn function_with_settlements(
    virtual_registers: Vec<VirtualRegister>,
    boundary_settlements: Vec<selected_instructions::SelectedBoundarySettlement>,
    blocks: Vec<SelectedBlock>,
) -> SelectedFunction {
    SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            boundary_settlements,
            ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(blocks),
    }
}

fn hosted_exit_settlement(
    block: u32,
    instruction_index: u32,
    edge: u64,
) -> selected_instructions::SelectedBoundarySettlement {
    selected_instructions::SelectedBoundarySettlement {
        block: SelectedBlockId(block),
        instruction_index,
        settlement:
            selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                edge: EdgeId::new(edge).unwrap(),
                execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                    target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                ),
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                source: ValueId::new(1).unwrap(),
            },
    }
}

fn run_if_convert(fixture: &SelectedIrFixture, function: &mut SelectedFunction) -> bool {
    if_convert_diamonds(
        function,
        &fixture.environment,
        &fixture.keys,
        fixture.gpr_class,
    )
}

fn row_return_unit(fixture: &SelectedIrFixture, id: u32, edge: u64) -> SelectedTerminator {
    return_terminator(
        fixture.instruction(id, Kind::ReturnUnit, fixture.keys.return_unit, &[]),
        edge,
    )
}

#[test]
fn resolved_subst_targets_tracks_chain_endpoints_in_linear_time() {
    let mut subst: TrackedVregMap<VirtualRegisterId> = TrackedVregMap::new();
    subst.insert(VirtualRegisterId(1), VirtualRegisterId(2));
    subst.insert(VirtualRegisterId(2), VirtualRegisterId(3));
    subst.insert(VirtualRegisterId(3), VirtualRegisterId(7));
    subst.insert(VirtualRegisterId(5), VirtualRegisterId(9));
    let targets = collect_resolved_subst_targets(&subst);
    assert!(targets.contains(7));
    assert!(targets.contains(9));
    assert!(!targets.contains(1));
    assert!(!targets.contains(2));
    assert!(!targets.contains(3));
    assert!(!targets.contains(5));
}

#[test]
fn direct_local_ranges_disjoint_refuses_u32_max_overflow_overlap() {
    let slot_a = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Boundary {
        operation: OperationId::new(2).unwrap(),
    };
    // Positive cases: distinct local slots or adjacent non-overlapping ranges.
    assert!(direct_local_ranges_disjoint(
        slot_a,
        8,
        8,
        FrameStorageSlotId::Local(slot_b),
        8,
        8,
    ));
    assert!(direct_local_ranges_disjoint(
        slot_a,
        8,
        8,
        FrameStorageSlotId::Local(slot_a),
        0,
        8,
    ));
    assert!(direct_local_ranges_disjoint(
        slot_a,
        0,
        8,
        FrameStorageSlotId::Local(slot_a),
        8,
        8,
    ));
    // Negative cases: overlapping at u32::MAX must not saturate to false disjointness.
    assert!(!direct_local_ranges_disjoint(
        slot_a,
        u32::MAX,
        8,
        FrameStorageSlotId::Local(slot_a),
        u32::MAX,
        8,
    ));
    assert!(!direct_local_ranges_disjoint(
        slot_a,
        u32::MAX - 4,
        8,
        FrameStorageSlotId::Local(slot_a),
        u32::MAX - 2,
        4,
    ));
}

#[test]
fn small_vreg_set_inline_overflow_and_symmetric_difference() {
    let mut left = SmallVregSet::new();
    let mut right = SmallVregSet::new();
    for id in [7u32, 2, 5, 2, 9] {
        left.insert(VirtualRegisterId(id));
    }
    assert!(left.buf.overflow.is_empty());
    assert_eq!(
        left.as_slice(),
        &[
            VirtualRegisterId(2),
            VirtualRegisterId(5),
            VirtualRegisterId(7),
            VirtualRegisterId(9),
        ]
    );
    for id in [9u32, 5, 2, 7] {
        right.insert(VirtualRegisterId(id));
    }
    assert!(!left.has_symmetric_difference(&right));
    assert!(left.all_symmetric_difference(&right, |_| false));

    // Spill past SMALL_VREG_INLINE_CAP (8) while inserting out of order and with duplicates.
    for id in [100u32, 50, 1, 80, 60, 40, 30, 50, 20] {
        left.insert(VirtualRegisterId(id));
    }
    assert!(!left.buf.overflow.is_empty());
    assert_eq!(left.len(), 12);
    assert!(
        left.as_slice()
            .windows(2)
            .all(|window| window[0] < window[1])
    );
    assert!(left.contains(&VirtualRegisterId(1)));
    assert!(left.contains(&VirtualRegisterId(100)));
    assert!(!left.contains(&VirtualRegisterId(99)));

    // Symmetric difference against right = {2, 5, 7, 9} is {1, 20, 30, 40, 50, 60, 80, 100}.
    assert!(left.has_symmetric_difference(&right));
    let mut seen = Vec::new();
    assert!(left.all_symmetric_difference(&right, |register| {
        seen.push(register.0);
        true
    }));
    assert_eq!(seen, vec![1, 20, 30, 40, 50, 60, 80, 100]);
    assert!(!left.all_symmetric_difference(&right, |register| register.0 != 60));
}

#[test]
fn small_vreg_remap_inline_overwrite_and_overflow() {
    let mut remap = SmallVregRemap::new();
    remap.insert(VirtualRegisterId(1000), VirtualRegisterId(2000));
    remap.insert(VirtualRegisterId(1001), VirtualRegisterId(2001));
    remap.insert(VirtualRegisterId(1000), VirtualRegisterId(3000));
    assert!(remap.buf.overflow.is_empty());
    assert_eq!(
        remap.get(VirtualRegisterId(1000)),
        Some(VirtualRegisterId(3000))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1001)),
        Some(VirtualRegisterId(2001))
    );
    assert_eq!(remap.get(VirtualRegisterId(999)), None);

    // Spill past inline capacity (8) and verify lookup + overwrite in overflow mode.
    for offset in 2u32..12u32 {
        remap.insert(
            VirtualRegisterId(1000 + offset),
            VirtualRegisterId(2000 + offset),
        );
    }
    assert!(!remap.buf.overflow.is_empty());
    remap.insert(VirtualRegisterId(1011), VirtualRegisterId(9999));
    assert_eq!(
        remap.get(VirtualRegisterId(1000)),
        Some(VirtualRegisterId(3000))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1010)),
        Some(VirtualRegisterId(2010))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1011)),
        Some(VirtualRegisterId(9999))
    );
    assert_eq!(remap.get(VirtualRegisterId(5555)), None);
}

fn convert_arithmetic_return(
    target: target::NativeTarget,
    scalar_type: ScalarType,
    kind: Kind,
    ranges: &SelectedValueRanges,
    prepare: impl FnOnce(&mut SelectedFunction),
) -> bool {
    let fixture = SelectedIrFixture::for_target(target);
    let input = VirtualRegisterId(0);
    let right = VirtualRegisterId(1);
    let output = VirtualRegisterId(2);
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "test only builds selected arithmetic arms"
    )]
    let key = match kind {
        Kind::ExactShiftLeftI64 { .. }
        | Kind::ExactShiftRightI64 { .. }
        | Kind::ExactShiftRightU64 { .. } => fixture.keys.shift_i64,
        Kind::ExactSubtractI64 { .. } => fixture.keys.subtract_i64,
        Kind::ExactAddI64Immediate { .. } => fixture.keys.add_i64_immediate,
        Kind::ExactMultiplyI64 { .. } => fixture.keys.multiply_i64,
        Kind::ExactDivideU64 { .. } => fixture.keys.divide_u64,
        Kind::ExactDivideI64 { .. } | Kind::WrappingDivideI64 { .. } => fixture.keys.divide_i64,
        Kind::ExactRemainderI64 { .. } => fixture.keys.remainder_i64,
        Kind::MultiplyHighI64 => fixture.keys.remainder_u64,
        Kind::Load64 { .. } => fixture.keys.load64.unwrap(),
        Kind::ExactAddI64 { .. }
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. } => fixture.keys.add_i64,
        _ => panic!("unexpected arithmetic fixture {kind:?}"),
    };
    let mut arm = if matches!(
        kind,
        Kind::ExactAddI64Immediate { .. } | Kind::Load64 { .. }
    ) {
        fixture.instruction(2, kind, key, &[0, 2])
    } else {
        fixture.instruction(2, kind, key, &[0, 1, 2])
    };
    let carries_obligation = !matches!(
        kind,
        Kind::Bmi2WrappingShiftI64 { .. } | Kind::MultiplyHighI64 | Kind::Load64 { .. }
    );
    if carries_obligation {
        arm.provenance
            .push_obligation(ObligationId::new(1).unwrap());
    }
    let mut function = fixture.function(
        vec![
            fixture.gpr_register(0, scalar_type, entry_origin(0, 1)),
            fixture.gpr_register(1, scalar_type, entry_origin(1, 2)),
            fixture.gpr_register(2, scalar_type, result_origin(2, 3)),
        ],
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.compare_zero(0, 0)],
                fixture.branch_nonzero(
                    1,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(1, 2, vec![arm], fixture.return_scalar(3, 2, 3)),
            block_from_raw_ids(2, 3, vec![], fixture.return_scalar(4, 0, 4)),
        ],
    );
    prepare(&mut function);
    ranges.verify_for_function(&function).unwrap();
    let mut scratch = IfConvertScratch::default();
    let converted = if_convert_diamonds_in(
        &mut function,
        &fixture.environment,
        &fixture.keys,
        fixture.gpr_class,
        IfConvertOptions {
            ranges: Some(ranges),
            scratch: Some(&mut scratch),
            ..Default::default()
        },
    );
    if converted {
        assert_eq!(function.blocks.len(), 1);
        assert!(
            function
                .instructions()
                .any(|row| matches!(row.kind, Kind::SelectI64 { .. }))
        );
        assert!(function.instructions().any(|row| {
            row.kind == kind
                && (!carries_obligation
                    || row.provenance.obligations_slice() == [ObligationId::new(1).unwrap()])
        }));
        assert!(scratch.invalidated(output));
        assert!(!scratch.invalidated(right));
        assert!(!scratch.widened(SelectedBlockId(0)));
        if let Some(order) = ranges.order_at_block(input, right, function.entry_block) {
            let mut updated = Some(std::sync::Arc::new(ranges.clone()));
            super::super::invalidate_hoisted_ranges(&mut updated, &scratch);
            let mut updated = std::sync::Arc::unwrap_or_clone(updated.unwrap());
            selected_instructions::compaction::compact_with_ranges(
                &mut function,
                Some(&mut updated),
            );
            updated.verify_for_function(&function).unwrap();
            assert_eq!(
                updated.order_at_block(input, right, function.entry_block),
                Some(order)
            );
        }
    }
    converted
}

#[test]
fn total_high_product_speculates_without_ranges_but_memory_and_unrelated_facts_do_not() {
    let target = target::NativeTarget::macos_arm64();
    let ranges = SelectedValueRanges {
        register_ranges: Default::default(),
        block_offsets: Default::default(),
        block_entries: Default::default(),
    };
    let product = Kind::MultiplyHighI64;
    assert!(convert_arithmetic_return(
        target,
        signed_i64(),
        product,
        &ranges,
        |_| {}
    ));
    assert!(!convert_arithmetic_return(
        target,
        signed_i64(),
        product,
        &ranges,
        |function| {
            function.blocks[1].instructions[0]
                .provenance
                .push_obligation(ObligationId::new(1).unwrap());
        }
    ));
    assert!(!convert_arithmetic_return(
        target,
        signed_i64(),
        Kind::Load64 { byte_offset: 0 },
        &ranges,
        |_| {}
    ));
}

#[test]
fn exact_shift_speculation_requires_a_header_count_and_untied_operands() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::instructions::Bmi2ShiftDirection;
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]));
    let direction = Bmi2ShiftDirection::RightArithmetic;
    let arm_shift = Kind::ExactShiftRightI64 {
        obligation,
        accepted_fact,
    };
    let bmi_shift = Kind::Bmi2ExactShiftI64 {
        direction,
        obligation,
        accepted_fact,
    };
    let arm_target = target::NativeTarget::macos_arm64();
    let x86_target = target::NativeTarget::linux_x64();
    let counts = |minimum, maximum, in_header| SelectedValueRanges {
        register_ranges: [(VirtualRegisterId(2), ValueRange::new(0, 4).unwrap())].into(),
        block_offsets: if in_header {
            [0, 1, 1, 1]
        } else {
            [0, 0, 1, 1]
        }
        .into(),
        block_entries: [(
            VirtualRegisterId(1),
            ValueRange::new(minimum, maximum).unwrap(),
        )]
        .into(),
    };
    for (target, shift) in [(arm_target, arm_shift), (x86_target, bmi_shift)] {
        for (minimum, maximum, in_header, expected) in [
            (0, 63, true, true),
            (-1, 63, true, false),
            (0, 64, true, false),
            (0, 63, false, false),
        ] {
            assert_eq!(
                convert_arithmetic_return(
                    target,
                    signed_i64(),
                    shift,
                    &counts(minimum, maximum, in_header),
                    |_| {}
                ),
                expected,
                "{target:?}, {minimum}..={maximum}, header={in_header}"
            );
        }
        assert!(!convert_arithmetic_return(
            target,
            signed_i64(),
            shift,
            &counts(0, 63, true),
            |function| {
                function.blocks[1].instructions[0]
                    .provenance
                    .push_obligation(ObligationId::new(2).unwrap());
            }
        ));
    }
    assert!(!convert_arithmetic_return(
        x86_target,
        signed_i64(),
        bmi_shift,
        &counts(0, 63, true),
        |function| {
            function.blocks[1].instructions[0].operands[2].tied_to = Some(0);
        }
    ));
    let narrow_signed = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
    for (minimum, maximum, expected) in [(-64, 63, true), (-65, 63, false), (-64, 64, false)] {
        let mut ranges = counts(0, 1, true);
        ranges.register_ranges = [(
            VirtualRegisterId(0),
            ValueRange::new(minimum, maximum).unwrap(),
        )]
        .into();
        assert_eq!(
            convert_arithmetic_return(
                x86_target,
                narrow_signed,
                Kind::Bmi2ExactShiftI64 {
                    direction: Bmi2ShiftDirection::Left,
                    obligation,
                    accepted_fact,
                },
                &ranges,
                |_| {},
            ),
            expected,
        );
    }
    // The baseline x86 shift requires CL. A BMI2 wrapping shift is
    // already total even without a valid-count interval.
    assert!(!convert_arithmetic_return(
        x86_target,
        signed_i64(),
        arm_shift,
        &counts(0, 63, true),
        |_| {}
    ));
    assert!(convert_arithmetic_return(
        x86_target,
        signed_i64(),
        Kind::Bmi2WrappingShiftI64 { direction },
        &counts(-1, 64, true),
        |_| {}
    ));

    // On the taken edge, the count is a copy of the zero input. Its
    // single-definition interval does not apply on the opposite edge.
    let local_count = SelectedValueRanges {
        register_ranges: [(VirtualRegisterId(1), ValueRange::new(0, 0).unwrap())].into(),
        block_offsets: Default::default(),
        block_entries: Default::default(),
    };
    assert!(!convert_arithmetic_return(
        arm_target,
        signed_i64(),
        arm_shift,
        &local_count,
        |function| {
            let arm_fixture = SelectedIrFixture::for_target(arm_target);
            let SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } = &mut function.blocks[0].terminator
            else {
                unreachable!()
            };
            std::mem::swap(when_zero, when_nonzero);
            function.virtual_registers[1].origin = result_origin(5, 2);
            let arm = &mut function.blocks[1].instructions;
            arm.push(arm_fixture.copy_i64(5, 0, 1));
            arm.swap(0, 1);
        }
    ));
}

#[test]
fn exact_subtraction_combines_header_order_with_carrier_bounds() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use operation_evidence::value_ranges::ValueOrder;
    use selected_instructions::SelectedValueOrder;

    let target = target::NativeTarget::macos_arm64();
    let subtract = Kind::ExactSubtractI64 {
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: facts
            .exact_facts
            .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32])),
    };
    let signed = signed_i64();
    let unsigned = unsigned_u64();
    let left = VirtualRegisterId(0);
    let right = VirtualRegisterId(1);
    let facts = |block, order, right_range: Option<ValueRange>| {
        let mut ranges = SelectedValueRanges {
            register_ranges: right_range
                .into_iter()
                .map(|range| (right, range))
                .collect(),
            block_offsets: [0; 4].into(),
            block_entries: Default::default(),
        };
        ranges.set_order(SelectedValueOrder::from_entries([(
            SelectedBlockId(block),
            right,
            left,
            order,
        )]));
        ranges
    };
    let at_most = ValueOrder::LESS_OR_EQUAL;
    let at_least = at_most.reversed();
    for (scalar_type, order, bound, expected) in [
        (unsigned, at_most, None, true),
        (unsigned, ValueOrder::LESS, None, true),
        (unsigned, at_least, None, false),
        (unsigned, ValueOrder::EQUAL.negated(), None, false),
        (signed, ValueOrder::EQUAL, None, true),
        (signed, at_most, None, false),
        // right <= left rules out underflow. A negative right operand
        // would still allow MAX - (-1). The reverse order is symmetric.
        (signed, at_most, ValueRange::new(0, 2), true),
        (signed, at_most, ValueRange::new(-1, 2), false),
        (signed, at_least, ValueRange::new(-2, 0), true),
        (signed, at_least, ValueRange::new(-2, 1), false),
    ] {
        assert_eq!(
            convert_arithmetic_return(
                target,
                scalar_type,
                subtract,
                &facts(0, order, bound),
                |_| {}
            ),
            expected,
            "{scalar_type:?} right {order:?} left with right in {bound:?}"
        );
    }

    // An order local to the arm cannot authorize speculation into the header.
    assert!(!convert_arithmetic_return(
        target,
        unsigned,
        subtract,
        &facts(1, at_most, None),
        |_| {}
    ));
    let header = facts(0, at_most, None);
    assert!(!convert_arithmetic_return(
        target,
        unsigned,
        subtract,
        &header,
        |function| {
            function.blocks[1].instructions[0]
                .provenance
                .push_obligation(ObligationId::new(2).unwrap());
        }
    ));
}

#[test]
fn exact_arithmetic_speculation_checks_signed_unsigned_and_narrow_endpoints() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]));
    let add = Kind::ExactAddI64 {
        obligation,
        accepted_fact,
    };
    let subtract = Kind::ExactSubtractI64 {
        obligation,
        accepted_fact,
    };
    let add_one = Kind::ExactAddI64Immediate {
        immediate: selected_instructions::SelectedInt64Immediate::unsigned(1),
        obligation,
        accepted_fact,
    };
    let multiply = Kind::ExactMultiplyI64 {
        obligation,
        accepted_fact,
    };
    let divide = Kind::ExactDivideI64 {
        obligation,
        accepted_fact,
    };
    let remainder = Kind::ExactRemainderI64 {
        obligation,
        accepted_fact,
    };
    let unsigned_divide = Kind::ExactDivideU64 {
        obligation,
        accepted_fact,
    };
    let wrapping_divide = Kind::WrappingDivideI64 {
        obligation,
        accepted_fact,
    };
    let shift = Kind::ExactShiftLeftI64 {
        obligation,
        accepted_fact,
    };
    let right_shift = Kind::ExactShiftRightU64 {
        obligation,
        accepted_fact,
    };
    let signed = signed_i64();
    let unsigned = unsigned_u64();
    let narrow = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let signed_max = i128::from(i64::MAX);
    let signed_min = i128::from(i64::MIN);
    let unsigned_max = i128::from(u64::MAX);
    for (operation, scalar_type, left, right, expected) in [
        (add, signed, (0, signed_max - 1), (0, 1), true),
        (add, signed, (0, signed_max), (0, 1), false),
        (add, unsigned, (0, signed_max), (0, 1), true),
        (add, unsigned, (0, unsigned_max), (0, 1), false),
        (subtract, signed, (signed_min, 0), (0, 1), false),
        (subtract, signed, (0, signed_max), (-1, 0), false),
        (subtract, unsigned, (1, unsigned_max), (0, 1), true),
        (subtract, unsigned, (0, unsigned_max), (0, 1), false),
        (add_one, narrow, (0, 254), (0, 0), true),
        (add_one, narrow, (0, 255), (0, 0), false),
        (multiply, narrow, (0, 85), (2, 3), true),
        (multiply, narrow, (0, 86), (2, 3), false),
        (
            multiply,
            unsigned,
            (0, unsigned_max),
            (1, unsigned_max),
            false,
        ),
        (multiply, signed, (signed_min, 1), (-1, 0), false),
        (divide, signed, (signed_min, 1), (-5, -2), true),
        (divide, signed, (signed_min, 1), (-5, -1), false),
        (divide, signed, (signed_min + 1, 1), (-5, 0), false),
        (remainder, signed, (signed_min + 1, 1), (-5, -1), true),
        (remainder, signed, (signed_min, 1), (-5, -1), false),
        (unsigned_divide, unsigned, (0, unsigned_max), (1, 16), true),
        (unsigned_divide, unsigned, (0, unsigned_max), (0, 16), false),
        (wrapping_divide, signed, (signed_min, 1), (-5, -1), true),
        (wrapping_divide, signed, (signed_min, 1), (-5, 1), false),
        (shift, signed, (-1, 0), (0, 63), true),
        (shift, signed, (-1, 1), (0, 63), false),
        (shift, unsigned, (0, 1), (0, 63), true),
        (right_shift, narrow, (0, 255), (0, 7), true),
        (right_shift, narrow, (0, 255), (0, 8), false),
    ] {
        let ranges = SelectedValueRanges {
            register_ranges: [
                (
                    VirtualRegisterId(0),
                    ValueRange::new(left.0, left.1).unwrap(),
                ),
                (
                    VirtualRegisterId(1),
                    ValueRange::new(right.0, right.1).unwrap(),
                ),
            ]
            .into(),
            block_offsets: Default::default(),
            block_entries: Default::default(),
        };
        assert_eq!(
            convert_arithmetic_return(
                target::NativeTarget::macos_arm64(),
                scalar_type,
                operation,
                &ranges,
                |_| {}
            ),
            expected,
            "{operation:?} {scalar_type:?} {left:?} {right:?}"
        );
    }
}

#[test]
fn return_diamond_refuses_arm_boundary_settlements_and_unclaimed_edge_work() {
    let fixture = SelectedIrFixture::linux_arm64();
    let make_return_diamond = |unclaimed_edge_work: bool, settlement_in_then: bool| {
        let taken_edge = EdgeId::new(1).unwrap();
        let other_edge = EdgeId::new(9).unwrap();
        let taken_work = vec![operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Edge(if unclaimed_edge_work {
                other_edge
            } else {
                taken_edge
            }),
            units: 1,
        }];
        let settlements = if settlement_in_then {
            vec![hosted_exit_settlement(1, 0, 3)]
        } else {
            Vec::new()
        };
        function_with_settlements(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, result_origin(3, 2)),
                (2, result_origin(5, 3)),
            ]),
            settlements,
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_zero(1, 0)],
                    fixture.branch_nonzero(
                        2,
                        SelectedSuccessor {
                            work: taken_work,
                            ..successor_with_edge_id(1, 2, taken_edge)
                        },
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.materialize_u64(3, 10, 1)],
                    fixture.return_scalar(4, 1, 3),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![fixture.materialize_u64(5, 20, 2)],
                    fixture.return_scalar(6, 2, 4),
                ),
            ],
        )
    };

    let mut clean = make_return_diamond(false, false);
    assert!(
        run_if_convert(&fixture, &mut clean),
        "return diamond with claimed edge work should convert"
    );

    let mut unclaimed_work = make_return_diamond(true, false);
    assert!(
        !run_if_convert(&fixture, &mut unclaimed_work),
        "must refuse return diamond when taken edge work settles an unclaimed site"
    );

    let mut with_settlement = make_return_diamond(false, true);
    assert!(
        !run_if_convert(&fixture, &mut with_settlement),
        "must refuse return diamond when a return arm holds a boundary settlement"
    );
}

#[test]
fn diamond_refuses_zero_cmp_branch_when_join_reads_live_flags() {
    let fixture = SelectedIrFixture::linux_arm64();
    let branch_nonzero_key = fixture.keys.branch_if_zero.expect("aarch64 cbnz");

    let make_diamond = |join_reads_flags: bool| {
        let join_instructions = if join_reads_flags {
            vec![fixture.instruction(
                7,
                Kind::MaterializeBooleanEqual,
                fixture.keys.materialize_boolean,
                &[5],
            )]
        } else {
            Vec::new()
        };
        let return_register = if join_reads_flags { 5 } else { 4 };
        fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, result_origin(3, 3)),
                (3, result_origin(5, 4)),
                (4, block_parameter_origin(3, 0, 5)),
                (5, result_origin(7, 6)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_zero(1, 1)],
                    SelectedTerminator::ConditionalBranch {
                        instruction: fixture.instruction(
                            2,
                            Kind::BranchIfNonZeroI64,
                            branch_nonzero_key,
                            &[0],
                        ),
                        when_nonzero: successor_from_raw_ids(1, 2, 1),
                        when_zero: successor_from_raw_ids(2, 3, 2),
                    },
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.materialize_u64(3, 11, 2)],
                    fixture.jump_with_bindings(
                        4,
                        3,
                        4,
                        3,
                        vec![register_value_binding_values(2, 3, 4, 5, signed_i64())],
                    ),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![fixture.materialize_u64(5, 22, 3)],
                    fixture.jump_with_bindings(
                        6,
                        3,
                        4,
                        4,
                        vec![register_value_binding_values(3, 4, 4, 5, signed_i64())],
                    ),
                ),
                block_from_raw_ids(
                    3,
                    4,
                    join_instructions,
                    fixture.return_scalar(8, return_register, 5),
                ),
            ],
        )
    };

    let mut flags_dead = make_diamond(false);
    assert!(
        run_if_convert(&fixture, &mut flags_dead),
        "BranchIfNonZeroI64 diamond should convert when join does not read live flags"
    );

    let mut flags_live = make_diamond(true);
    assert!(
        !run_if_convert(&fixture, &mut flags_live),
        "must refuse BranchIfNonZeroI64 diamond when join reads live-on-entry flags"
    );
}

#[test]
fn triangle_refuses_single_arm_mdef_defined_only_in_trailing_flag_group() {
    let fixture = SelectedIrFixture::linux_arm64();
    let make_triangle = |define_after_compare: bool| {
        let compare = fixture.compare_zero(1, 0);
        let initial_materialize = fixture.materialize_u64(2, 1, 1);
        let header_instructions = if define_after_compare {
            vec![compare, initial_materialize]
        } else {
            vec![initial_materialize, compare]
        };
        fixture.function(
            fixture.i64_registers(&[(0, entry_origin(0, 1)), (1, result_origin(2, 2))]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    header_instructions,
                    fixture.branch_nonzero(
                        3,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.materialize_u64(4, 2, 1)],
                    fixture.jump(5, 2, 3, 3),
                ),
                block_from_raw_ids(2, 3, Vec::new(), fixture.return_scalar(6, 1, 4)),
            ],
        )
    };

    let mut before_compare = make_triangle(false);
    assert!(
        run_if_convert(&fixture, &mut before_compare),
        "triangle should convert when single-arm mdef is defined before trailing flag group"
    );

    let mut in_trailing_group = make_triangle(true);
    assert!(
        !run_if_convert(&fixture, &mut in_trailing_group),
        "must refuse triangle when single-arm mdef is only defined inside trailing flag group"
    );
}

#[test]
fn shared_mdef_copy_elision_preserves_pre_branch_value_across_war_overwrite() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::linux_arm64();
    // Header defines d1 = 5, d2 = 99, then branches on v0.
    // Then arm: d2 = CopyI64(d1) (reads pre-branch d1 = 5), then d1 = 10.
    // Else arm: d1 = 20 (d2 remains 99).
    let mut selected_function = fixture.function(
        fixture.i64_registers(&[
            (0, entry_origin(0, 1)),
            (1, result_origin(1, 2)),
            (2, result_origin(2, 3)),
        ]),
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![
                    fixture.materialize_u64(1, 5, 1),
                    fixture.materialize_u64(2, 99, 2),
                    fixture.compare_zero(3, 0),
                ],
                fixture.branch_nonzero(
                    4,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.copy_i64(5, 1, 2), fixture.materialize_u64(6, 10, 1)],
                fixture.jump(7, 3, 4, 3),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![fixture.materialize_u64(8, 20, 1)],
                fixture.jump(9, 3, 4, 4),
            ),
            block_from_raw_ids(3, 4, Vec::new(), fixture.return_scalar(10, 2, 5)),
        ],
    );

    // A shift reading the original d1 keeps its operand when speculated.
    // Reading d1 after the arm writes it would rename the checked operand.
    let obligation = ObligationId::new(1).unwrap();
    let ranges = SelectedValueRanges {
        register_ranges: [(VirtualRegisterId(0), ValueRange::new(0, 63).unwrap())].into(),
        block_offsets: Default::default(),
        block_entries: Default::default(),
    };
    for read_after_write in [false, true] {
        let mut candidate = selected_function.clone();
        let mut shift = fixture.instruction(
            5,
            Kind::ExactShiftRightI64 {
                obligation,
                accepted_fact: facts
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32])),
            },
            fixture.keys.shift_i64,
            &[1, 0, 2],
        );
        shift.provenance.push_obligation(obligation);
        let arm = &mut candidate.blocks[1].instructions;
        arm[0] = shift;
        if read_after_write {
            arm.swap(0, 1);
        }
        let changed = if_convert_diamonds_in(
            &mut candidate,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class,
            IfConvertOptions {
                ranges: Some(&ranges),
                ..Default::default()
            },
        );
        assert_eq!(changed, !read_after_write);
        let shift = candidate
            .instructions()
            .find(|row| row.id == SelectedInstructionId(5))
            .unwrap();
        assert_eq!(shift.operands[0].virtual_register, VirtualRegisterId(1));
    }

    assert!(run_if_convert(&fixture, &mut selected_function));
    let instructions = &selected_function.blocks[0].instructions;
    let first_destination_select_index = instructions
        .iter()
        .position(|instruction| {
            matches!(instruction.kind, Kind::SelectI64 { .. })
                && instruction.operands[2].virtual_register == VirtualRegisterId(1)
        })
        .expect("expected SelectI64 defining d1");
    let second_destination_select_index = instructions
        .iter()
        .position(|instruction| {
            matches!(instruction.kind, Kind::SelectI64 { .. })
                && instruction.operands[2].virtual_register == VirtualRegisterId(2)
        })
        .expect("expected SelectI64 defining d2");
    assert!(first_destination_select_index < second_destination_select_index);
    let true_branch_source_register =
        instructions[second_destination_select_index].operands[0].virtual_register;
    assert_ne!(
        true_branch_source_register,
        VirtualRegisterId(1),
        "SelectI64 for d2 must read a saved pre-branch copy, not d1 after SelectI64 overwrote d1"
    );
    assert!(
        instructions[..first_destination_select_index]
            .iter()
            .any(|instruction| {
                instruction.kind == Kind::CopyI64
                    && instruction.operands[0].virtual_register == VirtualRegisterId(1)
                    && instruction.operands[1].virtual_register == true_branch_source_register
            }),
        "pre-branch CopyI64(d1 -> fresh) must execute before SelectI64 overwrites d1"
    );
}

#[test]
fn diamond_refuses_substituting_multidef_or_spilled_join_parameter() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::linux_arm64();
    let build_case = |redefine_argument_in_join: bool, spill_parameter: bool| {
        let make_binding = || vec![register_value_binding_values(1, 2, 2, 3, signed_i64())];
        let join_instructions = if redefine_argument_in_join {
            vec![fixture.materialize_u64(6, 999, 1)]
        } else {
            Vec::new()
        };
        let local_storage_slots = if spill_parameter {
            vec![local_storage_slot(
                LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(2),
                },
                8,
                8,
            )]
        } else {
            Vec::new()
        };
        fixture.function_with_slots(
            local_storage_slots,
            Vec::new(),
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, result_origin(1, 2)),
                (2, block_parameter_origin(3, 0, 3)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.materialize_u64(1, 5, 1), fixture.compare_zero(2, 0)],
                    fixture.branch_nonzero(
                        3,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    Vec::new(),
                    fixture.jump_with_bindings(4, 3, 4, 3, make_binding()),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    Vec::new(),
                    fixture.jump_with_bindings(5, 3, 4, 4, make_binding()),
                ),
                block_from_raw_ids(3, 4, join_instructions, fixture.return_scalar(7, 2, 5)),
            ],
        )
    };

    // Positive twin: single-def non-spilled argument substitutes into join param.
    let mut clean = build_case(false, false);
    assert!(run_if_convert(&fixture, &mut clean));
    assert!(
        !clean
            .virtual_registers
            .iter()
            .any(|register| register.id == VirtualRegisterId(2)),
        "clean single-def join param should substitute and be removed"
    );

    // A checked use in the join pins its parameter without blocking
    // conversion of the preceding diamond.
    let mut checked = build_case(false, false);
    let obligation = ObligationId::new(1).unwrap();
    let mut shift = fixture.instruction(
        6,
        Kind::ExactShiftRightI64 {
            obligation,
            accepted_fact: facts
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32])),
        },
        fixture.keys.shift_i64,
        &[2, 1, 3],
    );
    shift.provenance.push_obligation(obligation);
    checked
        .virtual_registers
        .push(fixture.i64_register(3, result_origin(6, 4)));
    checked.blocks[3].instructions.push(shift);
    let SelectedTerminator::Return { instruction, .. } = &mut checked.blocks[3].terminator else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = VirtualRegisterId(3);
    assert!(run_if_convert(&fixture, &mut checked));
    assert_eq!(
        checked.blocks[1].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(2)
    );
    assert!(checked.virtual_register(VirtualRegisterId(2)).is_some());

    // Negative twin 1: multi-def argument redefined in join must NOT be substituted.
    let mut multidef = build_case(true, false);
    assert!(run_if_convert(&fixture, &mut multidef));
    assert_eq!(
        terminator_instruction(&multidef.blocks[1].terminator).operands[0].virtual_register,
        VirtualRegisterId(2),
        "join return must keep BlockParameter v2 instead of reading post-redef multi-def v1"
    );

    // Negative twin 2: spill-referenced join param must NOT be substituted/deleted.
    let mut spilled = build_case(false, true);
    assert!(run_if_convert(&fixture, &mut spilled));
    assert!(
        spilled
            .virtual_registers
            .iter()
            .any(|register| register.id == VirtualRegisterId(2)),
        "spill-referenced join param must remain in virtual_registers"
    );
}

#[test]
fn diamond_preserves_jump_work_without_doubling_and_rejects_mismatched_jump_work() {
    let fixture = SelectedIrFixture::linux_arm64();
    let make_work_provenance = |operation_raw: u64, units: u64| {
        let operation_id = OperationId::new(operation_raw).unwrap();
        let mut provenance = SelectedInstructionProvenance::default();
        provenance.push_operation(operation_id);
        provenance.push_work(operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Operation(operation_id),
            units,
        });
        provenance
    };

    let build_case = |else_units: u64| {
        fixture.function(
            fixture.i64_registers(&[(0, entry_origin(0, 1))]),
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
                    Vec::new(),
                    SelectedTerminator::Jump {
                        instruction: fixture.instruction_with_provenance(
                            3,
                            Kind::Jump,
                            fixture.keys.jump,
                            &[],
                            make_work_provenance(10, 1),
                        ),
                        successor: successor_from_raw_ids(3, 4, 3),
                    },
                ),
                block_from_raw_ids(
                    2,
                    3,
                    Vec::new(),
                    SelectedTerminator::Jump {
                        instruction: fixture.instruction_with_provenance(
                            4,
                            Kind::Jump,
                            fixture.keys.jump,
                            &[],
                            make_work_provenance(20, else_units),
                        ),
                        successor: successor_from_raw_ids(3, 4, 4),
                    },
                ),
                block_from_raw_ids(3, 4, Vec::new(), row_return_unit(&fixture, 5, 5)),
            ],
        )
    };

    // Positive twin: equal jump work (1 vs 1 on distinct sites) converts without doubling to 2.
    let mut equal_work = build_case(1);
    assert!(run_if_convert(&fixture, &mut equal_work));
    let jump_provenance = &terminator_instruction(&equal_work.blocks[0].terminator).provenance;
    assert!(jump_provenance.work_settles_only_claimed_sites());
    assert_eq!(
        work_units(jump_provenance.work_slice()),
        1,
        "merging then and else jump work must not double total settled work units"
    );

    // Negative twin: mismatched jump work (1 vs 2) must refuse diamond conversion.
    let mut mismatched_work = build_case(2);
    assert!(
        !run_if_convert(&fixture, &mut mismatched_work),
        "mismatched then vs else jump instruction work must block diamond conversion"
    );

    // Negative twin 2: `inlined_obligations` on header branch must block diamond conversion.
    let mut branch_inlined_obligation = build_case(1);
    cleanup::term_prov_mut(&mut branch_inlined_obligation.blocks[0].terminator)
        .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
    assert!(
        !run_if_convert(&fixture, &mut branch_inlined_obligation),
        "branch carrying inlined_obligations must block diamond conversion"
    );

    // Negative twin 3: `inlined_obligations` on arm jump must block following the arm chain.
    let mut arm_inlined_obligation = build_case(1);
    cleanup::term_prov_mut(&mut arm_inlined_obligation.blocks[1].terminator)
        .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(2).unwrap());
    assert!(
        !run_if_convert(&fixture, &mut arm_inlined_obligation),
        "arm jump carrying inlined_obligations must block diamond conversion"
    );

    // Positive twin 2: one arm's Jump carries folded Operation work while the other arm's
    // Jump carries none, and the work-bearing arm has a surviving pure instruction.
    // Conversion re-homes the folded Operation work onto that arm instruction without
    // dropping or doubling work.
    let mut rehomed = build_case(1);
    cleanup::term_prov_mut(&mut rehomed.blocks[1].terminator).clear_work();
    rehomed
        .virtual_registers
        .push(fixture.i64_register(1, scratch_origin(6, 0)));
    rehomed.blocks[2]
        .instructions
        .push(fixture.materialize_u64(6, 7, 1));
    assert!(
        run_if_convert(&fixture, &mut rehomed),
        "single-arm folded Operation jump work should re-home onto the surviving arm instruction"
    );
    let moved_materialize = rehomed.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.id == SelectedInstructionId(6))
        .expect("else arm instruction should be moved into header");
    assert!(
        moved_materialize
            .provenance
            .work_settles_only_claimed_sites()
    );
    assert_eq!(moved_materialize.provenance.work_slice().len(), 1);
    assert_eq!(moved_materialize.provenance.work_slice()[0].units, 1);
    assert!(
        cleanup::term_prov_mut(&mut rehomed.blocks[0].terminator)
            .work_slice()
            .is_empty(),
        "re-homed arm jump work must not also remain on the header terminator"
    );
}

#[test]
fn resolve_subst_vreg_resolves_chains_longer_than_eight_hops() {
    let mut subst = TrackedVregMap::new();
    for hop in 1u32..=12 {
        subst.insert(VirtualRegisterId(hop), VirtualRegisterId(hop - 1));
    }
    assert_eq!(
        resolve_subst_vreg(&subst, VirtualRegisterId(12)),
        VirtualRegisterId(0),
        "substitution chains deeper than 8 hops must resolve to the root register"
    );
}

#[test]
fn if_convert_guards_early_clobber_and_structural_case_payload_param_subst() {
    let fixture = SelectedIrFixture::linux_arm64();
    let branch_row = fixture.row(fixture.keys.conditional_branch);

    let build_diamond = |early_clobber_arm: bool, use_parameter_in_case_payload: bool| {
        let join_parameter = VirtualRegisterId(3);
        let make_binding = |argument: u32, argument_value: u64| {
            register_value_binding_values(argument, argument_value, 3, 10, unsigned_u64())
        };
        let header = block_from_raw_ids(
            0,
            1,
            Vec::new(),
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(1),
                    Kind::BranchIfNonZeroI64,
                    fixture.keys.conditional_branch,
                    vec![SelectedOperand {
                        early_clobber: early_clobber_arm,
                        ..plain_register_operand(
                            0,
                            VirtualRegisterId(0),
                            RegisterOperandAccess::Use,
                            fixture.gpr_class,
                        )
                    }]
                    .into(),
                    branch_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let join_block = block_from_raw_ids(
            3,
            4,
            Vec::new(),
            if use_parameter_in_case_payload {
                SelectedTerminator::Jump {
                    instruction: fixture.instruction(6, Kind::Jump, fixture.keys.jump, &[]),
                    successor: SelectedSuccessor {
                        structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                            source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                place: PlaceId::new(1).unwrap(),
                                pointer: join_parameter,
                                byte_size: 8,
                            },
                            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                            case_tag: 0,
                            payloads: Vec::new(),
                            cleanup_actions: Vec::new(),
                        }),
                        ..successor_from_raw_ids(4, 5, 5)
                    },
                }
            } else {
                row_return_unit(&fixture, 6, 5)
            },
        );
        let mut blocks = vec![
            header,
            block_from_raw_ids(
                1,
                2,
                vec![fixture.materialize_u64(2, 11, 1)],
                fixture.jump_with_bindings(3, 3, 4, 3, vec![make_binding(1, 2)]),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![fixture.materialize_u64(4, 22, 2)],
                fixture.jump_with_bindings(5, 3, 4, 4, vec![make_binding(2, 3)]),
            ),
            join_block,
        ];
        if use_parameter_in_case_payload {
            blocks.push(block_from_raw_ids(
                4,
                5,
                Vec::new(),
                row_return_unit(&fixture, 7, 6),
            ));
        }
        fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, result_origin(2, 2)),
                (2, result_origin(4, 3)),
                (3, block_parameter_origin(3, 0, 10)),
            ]),
            blocks,
        )
    };

    // Negative: early_clobber operand in an arm instruction blocks diamond conversion.
    let mut early_clobber = build_diamond(true, false);
    assert!(
        !run_if_convert(&fixture, &mut early_clobber),
        "early_clobber operand in arm instruction must block if-conversion"
    );

    // Positive + structural-transport guard: diamond converts, but join_param (v3) is NOT
    // substituted away because it is referenced by a downstream structural case dispatch.
    let mut structural = build_diamond(false, true);
    assert!(run_if_convert(&fixture, &mut structural));
    assert!(
        structural
            .virtual_registers
            .iter()
            .any(|register| register.id == VirtualRegisterId(3)),
        "block parameter used in structural case transport must remain declared and bound"
    );
}

#[test]
fn if_convert_guards_header_boundary_settlements_at_trailing_flag_group() {
    let fixture = SelectedIrFixture::linux_arm64();
    let build_diamond = |return_diamond: bool, header_settlement_index: Option<u32>| {
        let arm_terminator = |instruction_id: u32, edge: u64| {
            if return_diamond {
                row_return_unit(&fixture, instruction_id, edge)
            } else {
                fixture.jump(instruction_id, 3, 4, edge)
            }
        };
        let mut blocks = vec![
            block_from_raw_ids(
                0,
                1,
                vec![fixture.materialize_u64(0, 7, 1), fixture.compare_zero(1, 0)],
                fixture.branch_nonzero(
                    2,
                    successor_from_raw_ids(1, 2, 1),
                    successor_from_raw_ids(2, 3, 2),
                ),
            ),
            block_from_raw_ids(
                1,
                2,
                vec![fixture.materialize_u64(3, 1, 2)],
                arm_terminator(4, 3),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![fixture.materialize_u64(5, 2, 3)],
                arm_terminator(6, 4),
            ),
        ];
        if !return_diamond {
            blocks.push(block_from_raw_ids(
                3,
                4,
                Vec::new(),
                row_return_unit(&fixture, 7, 5),
            ));
        }
        let settlements = header_settlement_index
            .map(|index| hosted_exit_settlement(0, index, 1))
            .into_iter()
            .collect();
        function_with_settlements(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, result_origin(0, 2)),
                (2, result_origin(3, 3)),
                (3, result_origin(5, 4)),
            ]),
            settlements,
            blocks,
        )
    };

    for (label, return_diamond) in [("return diamond", true), ("normal diamond", false)] {
        // Positive: header settlement BEFORE trailing_flag_group_start (index 0 < 1) converts cleanly.
        let mut before = build_diamond(return_diamond, Some(0));
        assert!(
            run_if_convert(&fixture, &mut before),
            "{label} with header settlement before trailing_flag_group_start should convert"
        );

        // Negative: header settlement AT trailing_flag_group_start (index 1) must block conversion.
        let mut at_group = build_diamond(return_diamond, Some(1));
        assert!(
            !run_if_convert(&fixture, &mut at_group),
            "{label} with header settlement at trailing_flag_group_start must refuse conversion"
        );
    }
}

#[test]
fn ordered_difference_exact_subtract_if_converts_only_for_compared_pair_own_obligation() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::macos_arm64();
    let obligation_then = ObligationId::new(10).unwrap();
    let obligation_else = ObligationId::new(11).unwrap();
    let obligation_extra = ObligationId::new(12).unwrap();
    let fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([0u8; 32]));

    let build = |use_unrelated_operand: bool, extra_obligation: bool| {
        let mut then_provenance = SelectedInstructionProvenance::default();
        then_provenance.push_obligation(obligation_then);
        if extra_obligation {
            then_provenance.push_obligation(obligation_extra);
        }
        let mut else_provenance = SelectedInstructionProvenance::default();
        else_provenance.push_obligation(obligation_else);

        let then_rhs = if use_unrelated_operand { 2 } else { 1 };
        fixture.function(
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, entry_origin(2, 3)),
                (3, result_origin(2, 4)),
                (4, result_origin(4, 5)),
            ]),
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_i64(0, 0, 1)],
                    fixture.branch_u64_greater_or_equal(
                        1,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.instruction_with_provenance(
                        2,
                        Kind::ExactSubtractI64 {
                            obligation: obligation_then,
                            accepted_fact: fact,
                        },
                        fixture.keys.subtract_i64,
                        &[0, then_rhs, 3],
                        then_provenance,
                    )],
                    fixture.return_scalar(3, 3, 3),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![fixture.instruction_with_provenance(
                        4,
                        Kind::ExactSubtractI64 {
                            obligation: obligation_else,
                            accepted_fact: fact,
                        },
                        fixture.keys.subtract_i64,
                        &[1, 0, 4],
                        else_provenance,
                    )],
                    fixture.return_scalar(5, 4, 4),
                ),
            ],
        )
    };

    let mut ordered = build(false, false);
    assert!(
        run_if_convert(&fixture, &mut ordered),
        "ordered difference ExactSubtractI64 over the compared pair should if-convert"
    );
    assert!(
        ordered.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::SelectI64 { .. }))
    );

    let mut unrelated = build(true, false);
    assert!(
        !run_if_convert(&fixture, &mut unrelated),
        "ExactSubtractI64 over unrelated operands must stay un-hoisted"
    );

    let mut extra = build(false, true);
    assert!(
        !run_if_convert(&fixture, &mut extra),
        "ExactSubtractI64 with an extra unrelated obligation must stay un-hoisted"
    );
}

#[test]
fn ordered_difference_exact_subtract_if_converts_narrow_u8_pair_and_rejects_mismatched_types() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::macos_arm64();
    let obligation_then = ObligationId::new(20).unwrap();
    let obligation_else = ObligationId::new(21).unwrap();
    let fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([0u8; 32]));
    let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u16_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());

    let build = |output_type: ScalarType| {
        let mut then_provenance = SelectedInstructionProvenance::default();
        then_provenance.push_obligation(obligation_then);
        let mut else_provenance = SelectedInstructionProvenance::default();
        else_provenance.push_obligation(obligation_else);

        let mut registers = fixture.i64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, result_origin(2, 3)),
            (3, result_origin(4, 4)),
        ]);
        registers[0].scalar_type = u8_type;
        registers[1].scalar_type = u8_type;
        registers[2].scalar_type = output_type;
        registers[3].scalar_type = output_type;

        fixture.function(
            registers,
            vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_i64(0, 0, 1)],
                    fixture.branch_u64_greater_or_equal(
                        1,
                        successor_from_raw_ids(1, 2, 1),
                        successor_from_raw_ids(2, 3, 2),
                    ),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.instruction_with_provenance(
                        2,
                        Kind::ExactSubtractI64 {
                            obligation: obligation_then,
                            accepted_fact: fact,
                        },
                        fixture.keys.subtract_i64,
                        &[0, 1, 2],
                        then_provenance,
                    )],
                    fixture.return_scalar(3, 2, 3),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![fixture.instruction_with_provenance(
                        4,
                        Kind::ExactSubtractI64 {
                            obligation: obligation_else,
                            accepted_fact: fact,
                        },
                        fixture.keys.subtract_i64,
                        &[1, 0, 3],
                        else_provenance,
                    )],
                    fixture.return_scalar(5, 3, 4),
                ),
            ],
        )
    };

    let mut narrow_u8 = build(u8_type);
    assert!(
        run_if_convert(&fixture, &mut narrow_u8),
        "narrow u8 ordered difference ExactSubtractI64 should if-convert"
    );
    assert!(
        narrow_u8.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::SelectI64 { .. }))
    );

    let mut mismatched = build(u16_type);
    assert!(
        !run_if_convert(&fixture, &mut mismatched),
        "mismatched output scalar type must stay un-hoisted"
    );
}
