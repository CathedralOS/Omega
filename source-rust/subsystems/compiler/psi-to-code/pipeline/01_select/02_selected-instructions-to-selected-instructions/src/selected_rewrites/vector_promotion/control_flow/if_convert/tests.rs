// Unit tests for diamond if-conversion and substitution target tracking.

use super::super::fixtures::*;
use super::arm_lowering_and_branch_extract::*;
use super::diamond_rewrite::*;
use super::*;
use operation_evidence::value_ranges::ValueRange;
use operation_operands::values::ValueBinding;
use selected_instructions::SelectedValueRanges;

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
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Boundary {
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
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
    let mut a = SmallVregSet::new();
    let mut b = SmallVregSet::new();
    for id in [7u32, 2, 5, 2, 9] {
        a.insert(VirtualRegisterId(id));
    }
    assert!(a.buf.overflow.is_empty());
    assert_eq!(
        a.as_slice(),
        &[
            VirtualRegisterId(2),
            VirtualRegisterId(5),
            VirtualRegisterId(7),
            VirtualRegisterId(9),
        ]
    );
    for id in [9u32, 5, 2, 7] {
        b.insert(VirtualRegisterId(id));
    }
    assert!(!a.has_symmetric_difference(&b));
    assert!(a.all_symmetric_difference(&b, |_| false));

    // Spill past SMALL_VREG_INLINE_CAP (8) while inserting out of order and with duplicates.
    for id in [100u32, 50, 1, 80, 60, 40, 30, 50, 20] {
        a.insert(VirtualRegisterId(id));
    }
    assert!(!a.buf.overflow.is_empty());
    assert_eq!(a.len(), 12);
    assert!(a.as_slice().windows(2).all(|w| w[0] < w[1]));
    assert!(a.contains(&VirtualRegisterId(1)));
    assert!(a.contains(&VirtualRegisterId(100)));
    assert!(!a.contains(&VirtualRegisterId(99)));

    // Symmetric difference against b = {2, 5, 7, 9} is {1, 20, 30, 40, 50, 60, 80, 100}.
    assert!(a.has_symmetric_difference(&b));
    let mut seen = Vec::new();
    assert!(a.all_symmetric_difference(&b, |v| {
        seen.push(v.0);
        true
    }));
    assert_eq!(seen, vec![1, 20, 30, 40, 50, 60, 80, 100]);
    assert!(!a.all_symmetric_difference(&b, |v| v.0 != 60));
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
    for i in 2u32..12u32 {
        remap.insert(VirtualRegisterId(1000 + i), VirtualRegisterId(2000 + i));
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

fn test_i64_scalar() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64"))
}

fn test_vreg(id: u32, class: RegisterClassId, origin: VirtualRegisterOrigin) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: test_i64_scalar(),
        class,
        origin,
        entry_fixed_view: None,
        definition_site: None,
    }
}

fn test_function(
    virtual_registers: Vec<VirtualRegister>,
    boundary_settlements: Vec<selected_instructions::SelectedBoundarySettlement>,
    blocks: Vec<SelectedBlock>,
) -> SelectedFunction {
    SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements,
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(blocks),
    }
}

fn convert_arithmetic_return(
    target: target::NativeTarget,
    scalar_type: ScalarType,
    kind: SelectedInstructionKind,
    ranges: &SelectedValueRanges,
    prepare: impl FnOnce(&mut SelectedFunction),
) -> bool {
    use SelectedInstructionKind as Kind;
    use selected_instruction_analyses::rewriting::instruction;
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let row = |id, operation, key, operands: &[VirtualRegisterId]| {
        instruction(
            SelectedInstructionId(id),
            operation,
            environment.constraint(key).unwrap(),
            operands,
        )
    };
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
        | Kind::ExactShiftRightU64 { .. } => keys.shift_i64,
        Kind::ExactSubtractI64 { .. } => keys.subtract_i64,
        Kind::ExactAddI64Immediate { .. } => keys.add_i64_immediate,
        Kind::ExactMultiplyI64 { .. } => keys.multiply_i64,
        Kind::ExactDivideU64 { .. } => keys.divide_u64,
        Kind::ExactDivideI64 { .. } | Kind::WrappingDivideI64 { .. } => keys.divide_i64,
        Kind::ExactRemainderI64 { .. } => keys.remainder_i64,
        Kind::MultiplyHighI64 => keys.remainder_u64,
        Kind::Load64 { .. } => keys.load64.unwrap(),
        Kind::ExactAddI64 { .. }
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. } => keys.add_i64,
        _ => panic!("unexpected arithmetic fixture {kind:?}"),
    };
    let mut arm = if matches!(
        kind,
        Kind::ExactAddI64Immediate { .. } | Kind::Load64 { .. }
    ) {
        row(2, kind, key, &[input, output])
    } else {
        row(2, kind, key, &[input, right, output])
    };
    let carries_obligation = !matches!(
        kind,
        Kind::Bmi2WrappingShiftI64 { .. } | Kind::MultiplyHighI64 | Kind::Load64 { .. }
    );
    if carries_obligation {
        arm.provenance
            .obligations
            .push(semantic_vocabulary::ObligationId::new(1).unwrap());
    }
    let mut function = test_function(
        vec![
            plain_virtual_register(input, general, scalar_type, entry_origin(0, 1)),
            plain_virtual_register(right, general, scalar_type, entry_origin(1, 2)),
            plain_virtual_register(output, general, scalar_type, result_origin(2, 3)),
        ],
        vec![],
        vec![
            block_from_raw_ids(
                0,
                1,
                vec![row(
                    0,
                    Kind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[input],
                )],
                SelectedTerminator::ConditionalBranch {
                    instruction: row(
                        1,
                        Kind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_nonzero: successor_from_raw_ids(1, 2, 1),
                    when_zero: successor_from_raw_ids(2, 3, 2),
                },
            ),
            block_from_raw_ids(
                1,
                2,
                vec![arm],
                return_terminator(row(3, Kind::ReturnScalar, keys.return_i64, &[output]), 3),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![],
                return_terminator(row(4, Kind::ReturnScalar, keys.return_i64, &[input]), 4),
            ),
        ],
    );
    prepare(&mut function);
    ranges.verify_for_function(&function).unwrap();
    let mut scratch = IfConvertScratch::default();
    let converted = if_convert_diamonds_in(
        &mut function,
        &environment,
        &keys,
        general,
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
        assert!(function.instructions().any(|row| row.kind == kind
            && (!carries_obligation
                || row.provenance.obligations
                    == [semantic_vocabulary::ObligationId::new(1).unwrap()])));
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
    let product = SelectedInstructionKind::MultiplyHighI64;
    assert!(convert_arithmetic_return(
        target,
        test_i64_scalar(),
        product,
        &ranges,
        |_| {}
    ));
    assert!(!convert_arithmetic_return(
        target,
        test_i64_scalar(),
        product,
        &ranges,
        |function| {
            function.blocks[1].instructions[0]
                .provenance
                .obligations
                .push(semantic_vocabulary::ObligationId::new(1).unwrap());
        }
    ));
    assert!(!convert_arithmetic_return(
        target,
        test_i64_scalar(),
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        &ranges,
        |_| {}
    ));
}

#[test]
fn exact_shift_speculation_requires_a_header_count_and_untied_operands() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::instructions::Bmi2ShiftDirection;
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]);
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
                    test_i64_scalar(),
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
            test_i64_scalar(),
            shift,
            &counts(0, 63, true),
            |function| {
                function.blocks[1].instructions[0]
                    .provenance
                    .obligations
                    .push(semantic_vocabulary::ObligationId::new(2).unwrap());
            }
        ));
    }
    assert!(!convert_arithmetic_return(
        x86_target,
        test_i64_scalar(),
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
        test_i64_scalar(),
        arm_shift,
        &counts(0, 63, true),
        |_| {}
    ));
    assert!(convert_arithmetic_return(
        x86_target,
        test_i64_scalar(),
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
        test_i64_scalar(),
        arm_shift,
        &local_count,
        |function| {
            let environment =
                register_environment::baseline_target_register_environment(arm_target).unwrap();
            let keys = environment.selected_keys();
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
            let copy = selected_instruction_analyses::rewriting::instruction(
                SelectedInstructionId(5),
                Kind::CopyI64,
                environment.constraint(keys.copy_i64).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            );
            let arm = &mut function.blocks[1].instructions;
            arm.push(copy);
            arm.swap(0, 1);
        }
    ));
}

#[test]
fn exact_subtraction_combines_header_order_with_carrier_bounds() {
    use operation_evidence::value_ranges::ValueOrder;
    use selected_instructions::SelectedValueOrder;

    let target = target::NativeTarget::macos_arm64();
    let subtract = SelectedInstructionKind::ExactSubtractI64 {
        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
        accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]),
    };
    let signed = test_i64_scalar();
    let unsigned = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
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
                .obligations
                .push(semantic_vocabulary::ObligationId::new(2).unwrap());
        }
    ));
}

#[test]
fn exact_arithmetic_speculation_checks_signed_unsigned_and_narrow_endpoints() {
    use SelectedInstructionKind as Kind;
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]);
    let add = Kind::ExactAddI64 {
        obligation,
        accepted_fact,
    };
    let subtract = Kind::ExactSubtractI64 {
        obligation,
        accepted_fact,
    };
    let add_one = Kind::ExactAddI64Immediate {
        immediate: IntegerValue::Unsigned(1),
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
    let signed = test_i64_scalar();
    let unsigned = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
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
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();

    let make_return_diamond = |unclaimed_edge_work: bool, settlement_in_then: bool| {
        let taken_edge = semantic_vocabulary::EdgeId::new(1).unwrap();
        let other_edge = semantic_vocabulary::EdgeId::new(9).unwrap();
        let taken_work = vec![operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Edge(if unclaimed_edge_work {
                other_edge
            } else {
                taken_edge
            }),
            units: 1,
        }];
        let header = block_from_raw_ids(
            0,
            1,
            vec![instruction_from_constraint_row(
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
                cmp_row,
            )],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    br_row,
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    work: taken_work,
                    ..successor_with_edge_id(1, 2, taken_edge)
                },
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(3),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(10),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(1),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    (vec![SelectedOperand {
                        fixed_view: ret_row.operands[0].fixed_view,
                        ..plain_register_operand(
                            0,
                            VirtualRegisterId(1),
                            RegisterOperandAccess::Use,
                            gpr,
                        )
                    }])
                    .into(),
                    ret_row,
                ),
                3,
            ),
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(5),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(20),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(2),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(6),
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    (vec![SelectedOperand {
                        fixed_view: ret_row.operands[0].fixed_view,
                        ..plain_register_operand(
                            0,
                            VirtualRegisterId(2),
                            RegisterOperandAccess::Use,
                            gpr,
                        )
                    }])
                    .into(),
                    ret_row,
                ),
                4,
            ),
        );
        let settlements = if settlement_in_then {
            vec![selected_instructions::SelectedBoundarySettlement {
                block: SelectedBlockId(1),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            }]
        } else {
            Vec::new()
        };
        test_function(
            vec![
                test_vreg(0, gpr, entry_origin(0, 1)),
                test_vreg(1, gpr, result_origin(3, 2)),
                test_vreg(2, gpr, result_origin(5, 3)),
            ],
            settlements,
            vec![header, then_block, else_block],
        )
    };

    let mut clean = make_return_diamond(false, false);
    assert!(
        if_convert_diamonds(&mut clean, &env, &keys, gpr),
        "return diamond with claimed edge work should convert"
    );

    let mut unclaimed_work = make_return_diamond(true, false);
    assert!(
        !if_convert_diamonds(&mut unclaimed_work, &env, &keys, gpr),
        "must refuse return diamond when taken edge work settles an unclaimed site"
    );

    let mut with_settlement = make_return_diamond(false, true);
    assert!(
        !if_convert_diamonds(&mut with_settlement, &env, &keys, gpr),
        "must refuse return diamond when a return arm holds a boundary settlement"
    );
}

#[test]
fn diamond_refuses_zero_cmp_branch_when_join_reads_live_flags() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let br_nz_key = keys.branch_if_zero.expect("aarch64 cbnz");
    let br_nz_row = env.constraint(br_nz_key).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

    let make_diamond = |join_reads_flags: bool| {
        let header = block_from_raw_ids(
            0,
            1,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(1),
                    RegisterOperandAccess::Use,
                    gpr,
                )])
                .into(),
                cmp_row,
            )],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::BranchIfNonZeroI64,
                    br_nz_key,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(0),
                        RegisterOperandAccess::Use,
                        gpr,
                    )])
                    .into(),
                    br_nz_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(3),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(2),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(3).unwrap(),
                            parameter: ValueId::new(5).unwrap(),
                            scalar_type: test_i64_scalar(),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(2),
                            parameter: VirtualRegisterId(4),
                        },
                    }],
                    ..successor_from_raw_ids(3, 4, 3)
                },
            },
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(5),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(22),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(3),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(6),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(4).unwrap(),
                            parameter: ValueId::new(5).unwrap(),
                            scalar_type: test_i64_scalar(),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(3),
                            parameter: VirtualRegisterId(4),
                        },
                    }],
                    ..successor_from_raw_ids(3, 4, 4)
                },
            },
        );
        let join_insts = if join_reads_flags {
            vec![instruction_from_constraint_row(
                SelectedInstructionId(7),
                SelectedInstructionKind::MaterializeBooleanEqual,
                keys.materialize_boolean,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(5),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_bool_row,
            )]
        } else {
            Vec::new()
        };
        let join_block = block_from_raw_ids(
            3,
            4,
            join_insts,
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(8),
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    (vec![SelectedOperand {
                        fixed_view: ret_row.operands[0].fixed_view,
                        ..plain_register_operand(
                            0,
                            if join_reads_flags {
                                VirtualRegisterId(5)
                            } else {
                                VirtualRegisterId(4)
                            },
                            RegisterOperandAccess::Use,
                            gpr,
                        )
                    }])
                    .into(),
                    ret_row,
                ),
                5,
            ),
        );
        test_function(
            vec![
                test_vreg(0, gpr, entry_origin(0, 1)),
                test_vreg(1, gpr, entry_origin(1, 2)),
                test_vreg(2, gpr, result_origin(3, 3)),
                test_vreg(3, gpr, result_origin(5, 4)),
                test_vreg(
                    4,
                    gpr,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(5).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(5, gpr, result_origin(7, 6)),
            ],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        )
    };

    let mut flags_dead = make_diamond(false);
    assert!(
        if_convert_diamonds(&mut flags_dead, &env, &keys, gpr),
        "BranchIfNonZeroI64 diamond should convert when join does not read live flags"
    );

    let mut flags_live = make_diamond(true);
    assert!(
        !if_convert_diamonds(&mut flags_live, &env, &keys, gpr),
        "must refuse BranchIfNonZeroI64 diamond when join reads live-on-entry flags"
    );
}

#[test]
fn triangle_refuses_single_arm_mdef_defined_only_in_trailing_flag_group() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let make_triangle = |def_after_compare: bool| {
        let comparison_instruction = instruction_from_constraint_row(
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
            cmp_row,
        );
        let initial_materialization = instruction_from_constraint_row(
            SelectedInstructionId(2),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            keys.materialize_i64,
            (vec![plain_register_operand(
                0,
                VirtualRegisterId(1),
                RegisterOperandAccess::Def,
                gpr,
            )])
            .into(),
            mat_row,
        );
        let header_instructions = if def_after_compare {
            vec![comparison_instruction, initial_materialization]
        } else {
            vec![initial_materialization, comparison_instruction]
        };
        let header = block_from_raw_ids(
            0,
            1,
            header_instructions,
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    br_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(4),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(1),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: successor_from_raw_ids(2, 3, 3),
            },
        );
        let join_block = block_from_raw_ids(
            2,
            3,
            Vec::new(),
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(6),
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    (vec![SelectedOperand {
                        fixed_view: ret_row.operands[0].fixed_view,
                        ..plain_register_operand(
                            0,
                            VirtualRegisterId(1),
                            RegisterOperandAccess::Use,
                            gpr,
                        )
                    }])
                    .into(),
                    ret_row,
                ),
                4,
            ),
        );
        test_function(
            vec![
                test_vreg(0, gpr, entry_origin(0, 1)),
                test_vreg(1, gpr, result_origin(2, 2)),
            ],
            Vec::new(),
            vec![header, then_block, join_block],
        )
    };

    let mut before_compare = make_triangle(false);
    assert!(
        if_convert_diamonds(&mut before_compare, &env, &keys, gpr),
        "triangle should convert when single-arm mdef is defined before trailing flag group"
    );

    let mut in_trailing_group = make_triangle(true);
    assert!(
        !if_convert_diamonds(&mut in_trailing_group, &env, &keys, gpr),
        "must refuse triangle when single-arm mdef is only defined inside trailing flag group"
    );
}

#[test]
fn shared_mdef_copy_elision_preserves_pre_branch_value_across_war_overwrite() {
    let selection_environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = selection_environment.selected_keys();
    let integer_register_class = selection_environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let comparison_constraint = selection_environment
        .constraint(keys.compare_i64_zero)
        .unwrap();
    let branch_constraint = selection_environment
        .constraint(keys.conditional_branch)
        .unwrap();
    let materialization_constraint = selection_environment
        .constraint(keys.materialize_i64)
        .unwrap();
    let copy_constraint = selection_environment.constraint(keys.copy_i64).unwrap();
    let jump_constraint = selection_environment.constraint(keys.jump).unwrap();
    let return_constraint = selection_environment.constraint(keys.return_i64).unwrap();

    let register_operand =
        |operand_index: u16, register_index: u32, access: RegisterOperandAccess| {
            plain_register_operand(
                operand_index,
                VirtualRegisterId(register_index),
                access,
                integer_register_class,
            )
        };
    let materialize_integer =
        |instruction_index: u32, destination_register: u32, immediate_value: u128| {
            instruction_from_constraint_row(
                SelectedInstructionId(instruction_index),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(immediate_value),
                },
                keys.materialize_i64,
                vec![register_operand(
                    0,
                    destination_register,
                    RegisterOperandAccess::Def,
                )]
                .into(),
                materialization_constraint,
            )
        };
    let jump_terminator = |instruction_index: u32,
                           selected_target_block: u32,
                           source_target_block: u64,
                           psi_edge: u64| SelectedTerminator::Jump {
        instruction: instruction_from_constraint_row(
            SelectedInstructionId(instruction_index),
            SelectedInstructionKind::Jump,
            keys.jump,
            Default::default(),
            jump_constraint,
        ),
        successor: successor_from_raw_ids(selected_target_block, source_target_block, psi_edge),
    };

    // Header defines d1 = 5, d2 = 99, then branches on v0.
    let header = block_from_raw_ids(
        0,
        1,
        vec![
            materialize_integer(1, 1, 5),
            materialize_integer(2, 2, 99),
            instruction_from_constraint_row(
                SelectedInstructionId(3),
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                vec![register_operand(0, 0, RegisterOperandAccess::Use)].into(),
                comparison_constraint,
            ),
        ],
        SelectedTerminator::ConditionalBranch {
            instruction: instruction_from_constraint_row(
                SelectedInstructionId(4),
                SelectedInstructionKind::ConditionalBranchNonZero,
                keys.conditional_branch,
                Default::default(),
                branch_constraint,
            ),
            when_nonzero: successor_from_raw_ids(1, 2, 1),
            when_zero: successor_from_raw_ids(2, 3, 2),
        },
    );
    // Then arm: d2 = CopyI64(d1) (reads pre-branch d1 = 5), then d1 = 10.
    let then_block = block_from_raw_ids(
        1,
        2,
        vec![
            instruction_from_constraint_row(
                SelectedInstructionId(5),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                (vec![
                    register_operand(0, 1, RegisterOperandAccess::Use),
                    register_operand(1, 2, RegisterOperandAccess::Def),
                ])
                .into(),
                copy_constraint,
            ),
            materialize_integer(6, 1, 10),
        ],
        jump_terminator(7, 3, 4, 3),
    );
    // Else arm: d1 = 20 (d2 remains 99).
    let else_block = block_from_raw_ids(
        2,
        3,
        vec![materialize_integer(8, 1, 20)],
        jump_terminator(9, 3, 4, 4),
    );
    let join_block = block_from_raw_ids(
        3,
        4,
        Vec::new(),
        return_terminator(
            instruction_from_constraint_row(
                SelectedInstructionId(10),
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                (vec![SelectedOperand {
                    fixed_view: return_constraint.operands[0].fixed_view,
                    ..plain_register_operand(
                        0,
                        VirtualRegisterId(2),
                        RegisterOperandAccess::Use,
                        integer_register_class,
                    )
                }])
                .into(),
                return_constraint,
            ),
            5,
        ),
    );

    let mut selected_function = test_function(
        vec![
            test_vreg(0, integer_register_class, entry_origin(0, 1)),
            test_vreg(1, integer_register_class, result_origin(1, 2)),
            test_vreg(2, integer_register_class, result_origin(2, 3)),
        ],
        Vec::new(),
        vec![header, then_block, else_block, join_block],
    );

    // A shift reading the original d1 keeps its operand when speculated.
    // Reading d1 after the arm writes it would rename the checked operand.
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let ranges = SelectedValueRanges {
        register_ranges: [(VirtualRegisterId(0), ValueRange::new(0, 63).unwrap())].into(),
        block_offsets: Default::default(),
        block_entries: Default::default(),
    };
    for read_after_write in [false, true] {
        let mut candidate = selected_function.clone();
        let mut shift = selected_instruction_analyses::rewriting::instruction(
            SelectedInstructionId(5),
            SelectedInstructionKind::ExactShiftRightI64 {
                obligation,
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [2; 32],
                ),
            },
            selection_environment.constraint(keys.shift_i64).unwrap(),
            &[
                VirtualRegisterId(1),
                VirtualRegisterId(0),
                VirtualRegisterId(2),
            ],
        );
        shift.provenance.obligations.push(obligation);
        let arm = &mut candidate.blocks[1].instructions;
        arm[0] = shift;
        if read_after_write {
            arm.swap(0, 1);
        }
        let changed = if_convert_diamonds_in(
            &mut candidate,
            &selection_environment,
            &keys,
            integer_register_class,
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

    assert!(if_convert_diamonds(
        &mut selected_function,
        &selection_environment,
        &keys,
        integer_register_class
    ));
    let instructions = &selected_function.blocks[0].instructions;
    let first_destination_select_index = instructions
        .iter()
        .position(|instruction| {
            matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. })
                && instruction.operands[2].virtual_register == VirtualRegisterId(1)
        })
        .expect("expected SelectI64 defining d1");
    let second_destination_select_index = instructions
        .iter()
        .position(|instruction| {
            matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. })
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
                instruction.kind == SelectedInstructionKind::CopyI64
                    && instruction.operands[0].virtual_register == VirtualRegisterId(1)
                    && instruction.operands[1].virtual_register == true_branch_source_register
            }),
        "pre-branch CopyI64(d1 -> fresh) must execute before SelectI64 overwrites d1"
    );
}

#[test]
fn diamond_refuses_substituting_multidef_or_spilled_join_parameter() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let register_operand =
        |operand_index: u16, register_index: u32, access: RegisterOperandAccess| {
            plain_register_operand(
                operand_index,
                VirtualRegisterId(register_index),
                access,
                gpr,
            )
        };
    let materialize_integer =
        |instruction_index: u32, destination_register: u32, immediate_value: u128| {
            instruction_from_constraint_row(
                SelectedInstructionId(instruction_index),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(immediate_value),
                },
                keys.materialize_i64,
                vec![register_operand(
                    0,
                    destination_register,
                    RegisterOperandAccess::Def,
                )]
                .into(),
                mat_row,
            )
        };

    let build_case = |redef_arg_in_join: bool, spill_param: bool| {
        let arg_v = VirtualRegisterId(1);
        let param_v = VirtualRegisterId(2);
        let mk_binding = || {
            vec![SelectedValueBinding {
                semantic: operation_operands::values::ValueBinding {
                    argument: ValueId::new(2).unwrap(),
                    parameter: ValueId::new(3).unwrap(),
                    scalar_type: test_i64_scalar(),
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg_v,
                    parameter: param_v,
                },
            }]
        };
        let header = block_from_raw_ids(
            0,
            1,
            vec![
                materialize_integer(1, 1, 5),
                instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    vec![register_operand(0, 0, RegisterOperandAccess::Use)].into(),
                    cmp_row,
                ),
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    br_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: mk_binding(),
                    ..successor_from_raw_ids(3, 4, 3)
                },
            },
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: mk_binding(),
                    ..successor_from_raw_ids(3, 4, 4)
                },
            },
        );
        let join_insts = if redef_arg_in_join {
            vec![materialize_integer(6, 1, 999)]
        } else {
            Vec::new()
        };
        let join_block = block_from_raw_ids(
            3,
            4,
            join_insts,
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(7),
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    (vec![SelectedOperand {
                        fixed_view: ret_row.operands[0].fixed_view,
                        ..plain_register_operand(0, param_v, RegisterOperandAccess::Use, gpr)
                    }])
                    .into(),
                    ret_row,
                ),
                5,
            ),
        );
        let mut func = test_function(
            vec![
                test_vreg(0, gpr, entry_origin(0, 1)),
                test_vreg(1, gpr, result_origin(1, 2)),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 0,
                    },
                ),
            ],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        );
        if spill_param {
            std::sync::Arc::make_mut(&mut func.contracts)
                .local_storage_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill { register: param_v },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill { register: param_v },
                    ),
                });
        }
        func
    };

    // Positive twin: single-def non-spilled argument substitutes into join param.
    let mut clean = build_case(false, false);
    assert!(if_convert_diamonds(&mut clean, &env, &keys, gpr));
    assert!(
        !clean
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(2)),
        "clean single-def join param should substitute and be removed"
    );

    // A checked use in the join pins its parameter without blocking
    // conversion of the preceding diamond.
    let mut checked = build_case(false, false);
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let mut shift = selected_instruction_analyses::rewriting::instruction(
        SelectedInstructionId(6),
        SelectedInstructionKind::ExactShiftRightI64 {
            obligation,
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]),
        },
        env.constraint(keys.shift_i64).unwrap(),
        &[
            VirtualRegisterId(2),
            VirtualRegisterId(1),
            VirtualRegisterId(3),
        ],
    );
    shift.provenance.obligations.push(obligation);
    checked
        .virtual_registers
        .push(test_vreg(3, gpr, result_origin(6, 4)));
    checked.blocks[3].instructions.push(shift);
    let SelectedTerminator::Return { instruction, .. } = &mut checked.blocks[3].terminator else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = VirtualRegisterId(3);
    assert!(if_convert_diamonds(&mut checked, &env, &keys, gpr));
    assert_eq!(
        checked.blocks[1].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(2)
    );
    assert!(checked.virtual_register(VirtualRegisterId(2)).is_some());

    // Negative twin 1: multi-def argument redefined in join must NOT be substituted.
    let mut multidef = build_case(true, false);
    assert!(if_convert_diamonds(&mut multidef, &env, &keys, gpr));
    assert_eq!(
        terminator_instruction(&multidef.blocks[1].terminator).operands[0].virtual_register,
        VirtualRegisterId(2),
        "join return must keep BlockParameter v2 instead of reading post-redef multi-def v1"
    );

    // Negative twin 2: spill-referenced join param must NOT be substituted/deleted.
    let mut spilled = build_case(false, true);
    assert!(if_convert_diamonds(&mut spilled, &env, &keys, gpr));
    assert!(
        spilled
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(2)),
        "spill-referenced join param must remain in virtual_registers"
    );
}

#[test]
fn diamond_preserves_jump_work_without_doubling_and_rejects_mismatched_jump_work() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let mk_work_prov = |op_raw: u64, units: u64| {
        let op_id = semantic_vocabulary::OperationId::new(op_raw).unwrap();
        let mut prov = SelectedInstructionProvenance::default();
        prov.operations.push(op_id);
        prov.work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units,
            });
        prov
    };

    let build_case = |else_units: u64| {
        let header = block_from_raw_ids(
            0,
            1,
            vec![instruction_from_constraint_row(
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
                cmp_row,
            )],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    br_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    provenance: mk_work_prov(10, 1),
                    ..instruction_from_constraint_row(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        Default::default(),
                        jump_row,
                    )
                },
                successor: successor_from_raw_ids(3, 4, 3),
            },
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            Vec::new(),
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    provenance: mk_work_prov(20, else_units),
                    ..instruction_from_constraint_row(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        Default::default(),
                        jump_row,
                    )
                },
                successor: successor_from_raw_ids(3, 4, 4),
            },
        );
        let join_block = block_from_raw_ids(
            3,
            4,
            Vec::new(),
            return_terminator(
                instruction_from_constraint_row(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    Default::default(),
                    ret_row,
                ),
                5,
            ),
        );
        test_function(
            vec![test_vreg(0, gpr, entry_origin(0, 1))],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        )
    };

    // Positive twin: equal jump work (1 vs 1 on distinct sites) converts without doubling to 2.
    let mut equal_work = build_case(1);
    assert!(if_convert_diamonds(&mut equal_work, &env, &keys, gpr));
    let jump_prov = &terminator_instruction(&equal_work.blocks[0].terminator).provenance;
    assert!(jump_prov.work_settles_only_claimed_sites());
    assert_eq!(
        work_units(&jump_prov.work),
        1,
        "merging then and else jump work must not double total settled work units"
    );

    // Negative twin: mismatched jump work (1 vs 2) must refuse diamond conversion.
    let mut mismatched_work = build_case(2);
    assert!(
        !if_convert_diamonds(&mut mismatched_work, &env, &keys, gpr),
        "mismatched then vs else jump instruction work must block diamond conversion"
    );

    // Negative twin 2: `inlined_obligations` on header branch must block diamond conversion.
    let mut branch_inlined_obl = build_case(1);
    cleanup::term_prov_mut(&mut branch_inlined_obl.blocks[0].terminator).push_inlined_obligation(
        semantic_vocabulary::MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(1).unwrap(),
    );
    assert!(
        !if_convert_diamonds(&mut branch_inlined_obl, &env, &keys, gpr),
        "branch carrying inlined_obligations must block diamond conversion"
    );

    // Negative twin 3: `inlined_obligations` on arm jump must block following the arm chain.
    let mut arm_inlined_obl = build_case(1);
    cleanup::term_prov_mut(&mut arm_inlined_obl.blocks[1].terminator).push_inlined_obligation(
        semantic_vocabulary::MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(2).unwrap(),
    );
    assert!(
        !if_convert_diamonds(&mut arm_inlined_obl, &env, &keys, gpr),
        "arm jump carrying inlined_obligations must block diamond conversion"
    );

    // Positive twin 2: one arm's Jump carries folded Operation work while the other arm's
    // Jump carries none, and the work-bearing arm has a surviving pure instruction.
    // Conversion re-homes the folded Operation work onto that arm instruction without
    // dropping or doubling work.
    let mut rehomed = build_case(1);
    cleanup::term_prov_mut(&mut rehomed.blocks[1].terminator).clear_work();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let scratch_register_id = VirtualRegisterId(1);
    rehomed
        .virtual_registers
        .push(test_vreg(scratch_register_id.0, gpr, scratch_origin(6, 0)));
    rehomed.blocks[2]
        .instructions
        .push(instruction_from_constraint_row(
            SelectedInstructionId(6),
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(7),
            },
            keys.materialize_i64,
            (vec![plain_register_operand(
                0,
                scratch_register_id,
                RegisterOperandAccess::Def,
                gpr,
            )])
            .into(),
            mat_row,
        ));
    assert!(
        if_convert_diamonds(&mut rehomed, &env, &keys, gpr),
        "single-arm folded Operation jump work should re-home onto the surviving arm instruction"
    );
    let moved_mat = rehomed.blocks[0]
        .instructions
        .iter()
        .find(|inst| inst.id == SelectedInstructionId(6))
        .expect("else arm instruction should be moved into header");
    assert!(moved_mat.provenance.work_settles_only_claimed_sites());
    assert_eq!(moved_mat.provenance.work.len(), 1);
    assert_eq!(moved_mat.provenance.work[0].units, 1);
    assert!(
        cleanup::term_prov_mut(&mut rehomed.blocks[0].terminator)
            .work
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
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;

    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let gpr = mat_row.operands[0].class;

    let build_diamond = |early_clobber_arm: bool, use_param_in_case_payload: bool| {
        let then_destination_operand =
            plain_register_operand(0, VirtualRegisterId(1), RegisterOperandAccess::Def, gpr);
        let else_destination_operand =
            plain_register_operand(0, VirtualRegisterId(2), RegisterOperandAccess::Def, gpr);
        let join_parameter = VirtualRegisterId(3);
        let make_binding =
            |arg: VirtualRegisterId, arg_val: u64| selected_instructions::SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(arg_val).unwrap(),
                    parameter: ValueId::new(10).unwrap(),
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    ),
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg,
                    parameter: join_parameter,
                },
            };
        let header = block_from_raw_ids(
            0,
            1,
            Vec::new(),
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::BranchIfNonZeroI64,
                    keys.conditional_branch,
                    (vec![SelectedOperand {
                        early_clobber: early_clobber_arm,
                        ..plain_register_operand(
                            0,
                            VirtualRegisterId(0),
                            RegisterOperandAccess::Use,
                            gpr,
                        )
                    }])
                    .into(),
                    br_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(2),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                keys.materialize_i64,
                vec![then_destination_operand].into(),
                mat_row,
            )],
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: vec![make_binding(VirtualRegisterId(1), 2)],
                    ..successor_from_raw_ids(3, 4, 3)
                },
            },
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(4),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(22),
                },
                keys.materialize_i64,
                vec![else_destination_operand].into(),
                mat_row,
            )],
            SelectedTerminator::Jump {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    Default::default(),
                    jump_row,
                ),
                successor: selected_instructions::SelectedSuccessor {
                    bindings: vec![make_binding(VirtualRegisterId(2), 3)],
                    ..successor_from_raw_ids(3, 4, 4)
                },
            },
        );
        let join_block = block_from_raw_ids(
            3,
            4,
            Vec::new(),
            if use_param_in_case_payload {
                SelectedTerminator::Jump {
                    instruction: instruction_from_constraint_row(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        Default::default(),
                        jump_row,
                    ),
                    successor: selected_instructions::SelectedSuccessor {
                        structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                            source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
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
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Default::default(),
                        ret_row,
                    ),
                    5,
                )
            },
        );
        let mut blocks = vec![header, then_block, else_block, join_block];
        let virtual_registers = vec![
            test_vreg(0, gpr, entry_origin(0, 1)),
            test_vreg(1, gpr, result_origin(2, 2)),
            test_vreg(2, gpr, result_origin(4, 3)),
            test_vreg(
                3,
                gpr,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(3),
                    parameter_index: 0,
                    source_value: ValueId::new(10).unwrap(),
                },
            ),
        ];
        if use_param_in_case_payload {
            blocks.push(block_from_raw_ids(
                4,
                5,
                Vec::new(),
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(7),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Default::default(),
                        ret_row,
                    ),
                    6,
                ),
            ));
        }
        test_function(virtual_registers, Vec::new(), blocks)
    };

    // Negative: early_clobber operand in an arm instruction blocks diamond conversion.
    let mut early_clobber = build_diamond(true, false);
    assert!(
        !if_convert_diamonds(&mut early_clobber, &env, &keys, gpr),
        "early_clobber operand in arm instruction must block if-conversion"
    );

    // Positive + structural-transport guard: diamond converts, but join_param (v3) is NOT
    // substituted away because it is referenced by a downstream structural case dispatch.
    let mut structural = build_diamond(false, true);
    assert!(if_convert_diamonds(&mut structural, &env, &keys, gpr));
    assert!(
        structural
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(3)),
        "block parameter used in structural case transport must remain declared and bound"
    );
}

#[test]
fn if_convert_guards_header_boundary_settlements_at_trailing_flag_group() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let gpr = cmp0_row.operands[0].class;
    let cb_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let mk_settlement =
        |instruction_index: u32| selected_instructions::SelectedBoundarySettlement {
            block: SelectedBlockId(0),
            instruction_index,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        };

    let build_diamond = |return_diamond: bool, header_settlement_idx: Option<u32>| {
        let header = block_from_raw_ids(
            0,
            1,
            vec![
                instruction_from_constraint_row(
                    SelectedInstructionId(0),
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(7),
                    },
                    keys.materialize_i64,
                    (vec![plain_register_operand(
                        0,
                        VirtualRegisterId(1),
                        RegisterOperandAccess::Def,
                        gpr,
                    )])
                    .into(),
                    mat_row,
                ),
                instruction_from_constraint_row(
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
                    cmp0_row,
                ),
            ],
            SelectedTerminator::ConditionalBranch {
                instruction: instruction_from_constraint_row(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    Default::default(),
                    cb_row,
                ),
                when_nonzero: successor_from_raw_ids(1, 2, 1),
                when_zero: successor_from_raw_ids(2, 3, 2),
            },
        );
        let then_block = block_from_raw_ids(
            1,
            2,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(3),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(2),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            if return_diamond {
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Default::default(),
                        ret_row,
                    ),
                    3,
                )
            } else {
                SelectedTerminator::Jump {
                    instruction: instruction_from_constraint_row(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        Default::default(),
                        jump_row,
                    ),
                    successor: successor_from_raw_ids(3, 4, 3),
                }
            },
        );
        let else_block = block_from_raw_ids(
            2,
            3,
            vec![instruction_from_constraint_row(
                SelectedInstructionId(5),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                keys.materialize_i64,
                (vec![plain_register_operand(
                    0,
                    VirtualRegisterId(3),
                    RegisterOperandAccess::Def,
                    gpr,
                )])
                .into(),
                mat_row,
            )],
            if return_diamond {
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Default::default(),
                        ret_row,
                    ),
                    4,
                )
            } else {
                SelectedTerminator::Jump {
                    instruction: instruction_from_constraint_row(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        Default::default(),
                        jump_row,
                    ),
                    successor: successor_from_raw_ids(3, 4, 4),
                }
            },
        );
        let mut blocks = vec![header, then_block, else_block];
        if !return_diamond {
            blocks.push(block_from_raw_ids(
                3,
                4,
                Vec::new(),
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(7),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Default::default(),
                        ret_row,
                    ),
                    5,
                ),
            ));
        }
        let virtual_registers = vec![
            test_vreg(0, gpr, entry_origin(0, 1)),
            test_vreg(1, gpr, result_origin(0, 2)),
            test_vreg(2, gpr, result_origin(3, 3)),
            test_vreg(3, gpr, result_origin(5, 4)),
        ];
        let settlements = header_settlement_idx
            .map(mk_settlement)
            .into_iter()
            .collect();
        test_function(virtual_registers, settlements, blocks)
    };

    for (label, return_diamond) in [("return diamond", true), ("normal diamond", false)] {
        // Positive: header settlement BEFORE trailing_flag_group_start (index 0 < 1) converts cleanly.
        let mut before = build_diamond(return_diamond, Some(0));
        assert!(
            if_convert_diamonds(&mut before, &env, &keys, gpr),
            "{label} with header settlement before trailing_flag_group_start should convert"
        );

        // Negative: header settlement AT trailing_flag_group_start (index 1) must block conversion.
        let mut at_group = build_diamond(return_diamond, Some(1));
        assert!(
            !if_convert_diamonds(&mut at_group, &env, &keys, gpr),
            "{label} with header settlement at trailing_flag_group_start must refuse conversion"
        );
    }
}

#[test]
fn ordered_difference_exact_subtract_if_converts_only_for_compared_pair_own_obligation() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.subtract_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let ob_then = semantic_vocabulary::ObligationId::new(10).unwrap();
    let ob_else = semantic_vocabulary::ObligationId::new(11).unwrap();
    let ob_extra = semantic_vocabulary::ObligationId::new(12).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([0u8; 32]);

    let build = |use_unrelated_operand: bool, extra_obligation: bool| {
        let mut then_prov = SelectedInstructionProvenance::default();
        then_prov.obligations.push(ob_then);
        if extra_obligation {
            then_prov.obligations.push(ob_extra);
        }
        let mut else_prov = SelectedInstructionProvenance::default();
        else_prov.obligations.push(ob_else);

        let then_rhs = if use_unrelated_operand {
            VirtualRegisterId(2)
        } else {
            VirtualRegisterId(1)
        };
        let blocks = vec![
            block_from_raw_ids(
                0,
                1,
                vec![instruction_from_constraint_row(
                    SelectedInstructionId(0),
                    SelectedInstructionKind::CompareI64,
                    keys.compare_i64,
                    vec![
                        plain_register_operand(
                            0,
                            VirtualRegisterId(0),
                            RegisterOperandAccess::Use,
                            gpr,
                        ),
                        plain_register_operand(
                            1,
                            VirtualRegisterId(1),
                            RegisterOperandAccess::Use,
                            gpr,
                        ),
                    ]
                    .into(),
                    cmp_row,
                )],
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: instruction_from_constraint_row(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                        keys.conditional_branch,
                        Default::default(),
                        br_row,
                    ),
                    when_not_less: successor_from_raw_ids(1, 2, 1),
                    when_less: successor_from_raw_ids(2, 3, 2),
                },
            ),
            block_from_raw_ids(
                1,
                2,
                vec![SelectedInstruction {
                    provenance: then_prov,
                    ..instruction_from_constraint_row(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ExactSubtractI64 {
                            obligation: ob_then,
                            accepted_fact: fact,
                        },
                        keys.subtract_i64,
                        vec![
                            plain_register_operand(
                                0,
                                VirtualRegisterId(0),
                                RegisterOperandAccess::Use,
                                gpr,
                            ),
                            plain_register_operand(1, then_rhs, RegisterOperandAccess::Use, gpr),
                            plain_register_operand(
                                2,
                                VirtualRegisterId(3),
                                RegisterOperandAccess::Def,
                                gpr,
                            ),
                        ]
                        .into(),
                        sub_row,
                    )
                }],
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        vec![SelectedOperand {
                            fixed_view: ret_row.operands[0].fixed_view,
                            ..plain_register_operand(
                                0,
                                VirtualRegisterId(3),
                                RegisterOperandAccess::Use,
                                gpr,
                            )
                        }]
                        .into(),
                        ret_row,
                    ),
                    3,
                ),
            ),
            block_from_raw_ids(
                2,
                3,
                vec![SelectedInstruction {
                    provenance: else_prov,
                    ..instruction_from_constraint_row(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::ExactSubtractI64 {
                            obligation: ob_else,
                            accepted_fact: fact,
                        },
                        keys.subtract_i64,
                        vec![
                            plain_register_operand(
                                0,
                                VirtualRegisterId(1),
                                RegisterOperandAccess::Use,
                                gpr,
                            ),
                            plain_register_operand(
                                1,
                                VirtualRegisterId(0),
                                RegisterOperandAccess::Use,
                                gpr,
                            ),
                            plain_register_operand(
                                2,
                                VirtualRegisterId(4),
                                RegisterOperandAccess::Def,
                                gpr,
                            ),
                        ]
                        .into(),
                        sub_row,
                    )
                }],
                return_terminator(
                    instruction_from_constraint_row(
                        SelectedInstructionId(5),
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        vec![SelectedOperand {
                            fixed_view: ret_row.operands[0].fixed_view,
                            ..plain_register_operand(
                                0,
                                VirtualRegisterId(4),
                                RegisterOperandAccess::Use,
                                gpr,
                            )
                        }]
                        .into(),
                        ret_row,
                    ),
                    4,
                ),
            ),
        ];
        let virtual_registers = vec![
            test_vreg(0, gpr, entry_origin(0, 1)),
            test_vreg(1, gpr, entry_origin(1, 2)),
            test_vreg(2, gpr, entry_origin(2, 3)),
            test_vreg(3, gpr, result_origin(2, 4)),
            test_vreg(4, gpr, result_origin(4, 5)),
        ];
        test_function(virtual_registers, Vec::new(), blocks)
    };

    let mut ordered = build(false, false);
    assert!(
        if_convert_diamonds(&mut ordered, &env, &keys, gpr),
        "ordered difference ExactSubtractI64 over the compared pair should if-convert"
    );
    assert!(
        ordered.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
    );

    let mut unrelated = build(true, false);
    assert!(
        !if_convert_diamonds(&mut unrelated, &env, &keys, gpr),
        "ExactSubtractI64 over unrelated operands must stay un-hoisted"
    );

    let mut extra_ob = build(false, true);
    assert!(
        !if_convert_diamonds(&mut extra_ob, &env, &keys, gpr),
        "ExactSubtractI64 with an extra unrelated obligation must stay un-hoisted"
    );
}
