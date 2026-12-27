// Unit tests for immediate folding, power-of-two strength reduction, and scoped-range integration.

use super::*;
use crate::instruction_selection::selection::value_transport;
use legalized_operations::{
    LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
    LegalizedScalarTerminator, LegalizedValueDefinition,
};
use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
use semantic_vocabulary::{
    BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, MachineId, ObligationId, OperationId,
    ValueId,
};

fn u64_type() -> ClosedScalarType {
    ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn i64_type() -> ClosedScalarType {
    ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap())
}

fn u8_type() -> ClosedScalarType {
    ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap())
}

fn def(value: u64, scalar_type: ClosedScalarType) -> LegalizedValueDefinition {
    LegalizedValueDefinition {
        value: ValueId::new(value).unwrap(),
        scalar_type,
        definition_site: ValueDefinitionSite::Node {
            block: BlockId::new(1).unwrap(),
            node: value as u32,
        },
    }
}

fn effect() -> EffectLink {
    EffectLink {
        input: 0,
        output: 0,
    }
}

fn inst(
    op: u64,
    result: Option<LegalizedValueDefinition>,
    kind: LegalizedScalarInstructionKind,
) -> LegalizedScalarInstruction {
    LegalizedScalarInstruction {
        operation: OperationId::new(op).unwrap(),
        result,
        kind,
        work: Vec::new().into(),
        effect: effect(),
        ownership: Vec::new().into(),
    }
}

fn function_with_instructions(
    instructions: Vec<LegalizedScalarInstruction>,
    returned: ValueId,
) -> LegalizedScalarFunction {
    let entry_block = BlockId::new(1).unwrap();
    let call_plan = calling_conventions::evaluate_call_plan(
        calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::host()),
        &calling_conventions::CallSignature {
            parameters: Vec::new(),
            result: Some(calling_conventions::ValueShape::integer(8, 8)),
        },
    )
    .unwrap();
    LegalizedScalarFunction {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        structural: None,
        parameters: Vec::new(),
        entry_block,
        blocks: vec![LegalizedScalarBlock {
            id: entry_block,
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: returned,
                    scalar_type: u64_type(),
                },
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            }),
        }],
    }
}

#[test]
fn bitwise_and_mask_width_respects_target_immediate_limits() {
    assert_eq!(
        bitwise_and_mask_width(0, target::Architecture::Aarch64),
        None
    );
    assert_eq!(
        bitwise_and_mask_width(0, target::Architecture::X86_64),
        None
    );
    assert_eq!(
        bitwise_and_mask_width(0xff, target::Architecture::Aarch64),
        Some(8)
    );
    assert_eq!(
        bitwise_and_mask_width(0xff, target::Architecture::X86_64),
        Some(8)
    );
    assert_eq!(
        bitwise_and_mask_width(0x7fff_ffff, target::Architecture::X86_64),
        Some(31)
    );
    assert_eq!(
        bitwise_and_mask_width(0xffff_ffff, target::Architecture::X86_64),
        None
    );
    assert_eq!(
        bitwise_and_mask_width(0xffff_ffff, target::Architecture::Aarch64),
        Some(32)
    );
    assert_eq!(
        bitwise_and_mask_width(u64::MAX >> 1, target::Architecture::Aarch64),
        Some(63)
    );
    assert_eq!(
        bitwise_and_mask_width(u64::MAX, target::Architecture::Aarch64),
        None
    );
    assert_eq!(
        bitwise_and_mask_width(0x101, target::Architecture::Aarch64),
        None
    );
}

#[test]
fn bitwise_logical_immediate_supported_respects_target_limits() {
    assert!(bitwise_logical_immediate_supported(
        1,
        target::Architecture::Aarch64
    ));
    assert!(bitwise_logical_immediate_supported(
        0x3c,
        target::Architecture::Aarch64
    ));
    assert!(bitwise_logical_immediate_supported(
        0x8000_0000_0000_0000,
        target::Architecture::Aarch64
    ));
    assert!(bitwise_logical_immediate_supported(
        0x00ff_00ff_00ff_00ff,
        target::Architecture::Aarch64
    ));
    assert!(!bitwise_logical_immediate_supported(
        0,
        target::Architecture::Aarch64
    ));
    assert!(!bitwise_logical_immediate_supported(
        u64::MAX,
        target::Architecture::Aarch64
    ));
    assert!(!bitwise_logical_immediate_supported(
        0xa5,
        target::Architecture::Aarch64
    ));

    assert!(bitwise_logical_immediate_supported(
        1,
        target::Architecture::X86_64
    ));
    assert!(bitwise_logical_immediate_supported(
        0xa5,
        target::Architecture::X86_64
    ));
    assert!(bitwise_logical_immediate_supported(
        u64::MAX,
        target::Architecture::X86_64
    ));
    assert!(!bitwise_logical_immediate_supported(
        0x8000_0000_0000_0000,
        target::Architecture::X86_64
    ));
    assert!(!bitwise_logical_immediate_supported(
        0x00ff_00ff_00ff_00ff,
        target::Architecture::X86_64
    ));
}

#[test]
fn decode_shift_constant_handles_wrapping_and_exact_bounds() {
    let wrap_left = LegalizedScalarInstructionKind::WrappingShiftLeft {
        value: ValueId::new(1).unwrap(),
        count: ValueId::new(2).unwrap(),
    };
    assert_eq!(
        decode_shift_constant(&wrap_left, 64, IntegerValue::Unsigned(13)),
        Some(13)
    );
    assert_eq!(
        decode_shift_constant(&wrap_left, 64, IntegerValue::Unsigned(64)),
        Some(0)
    );
    assert_eq!(
        decode_shift_constant(&wrap_left, 8, IntegerValue::Unsigned(11)),
        Some(3)
    );
    assert_eq!(
        decode_shift_constant(&wrap_left, 24, IntegerValue::Signed(-1)),
        Some(23)
    );
    let minimum = i128::from(i64::MIN);
    let maximum = u128::from(u64::MAX);
    for (count, expected) in [
        (IntegerValue::Signed(minimum), Some(16)),
        (IntegerValue::Signed(minimum - 1), None),
        (IntegerValue::Signed(i128::from(i64::MAX) + 1), None),
        (IntegerValue::Unsigned(maximum), Some(15)),
        (IntegerValue::Unsigned(maximum + 1), None),
    ] {
        assert_eq!(decode_shift_constant(&wrap_left, 24, count), expected);
    }
    assert_eq!(
        decode_shift_constant(&wrap_left, 64, IntegerValue::Signed(minimum)),
        Some(0)
    );

    let exact_right = LegalizedScalarInstructionKind::ExactShiftRight {
        value: ValueId::new(1).unwrap(),
        count: ValueId::new(2).unwrap(),
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
            b"shift",
        ),
    };
    assert_eq!(
        decode_shift_constant(&exact_right, 64, IntegerValue::Unsigned(51)),
        Some(51)
    );
    assert_eq!(
        decode_shift_constant(&exact_right, 64, IntegerValue::Unsigned(64)),
        None
    );
    assert_eq!(
        decode_shift_constant(&exact_right, 64, IntegerValue::Signed(-1)),
        None
    );
    assert_eq!(
        decode_shift_constant(&exact_right, 8, IntegerValue::Unsigned(8)),
        None
    );
}

#[test]
fn immediate_constants_elides_single_use_and_keeps_shared_or_self_referencing_constants() {
    let v_x = ValueId::new(1).unwrap();
    // Exercise folding and pinning beyond the dense prefix of both tables.
    let v_shift = ValueId::new(65_535).unwrap();
    let v_shifted = ValueId::new(3).unwrap();
    let v_mask_shared = ValueId::new(4).unwrap();
    let v_and1 = ValueId::new(5).unwrap();
    let v_and2 = ValueId::new(6).unwrap();
    let v_c1 = ValueId::new(7).unwrap();
    let v_c2 = ValueId::new(8).unwrap();
    let v_and_two_consts = ValueId::new(9).unwrap();
    let v_self = ValueId::new(10).unwrap();
    let v_self_shift = ValueId::new(11).unwrap();
    let v_wide_mask = ValueId::new(12).unwrap();
    let v_wide_and = ValueId::new(13).unwrap();

    let instructions = vec![
        inst(
            1,
            Some(def(1, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(99)),
        ),
        inst(
            2,
            Some(def(v_shift.get(), u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(13)),
        ),
        inst(
            3,
            Some(def(3, u64_type())),
            LegalizedScalarInstructionKind::WrappingShiftLeft {
                value: v_x,
                count: v_shift,
            },
        ),
        inst(
            4,
            Some(def(4, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0xff)),
        ),
        inst(
            5,
            Some(def(5, u64_type())),
            LegalizedScalarInstructionKind::BitwiseAnd {
                left: v_shifted,
                right: v_mask_shared,
            },
        ),
        inst(
            6,
            Some(def(6, u64_type())),
            LegalizedScalarInstructionKind::BitwiseAnd {
                left: v_mask_shared,
                right: v_and1,
            },
        ),
        inst(
            7,
            Some(def(7, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0x1f)),
        ),
        inst(
            8,
            Some(def(8, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0x7)),
        ),
        inst(
            9,
            Some(def(9, u64_type())),
            LegalizedScalarInstructionKind::BitwiseAnd {
                left: v_c1,
                right: v_c2,
            },
        ),
        inst(
            10,
            Some(def(10, u8_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(3)),
        ),
        inst(
            11,
            Some(def(11, u8_type())),
            LegalizedScalarInstructionKind::WrappingShiftLeft {
                value: v_self,
                count: v_self,
            },
        ),
        inst(
            12,
            Some(def(12, i64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0xffff_ffff)),
        ),
        inst(
            13,
            Some(def(13, i64_type())),
            LegalizedScalarInstructionKind::BitwiseAnd {
                left: v_wide_mask,
                right: v_wide_mask,
            },
        ),
    ];
    let func = function_with_instructions(instructions, v_and2);

    let caps = |architecture| ImmediateCapabilities {
        architecture,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let no_branch = [func.blocks[0].instructions.len()];
    let all_results: Vec<ValueId> = func.blocks[0]
        .instructions
        .iter()
        .filter_map(|instruction| instruction.result.map(|result| result.value))
        .collect();
    let required_values = value_transport::required_values(&func, &all_results, Default::default());
    let aarch64 = ImmediateConstants::analyze(
        &func,
        caps(target::Architecture::Aarch64),
        &no_branch,
        &[],
        &required_values,
        None,
    );
    // Single-use shift count is folded and skipped.
    assert!(aarch64.is_folded_constant(&func.blocks[0].instructions[1]));
    assert!(!aarch64.is_folded_constant(&func.blocks[0].instructions[2]));
    let mut other_definition = func.blocks[0].instructions[1].clone();
    other_definition.operation = OperationId::new(99).unwrap();
    assert!(!aarch64.is_folded_constant(&other_definition));
    let folded_shift = aarch64
        .shift_immediate(&func.blocks[0].instructions[2])
        .unwrap();
    assert_eq!(folded_shift.shift, 13);
    assert!(folded_shift.folded_constant.is_some());

    // A pinned shift count must still be materialized even with one instruction use.
    let pinned = ImmediateConstants::analyze(
        &func,
        caps(target::Architecture::Aarch64),
        &no_branch,
        &[v_shift],
        &required_values,
        None,
    );
    assert!(!pinned.is_folded_constant(&func.blocks[0].instructions[1]));
    let pinned_shift = pinned
        .shift_immediate(&func.blocks[0].instructions[2])
        .unwrap();
    assert_eq!(pinned_shift.shift, 13);
    assert!(pinned_shift.folded_constant.is_none());

    // Multi-use mask is NOT skipped, yet still folds at both BitwiseAnd sites (including commutative left).
    assert!(!aarch64.is_folded_constant(&func.blocks[0].instructions[3]));
    let and1 = aarch64
        .bitwise_and_mask(
            &func.blocks[0].instructions[4],
            target::Architecture::Aarch64,
        )
        .unwrap();
    assert_eq!(and1.width, 8);
    assert_eq!(and1.other, v_shifted);
    assert!(and1.folded_constant.is_none());
    let and2 = aarch64
        .bitwise_and_mask(
            &func.blocks[0].instructions[5],
            target::Architecture::Aarch64,
        )
        .unwrap();
    assert_eq!(and2.width, 8);
    assert_eq!(and2.other, v_and1);
    assert!(and2.folded_constant.is_none());

    // When both operands of BitwiseAnd are single-use constants, only the selected right operand is skipped.
    assert!(!aarch64.is_folded_constant(&func.blocks[0].instructions[6]));
    assert!(aarch64.is_folded_constant(&func.blocks[0].instructions[7]));
    let two_consts = aarch64
        .bitwise_and_mask(
            &func.blocks[0].instructions[8],
            target::Architecture::Aarch64,
        )
        .unwrap();
    assert_eq!(two_consts.other, v_c1);
    assert_eq!(two_consts.width, 3);
    assert!(two_consts.folded_constant.is_some());

    // Self-referencing `c << c` has 2 uses, so `c` is NOT skipped, while shift still uses immediate 3.
    assert!(!aarch64.is_folded_constant(&func.blocks[0].instructions[9]));
    let self_shift = aarch64
        .shift_immediate(&func.blocks[0].instructions[10])
        .unwrap();
    assert_eq!(self_shift.shift, 3);
    assert!(self_shift.folded_constant.is_none());

    // On x86-64, 0xffff_ffff exceeds the 31-bit immediate mask width.
    let x86 = ImmediateConstants::analyze(
        &func,
        caps(target::Architecture::X86_64),
        &no_branch,
        &[],
        &required_values,
        None,
    );
    assert!(
        x86.bitwise_and_mask(
            &func.blocks[0].instructions[12],
            target::Architecture::X86_64
        )
        .is_none()
    );
    assert!(
        aarch64
            .bitwise_and_mask(
                &func.blocks[0].instructions[12],
                target::Architecture::Aarch64
            )
            .is_some()
    );
    let _ = (v_and_two_consts, v_self_shift, v_wide_and);
}

#[test]
fn immediate_constants_folds_exact_add_sub_and_compare_across_widths_and_predicates() {
    let u8_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let i32_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap());
    let bool_type = ClosedScalarType::Boolean;
    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);

    let v_x = ValueId::new(1).unwrap();
    let v_neg5 = ValueId::new(2).unwrap();
    let v_add_neg = ValueId::new(3).unwrap();
    let v_pos7 = ValueId::new(4).unwrap();
    let v_sub_left = ValueId::new(5).unwrap();
    let v_big = ValueId::new(6).unwrap();
    let v_add_big = ValueId::new(7).unwrap();
    let v_byte = ValueId::new(8).unwrap();
    let v_space = ValueId::new(9).unwrap();
    let v_cmp_eq = ValueId::new(10).unwrap();
    let v_limit = ValueId::new(11).unwrap();
    let v_cmp_le = ValueId::new(12).unwrap();

    let instructions = vec![
        // 0: v_x (non-constant via bitwise not of itself placeholder? use Copy-like: BitwiseNot on v_byte? no, just a large constant >= 4096)
        inst(
            1,
            Some(def(1, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(100_000)),
        ),
        // 1: v_neg5 = -5i32
        inst(
            2,
            Some(def(2, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-5)),
        ),
        // 2: v_add_neg = v_neg5 + v_x (commutative negative constant -> ExactSubtractI64Immediate(5))
        inst(
            3,
            Some(def(3, i32_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                left: v_neg5,
                right: v_x,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 3: v_pos7 = 7i32
        inst(
            4,
            Some(def(4, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(7)),
        ),
        // 4: v_sub_left = v_pos7 - v_x (left constant on Subtract must NOT fold)
        inst(
            5,
            Some(def(5, i32_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: legalized_operations::LegalizedExactIntegerOperator::Subtract,
                left: v_pos7,
                right: v_x,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 5: v_big = 4096i32 (out of u12 range)
        inst(
            6,
            Some(def(6, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4096)),
        ),
        // 6: v_add_big = v_x + v_big
        inst(
            7,
            Some(def(7, i32_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                left: v_x,
                right: v_big,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 7: v_byte = 65u8 (also used as non-folded operand since we test u8 compare)
        inst(
            8,
            Some(def(8, u8_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(65)),
        ),
        // 8: v_space = 32u8
        inst(
            9,
            Some(def(9, u8_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(32)),
        ),
        // 9: v_cmp_eq = (v_byte == v_space) (u8 equality folds right constant 32)
        inst(
            10,
            Some(def(10, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::Equal,
                operand_type: u8_type,
                right_operand_type: u8_type,
                left: v_byte,
                right: v_space,
            },
        ),
        // 10: v_limit = 10i32
        inst(
            11,
            Some(def(11, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(10)),
        ),
        // 11: v_cmp_le = (v_limit <= v_x) as branch suffix (swaps operands -> folds left constant 10)
        inst(
            12,
            Some(def(12, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                operand_type: i32_type,
                right_operand_type: i32_type,
                left: v_limit,
                right: v_x,
            },
        ),
    ];
    let func = function_with_instructions(instructions, v_add_neg);
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let branch_suffix = [11usize];
    let all_results: Vec<ValueId> = func.blocks[0]
        .instructions
        .iter()
        .filter_map(|instruction| instruction.result.map(|result| result.value))
        .collect();
    let required_values = value_transport::required_values(&func, &all_results, Default::default());
    let analyzed = ImmediateConstants::analyze(
        &func,
        caps,
        &branch_suffix,
        &[v_byte],
        &required_values,
        None,
    );

    // v_neg5 + v_x folds to ExactSubtractI64Immediate(5) and elides v_neg5.
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[1]));
    let add_neg = analyzed
        .exact_add_subtract_immediate(&func.blocks[0].instructions[2], caps)
        .unwrap();
    assert!(!add_neg.emit_add);
    assert_eq!(add_neg.immediate, 5);
    assert_eq!(add_neg.other, v_x);
    assert!(add_neg.folded_constant.is_some());

    let subtract = |right| {
        inst(
            13,
            Some(def(13, i32_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: legalized_operations::LegalizedExactIntegerOperator::Subtract,
                left: v_x,
                right,
                obligation: ob,
                accepted_fact: fact,
            },
        )
    };
    let subtract_negative = subtract(v_neg5);
    let folded = analyzed
        .exact_add_subtract_immediate(&subtract_negative, caps)
        .unwrap();
    assert!(folded.emit_add);
    assert_eq!(folded.constant, v_neg5);
    assert_eq!(folded.immediate, 5);
    let subtract_only = ImmediateCapabilities {
        add_i64_immediate: false,
        ..caps
    };
    assert!(
        analyzed
            .exact_add_subtract_immediate(&subtract_negative, subtract_only)
            .is_none()
    );
    // A u8 literal cannot be elided for an i32 result.
    assert!(
        analyzed
            .exact_add_subtract_immediate(&subtract(v_space), caps)
            .is_none()
    );

    // 7 - v_x does NOT fold left constant on Subtract.
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[3]));
    assert!(
        analyzed
            .exact_add_subtract_immediate(&func.blocks[0].instructions[4], caps)
            .is_none()
    );

    // 4096 exceeds u12 range and does NOT fold.
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[5]));
    assert!(
        analyzed
            .exact_add_subtract_immediate(&func.blocks[0].instructions[6], caps)
            .is_none()
    );

    // u8 equality folds right constant 32 and elides v_space (while pinned v_byte stays).
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[7]));
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[8]));
    let cmp_eq = analyzed
        .compare_immediate(&func.blocks[0].instructions[9], caps, false)
        .unwrap();
    assert_eq!(cmp_eq.operand, v_byte);
    assert_eq!(cmp_eq.immediate, 32);
    assert!(cmp_eq.folded_constant.is_some());

    // Branch-suffix LessOrEqual folds left constant 10 (and does NOT fold as non-branch compare).
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[10]));
    let cmp_le = analyzed
        .compare_immediate(&func.blocks[0].instructions[11], caps, true)
        .unwrap();
    assert_eq!(cmp_le.operand, v_x);
    assert_eq!(cmp_le.immediate, 10);
    assert!(cmp_le.folded_constant.is_some());
    assert!(
        analyzed
            .compare_immediate(&func.blocks[0].instructions[11], caps, false)
            .is_none()
    );
    let _ = (v_sub_left, v_add_big, v_cmp_eq, v_cmp_le);
}

#[test]
fn branch_compare_folds_left_constant_less_than_and_right_constant_less_or_equal() {
    let i64_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u64_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let bool_type = ClosedScalarType::Boolean;
    let v_x = ValueId::new(1).unwrap();
    let v_u = ValueId::new(2).unwrap();
    let v_k20 = ValueId::new(3).unwrap();
    let v_cmp_left_lt = ValueId::new(4).unwrap();
    let v_km1 = ValueId::new(5).unwrap();
    let v_cmp_neg_lt = ValueId::new(6).unwrap();
    let v_k4094 = ValueId::new(7).unwrap();
    let v_cmp_right_le = ValueId::new(8).unwrap();
    let v_k4095 = ValueId::new(9).unwrap();
    let v_cmp_overflow = ValueId::new(10).unwrap();

    let instructions = vec![
        inst(
            1,
            Some(def(3, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(20)),
        ),
        inst(
            2,
            Some(def(4, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_k20,
                right: v_x,
            },
        ),
        inst(
            3,
            Some(def(5, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-1)),
        ),
        inst(
            4,
            Some(def(6, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_km1,
                right: v_x,
            },
        ),
        inst(
            5,
            Some(def(7, u64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(4094)),
        ),
        inst(
            6,
            Some(def(8, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                operand_type: u64_type,
                right_operand_type: u64_type,
                left: v_u,
                right: v_k4094,
            },
        ),
        inst(
            7,
            Some(def(9, u64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(4095)),
        ),
        inst(
            8,
            Some(def(10, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                operand_type: u64_type,
                right_operand_type: u64_type,
                left: v_u,
                right: v_k4095,
            },
        ),
    ];
    let _ = (v_cmp_left_lt, v_cmp_neg_lt, v_cmp_right_le);
    let func = function_with_instructions(instructions, v_cmp_overflow);
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let all_results: Vec<ValueId> = func.blocks[0]
        .instructions
        .iter()
        .filter_map(|instruction| instruction.result.map(|result| result.value))
        .collect();
    let required_values = value_transport::required_values(&func, &all_results, Default::default());
    let analyzed = ImmediateConstants::analyze(&func, caps, &[0usize], &[], &required_values, None);

    // Positive: `20 < x` folds to `!(x < 21)` for branch compares only.
    let left_lt = analyzed
        .compare_immediate(&func.blocks[0].instructions[1], caps, true)
        .unwrap();
    assert_eq!(left_lt.operand, v_x);
    assert_eq!(left_lt.immediate, 21);
    assert!(left_lt.invert_branch);
    assert!(
        analyzed
            .compare_immediate(&func.blocks[0].instructions[1], caps, false)
            .is_none()
    );

    // Positive: `-1 < x` folds to `!(x < 0)` for signed branch compares.
    let neg_lt = analyzed
        .compare_immediate(&func.blocks[0].instructions[3], caps, true)
        .unwrap();
    assert_eq!(neg_lt.operand, v_x);
    assert_eq!(neg_lt.immediate, 0);
    assert!(neg_lt.invert_branch);

    // Comparing against zero has a dedicated form even without general immediates.
    let zero_only = ImmediateCapabilities {
        compare_i64_immediate: false,
        ..caps
    };
    let instructions = &func.blocks[0].instructions;
    let zero = analyzed
        .compare_immediate(&instructions[3], zero_only, true)
        .unwrap();
    assert_eq!(zero.constant, v_km1);
    assert_eq!(zero.immediate, 0);
    assert!(zero.invert_branch);
    assert!(
        analyzed
            .compare_immediate(&instructions[1], zero_only, true)
            .is_none()
    );

    // A matching literal cannot justify changing the result or operand types.
    let mut invalid = instructions[1].clone();
    invalid.result.as_mut().unwrap().scalar_type = i64_type;
    assert!(analyzed.compare_immediate(&invalid, caps, true).is_none());
    let mut mixed = instructions[1].clone();
    if let LegalizedScalarInstructionKind::Compare {
        right_operand_type, ..
    } = &mut mixed.kind
    {
        *right_operand_type = u64_type;
    }
    assert!(analyzed.compare_immediate(&mixed, caps, true).is_none());

    // Positive: `u <= 4094` folds to `u < 4095` with `invert_branch` canceling `LessOrEqual`'s
    // normal `(when_false, when_true)` polarity swap.
    let right_le = analyzed
        .compare_immediate(&func.blocks[0].instructions[5], caps, true)
        .unwrap();
    assert_eq!(right_le.operand, v_u);
    assert_eq!(right_le.immediate, 4095);
    assert!(right_le.invert_branch);
    // Non-branch `u <= 4094` uses `4094` directly with `MaterializeBooleanU64LessOrEqual`.
    let non_branch_le = analyzed
        .compare_immediate(&func.blocks[0].instructions[5], caps, false)
        .unwrap();
    assert_eq!(non_branch_le.operand, v_u);
    assert_eq!(non_branch_le.immediate, 4094);
    assert!(!non_branch_le.invert_branch);

    // Negative: `u <= 4095` would need `4096`, exceeding the 12-bit immediate range.
    assert!(
        analyzed
            .compare_immediate(&func.blocks[0].instructions[7], caps, true)
            .is_none()
    );
}

#[test]
fn immediate_constants_folds_byte_subslice_read_indices_within_u12() {
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, MachineId, ObligationId, OperationId,
        PlaceId, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    };

    let u8_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let b1 = BlockId::new(1).unwrap();
    let effect = EffectLink {
        input: 0,
        output: 0,
    };
    let root_place = PlaceId::new(1).unwrap();
    let sub_place = PlaceId::new(2).unwrap();
    let slice_ty = StructuralTypeId::new(1).unwrap();
    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let v_start = ValueId::new(1).unwrap();
    let v_end = ValueId::new(2).unwrap();
    let v_len = ValueId::new(3).unwrap();
    let v_zero = ValueId::new(4).unwrap();
    let v_fifteen = ValueId::new(5).unwrap();
    let v_big = ValueId::new(6).unwrap();
    let v_unsliced_idx = ValueId::new(7).unwrap();
    let v_b0 = ValueId::new(8).unwrap();
    let v_b15 = ValueId::new(9).unwrap();
    let v_bbig = ValueId::new(10).unwrap();
    let v_bunsliced = ValueId::new(11).unwrap();

    let mk_const = |op: u64, node: u32, value: ValueId, imm: u128| LegalizedScalarInstruction {
        operation: OperationId::new(op).unwrap(),
        kind: Kind::Constant(IntegerValue::Unsigned(imm)),
        result: Some(LegalizedValueDefinition {
            value,
            definition_site: ValueDefinitionSite::Node { block: b1, node },
            scalar_type: u64_ty,
        }),
        work: vec![].into(),
        effect,
        ownership: vec![].into(),
    };
    let mk_read = |op: u64, node: u32, place: PlaceId, index: ValueId, out: ValueId| {
        LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            kind: Kind::ByteSequenceRead {
                source: StructuralArgument {
                    place,
                    path: vec![],
                    access: StructuralAccess::SharedBorrow,
                },
                indices: vec![].into(),
                index,
                length: v_len,
                obligation: ob,
                accepted_fact: fact,
            },
            result: Some(LegalizedValueDefinition {
                value: out,
                definition_site: ValueDefinitionSite::Node { block: b1, node },
                scalar_type: u8_ty,
            }),
            work: vec![].into(),
            effect,
            ownership: vec![].into(),
        }
    };

    let func = LegalizedScalarFunction {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::native_for_target(
                target::NativeTarget::macos_arm64(),
            ),
            &calling_conventions::CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap(),
        parameters: vec![],
        entry_block: b1,
        structural: None,
        blocks: vec![LegalizedScalarBlock {
            id: b1,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![
                LegalizedScalarInstruction {
                    operation: OperationId::new(1).unwrap(),
                    kind: Kind::ByteSequenceSubslice {
                        result: StructuralOperationResult {
                            place: sub_place,
                            structural_type: slice_ty,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            qualifications: Vec::new(),
                            projected_qualifications: Vec::new(),
                            additional_input_qualifications: Vec::new(),
                            qualification_establishments: Vec::new(),
                            claims: Vec::new(),
                        },
                        source: StructuralArgument {
                            place: root_place,
                            path: vec![],
                            access: StructuralAccess::SharedBorrow,
                        },
                        indices: vec![].into(),
                        start: v_start,
                        end: v_end,
                        length: v_len,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                    result: None,
                    work: vec![].into(),
                    effect,
                    ownership: vec![].into(),
                },
                mk_const(2, 1, v_zero, 0),
                mk_read(3, 2, sub_place, v_zero, v_b0),
                mk_const(4, 3, v_fifteen, 15),
                mk_read(5, 4, sub_place, v_fifteen, v_b15),
                mk_const(6, 5, v_big, 4096),
                mk_read(7, 6, sub_place, v_big, v_bbig),
                mk_const(8, 7, v_unsliced_idx, 3),
                mk_read(9, 8, root_place, v_unsliced_idx, v_bunsliced),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: vec![].into(),
                effect,
                ownership: vec![].into(),
            }),
        }],
    };
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let required = value_transport::required_values(&func, &[], Default::default());
    let analyzed = ImmediateConstants::analyze(&func, caps, &[usize::MAX], &[], &required, None);

    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[0]));

    // Positive: subslice indices 0 and 15 fold and elide their single-use constants.
    let zero = analyzed
        .byte_subslice_index(&func.blocks[0].instructions[2])
        .unwrap();
    assert_eq!(zero.immediate, 0);
    assert!(zero.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[1]));

    let fifteen = analyzed
        .byte_subslice_index(&func.blocks[0].instructions[4])
        .unwrap();
    assert_eq!(fifteen.immediate, 15);
    assert!(fifteen.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[3]));

    // Negative: 4096 exceeds u12, and unsliced root_place is not elided.
    assert!(
        analyzed
            .byte_subslice_index(&func.blocks[0].instructions[6])
            .is_none()
    );
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[5]));
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[7]));
}

#[test]
fn decode_power_of_two_shift_handles_widths_and_rejects_non_powers() {
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(1), 64),
        Some(0)
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(256), 64),
        Some(8)
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(1u128 << 63), 64),
        Some(63)
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Signed(1), 64),
        Some(0)
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Signed(64), 8),
        Some(6)
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(128), 8),
        Some(7)
    );
    // Rejects zero, negative values, non-powers, and out-of-width shifts.
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(0), 64),
        None
    );
    assert_eq!(decode_power_of_two_shift(IntegerValue::Signed(0), 64), None);
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Signed(-8), 64),
        None
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(24), 64),
        None
    );
    assert_eq!(
        decode_power_of_two_shift(IntegerValue::Unsigned(256), 8),
        None
    );
}

#[test]
fn immediate_constants_folds_power_of_two_multiply_and_unsigned_divide() {
    let v_x = ValueId::new(1).unwrap();
    let v_sx = ValueId::new(2).unwrap();
    let v_256 = ValueId::new(3).unwrap();
    let v_exact_mul = ValueId::new(4).unwrap();
    let v_16 = ValueId::new(5).unwrap();
    let v_comm_wrap_mul = ValueId::new(6).unwrap();
    let v_8 = ValueId::new(7).unwrap();
    let v_udiv = ValueId::new(8).unwrap();
    let v_8_lhs = ValueId::new(9).unwrap();
    let v_udiv_const_lhs = ValueId::new(10).unwrap();
    let v_s8 = ValueId::new(11).unwrap();
    let v_sdiv = ValueId::new(12).unwrap();
    let v_s4 = ValueId::new(13).unwrap();
    let v_smul = ValueId::new(14).unwrap();
    let v_24 = ValueId::new(15).unwrap();
    let v_non_pow2 = ValueId::new(16).unwrap();

    use legalized_operations::LegalizedExactIntegerOperator;
    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"power-of-two-test-fact",
    );
    let instructions = vec![
        inst(
            1,
            Some(def(1, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(7)),
        ),
        inst(
            2,
            Some(def(2, i64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-5)),
        ),
        // Exact u64 multiply by 256 -> shift left 8, constant elided.
        inst(
            3,
            Some(def(3, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(256)),
        ),
        inst(
            4,
            Some(def(4, u64_type())),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Multiply,
                left: v_x,
                right: v_256,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // Commutative wrapping multiply 16 * x -> shift left 4, constant elided.
        inst(
            5,
            Some(def(5, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(16)),
        ),
        inst(
            6,
            Some(def(6, u64_type())),
            LegalizedScalarInstructionKind::WrappingMultiply {
                left: v_16,
                right: v_x,
            },
        ),
        // Unsigned exact divide x / 8 -> shift right 3, constant elided.
        inst(
            7,
            Some(def(7, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(8)),
        ),
        inst(
            8,
            Some(def(8, u64_type())),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Divide,
                left: v_x,
                right: v_8,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // Negative twin 1: constant on LHS of divide (8 / x) must NOT fold.
        inst(
            9,
            Some(def(9, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(8)),
        ),
        inst(
            10,
            Some(def(10, u64_type())),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Divide,
                left: v_8_lhs,
                right: v_x,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // Negative twin 2: signed exact divide (-5 / 8) must NOT fold to arithmetic shift.
        inst(
            11,
            Some(def(11, i64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
        ),
        inst(
            12,
            Some(def(12, i64_type())),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Divide,
                left: v_sx,
                right: v_s8,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // Signed exact multiply (-5 * 4) -> shift left 2, constant elided.
        inst(
            13,
            Some(def(13, i64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4)),
        ),
        inst(
            14,
            Some(def(14, i64_type())),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Multiply,
                left: v_sx,
                right: v_s4,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // Negative twin 3: non-power-of-two multiply (x * 24) must NOT fold.
        inst(
            15,
            Some(def(15, u64_type())),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(24)),
        ),
        inst(
            16,
            Some(def(16, u64_type())),
            LegalizedScalarInstructionKind::WrappingMultiply {
                left: v_x,
                right: v_24,
            },
        ),
    ];
    let func = function_with_instructions(instructions, v_exact_mul);
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let required = value_transport::required_values(
        &func,
        &[
            v_exact_mul,
            v_comm_wrap_mul,
            v_udiv,
            v_udiv_const_lhs,
            v_sdiv,
            v_smul,
            v_non_pow2,
        ],
        Default::default(),
    );
    let analyzed =
        ImmediateConstants::analyze(&func, caps, &[usize::MAX], &[v_x, v_sx], &required, None);

    let exact_mul = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[0].instructions[3])
        .unwrap();
    assert_eq!(
        (exact_mul.other, exact_mul.shift, exact_mul.is_divide),
        (v_x, 8, false)
    );
    assert!(exact_mul.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[2]));

    let wrap_mul = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[0].instructions[5])
        .unwrap();
    assert_eq!(
        (wrap_mul.other, wrap_mul.shift, wrap_mul.is_divide),
        (v_x, 4, false)
    );
    assert!(wrap_mul.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[4]));

    let udiv = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[0].instructions[7])
        .unwrap();
    assert_eq!((udiv.other, udiv.shift, udiv.is_divide), (v_x, 3, true));
    assert!(udiv.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[6]));

    assert!(
        analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[9])
            .is_none()
    );
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[8]));

    assert!(
        analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[11])
            .is_none()
    );
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[10]));

    let smul = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[0].instructions[13])
        .unwrap();
    assert_eq!((smul.other, smul.shift, smul.is_divide), (v_sx, 2, false));
    assert!(smul.folded_constant.is_some());
    assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[12]));

    assert!(
        analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[15])
            .is_none()
    );
    assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[14]));
}

#[test]
fn proved_value_ranges_folds_signed_power_of_two_div_rem_and_static_compares() {
    use legalized_operations::LegalizedExactIntegerOperator;
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};

    let i64_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap());
    let i32_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap());
    let bool_type = ClosedScalarType::Boolean;

    let v_nonneg = ValueId::new(1).unwrap();
    let v_signed = ValueId::new(2).unwrap();
    let v_nonneg32 = ValueId::new(3).unwrap();
    let v_clamped = ValueId::new(4).unwrap();
    let v_high = ValueId::new(5).unwrap();

    let v_c8_a = ValueId::new(10).unwrap();
    let v_sdiv_pos = ValueId::new(11).unwrap();
    let v_c8_b = ValueId::new(12).unwrap();
    let v_sdiv_neg = ValueId::new(13).unwrap();
    let v_c8_c = ValueId::new(14).unwrap();
    let v_srem_pos = ValueId::new(15).unwrap();
    let v_c8_d = ValueId::new(16).unwrap();
    let v_srem_neg = ValueId::new(17).unwrap();
    let v_c4_a = ValueId::new(18).unwrap();
    let v_wdiv32_pos = ValueId::new(19).unwrap();
    let v_c4_b = ValueId::new(20).unwrap();
    let v_wrem32_pos = ValueId::new(21).unwrap();

    let v_c0_a = ValueId::new(22).unwrap();
    let v_cmp_lt0_pos = ValueId::new(23).unwrap();
    let v_c255_a = ValueId::new(24).unwrap();
    let v_cmp_gt255_pos = ValueId::new(25).unwrap();
    let v_c0_b = ValueId::new(26).unwrap();
    let v_cmp_ge0_pos = ValueId::new(27).unwrap();
    let v_c0_c = ValueId::new(28).unwrap();
    let v_cmp_lt0_neg = ValueId::new(29).unwrap();
    let v_c100 = ValueId::new(30).unwrap();
    let v_cmp_mid_neg = ValueId::new(31).unwrap();
    let v_cmp_ranged_pos = ValueId::new(32).unwrap();

    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"proved-value-ranges-test-fact",
    );

    let instructions = vec![
        // 0..=1: sdiv_nonneg = v_nonneg / 8
        inst(
            10,
            Some(def(10, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
        ),
        inst(
            11,
            Some(def(11, i64_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Divide,
                left: v_nonneg,
                right: v_c8_a,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 2..=3: sdiv_signed = v_signed / 8 (negative twin)
        inst(
            12,
            Some(def(12, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
        ),
        inst(
            13,
            Some(def(13, i64_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Divide,
                left: v_signed,
                right: v_c8_b,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 4..=5: srem_nonneg = v_nonneg % 8
        inst(
            14,
            Some(def(14, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
        ),
        inst(
            15,
            Some(def(15, i64_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Remainder,
                left: v_nonneg,
                right: v_c8_c,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 6..=7: srem_signed = v_signed % 8 (negative twin)
        inst(
            16,
            Some(def(16, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
        ),
        inst(
            17,
            Some(def(17, i64_type)),
            LegalizedScalarInstructionKind::ExactBinary {
                operator: LegalizedExactIntegerOperator::Remainder,
                left: v_signed,
                right: v_c8_d,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 8..=9: wrapping i32 divide by 4 on nonneg i32
        inst(
            18,
            Some(def(18, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4)),
        ),
        inst(
            19,
            Some(def(19, i32_type)),
            LegalizedScalarInstructionKind::WrappingDivide {
                left: v_nonneg32,
                right: v_c4_a,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 10..=11: wrapping i32 remainder by 4 on nonneg i32
        inst(
            20,
            Some(def(20, i32_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4)),
        ),
        inst(
            21,
            Some(def(21, i32_type)),
            LegalizedScalarInstructionKind::WrappingRemainder {
                left: v_nonneg32,
                right: v_c4_b,
                obligation: ob,
                accepted_fact: fact,
            },
        ),
        // 12..=13: v_clamped < 0 (always false)
        inst(
            22,
            Some(def(22, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
        ),
        inst(
            23,
            Some(def(23, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_clamped,
                right: v_c0_a,
            },
        ),
        // 14..=15: 255 < v_clamped (always false)
        inst(
            24,
            Some(def(24, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(255)),
        ),
        inst(
            25,
            Some(def(25, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_c255_a,
                right: v_clamped,
            },
        ),
        // 16..=17: 0 <= v_clamped (always true)
        inst(
            26,
            Some(def(26, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
        ),
        inst(
            27,
            Some(def(27, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_c0_b,
                right: v_clamped,
            },
        ),
        // 18..=19: v_signed < 0 (undecided negative twin)
        inst(
            28,
            Some(def(28, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
        ),
        inst(
            29,
            Some(def(29, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_signed,
                right: v_c0_c,
            },
        ),
        // 20..=21: v_clamped < 100 (undecided interior constant)
        inst(
            30,
            Some(def(30, i64_type)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(100)),
        ),
        inst(
            31,
            Some(def(31, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_clamped,
                right: v_c100,
            },
        ),
        // 22: v_clamped < v_high (ranged vs ranged, always true)
        inst(
            32,
            Some(def(32, bool_type)),
            LegalizedScalarInstructionKind::Compare {
                predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                operand_type: i64_type,
                right_operand_type: i64_type,
                left: v_clamped,
                right: v_high,
            },
        ),
    ];

    let func = function_with_instructions(instructions, v_sdiv_pos);
    let required = value_transport::required_values(
        &func,
        &[
            v_sdiv_pos,
            v_sdiv_neg,
            v_srem_pos,
            v_srem_neg,
            v_wdiv32_pos,
            v_wrem32_pos,
            v_cmp_lt0_pos,
            v_cmp_gt255_pos,
            v_cmp_ge0_pos,
            v_cmp_lt0_neg,
            v_cmp_mid_neg,
            v_cmp_ranged_pos,
        ],
        Default::default(),
    );
    let ranges = MachineValueRanges {
        parameters: vec![
            (v_nonneg, ValueRange::new(0, i64::MAX as i128).unwrap()),
            (
                v_signed,
                ValueRange::new(i64::MIN as i128, i64::MAX as i128).unwrap(),
            ),
            (v_nonneg32, ValueRange::new(0, i32::MAX as i128).unwrap()),
            (v_clamped, ValueRange::new(0, 255).unwrap()),
            (v_high, ValueRange::new(300, 400).unwrap()),
        ],
        return_range: None,
    };

    for arch in [target::Architecture::Aarch64, target::Architecture::X86_64] {
        let caps = ImmediateCapabilities {
            architecture: arch,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let analyzed = ImmediateConstants::analyze_with_aliases(
            &func,
            caps,
            &[usize::MAX],
            &[v_nonneg, v_signed, v_nonneg32, v_clamped, v_high],
            &required,
            None,
            None,
            &[],
            Some(&ranges),
        );

        let sdiv_pos = analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[1])
            .unwrap();
        assert_eq!(
            (sdiv_pos.other, sdiv_pos.shift, sdiv_pos.is_divide),
            (v_nonneg, 3, true)
        );
        assert!(sdiv_pos.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[0]));

        assert!(
            analyzed
                .power_of_two_multiply_or_divide(&func.blocks[0].instructions[3])
                .is_none()
        );
        assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[2]));

        let srem_pos = analyzed
            .power_of_two_remainder(&func.blocks[0].instructions[5])
            .unwrap();
        assert_eq!((srem_pos.dividend, srem_pos.shift), (v_nonneg, 3));
        assert!(srem_pos.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[4]));

        assert!(
            analyzed
                .power_of_two_remainder(&func.blocks[0].instructions[7])
                .is_none()
        );
        assert!(!analyzed.is_folded_constant(&func.blocks[0].instructions[6]));

        let wdiv32 = analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[9])
            .unwrap();
        assert_eq!(
            (wdiv32.other, wdiv32.shift, wdiv32.is_divide),
            (v_nonneg32, 2, true)
        );
        assert!(wdiv32.folded_constant.is_some());

        let wrem32 = analyzed
            .power_of_two_remainder(&func.blocks[0].instructions[11])
            .unwrap();
        assert_eq!((wrem32.dividend, wrem32.shift), (v_nonneg32, 2));
        assert!(wrem32.folded_constant.is_some());

        let lt0 = analyzed
            .static_compare(&func.blocks[0].instructions[13])
            .unwrap();
        assert!(!lt0.result);
        assert!(lt0.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[12]));

        let gt255 = analyzed
            .static_compare(&func.blocks[0].instructions[15])
            .unwrap();
        assert!(!gt255.result);
        assert!(gt255.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[14]));

        let ge0 = analyzed
            .static_compare(&func.blocks[0].instructions[17])
            .unwrap();
        assert!(ge0.result);
        assert!(ge0.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(&func.blocks[0].instructions[16]));

        assert!(
            analyzed
                .static_compare(&func.blocks[0].instructions[19])
                .is_none()
        );
        assert!(
            analyzed
                .static_compare(&func.blocks[0].instructions[21])
                .is_none()
        );

        let ranged = analyzed
            .static_compare(&func.blocks[0].instructions[22])
            .unwrap();
        assert!(ranged.result);
        assert!(ranged.folded_constant.is_none());
    }
}

fn succ(
    edge: u64,
    target: u64,
    bindings: Vec<(ValueId, ValueId)>,
) -> legalized_operations::LegalizedScalarSuccessor {
    legalized_operations::LegalizedScalarSuccessor {
        edge: EdgeId::new(edge).unwrap(),
        target: BlockId::new(target).unwrap(),
        bindings: bindings
            .into_iter()
            .map(
                |(parameter, argument)| operation_operands::values::ValueBinding {
                    parameter,
                    argument,
                    scalar_type: i64_type().into(),
                },
            )
            .collect(),
        structural_bindings: Vec::new(),
        work: Vec::new().into(),
        cleanup_calls: Vec::new().into(),
    }
}

fn function_with_blocks(
    param_specs: Vec<(ValueId, ClosedScalarType)>,
    blocks: Vec<LegalizedScalarBlock>,
) -> LegalizedScalarFunction {
    let entry_block = blocks[0].id;
    let call_plan = calling_conventions::evaluate_call_plan(
        calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::host()),
        &calling_conventions::CallSignature {
            parameters: vec![calling_conventions::ValueShape::integer(8, 8); param_specs.len()],
            result: Some(calling_conventions::ValueShape::integer(8, 8)),
        },
    )
    .unwrap();
    let parameters = param_specs
        .into_iter()
        .enumerate()
        .map(
            |(index, (value, scalar_type))| legalized_operations::LegalizedScalarParameter {
                value,
                scalar_type,
                definition_site: ValueDefinitionSite::FunctionParameter(index as u32),
                placement: call_plan.parameters[index].clone(),
            },
        )
        .collect();
    LegalizedScalarFunction {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan,
        structural: None,
        parameters,
        entry_block,
        blocks,
    }
}

#[test]
fn mask_identity_requires_every_cleared_bit_to_be_zero() {
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};

    let input = ValueId::new(1).unwrap();
    let mask = ValueId::new(2).unwrap();
    let result = ValueId::new(3).unwrap();
    for (left, right) in [(input, mask), (mask, input)] {
        let operations = vec![
            inst(
                2,
                Some(def(2, u64_type())),
                LegalizedScalarInstructionKind::Constant(
                    semantic_vocabulary::IntegerValue::Unsigned(767),
                ),
            ),
            inst(
                3,
                Some(def(3, u64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd { left, right },
            ),
        ];
        let blocks = function_with_instructions(operations, result).blocks;
        let function = function_with_blocks(vec![(input, u64_type())], blocks);
        for (min, max, expected) in [(512, 767, Some(input)), (512, 768, None), (0, 512, None)] {
            let ranges = MachineValueRanges {
                parameters: vec![(input, ValueRange { min, max })],
                return_range: None,
            };
            let scoped = super::super::scoped_ranges::ScopedValueRanges::analyze(
                &function,
                Some(&ranges),
                None,
            );
            assert_eq!(
                scoped.unchanged_bitwise_operand(&function.blocks[0].instructions[1]),
                expected
            );
        }
    }
}

#[test]
fn scoped_ranges_fold_saturating_comparisons_only_inside_the_proved_bound() {
    use legalized_operations::{LegalizedSaturatingOperator, LegalizedScalarComparison};
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};

    let input = ValueId::new(1).unwrap();
    let operand = ValueId::new(2).unwrap();
    let result = ValueId::new(3).unwrap();
    let limit = ValueId::new(4).unwrap();
    let comparison = ValueId::new(5).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"saturating-nonzero-divisor",
    );
    let cases = [
        (LegalizedSaturatingOperator::Multiply, 17, 256, 15),
        (
            LegalizedSaturatingOperator::Divide {
                obligation,
                accepted_fact,
            },
            2,
            1,
            1,
        ),
        (
            LegalizedSaturatingOperator::Remainder {
                obligation,
                accepted_fact,
            },
            -8,
            7,
            6,
        ),
    ];
    for (operator, constant, threshold, maximum) in cases {
        let instructions = vec![
            inst(
                2,
                Some(def(2, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(constant)),
            ),
            inst(
                3,
                Some(def(3, i64_type())),
                LegalizedScalarInstructionKind::SaturatingBinary {
                    operator,
                    left: input,
                    right: operand,
                },
            ),
            inst(
                4,
                Some(def(4, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(threshold)),
            ),
            inst(
                5,
                Some(def(5, ClosedScalarType::Boolean)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: LegalizedScalarComparison::LessThan,
                    operand_type: i64_type(),
                    right_operand_type: i64_type(),
                    left: result,
                    right: limit,
                },
            ),
        ];
        let block = LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Default::default(),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: comparison,
                    scalar_type: ClosedScalarType::Boolean,
                },
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            }),
        };
        let function = function_with_blocks(vec![(input, i64_type())], vec![block]);
        for (bound, expected) in [(maximum, Some(true)), (maximum + 1, None)] {
            let ranges = MachineValueRanges {
                parameters: vec![(input, ValueRange { min: 0, max: bound })],
                return_range: None,
            };
            let scoped = super::super::scoped_ranges::ScopedValueRanges::analyze(
                &function,
                Some(&ranges),
                None,
            );
            let required_for = |roots: &[ValueId]| {
                value_transport::required_values(
                    &function,
                    roots,
                    value_transport::DemandInputs {
                        ranges: Some(&scoped),
                        ..Default::default()
                    },
                )
            };
            let required = required_for(&[]);
            assert!(required.contains(&comparison));
            for value in [input, operand, result, limit] {
                assert_eq!(
                    required.contains(&value),
                    expected.is_none(),
                    "{operator:?} with bound {bound} at {value:?}"
                );
            }
            // Another use of the arithmetic result still needs its producers.
            let shared = required_for(&[result]);
            for value in [input, operand, result, comparison] {
                assert!(shared.contains(&value));
            }
            let analysis = ImmediateConstants::analyze_with_scoped_ranges(
                &function,
                ImmediateCapabilities {
                    architecture: target::Architecture::Aarch64,
                    add_i64_immediate: true,
                    subtract_i64_immediate: true,
                    compare_i64_immediate: true,
                },
                &[usize::MAX],
                &[],
                &required,
                None,
                None,
                &[],
                scoped,
                ImmediateFoldingPolicy {
                    static_compare: true,
                    ..ImmediateFoldingPolicy::default()
                },
            );
            let folded = analysis.static_compare(&function.blocks[0].instructions[3]);
            assert_eq!(
                folded.map(|comparison| comparison.result),
                expected,
                "{operator:?} with bound {bound}"
            );
        }
    }
}

#[test]
fn scoped_ranges_propagates_masked_and_shifted_ssa_for_signed_div_rem() {
    use legalized_operations::LegalizedExactIntegerOperator;

    let v_x = ValueId::new(1).unwrap();
    let v_c255 = ValueId::new(2).unwrap();
    let v_masked = ValueId::new(3).unwrap();
    let v_c8_pos = ValueId::new(4).unwrap();
    let v_div_pos = ValueId::new(5).unwrap();
    let v_c8_rem = ValueId::new(6).unwrap();
    let v_rem_pos = ValueId::new(7).unwrap();
    let v_c8_neg = ValueId::new(8).unwrap();
    let v_div_neg = ValueId::new(9).unwrap();

    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"scoped-mask-test",
    );

    // No MachineValueRanges (unconstrained signed `x: i64`).
    // `y = x & 255` proves `y in [0, 255]` so `y / 8` and `y % 8` strength-reduce,
    // while unmasked `x / 8` keeps signed negative-dividend lowering.
    let blocks = vec![LegalizedScalarBlock {
        id: BlockId::new(1).unwrap(),
        parameters: Vec::new(),
        structural_parameters: std::sync::Arc::new([]),
        instructions: vec![
            inst(
                2,
                Some(def(2, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(255)),
            ),
            inst(
                3,
                Some(def(3, i64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_x,
                    right: v_c255,
                },
            ),
            inst(
                4,
                Some(def(4, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
            ),
            inst(
                5,
                Some(def(5, i64_type())),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: LegalizedExactIntegerOperator::Divide,
                    left: v_masked,
                    right: v_c8_pos,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            inst(
                6,
                Some(def(6, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
            ),
            inst(
                7,
                Some(def(7, i64_type())),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: LegalizedExactIntegerOperator::Remainder,
                    left: v_masked,
                    right: v_c8_rem,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            inst(
                8,
                Some(def(8, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
            ),
            inst(
                9,
                Some(def(9, i64_type())),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: LegalizedExactIntegerOperator::Divide,
                    left: v_x,
                    right: v_c8_neg,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
        ],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Value {
                value: v_div_pos,
                scalar_type: i64_type(),
            },
            work: Vec::new().into(),
            effect: effect(),
            ownership: Vec::new().into(),
        }),
    }];
    let func = function_with_blocks(vec![(v_x, i64_type())], blocks);
    let required = value_transport::required_values(
        &func,
        &[v_x, v_masked, v_div_pos, v_rem_pos, v_div_neg],
        Default::default(),
    );
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let analyzed = ImmediateConstants::analyze_with_aliases(
        &func,
        caps,
        &[usize::MAX],
        &[v_x],
        &required,
        None,
        None,
        &[],
        None,
    );

    let div_pos = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[0].instructions[3])
        .unwrap();
    assert_eq!(
        (div_pos.other, div_pos.shift, div_pos.is_divide),
        (v_masked, 3, true)
    );

    let rem_pos = analyzed
        .power_of_two_remainder(&func.blocks[0].instructions[5])
        .unwrap();
    assert_eq!((rem_pos.dividend, rem_pos.shift), (v_masked, 3));

    // Negative twin: unmasked `x / 8` must NOT strength-reduce.
    assert!(
        analyzed
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[7])
            .is_none()
    );
}

#[test]
fn a_sealed_index_order_applies_only_after_its_exact_access() {
    use super::super::scoped_ranges::ScopedValueRanges;
    use legalized_operations::LegalizedScalarComparison::{Equal, LessThan};
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use operation_evidence::value_ranges::{ProvedValueRanges, SealedIndexOrder};
    use optimization_unit::AcceptedObligationFact;
    use semantic_vocabulary::PlaceId;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let value = |number| ValueId::new(number).unwrap();
    let index = value(1);
    let length = value(2);
    let other = value(3);
    let obligation = ObligationId::new(1).unwrap();
    let identity = |product: u8, fingerprint: u8| {
        let mut psi = target_lowering::test_support::psi();
        psi.program_fingerprint = terminal_psi::SemanticFingerprint::from_bytes([product; 32]);
        AcceptedObligationFact::new(
            psi,
            [fingerprint; 32],
            MachineId::new(1).unwrap(),
            OperationId::new(5).unwrap(),
            obligation,
            Vec::new(),
        )
        .identity
    };
    let accepted_fact = identity(1, 71);
    let mut load = inst(
        5,
        Some(def(5, u8_type())),
        LegalizedScalarInstructionKind::ByteSequenceRead {
            source: StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::SharedBorrow,
            ),
            indices: Vec::new().into(),
            index,
            length,
            obligation,
            accepted_fact,
        },
    );
    load.effect = EffectLink {
        input: 2,
        output: 3,
    };
    let compare = |number, predicate, left, right| {
        let mut instruction = inst(
            number,
            Some(def(number, ClosedScalarType::Boolean)),
            LegalizedScalarInstructionKind::Compare {
                predicate,
                operand_type: u64_type(),
                right_operand_type: u64_type(),
                left,
                right,
            },
        );
        instruction.effect = EffectLink {
            input: number - 3,
            output: number - 2,
        };
        instruction.work = std::sync::Arc::from([WorkSettlement {
            site: PsiProvenance::Operation(instruction.operation),
            units: 1,
        }]);
        instruction
    };
    let mut barrier = inst(
        9,
        Some(def(9, u64_type())),
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
    );
    // The prior comparison leaves token 6. A missing link must close the window.
    barrier.effect = EffectLink {
        input: 99,
        output: 100,
    };
    let mut after_effect = compare(10, Equal, index, length);
    after_effect.effect = EffectLink {
        input: 100,
        output: 101,
    };
    let block = |number, instructions, terminator| LegalizedScalarBlock {
        id: BlockId::new(number).unwrap(),
        parameters: Vec::new(),
        structural_parameters: std::sync::Arc::new([]),
        instructions,
        terminator,
    };
    let function = function_with_blocks(
        vec![
            (index, u64_type()),
            (length, u64_type()),
            (other, u64_type()),
        ],
        vec![
            block(
                1,
                vec![
                    compare(4, Equal, index, length),
                    load,
                    compare(6, Equal, index, length),
                    compare(7, LessThan, length, index),
                    compare(8, Equal, index, other),
                ],
                LegalizedScalarTerminator::Jump {
                    successor: succ(1, 2, Vec::new()),
                    effect: effect(),
                    ownership: Vec::new().into(),
                },
            ),
            block(
                2,
                vec![compare(11, Equal, index, length)],
                LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(2).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: index,
                        scalar_type: u64_type(),
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            ),
        ],
    );
    let order = SealedIndexOrder {
        machine: function.machine,
        operation: OperationId::new(5).unwrap(),
        obligation,
        accepted_fact: accepted_fact.bytes(),
        index,
        length,
    };
    let analyze = |function: &LegalizedScalarFunction, orders| {
        let mut ranges = ProvedValueRanges::empty();
        ranges.set_sealed_index_orders(orders);
        ScopedValueRanges::analyze(function, None, Some(&ranges))
    };
    let proved = analyze(&function, vec![order]);
    let answer = |number| proved.sealed_index_decision(value(number));
    assert_eq!(answer(4), None);
    assert_eq!(answer(6), Some((false, accepted_fact)));
    assert_eq!(function.blocks[0].instructions[2].work[0].units, 1);
    assert_eq!(answer(7), Some((false, accepted_fact)));
    assert_eq!(answer(8), None);
    assert_eq!(answer(11), None);
    let comparisons = &function.blocks[0].instructions;
    let constants = ImmediateConstants {
        folding_policy: ImmediateFoldingPolicy::all(),
        scoped_ranges: proved,
        ..ImmediateConstants::default()
    };
    assert!(constants.static_compare(&comparisons[0]).is_none());
    assert!(!constants.static_compare(&comparisons[2]).unwrap().result);
    assert!(!constants.static_compare(&comparisons[3]).unwrap().result);
    assert!(constants.static_compare(&comparisons[4]).is_none());
    assert!(
        constants
            .static_compare(&function.blocks[1].instructions[0])
            .is_none()
    );

    for stale in [
        Vec::new(),
        vec![SealedIndexOrder {
            accepted_fact: identity(2, 71).bytes(),
            ..order
        }],
        vec![SealedIndexOrder {
            accepted_fact: identity(1, 72).bytes(),
            ..order
        }],
        vec![SealedIndexOrder {
            operation: OperationId::new(4).unwrap(),
            ..order
        }],
        vec![SealedIndexOrder {
            machine: MachineId::new(2).unwrap(),
            ..order
        }],
        vec![SealedIndexOrder {
            obligation: ObligationId::new(2).unwrap(),
            ..order
        }],
        vec![SealedIndexOrder {
            index: other,
            ..order
        }],
        vec![SealedIndexOrder {
            length: other,
            ..order
        }],
    ] {
        let missing = analyze(&function, stale);
        assert_eq!(missing.sealed_index_decision(value(6)), None);
        assert_eq!(missing.decided_comparison(&comparisons[2]), None);
    }

    // Source indexing creates a private length measurement. Its u64
    // carrier still makes comparison with the maximum a usable consequence.
    let mut maximum = barrier.clone();
    maximum.kind =
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(u128::from(u64::MAX)));
    maximum.effect = EffectLink {
        input: 6,
        output: 7,
    };
    maximum.work = std::sync::Arc::from([WorkSettlement {
        site: PsiProvenance::Operation(maximum.operation),
        units: 1,
    }]);
    let mut with_literal = function.clone();
    with_literal.blocks[0]
        .instructions
        .extend([maximum, compare(10, Equal, index, value(9))]);
    let upper = analyze(&with_literal, vec![order]);
    assert_eq!(
        upper.sealed_index_decision(value(10)),
        Some((false, accepted_fact))
    );
    let exact = ImmediateConstants {
        folding_policy: ImmediateFoldingPolicy::all(),
        scoped_ranges: upper,
        ..ImmediateConstants::default()
    };
    assert!(
        !exact
            .static_compare(&with_literal.blocks[0].instructions[6])
            .unwrap()
            .result
    );
    with_literal.blocks[0].instructions[5].kind =
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(u128::from(u64::MAX - 1)));
    let weaker = analyze(&with_literal, vec![order]);
    assert_eq!(
        weaker.decided_comparison(&with_literal.blocks[0].instructions[6]),
        None
    );

    // Lowering a second bytes.length produces a fresh ID for the same
    // descriptor. The exact shared read is the only intervening operation.
    let length_at = |number, place, input| {
        let mut row = inst(
            number,
            Some(def(number, u64_type())),
            LegalizedScalarInstructionKind::ByteSequenceLength {
                source: StructuralArgument::whole(
                    PlaceId::new(place).unwrap(),
                    StructuralAccess::SharedBorrow,
                ),
                indices: Vec::new().into(),
                length_byte_offset: 8,
            },
        );
        row.effect = EffectLink {
            input,
            output: input + 1,
        };
        row
    };
    let mut reread = function.clone();
    let mut read = function.blocks[0].instructions[1].clone();
    let LegalizedScalarInstructionKind::ByteSequenceRead {
        length: read_length,
        ..
    } = &mut read.kind
    else {
        unreachable!()
    };
    *read_length = value(12);
    let sealed = SealedIndexOrder {
        length: value(12),
        ..order
    };
    let proof = |program: &LegalizedScalarFunction| {
        analyze(program, vec![sealed]).sealed_index_decision(value(7))
    };
    reread.blocks[0].instructions = vec![
        length_at(12, 1, 1),
        read,
        length_at(6, 1, 3),
        compare(7, LessThan, index, value(6)),
    ];
    assert_eq!(proof(&reread), Some((true, accepted_fact)));
    assert_eq!(
        analyze(&reread, vec![order]).sealed_index_decision(value(7)),
        None
    );
    reread.blocks[0].instructions[2] = length_at(6, 2, 3);
    assert_eq!(proof(&reread), None);
    reread.blocks[0].instructions[0] = length_at(12, 2, 1);
    assert_eq!(proof(&reread), None);
    reread.blocks[0].instructions[0] = length_at(12, 1, 1);
    reread.blocks[0].instructions[2] = length_at(6, 1, 4);
    assert_eq!(proof(&reread), None);

    // A shared observation of another slice has no effect on the first
    // descriptor. Its length cannot replace the sealed length, even if a
    // later read of the original descriptor is in scope.
    let ClosedScalarType::Integer(source_type) = u8_type() else {
        unreachable!()
    };
    let mut widen = inst(
        13,
        Some(def(13, u64_type())),
        LegalizedScalarInstructionKind::IntegerWiden {
            operand: value(5),
            source_type,
        },
    );
    widen.effect = EffectLink {
        input: 3,
        output: 4,
    };
    let mut distinct = reread.clone();
    let rows = &mut distinct.blocks[0].instructions;
    rows.truncate(2);
    rows.extend([
        widen,
        length_at(14, 2, 4),
        length_at(15, 1, 5),
        compare(9, LessThan, index, value(15)),
        compare(10, LessThan, index, value(14)),
        compare(11, LessThan, index, value(12)),
    ]);
    let checked = analyze(&distinct, vec![sealed]);
    let proved_less = Some((true, accepted_fact));
    assert_eq!(checked.sealed_index_decision(value(9)), proved_less);
    assert_eq!(checked.sealed_index_decision(value(10)), None);
    assert_eq!(checked.sealed_index_decision(value(11)), proved_less);
    assert_eq!(
        analyze(&distinct, vec![order]).sealed_index_decision(value(9)),
        None
    );
    let mut broken = distinct.clone();
    broken.blocks[0].instructions[3].effect.input = 99;
    assert_eq!(
        analyze(&broken, vec![sealed]).sealed_index_decision(value(9)),
        None
    );
    let LegalizedScalarInstructionKind::ByteSequenceLength {
        length_byte_offset, ..
    } = &mut distinct.blocks[0].instructions[4].kind
    else {
        unreachable!()
    };
    *length_byte_offset = 0;
    assert_eq!(
        analyze(&distinct, vec![sealed]).sealed_index_decision(value(9)),
        None
    );

    // A checked store changes one byte. Its bound relates to the exact
    // destination, even though the length is observed by a shared borrow.
    let mut store = reread.clone();
    let rows = &mut store.blocks[0].instructions;
    let mut byte = inst(
        13,
        Some(def(13, u8_type())),
        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(7)),
    );
    byte.effect = EffectLink {
        input: 0,
        output: 1,
    };
    rows[1].kind = LegalizedScalarInstructionKind::ByteSequenceWrite {
        destination: StructuralArgument::whole(
            PlaceId::new(1).unwrap(),
            StructuralAccess::MutableBorrow,
        ),
        indices: Vec::new().into(),
        index,
        value: value(13),
        length: value(12),
        obligation,
        accepted_fact,
    };
    rows[1].result = None;
    rows[2] = length_at(6, 1, 3);
    rows.insert(0, byte);
    assert_eq!(proof(&store), proved_less);
    store.blocks[0].instructions[3] = length_at(6, 2, 3);
    assert_eq!(proof(&store), None);
    store.blocks[0].instructions[1] = length_at(12, 2, 1);
    assert_eq!(proof(&store), None);

    // Each read establishes a different order. Only the matching proof may
    // justify a later comparison, including when both reads use one index.
    let second_site = OperationId::new(14).unwrap();
    let second_obligation = ObligationId::new(2).unwrap();
    let second_fact = AcceptedObligationFact::new(
        target_lowering::test_support::psi(),
        [73; 32],
        function.machine,
        second_site,
        second_obligation,
        Vec::new(),
    )
    .identity;
    let paired = |second_index, second_place| {
        let mut program = reread.clone();
        let mut other_load = inst(
            14,
            Some(def(14, u8_type())),
            LegalizedScalarInstructionKind::ByteSequenceRead {
                source: StructuralArgument::whole(
                    PlaceId::new(second_place).unwrap(),
                    StructuralAccess::SharedBorrow,
                ),
                indices: Vec::new().into(),
                index: second_index,
                length: value(13),
                obligation: second_obligation,
                accepted_fact: second_fact,
            },
        );
        other_load.effect = EffectLink {
            input: 4,
            output: 5,
        };
        let rows = &mut program.blocks[0].instructions;
        rows.truncate(2);
        rows[0] = length_at(12, 1, 1);
        rows.extend([
            length_at(13, second_place, 3),
            other_load,
            length_at(15, 1, 5),
            compare(9, LessThan, index, value(15)),
            length_at(16, second_place, 7),
            compare(11, LessThan, value(16), second_index),
            compare(17, LessThan, index, value(16)),
            compare(18, LessThan, index, value(12)),
        ]);
        rows[8].effect = EffectLink {
            input: 9,
            output: 10,
        };
        rows[9].effect = EffectLink {
            input: 10,
            output: 11,
        };
        let second = SealedIndexOrder {
            machine: function.machine,
            operation: second_site,
            obligation: second_obligation,
            accepted_fact: second_fact.bytes(),
            index: second_index,
            length: value(13),
        };
        (program, second)
    };
    let (pair, second) = paired(other, 2);
    let decisions = analyze(&pair, vec![sealed, second]);
    assert_eq!(decisions.sealed_index_decision(value(9)), proved_less);
    assert_eq!(
        decisions.sealed_index_decision(value(11)),
        Some((false, second_fact))
    );
    assert_eq!(decisions.sealed_index_decision(value(17)), None);
    assert_eq!(decisions.sealed_index_decision(value(18)), proved_less);
    for (next_index, next_place) in [(index, 2), (other, 1)] {
        let (pair, second) = paired(next_index, next_place);
        let decisions = analyze(&pair, vec![sealed, second]);
        assert_eq!(decisions.sealed_index_decision(value(9)), proved_less);
        assert_eq!(
            decisions.sealed_index_decision(value(11)),
            Some((false, second_fact))
        );
    }
    for orders in [
        vec![sealed],
        vec![second],
        vec![
            sealed,
            SealedIndexOrder {
                obligation,
                ..second
            },
        ],
        vec![
            sealed,
            SealedIndexOrder {
                operation: sealed.operation,
                ..second
            },
        ],
        vec![
            sealed,
            SealedIndexOrder {
                accepted_fact: accepted_fact.bytes(),
                ..second
            },
        ],
    ] {
        assert_eq!(analyze(&pair, orders).sealed_index_decision(value(9)), None);
    }
    let mut discontinuous = pair.clone();
    discontinuous.blocks[0].instructions[3].effect.input = 99;
    assert_eq!(
        analyze(&discontinuous, vec![sealed, second]).sealed_index_decision(value(9)),
        None
    );
    let mut changed = pair.clone();
    changed.blocks[0].instructions[2] = length_at(13, 1, 3);
    assert_eq!(
        analyze(&changed, vec![sealed, second]).sealed_index_decision(value(9)),
        None
    );
    let mut write = pair;
    write.blocks[0].instructions[3].kind = LegalizedScalarInstructionKind::ByteSequenceWrite {
        destination: StructuralArgument::whole(
            PlaceId::new(2).unwrap(),
            StructuralAccess::MutableBorrow,
        ),
        indices: Vec::new().into(),
        index: other,
        value: value(5),
        length: value(13),
        obligation: second_obligation,
        accepted_fact: second_fact,
    };
    write.blocks[0].instructions[3].result = None;
    assert_eq!(
        analyze(&write, vec![sealed, second]).sealed_index_decision(value(9)),
        None
    );

    let mut interrupted = function;
    interrupted.blocks[0]
        .instructions
        .extend([barrier, after_effect]);
    let stopped = analyze(&interrupted, vec![order]);
    assert_eq!(stopped.sealed_index_decision(value(10)), None);
    assert_eq!(
        stopped.decided_comparison(&interrupted.blocks[0].instructions[6]),
        None
    );
    // An unsealed read ends the window even when its token is contiguous.
    let mut other_read = interrupted.blocks[0].instructions[1].clone();
    other_read.operation = OperationId::new(9).unwrap();
    other_read.result = Some(def(9, u8_type()));
    other_read.effect = EffectLink {
        input: 6,
        output: 7,
    };
    interrupted.blocks[0].instructions[5] = other_read;
    interrupted.blocks[0].instructions[6].effect = EffectLink {
        input: 7,
        output: 8,
    };
    let replaced = analyze(&interrupted, vec![order]);
    assert_eq!(replaced.sealed_index_decision(value(10)), None);
}

#[test]
fn scoped_orders_follow_guarded_values_and_merge_all_arrivals() {
    use super::super::scoped_ranges::ScopedValueRanges;
    use legalized_operations::LegalizedScalarComparison::{Equal, LessOrEqual, LessThan};

    let value = |number| ValueId::new(number).unwrap();
    let compare = |number, predicate, left, right| {
        inst(
            number,
            Some(def(number, ClosedScalarType::Boolean)),
            LegalizedScalarInstructionKind::Compare {
                predicate,
                operand_type: i64_type(),
                right_operand_type: i64_type(),
                left: value(left),
                right: value(right),
            },
        )
    };
    let block = |number, parameters, instructions, terminator| LegalizedScalarBlock {
        id: BlockId::new(number).unwrap(),
        parameters,
        structural_parameters: std::sync::Arc::new([]),
        instructions,
        terminator,
    };
    let jump = |edge, lower, upper| LegalizedScalarTerminator::Jump {
        successor: succ(
            edge,
            4,
            vec![(value(11), value(lower)), (value(12), value(upper))],
        ),
        effect: effect(),
        ownership: Vec::new().into(),
    };
    // Neither input has an interval restriction. Sort the pair on the two
    // edges to the join, keeping the original IDs available there too.
    let function = function_with_blocks(
        vec![
            (value(1), i64_type()),
            (value(2), i64_type()),
            (value(3), i64_type()),
        ],
        vec![
            block(
                1,
                vec![],
                vec![compare(4, LessThan, 1, 2)],
                LegalizedScalarTerminator::Conditional {
                    condition: value(4),
                    when_true: succ(1, 2, vec![]),
                    when_false: succ(2, 3, vec![]),
                    effect: effect(),
                    ownership: Vec::new().into(),
                },
            ),
            block(
                2,
                vec![],
                vec![
                    compare(5, Equal, 1, 2),
                    compare(6, LessThan, 2, 1),
                    compare(7, Equal, 1, 3),
                ],
                jump(3, 1, 2),
            ),
            block(
                3,
                vec![],
                vec![compare(8, LessOrEqual, 2, 1), compare(9, Equal, 1, 2)],
                jump(4, 2, 1),
            ),
            block(
                4,
                vec![def(11, i64_type()), def(12, i64_type())],
                vec![
                    compare(10, LessThan, 1, 2),
                    compare(13, LessOrEqual, 11, 12),
                    compare(14, LessThan, 11, 12),
                ],
                LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(5).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: value(11),
                        scalar_type: i64_type(),
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            ),
        ],
    );
    let analysis = ScopedValueRanges::analyze(&function, None, None);
    let decision = |block: usize, index: usize| {
        analysis.decided_comparison(&function.blocks[block].instructions[index])
    };
    assert_eq!(decision(0, 0), None);
    assert_eq!(decision(1, 0), Some(false));
    assert_eq!(decision(1, 1), Some(false));
    assert_eq!(decision(1, 2), None);
    assert_eq!(decision(2, 0), Some(true));
    assert_eq!(decision(2, 1), None);
    assert_eq!(decision(3, 0), None);
    assert_eq!(decision(3, 1), Some(true));
    assert_eq!(decision(3, 2), None);

    // The sorted pair proves <= but allows equality. Only a strict comparison
    // needs the upper parameter at runtime. The return keeps the lower one.
    let demand = |root| {
        value_transport::required_values(
            &function,
            &[value(root)],
            value_transport::DemandInputs {
                ranges: Some(&analysis),
                ..Default::default()
            },
        )
    };
    let sorted = demand(13);
    assert!(sorted.contains(&value(11)));
    assert!(!sorted.contains(&value(12)));
    assert!(demand(14).contains(&value(12)));
    let constants = ImmediateConstants {
        folding_policy: ImmediateFoldingPolicy::all(),
        scoped_ranges: analysis,
        ..ImmediateConstants::default()
    };
    let comparisons = &function.blocks[3].instructions;
    assert!(constants.static_compare(&comparisons[1]).unwrap().result);
    assert!(constants.static_compare(&comparisons[2]).is_none());

    // A Boolean match branches on equality with a literal. Inverting the
    // literal changes which arm receives the strict order.
    for (literal, left, right) in [(true, 4, 15), (false, 15, 4)] {
        let mut matched = function.clone();
        let entry = &mut matched.blocks[0];
        entry.instructions.extend([
            inst(
                15,
                Some(def(15, ClosedScalarType::Boolean)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(u128::from(
                    literal,
                ))),
            ),
            inst(
                16,
                Some(def(16, ClosedScalarType::Boolean)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: Equal,
                    operand_type: ClosedScalarType::Boolean,
                    right_operand_type: ClosedScalarType::Boolean,
                    left: value(left),
                    right: value(right),
                },
            ),
        ]);
        let LegalizedScalarTerminator::Conditional { condition, .. } = &mut entry.terminator else {
            unreachable!()
        };
        *condition = value(16);
        let facts = ScopedValueRanges::analyze(&matched, None, None);
        assert_eq!(
            facts.decided_comparison(&matched.blocks[1].instructions[0]),
            literal.then_some(false)
        );
        assert_eq!(
            facts.decided_comparison(&matched.blocks[2].instructions[0]),
            Some(literal)
        );
    }
}

#[test]
fn scoped_boolean_outcomes_cross_parallel_bindings_only_when_every_edge_agrees() {
    use super::super::scoped_ranges::ScopedValueRanges;
    use legalized_operations::LegalizedScalarComparison::Equal;
    use semantic_vocabulary::ScalarType;

    let boolean = ClosedScalarType::Boolean;
    let value = |number| ValueId::new(number).unwrap();
    let flag = value(1);
    let inverted = value(2);
    let literal = value(3);
    let agreed = value(4);
    let mixed = value(5);
    let successor = |edge, source| {
        let mut successor = succ(edge, 2, vec![(agreed, source), (mixed, flag)]);
        for binding in &mut successor.bindings {
            binding.scalar_type = ScalarType::Boolean;
        }
        successor
    };
    let comparison = |number, operand| {
        inst(
            number,
            Some(def(number, boolean)),
            LegalizedScalarInstructionKind::Compare {
                predicate: Equal,
                operand_type: boolean,
                right_operand_type: boolean,
                left: operand,
                right: literal,
            },
        )
    };
    // A branch on !flag establishes both the tested result and its operand.
    // Each arm forwards the same truth value under a different SSA name.
    for (when_true, when_false, expected) in [(inverted, flag, true), (flag, inverted, false)] {
        let function = function_with_blocks(
            vec![(flag, boolean)],
            vec![
                LegalizedScalarBlock {
                    id: BlockId::new(1).unwrap(),
                    parameters: vec![],
                    structural_parameters: Default::default(),
                    instructions: vec![inst(
                        2,
                        Some(def(2, boolean)),
                        LegalizedScalarInstructionKind::BooleanNot { operand: flag },
                    )],
                    terminator: LegalizedScalarTerminator::Conditional {
                        condition: inverted,
                        when_true: successor(1, when_true),
                        when_false: successor(2, when_false),
                        effect: effect(),
                        ownership: vec![].into(),
                    },
                },
                LegalizedScalarBlock {
                    id: BlockId::new(2).unwrap(),
                    parameters: vec![def(4, boolean), def(5, boolean)],
                    structural_parameters: Default::default(),
                    instructions: vec![
                        inst(
                            3,
                            Some(def(3, boolean)),
                            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                        ),
                        comparison(6, agreed),
                        comparison(7, mixed),
                        comparison(8, flag),
                        comparison(9, inverted),
                    ],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(3).unwrap(),
                        value: LegalizedScalarReturnValue::Value {
                            value: value(6),
                            scalar_type: boolean,
                        },
                        work: Vec::new().into(),
                        effect: effect(),
                        ownership: Vec::new().into(),
                    }),
                },
            ],
        );
        let constants = ImmediateConstants {
            folding_policy: ImmediateFoldingPolicy::all(),
            scoped_ranges: ScopedValueRanges::analyze(&function, None, None),
            ..ImmediateConstants::default()
        };
        let comparisons = &function.blocks[1].instructions[1..];
        assert_eq!(
            constants
                .static_compare(&comparisons[0])
                .map(|fold| fold.result),
            Some(expected)
        );
        for comparison in &comparisons[1..] {
            assert!(constants.static_compare(comparison).is_none());
        }
    }
}

#[test]
fn widening_refreshes_outgoing_boolean_bindings_before_replaying_consumers() {
    use super::super::scoped_ranges::ScopedValueRanges;
    use semantic_vocabulary::ScalarType;

    let boolean = ClosedScalarType::Boolean;
    let value = |number| ValueId::new(number).unwrap();
    let literal = |number, bit| {
        inst(
            number,
            Some(def(number, boolean)),
            LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(bit)),
        )
    };
    let edge = |number, target, bindings| {
        let mut successor = succ(number, target, bindings);
        for binding in &mut successor.bindings {
            binding.scalar_type = ScalarType::Boolean;
        }
        successor
    };
    let block = |number, parameters, instructions, terminator| LegalizedScalarBlock {
        id: BlockId::new(number).unwrap(),
        parameters,
        structural_parameters: Default::default(),
        instructions,
        terminator,
    };
    let jump = |successor| LegalizedScalarTerminator::Jump {
        successor,
        effect: effect(),
        ownership: vec![].into(),
    };
    // All flags start true. A false flag advances one position per iteration.
    // The first flag changes only after the regular widening budget expires.
    let flags = 3..=34;
    let initial = flags
        .clone()
        .map(|number| (value(number), value(1)))
        .collect();
    let shifted = flags
        .clone()
        .map(|number| {
            let next = if number == 34 { 2 } else { number + 1 };
            (value(number), value(next))
        })
        .collect();
    let function = function_with_blocks(
        vec![],
        vec![
            block(
                1,
                vec![],
                vec![literal(1, 1), literal(2, 0)],
                jump(edge(1, 2, initial)),
            ),
            block(
                2,
                flags.map(|number| def(number, boolean)).collect(),
                vec![],
                jump(edge(2, 3, vec![(value(35), value(3))])),
            ),
            block(
                3,
                vec![def(35, boolean)],
                vec![inst(
                    36,
                    Some(def(36, boolean)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::Equal,
                        operand_type: boolean,
                        right_operand_type: boolean,
                        left: value(35),
                        right: value(1),
                    },
                )],
                LegalizedScalarTerminator::Conditional {
                    condition: value(36),
                    when_true: edge(3, 2, shifted),
                    when_false: edge(4, 4, vec![]),
                    effect: effect(),
                    ownership: vec![].into(),
                },
            ),
            block(
                4,
                vec![],
                vec![],
                LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(5).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: value(36),
                        scalar_type: boolean,
                    },
                    work: vec![].into(),
                    effect: effect(),
                    ownership: vec![].into(),
                }),
            ),
        ],
    );
    let facts = ScopedValueRanges::analyze(&function, None, None);
    assert_eq!(
        facts.decided_comparison(&function.blocks[2].instructions[0]),
        None
    );
}

#[test]
fn scoped_ranges_branch_guard_folds_then_arm_while_else_and_join_stay_sound() {
    let bool_type = ClosedScalarType::Boolean;
    let v_x = ValueId::new(1).unwrap();
    let v_c0_b1 = ValueId::new(2).unwrap();
    let v_cond_ge0 = ValueId::new(3).unwrap();
    let v_c255_b2 = ValueId::new(4).unwrap();
    let v_cond_le255 = ValueId::new(5).unwrap();

    // B3 (then: x in [0, 255]): check `x < 0` (false) and `255 < x` (false)
    let v_c0_b3 = ValueId::new(6).unwrap();
    let v_then_lt0 = ValueId::new(7).unwrap();
    let v_c255_b3 = ValueId::new(8).unwrap();
    let v_then_gt255 = ValueId::new(9).unwrap();

    // B4 (else: x < 0 OR x > 255 -> union is full i64): `x < 0` must NOT fold
    let v_c0_b4 = ValueId::new(10).unwrap();
    let v_else_lt0 = ValueId::new(11).unwrap();

    // B5 (join of B3 and B4): `x < 0` must NOT fold
    let v_c0_b5 = ValueId::new(12).unwrap();
    let v_join_lt0 = ValueId::new(13).unwrap();

    let blocks = vec![
        LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    2,
                    Some(def(2, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
                ),
                inst(
                    3,
                    Some(def(3, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_c0_b1,
                        right: v_x,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond_ge0,
                when_true: succ(1, 2, Vec::new()),
                when_false: succ(2, 4, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(2).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    4,
                    Some(def(4, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(255)),
                ),
                inst(
                    5,
                    Some(def(5, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_x,
                        right: v_c255_b2,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond_le255,
                when_true: succ(3, 3, Vec::new()),
                when_false: succ(4, 4, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(3).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    6,
                    Some(def(6, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
                ),
                inst(
                    7,
                    Some(def(7, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_x,
                        right: v_c0_b3,
                    },
                ),
                inst(
                    8,
                    Some(def(8, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(255)),
                ),
                inst(
                    9,
                    Some(def(9, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_c255_b3,
                        right: v_x,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(5, 5, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(4).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    10,
                    Some(def(10, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
                ),
                inst(
                    11,
                    Some(def(11, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_x,
                        right: v_c0_b4,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(6, 5, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(5).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    12,
                    Some(def(12, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
                ),
                inst(
                    13,
                    Some(def(13, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_x,
                        right: v_c0_b5,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(7).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_x,
                    scalar_type: i64_type(),
                },
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            }),
        },
    ];

    let mut func = function_with_blocks(vec![(v_x, i64_type())], blocks);
    // Try the same mask on both paths and after their join. Also check a
    // narrower mask and one with a hole inside the proved low byte.
    let mut roots = Vec::new();
    let mut masks = Vec::new();
    for (block, bits, reverse) in [
        (2, 255, false),
        (2, 255, true),
        (3, 255, false),
        (4, 255, false),
        (2, 127, false),
        (2, 510, false),
    ] {
        let mask_id = 14 + 2 * roots.len() as u64;
        let mask = ValueId::new(mask_id).unwrap();
        let result = ValueId::new(mask_id + 1).unwrap();
        let (left, right) = if reverse { (mask, v_x) } else { (v_x, mask) };
        func.blocks[block].instructions.extend([
            inst(
                mask_id,
                Some(def(mask_id, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(bits)),
            ),
            inst(
                mask_id + 1,
                Some(def(mask_id + 1, i64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd { left, right },
            ),
        ]);
        roots.push(result);
        masks.push(mask);
    }
    // A right shift by eight and a mask selecting bit eight both vanish
    // inside the low byte. Keep each producer on the other path and at
    // the join, where OR and XOR can still observe its result.
    let mut uses = Vec::new();
    for (block, use_union) in [(2, false), (2, true), (3, false), (4, true)] {
        for masked in [false, true] {
            let constant_id = 14 + 2 * masks.len() as u64 + 3 * uses.len() as u64;
            let constant = ValueId::new(constant_id).unwrap();
            let intermediate = ValueId::new(constant_id + 1).unwrap();
            let combined = ValueId::new(constant_id + 2).unwrap();
            let (literal, producer) = if masked {
                (
                    256,
                    LegalizedScalarInstructionKind::BitwiseAnd {
                        left: v_x,
                        right: constant,
                    },
                )
            } else {
                (
                    8,
                    LegalizedScalarInstructionKind::WrappingShiftRight {
                        value: v_x,
                        count: constant,
                    },
                )
            };
            func.blocks[block].instructions.extend([
                inst(
                    constant_id,
                    Some(def(constant_id, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(literal)),
                ),
                inst(
                    constant_id + 1,
                    Some(def(constant_id + 1, i64_type())),
                    producer,
                ),
                inst(
                    constant_id + 2,
                    Some(def(constant_id + 2, i64_type())),
                    if use_union {
                        LegalizedScalarInstructionKind::BitwiseOr {
                            left: v_x,
                            right: intermediate,
                        }
                    } else {
                        LegalizedScalarInstructionKind::BitwiseXor {
                            left: intermediate,
                            right: v_x,
                        }
                    },
                ),
            ]);
            roots.push(combined);
            uses.push((block, intermediate, combined));
        }
    }
    let scoped = super::super::scoped_ranges::ScopedValueRanges::analyze(&func, None, None);
    let demands = value_transport::required_values(
        &func,
        &roots,
        value_transport::DemandInputs {
            ranges: Some(&scoped),
            ..Default::default()
        },
    );
    for (index, result) in roots.iter().take(masks.len()).enumerate() {
        assert_eq!(demands.bitwise_source(*result), (index < 2).then_some(v_x));
        assert_eq!(demands.contains(&masks[index]), index >= 2);
    }
    for (block, intermediate, combined) in uses {
        let guarded = block == 2;
        assert_eq!(demands.bitwise_source(combined), guarded.then_some(v_x));
        assert_eq!(demands.contains(&intermediate), !guarded);
    }
    let required = value_transport::required_values(
        &func,
        &[
            v_x,
            v_cond_ge0,
            v_cond_le255,
            v_then_lt0,
            v_then_gt255,
            v_else_lt0,
            v_join_lt0,
        ],
        Default::default(),
    );
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let analyzed = ImmediateConstants::analyze_with_aliases(
        &func,
        caps,
        &[usize::MAX; 5],
        &[v_x],
        &required,
        None,
        None,
        &[],
        None,
    );

    // Inside `then` arm (B3): both clamp bounds fold away!
    let then_lt0 = analyzed
        .static_compare(&func.blocks[2].instructions[1])
        .unwrap();
    assert!(!then_lt0.result);
    let then_gt255 = analyzed
        .static_compare(&func.blocks[2].instructions[3])
        .unwrap();
    assert!(!then_gt255.result);

    // Inside `else` arm (B4) and post-merge join (B5): must stay dynamic!
    assert!(
        analyzed
            .static_compare(&func.blocks[3].instructions[1])
            .is_none()
    );
    assert!(
        analyzed
            .static_compare(&func.blocks[4].instructions[1])
            .is_none()
    );
}

#[test]
fn scoped_ranges_loop_induction_variable_unlocks_div_rem_in_body() {
    use legalized_operations::LegalizedExactIntegerOperator;

    let bool_type = ClosedScalarType::Boolean;
    let v_zero = ValueId::new(1).unwrap();
    let v_i_phi = ValueId::new(2).unwrap();
    let v_c64 = ValueId::new(3).unwrap();
    let v_cond = ValueId::new(4).unwrap();
    let v_c4_div = ValueId::new(5).unwrap();
    let v_div = ValueId::new(6).unwrap();
    let v_c4_rem = ValueId::new(7).unwrap();
    let v_rem = ValueId::new(8).unwrap();
    let v_c1 = ValueId::new(9).unwrap();
    let v_i_next = ValueId::new(10).unwrap();

    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"scoped-loop-test",
    );

    // B1 (entry): i0 = 0; jump B2(i_phi = i0)
    // B2 (header, i_phi): cond = i_phi < 64; if cond -> B3 else -> B4
    // B3 (body): i_phi / 4, i_phi % 4, i_next = i_phi + 1; jump B2(i_phi = i_next)
    // B4 (exit): return i_phi
    let blocks = vec![
        LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![inst(
                1,
                Some(def(1, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0)),
            )],
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(1, 2, vec![(v_i_phi, v_zero)]),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(2).unwrap(),
            parameters: vec![def(2, i64_type())],
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    3,
                    Some(def(3, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(64)),
                ),
                inst(
                    4,
                    Some(def(4, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_i_phi,
                        right: v_c64,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: succ(2, 3, Vec::new()),
                when_false: succ(3, 4, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(3).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    5,
                    Some(def(5, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4)),
                ),
                inst(
                    6,
                    Some(def(6, i64_type())),
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: LegalizedExactIntegerOperator::Divide,
                        left: v_i_phi,
                        right: v_c4_div,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                ),
                inst(
                    7,
                    Some(def(7, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4)),
                ),
                inst(
                    8,
                    Some(def(8, i64_type())),
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: LegalizedExactIntegerOperator::Remainder,
                        left: v_i_phi,
                        right: v_c4_rem,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                ),
                inst(
                    9,
                    Some(def(9, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(1)),
                ),
                inst(
                    10,
                    Some(def(10, i64_type())),
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: LegalizedExactIntegerOperator::Add,
                        left: v_i_phi,
                        right: v_c1,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(4, 2, vec![(v_i_phi, v_i_next)]),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(4).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: Vec::new(),
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(5).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_i_phi,
                    scalar_type: i64_type(),
                },
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            }),
        },
    ];

    let func = function_with_blocks(Vec::new(), blocks);
    let required = value_transport::required_values(
        &func,
        &[v_zero, v_i_phi, v_cond, v_div, v_rem, v_i_next],
        Default::default(),
    );
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let analyzed = ImmediateConstants::analyze_with_aliases(
        &func,
        caps,
        &[usize::MAX; 4],
        &[],
        &required,
        None,
        None,
        &[],
        None,
    );

    // Header compare `i_phi < 64` must NOT be statically folded (i_phi in [0, 64]).
    assert!(
        analyzed
            .static_compare(&func.blocks[1].instructions[1])
            .is_none()
    );

    // Body `i_phi / 4` and `i_phi % 4` MUST strength-reduce (i_phi in [0, 63]).
    let div = analyzed
        .power_of_two_multiply_or_divide(&func.blocks[2].instructions[1])
        .unwrap();
    assert_eq!((div.other, div.shift, div.is_divide), (v_i_phi, 2, true));
    let rem = analyzed
        .power_of_two_remainder(&func.blocks[2].instructions[3])
        .unwrap();
    assert_eq!((rem.dividend, rem.shift), (v_i_phi, 2));
}

#[test]
fn scoped_ranges_cfg_join_uses_union_not_intersection() {
    use legalized_operations::LegalizedExactIntegerOperator;
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};

    let bool_type = ClosedScalarType::Boolean;
    let v_cond = ValueId::new(1).unwrap();
    let v_x = ValueId::new(2).unwrap();
    let v_y = ValueId::new(3).unwrap();
    let v_joined = ValueId::new(4).unwrap();
    let v_c8 = ValueId::new(5).unwrap();
    let v_div = ValueId::new(6).unwrap();
    let v_c20 = ValueId::new(7).unwrap();
    let v_le20 = ValueId::new(8).unwrap();

    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"scoped-join-union-test",
    );

    // B1 branches on `v_cond` to B2 (passes `v_x in [-5, 10]`) or B3 (passes `v_y in [0, 20]`).
    // B4 joins `v_joined` -> MUST be `[-5, 20]` (union), NEVER `[0, 10]` (intersection)!
    // Therefore `v_joined / 8` in B4 must NOT strength-reduce (negative values possible!),
    // while `v_joined <= 20` DOES fold to `true`.
    let blocks = vec![
        LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: Vec::new(),
            terminator: LegalizedScalarTerminator::Conditional {
                condition: v_cond,
                when_true: succ(1, 2, Vec::new()),
                when_false: succ(2, 3, Vec::new()),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(2).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: Vec::new(),
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(3, 4, vec![(v_joined, v_x)]),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(3).unwrap(),
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: Vec::new(),
            terminator: LegalizedScalarTerminator::Jump {
                successor: succ(4, 4, vec![(v_joined, v_y)]),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        },
        LegalizedScalarBlock {
            id: BlockId::new(4).unwrap(),
            parameters: vec![def(4, i64_type())],
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    5,
                    Some(def(5, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
                ),
                inst(
                    6,
                    Some(def(6, i64_type())),
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: LegalizedExactIntegerOperator::Divide,
                        left: v_joined,
                        right: v_c8,
                        obligation: ob,
                        accepted_fact: fact,
                    },
                ),
                inst(
                    7,
                    Some(def(7, i64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(20)),
                ),
                inst(
                    8,
                    Some(def(8, bool_type)),
                    LegalizedScalarInstructionKind::Compare {
                        predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                        operand_type: i64_type(),
                        right_operand_type: i64_type(),
                        left: v_joined,
                        right: v_c20,
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(5).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_div,
                    scalar_type: i64_type(),
                },
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            }),
        },
    ];

    let func = function_with_blocks(
        vec![(v_cond, bool_type), (v_x, i64_type()), (v_y, i64_type())],
        blocks,
    );
    let required = value_transport::required_values(
        &func,
        &[v_cond, v_x, v_y, v_joined, v_div, v_le20],
        Default::default(),
    );
    let ranges = MachineValueRanges {
        parameters: vec![
            (v_x, ValueRange::new(-5, 10).unwrap()),
            (v_y, ValueRange::new(0, 20).unwrap()),
        ],
        return_range: None,
    };
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };
    let analyzed = ImmediateConstants::analyze_with_aliases(
        &func,
        caps,
        &[usize::MAX; 4],
        &[v_cond, v_x, v_y],
        &required,
        None,
        None,
        &[],
        Some(&ranges),
    );

    // Soundness negative twin: `[-5, 10] U [0, 20] = [-5, 20]` contains negative
    // values, so signed `/ 8` must NOT strength-reduce to unsigned shift.
    assert!(
        analyzed
            .power_of_two_multiply_or_divide(&func.blocks[3].instructions[1])
            .is_none()
    );
    // Upper bound 20 IS preserved across the union.
    let le20 = analyzed
        .static_compare(&func.blocks[3].instructions[3])
        .unwrap();
    assert!(le20.result);
}

#[test]
fn immediate_folding_policy_gates_power_of_two_and_static_compare_and_dce() {
    use legalized_operations::{LegalizedExactIntegerOperator, LegalizedScalarReturnValue};
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use semantic_vocabulary::{BlockId, EdgeId, ObligationId, ValueId};

    let bool_type = ClosedScalarType::Boolean;
    let v_param = ValueId::new(1).unwrap();
    let v_eight = ValueId::new(2).unwrap();
    let v_mul = ValueId::new(3).unwrap();
    let v_div = ValueId::new(4).unwrap();
    let v_bound = ValueId::new(5).unwrap();
    let v_cmp = ValueId::new(6).unwrap();
    let v_dead_const = ValueId::new(7).unwrap();
    let v_dead_add = ValueId::new(8).unwrap();
    let v_mask_const = ValueId::new(9).unwrap();
    let v_masked = ValueId::new(10).unwrap();
    let v_sum = ValueId::new(11).unwrap();
    let ob = ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"immediate-folding-policy-test",
    );

    let blocks = vec![LegalizedScalarBlock {
        id: BlockId::new(1).unwrap(),
        parameters: Vec::new(),
        structural_parameters: std::sync::Arc::new([]),
        instructions: vec![
            inst(
                1,
                Some(def(2, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(8)),
            ),
            inst(
                2,
                Some(def(3, i64_type())),
                LegalizedScalarInstructionKind::WrappingMultiply {
                    left: v_param,
                    right: v_eight,
                },
            ),
            inst(
                3,
                Some(def(4, i64_type())),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: LegalizedExactIntegerOperator::Divide,
                    left: v_param,
                    right: v_eight,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            inst(
                4,
                Some(def(5, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(100)),
            ),
            inst(
                5,
                Some(def(6, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                    operand_type: i64_type(),
                    right_operand_type: i64_type(),
                    left: v_param,
                    right: v_bound,
                },
            ),
            inst(
                6,
                Some(def(7, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(99)),
            ),
            inst(
                7,
                Some(def(8, u64_type())),
                LegalizedScalarInstructionKind::WrappingAdd {
                    left: v_dead_const,
                    right: v_dead_const,
                },
            ),
            inst(
                8,
                Some(def(9, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(0xff)),
            ),
            inst(
                9,
                Some(def(10, i64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_param,
                    right: v_mask_const,
                },
            ),
            inst(
                10,
                Some(def(11, i64_type())),
                LegalizedScalarInstructionKind::WrappingAdd {
                    left: v_mul,
                    right: v_div,
                },
            ),
        ],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Value {
                value: v_sum,
                scalar_type: i64_type(),
            },
            work: Vec::new().into(),
            effect: effect(),
            ownership: Vec::new().into(),
        }),
    }];
    let func = function_with_blocks(vec![(v_param, i64_type())], blocks);
    let _ = (v_dead_add, v_masked);

    let proved = MachineValueRanges {
        parameters: vec![(v_param, ValueRange::new(0, 15).unwrap())],
        return_range: None,
    };
    let scoped =
        super::super::scoped_ranges::ScopedValueRanges::analyze(&func, Some(&proved), None);

    // Negative twin: `allow_scalar_cleanup = false` disables dead pure-scalar DCE
    // and range-driven bitwise mask elision.
    let required_no_cleanup = value_transport::required_values(
        &func,
        &[v_param, v_cmp, v_masked],
        value_transport::DemandInputs {
            ranges: Some(&scoped),
            allow_scalar_cleanup: false,
            ..Default::default()
        },
    );
    assert!(!value_transport::is_dead_elidable_scalar(
        &func.blocks[0].instructions[6],
        &required_no_cleanup,
    ));
    assert!(required_no_cleanup.bitwise_source(v_masked).is_none());

    // Positive twin: `allow_scalar_cleanup = true` elides the dead pure scalar
    // and records the unchanged bitwise source.
    let required_with_cleanup = value_transport::required_values(
        &func,
        &[v_param, v_cmp, v_masked],
        value_transport::DemandInputs {
            ranges: Some(&scoped),
            ..Default::default()
        },
    );
    assert!(value_transport::is_dead_elidable_scalar(
        &func.blocks[0].instructions[6],
        &required_with_cleanup,
    ));
    assert_eq!(
        required_with_cleanup.bitwise_source(v_masked),
        Some(v_param)
    );

    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };

    // Empty folding policy: neither power-of-two mul/div nor static compare folds.
    let empty_policy = ImmediateConstants::analyze_with_scoped_ranges(
        &func,
        caps,
        &[usize::MAX],
        &[v_param, v_cmp, v_masked],
        &required_no_cleanup,
        None,
        None,
        &[],
        scoped.clone(),
        ImmediateFoldingPolicy::default(),
    );
    assert!(
        empty_policy
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[1])
            .is_none()
    );
    assert!(
        empty_policy
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[2])
            .is_none()
    );
    assert!(
        empty_policy
            .static_compare(&func.blocks[0].instructions[4])
            .is_none()
    );

    // TargetInstructionFusion only: folds power-of-two mul/div, leaves static compare unfolded.
    let fusion_only = ImmediateConstants::analyze_with_scoped_ranges(
        &func,
        caps,
        &[usize::MAX],
        &[v_param, v_cmp, v_masked],
        &required_no_cleanup,
        None,
        None,
        &[],
        scoped.clone(),
        ImmediateFoldingPolicy {
            power_of_two_multiply_or_divide: true,
            ..ImmediateFoldingPolicy::default()
        },
    );
    assert_eq!(
        fusion_only
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[1])
            .map(|folded| (folded.shift, folded.is_divide)),
        Some((3, false))
    );
    assert_eq!(
        fusion_only
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[2])
            .map(|folded| (folded.shift, folded.is_divide)),
        Some((3, true))
    );
    assert!(
        fusion_only
            .static_compare(&func.blocks[0].instructions[4])
            .is_none()
    );

    // TargetScalarCleanup only: folds static compare, leaves power-of-two mul/div unfolded.
    let cleanup_only = ImmediateConstants::analyze_with_scoped_ranges(
        &func,
        caps,
        &[usize::MAX],
        &[v_param, v_cmp, v_masked],
        &required_with_cleanup,
        None,
        None,
        &[],
        scoped,
        ImmediateFoldingPolicy {
            static_compare: true,
            ..ImmediateFoldingPolicy::default()
        },
    );
    assert!(
        cleanup_only
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[1])
            .is_none()
    );
    assert!(
        cleanup_only
            .power_of_two_multiply_or_divide(&func.blocks[0].instructions[2])
            .is_none()
    );
    assert_eq!(
        cleanup_only
            .static_compare(&func.blocks[0].instructions[4])
            .map(|folded| folded.result),
        Some(true)
    );
}

#[test]
fn immediate_constants_retains_invoke_no_normal_selector_and_boolean_guard_operand() {
    let b1 = BlockId::new(1).unwrap();
    let b2 = BlockId::new(2).unwrap();
    let v_param = ValueId::new(1).unwrap();
    let v_sel = ValueId::new(2).unwrap();
    let v_sum = ValueId::new(3).unwrap();
    let call_plan = calling_conventions::evaluate_call_plan(
        calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
        &calling_conventions::CallSignature {
            parameters: vec![calling_conventions::ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    let caps = ImmediateCapabilities {
        architecture: target::Architecture::Aarch64,
        add_i64_immediate: true,
        subtract_i64_immediate: true,
        compare_i64_immediate: true,
    };

    // Case 1: constant used once in ExactBinary::Add and again as an
    // InvokeNoNormal Callable selector must not be folded away.
    let invoke_func = LegalizedScalarFunction {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: call_plan.clone(),
        structural: None,
        parameters: vec![legalized_operations::LegalizedScalarParameter {
            value: v_param,
            scalar_type: u64_type(),
            definition_site: ValueDefinitionSite::FunctionParameter(0),
            placement: call_plan.parameters[0].clone(),
        }],
        entry_block: b1,
        blocks: vec![LegalizedScalarBlock {
            id: b1,
            parameters: Vec::new(),
            structural_parameters: std::sync::Arc::new([]),
            instructions: vec![
                inst(
                    1,
                    Some(def(2, u64_type())),
                    LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                ),
                inst(
                    2,
                    Some(def(3, u64_type())),
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                        left: v_param,
                        right: v_sel,
                        obligation: ObligationId::new(1).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                ),
            ],
            terminator: LegalizedScalarTerminator::InvokeNoNormal {
                psi_edge: EdgeId::new(1).unwrap(),
                call: legalized_operations::LegalizedScalarCall {
                    suspension_crossing: None,
                    descriptor_origins: std::sync::Arc::from([]),
                    access_bindings: std::sync::Arc::from([]),
                    source: target_vocabulary::NativeCallOrigin::Authored,
                    target: target_vocabulary::NativeCallTarget::Callable {
                        callee: v_sel,
                        contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                    },
                    call_plan: call_plan.clone(),
                    arguments: vec![legalized_operations::LegalizedScalarArgument::Scalar {
                        source: operation_operands::values::AbstractResult {
                            value: v_sum,
                            scalar_type: u64_type().as_checking(),
                        },
                        placement: call_plan.parameters[0].clone(),
                    }]
                    .into(),
                    result_placement: None,
                    structural_result: None,
                    claim_transfers: std::sync::Arc::from([]),
                    requirement_obligations: std::sync::Arc::from([]),
                    crash_continuations: std::sync::Arc::from([]),
                },
                declared_result: operation_operands::values::AbstractFunctionResult::Unit,
                work: Vec::new().into(),
                effect: effect(),
                ownership: Vec::new().into(),
            },
        }],
    };
    let required = value_transport::required_values(&invoke_func, &[], Default::default());
    let imm = ImmediateConstants::analyze(&invoke_func, caps, &[2], &[], &required, None);
    assert!(
        !imm.is_folded_constant(&invoke_func.blocks[0].instructions[0]),
        "constant used as InvokeNoNormal callable selector must remain materialized"
    );

    // Case 2: Boolean constant used in an earlier foldable Compare and also as
    // `guard.operand` of a branch-suffix BooleanGuard (`c_false == c_true`)
    // must be retained so branch lowering can resolve `guard.operand`.
    let bool_ty = ClosedScalarType::Boolean;
    let v_false = ValueId::new(10).unwrap();
    let v_true = ValueId::new(11).unwrap();
    let v_cmp_other = ValueId::new(12).unwrap();
    let v_guard = ValueId::new(13).unwrap();
    let v_flag = ValueId::new(14).unwrap();
    let bool_call_plan = calling_conventions::evaluate_call_plan(
        calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
        &calling_conventions::CallSignature {
            parameters: vec![calling_conventions::ValueShape::integer(1, 1)],
            result: Some(calling_conventions::ValueShape::integer(1, 1)),
        },
    )
    .unwrap();
    let guard_func = LegalizedScalarFunction {
        machine: MachineId::new(2).unwrap(),
        attachment: None,
        provenance: Default::default(),
        call_plan: bool_call_plan.clone(),
        structural: None,
        parameters: vec![legalized_operations::LegalizedScalarParameter {
            value: v_flag,
            scalar_type: bool_ty,
            definition_site: ValueDefinitionSite::FunctionParameter(0),
            placement: bool_call_plan.parameters[0].clone(),
        }],
        entry_block: b1,
        blocks: vec![
            LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::new([]),
                instructions: vec![
                    inst(
                        1,
                        Some(def(10, bool_ty)),
                        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0)),
                    ),
                    inst(
                        2,
                        Some(def(11, bool_ty)),
                        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                    ),
                    // Earlier foldable compare using `v_false` as immediate `0`.
                    inst(
                        3,
                        Some(def(12, bool_ty)),
                        LegalizedScalarInstructionKind::Compare {
                            predicate: legalized_operations::LegalizedScalarComparison::Equal,
                            operand_type: bool_ty,
                            right_operand_type: bool_ty,
                            left: v_flag,
                            right: v_false,
                        },
                    ),
                    // Branch-suffix BooleanGuard whose `operand` is `v_false` and `constant` is `v_true`.
                    inst(
                        4,
                        Some(def(13, bool_ty)),
                        LegalizedScalarInstructionKind::Compare {
                            predicate: legalized_operations::LegalizedScalarComparison::Equal,
                            operand_type: bool_ty,
                            right_operand_type: bool_ty,
                            left: v_false,
                            right: v_true,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Conditional {
                    condition: v_guard,
                    when_true: legalized_operations::LegalizedScalarSuccessor {
                        edge: EdgeId::new(1).unwrap(),
                        target: b2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    when_false: legalized_operations::LegalizedScalarSuccessor {
                        edge: EdgeId::new(2).unwrap(),
                        target: b2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        work: Vec::new().into(),
                        cleanup_calls: Vec::new().into(),
                    },
                    effect: effect(),
                    ownership: Vec::new().into(),
                },
            },
            LegalizedScalarBlock {
                id: b2,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::new([]),
                instructions: Vec::new(),
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(3).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_cmp_other,
                        scalar_type: bool_ty,
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            },
        ],
    };
    let required_guard = value_transport::required_values(&guard_func, &[], Default::default());
    let imm_guard =
        ImmediateConstants::analyze(&guard_func, caps, &[3, 0], &[], &required_guard, None);
    assert!(
        !imm_guard.is_folded_constant(&guard_func.blocks[0].instructions[0]),
        "constant serving as branch-suffix BooleanGuard operand must not be folded away"
    );
}

#[test]
fn bitwise_and_two_constants_folds_mask_operand_matching_emit_precedence() {
    let u32_ty = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
    );
    let b1 = BlockId::new(1).unwrap();
    let v_left = ValueId::new(1).unwrap();
    let v_right = ValueId::new(2).unwrap();
    let v_res = ValueId::new(3).unwrap();

    let u32_call_plan = calling_conventions::evaluate_call_plan(
        calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
        &calling_conventions::CallSignature {
            parameters: Vec::new(),
            result: Some(calling_conventions::ValueShape::integer(4, 4)),
        },
    )
    .unwrap();

    for (architecture, right_mask) in [
        (target::Architecture::Aarch64, 0xFFFF_FFFEu128),
        (target::Architecture::X86_64, 0x7FFF_FFFEu128),
    ] {
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: u32_call_plan.clone(),
            structural: None,
            parameters: Vec::new(),
            entry_block: b1,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::new([]),
                instructions: vec![
                    inst(
                        1,
                        Some(def(1, u32_ty)),
                        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(1)),
                    ),
                    inst(
                        2,
                        Some(def(2, u32_ty)),
                        LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(
                            right_mask,
                        )),
                    ),
                    inst(
                        3,
                        Some(def(3, u32_ty)),
                        LegalizedScalarInstructionKind::BitwiseAnd {
                            left: v_left,
                            right: v_right,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_res,
                        scalar_type: u32_ty,
                    },
                    work: Vec::new().into(),
                    effect: effect(),
                    ownership: Vec::new().into(),
                }),
            }],
        };
        let caps = ImmediateCapabilities {
            architecture,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let imm = ImmediateConstants::analyze(&func, caps, &[3], &[], &required, None);

        // `emit` tries `bitwise_and_mask` before `bitwise_logical_immediate`, so `v_left` (1)
        // is folded as the mask and `v_right` (logical immediate only) must remain materialized.
        assert!(
            imm.is_folded_constant(&func.blocks[0].instructions[0]),
            "left mask constant should be folded for {architecture:?}"
        );
        assert!(
            !imm.is_folded_constant(&func.blocks[0].instructions[1]),
            "right logical-immediate-only constant must stay materialized for {architecture:?}"
        );
        let folded = imm
            .bitwise_and_mask(&func.blocks[0].instructions[2], architecture)
            .expect("bitwise_and_mask should match left constant");
        assert_eq!(folded.constant, v_left);
        assert_eq!(folded.other, v_right);
        assert!(folded.folded_constant.is_some());
    }
}
