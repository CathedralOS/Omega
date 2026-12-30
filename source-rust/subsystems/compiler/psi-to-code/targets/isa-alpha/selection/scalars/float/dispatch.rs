use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatComparisonOperation as Relation, IeeeFloatFormat,
};
use target_vocabulary::{
    IeeeFloatArithmeticOperation as Op, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
    IeeeFloatToIntegerDomain, NearestIeeeFloatArithmeticRealization,
};

use super::super::{
    Instruction, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3, TEMP4, TEMP5, TEMP6, TEMP7,
    Value, ValueId,
};
use super::{AlphaRounding, FLOAT_OUT, FLOAT_TMP};

impl Selector<'_> {
    pub(in super::super) fn nearest_ieee_float_arithmetic(
        &mut self,
        destination: ValueId,
        realization: NearestIeeeFloatArithmeticRealization,
        arguments: &[ValueId],
    ) -> Result<(), String> {
        if realization.x86_scalar_fma.is_some() {
            return Err("Alpha does not support x86 scalar FMA providers".into());
        }
        let format = realization.format;
        let expected_float = ClosedScalarType::IeeeFloat(format);
        let (min_normal, inf, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (0x0080_0000u64, 0x7f80_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (
                0x0010_0000_0000_0000u64,
                0x7ff0_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        match realization.operation {
            Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::DirectedBinary { .. } => {
                let (binary_op, rounding) = match realization.operation {
                    Op::Add => (IeeeFloatBinaryOperation::Add, AlphaRounding::NearestEven),
                    Op::Subtract => (
                        IeeeFloatBinaryOperation::Subtract,
                        AlphaRounding::NearestEven,
                    ),
                    Op::Multiply => (
                        IeeeFloatBinaryOperation::Multiply,
                        AlphaRounding::NearestEven,
                    ),
                    Op::Divide => (IeeeFloatBinaryOperation::Divide, AlphaRounding::NearestEven),
                    Op::DirectedBinary {
                        operation,
                        rounding,
                    } => (operation, AlphaRounding::from(rounding)),
                    Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float binary op requires 2 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float binary left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float binary right operand type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float binary result type mismatch",
                )?;
                match binary_op {
                    IeeeFloatBinaryOperation::Add => self.emit_add_sub(
                        FLOAT_OUT,
                        format,
                        Value(left),
                        Value(right),
                        false,
                        rounding,
                    ),
                    IeeeFloatBinaryOperation::Subtract => self.emit_add_sub(
                        FLOAT_OUT,
                        format,
                        Value(left),
                        Value(right),
                        true,
                        rounding,
                    ),
                    IeeeFloatBinaryOperation::Multiply => {
                        self.emit_multiply(FLOAT_OUT, format, Value(left), Value(right), rounding)
                    }
                    IeeeFloatBinaryOperation::Divide => {
                        self.emit_divide(FLOAT_OUT, format, Value(left), Value(right), rounding)
                    }
                }
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::SquareRoot | Op::DirectedSquareRoot { .. } => {
                let rounding = match realization.operation {
                    Op::SquareRoot => AlphaRounding::NearestEven,
                    Op::DirectedSquareRoot { rounding } => AlphaRounding::from(rounding),
                    Op::DirectedBinary { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float square root requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float square root argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float square root result type mismatch",
                )?;
                self.emit_square_root(FLOAT_OUT, format, Value(argument), rounding);
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::MultiplyThenAdd => {
                let [left, right, addend] = *arguments else {
                    return Err("Alpha IEEE float multiply-then-add requires 3 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float multiply-then-add left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float multiply-then-add right operand type mismatch",
                )?;
                self.check_scalar_type(
                    addend,
                    expected_float,
                    "Alpha IEEE float multiply-then-add addend type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float multiply-then-add result type mismatch",
                )?;
                self.emit_multiply(
                    FLOAT_TMP,
                    format,
                    Value(left),
                    Value(right),
                    AlphaRounding::NearestEven,
                );
                self.emit_add_sub(
                    FLOAT_OUT,
                    format,
                    FLOAT_TMP,
                    Value(addend),
                    false,
                    AlphaRounding::NearestEven,
                );
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::FusedMultiplyAdd | Op::DirectedFusedMultiplyAdd { .. } => {
                let rounding = match realization.operation {
                    Op::FusedMultiplyAdd => AlphaRounding::NearestEven,
                    Op::DirectedFusedMultiplyAdd { rounding } => AlphaRounding::from(rounding),
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [left, right, addend] = *arguments else {
                    return Err("Alpha IEEE float FMA requires 3 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float FMA left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float FMA right operand type mismatch",
                )?;
                self.check_scalar_type(
                    addend,
                    expected_float,
                    "Alpha IEEE float FMA addend type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float FMA result type mismatch",
                )?;
                self.emit_fma(
                    FLOAT_OUT,
                    format,
                    Value(left),
                    Value(right),
                    Value(addend),
                    rounding,
                );
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float predicate requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float predicate argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    "Alpha IEEE float predicate result must be Boolean",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let is_true = self.label();
                let is_false = self.label();
                let done = self.label();
                match realization.operation {
                    Op::IsNan => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(SCRATCH, TEMP2, is_true),
                        ]);
                    }
                    Op::IsInfinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpEqual(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsFinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsNormal => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_false),
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsSubnormal => {
                        self.code.extend([
                            Instruction::JumpZero(TEMP2, is_false),
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                }
                self.code.extend([
                    Instruction::Label(is_false),
                    Instruction::Imm(FLOAT_OUT, 0),
                    Instruction::Jump(done),
                    Instruction::Label(is_true),
                    Instruction::Imm(FLOAT_OUT, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Negate => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float negate requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float negate argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float negate result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let set_neg = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(FLOAT_OUT, TEMP2),
                    Instruction::JumpZero(TEMP1, set_neg),
                    Instruction::Jump(done),
                    Instruction::Label(set_neg),
                    Instruction::Imm(SCRATCH, sign_bit),
                    Instruction::Add(FLOAT_OUT, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Minimum | Op::Maximum => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float min/max requires 2 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float min/max left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float min/max right operand type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float min/max result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(left), format, TEMP1, TEMP2, Some(TEMP5));
                self.emit_split_ieee_float(Value(right), format, TEMP3, TEMP4, Some(TEMP6));
                let relation = if realization.operation == Op::Minimum {
                    Relation::Less
                } else {
                    Relation::Greater
                };
                self.emit_ieee_float_compare_split(
                    TEMP7, relation, format, TEMP1, TEMP2, TEMP3, TEMP4,
                );
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(FLOAT_OUT, TEMP6),
                    Instruction::JumpZero(TEMP7, done),
                    Instruction::Mov(FLOAT_OUT, TEMP5),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Compare(relation) => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float compare requires 2 arguments".into());
                };
                self.ieee_float_compare(destination, relation, format, left, right)
            }
            Op::Classify => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float classify requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float classify argument type mismatch",
                )?;
                self.check_integer_carrier_type(
                    destination,
                    IeeeFloatIntegerCarrier::U64,
                    "Alpha IEEE float classify scalar result must be u64",
                )?;
                self.emit_ieee_float_classify_word(format, argument, FLOAT_OUT);
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::ConvertFormat => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float convert requires 1 argument".into());
                };
                let source_format = match format {
                    IeeeFloatFormat::Binary32 => IeeeFloatFormat::Binary64,
                    IeeeFloatFormat::Binary64 => IeeeFloatFormat::Binary32,
                };
                self.check_scalar_type(
                    argument,
                    ClosedScalarType::IeeeFloat(source_format),
                    "Alpha IEEE float convert source type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float convert result type mismatch",
                )?;
                self.emit_convert_format(destination, format, argument);
                Ok(())
            }
            Op::FromInteger(source) => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float from-integer requires 1 argument".into());
                };
                self.check_integer_carrier_type(
                    argument,
                    source,
                    "Alpha IEEE float from-integer argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float from-integer result type mismatch",
                )?;
                self.emit_from_integer(destination, format, source, argument);
                Ok(())
            }
            Op::TruncateToInteger { target, domain } => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float truncate-to-integer requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float truncate-to-integer argument type mismatch",
                )?;
                self.check_integer_carrier_type(
                    destination,
                    target,
                    "Alpha IEEE float truncate-to-integer result type mismatch",
                )?;
                self.emit_truncate_to_integer(destination, format, target, domain, argument);
                Ok(())
            }
        }
    }

    pub(in super::super) fn emit_float_add_sub_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        subtract: bool,
    ) {
        self.emit_add_sub(
            destination,
            format,
            left,
            right,
            subtract,
            AlphaRounding::NearestEven,
        );
    }

    pub(in super::super) fn emit_float_mul_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        self.emit_multiply(destination, format, left, right, AlphaRounding::NearestEven);
    }

    pub(in super::super) fn emit_float_div_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        self.emit_divide(destination, format, left, right, AlphaRounding::NearestEven);
    }

    pub(in super::super) fn emit_float_sqrt_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        argument: Register,
    ) {
        self.emit_square_root(destination, format, argument, AlphaRounding::NearestEven);
    }

    pub(in super::super) fn emit_float_from_i32_reg(
        &mut self,
        destination: Register,
        argument: Register,
    ) {
        self.emit_from_integer_reg(
            destination,
            IeeeFloatFormat::Binary32,
            IeeeFloatIntegerCarrier::I32,
            argument,
        );
    }

    pub(in super::super) fn emit_float_to_i32_saturating_reg(
        &mut self,
        destination: Register,
        argument: Register,
    ) {
        self.emit_truncate_to_integer_reg(
            destination,
            IeeeFloatFormat::Binary32,
            IeeeFloatIntegerCarrier::I32,
            IeeeFloatToIntegerDomain::Saturating,
            argument,
        );
    }

    pub(in super::super) fn emit_float_fma_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        addend: Register,
    ) {
        self.emit_fma(
            destination,
            format,
            left,
            right,
            addend,
            AlphaRounding::NearestEven,
        );
    }

    pub(in super::super) fn emit_float_compare_mask(
        &mut self,
        destination: Register,
        comparison: Relation,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        let mask = match format {
            IeeeFloatFormat::Binary32 => u64::from(u32::MAX),
            IeeeFloatFormat::Binary64 => u64::MAX,
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        self.emit_ieee_float_compare_split(
            FLOAT_OUT, comparison, format, TEMP1, TEMP2, TEMP3, TEMP4,
        );
        let is_false = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpZero(FLOAT_OUT, is_false),
            Instruction::Imm(destination, mask),
            Instruction::Jump(done),
            Instruction::Label(is_false),
            Instruction::Imm(destination, 0),
            Instruction::Label(done),
        ]);
    }

    pub(in super::super) fn emit_float_min_max_num(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        is_max: bool,
    ) {
        let inf = match format {
            IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        let pick_left = self.label();
        let pick_right = self.label();
        let same_sign = self.label();
        let both_neg = self.label();
        let left_lt_right = self.label();
        let left_ge_right = self.label();
        let done = self.label();
        // If left is NaN (`inf < left_abs`), return right; if right is NaN, return left.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, pick_right),
            Instruction::JumpLess(SCRATCH, TEMP4, pick_left),
            Instruction::JumpEqual(TEMP1, TEMP3, same_sign),
            // Different signs: left < right iff left is negative (`TEMP1 != 0`).
            Instruction::JumpZero(TEMP1, left_ge_right),
            Instruction::Jump(left_lt_right),
            Instruction::Label(same_sign),
            Instruction::JumpZero(TEMP1, both_neg),
        ]);
        // Wait: TEMP1 != 0 means both negative, TEMP1 == 0 means both positive.
        // Swap label roles cleanly:
        let both_pos = both_neg;
        self.code.extend([
            // Both negative: left < right iff right_abs < left_abs.
            Instruction::JumpLess(TEMP4, TEMP2, left_lt_right),
            Instruction::Jump(left_ge_right),
            Instruction::Label(both_pos),
            // Both positive: left < right iff left_abs < right_abs.
            Instruction::JumpLess(TEMP2, TEMP4, left_lt_right),
            Instruction::Label(left_ge_right),
            Instruction::Jump(if is_max { pick_left } else { pick_right }),
            Instruction::Label(left_lt_right),
            Instruction::Jump(if is_max { pick_right } else { pick_left }),
            Instruction::Label(pick_left),
            Instruction::Mov(destination, left),
            Instruction::Jump(done),
            Instruction::Label(pick_right),
            Instruction::Mov(destination, right),
            Instruction::Label(done),
        ]);
    }
}
