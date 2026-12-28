// Hardware RV64F/RV64D floating-point instruction selection; `f32` values
// stay canonically NaN-boxed in 64-bit `f` registers across `fsgnj.d`/`fsd`/`fld`.

use super::*;
use legalized_operations::LegalizedValueDefinition;
use semantic_vocabulary::{IeeeFloatComparisonOperation, IeeeFloatFormat};
use target_vocabulary::{
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
    IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain, NearestIeeeFloatArithmeticRealization,
};

pub(super) const fn precision(format: IeeeFloatFormat) -> FloatPrecision {
    match format {
        IeeeFloatFormat::Binary32 => FloatPrecision::Single,
        IeeeFloatFormat::Binary64 => FloatPrecision::Double,
    }
}

const fn rounding_mode(direction: IeeeFloatRoundingDirection) -> RoundingMode {
    match direction {
        IeeeFloatRoundingDirection::TowardZero => RoundingMode::TowardZero,
        IeeeFloatRoundingDirection::TowardPositive => RoundingMode::Up,
        IeeeFloatRoundingDirection::TowardNegative => RoundingMode::Down,
    }
}

const fn float_predicate_mask(operation: IeeeFloatArithmeticOperation) -> Option<i16> {
    match operation {
        IeeeFloatArithmeticOperation::IsNan => Some(0x300),
        IeeeFloatArithmeticOperation::IsInfinite => Some(0x081),
        IeeeFloatArithmeticOperation::IsFinite => Some(0x07e),
        IeeeFloatArithmeticOperation::IsNormal => Some(0x042),
        IeeeFloatArithmeticOperation::IsSubnormal => Some(0x024),
        IeeeFloatArithmeticOperation::DirectedBinary { .. }
        | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
        | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
        | IeeeFloatArithmeticOperation::Add
        | IeeeFloatArithmeticOperation::Subtract
        | IeeeFloatArithmeticOperation::Multiply
        | IeeeFloatArithmeticOperation::Divide
        | IeeeFloatArithmeticOperation::Minimum
        | IeeeFloatArithmeticOperation::Maximum
        | IeeeFloatArithmeticOperation::Negate
        | IeeeFloatArithmeticOperation::SquareRoot
        | IeeeFloatArithmeticOperation::ConvertFormat
        | IeeeFloatArithmeticOperation::FromInteger(_)
        | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
        | IeeeFloatArithmeticOperation::MultiplyThenAdd
        | IeeeFloatArithmeticOperation::FusedMultiplyAdd
        | IeeeFloatArithmeticOperation::Classify
        | IeeeFloatArithmeticOperation::Compare(_) => None,
    }
}

const fn float_from_int_convert_op(format: IeeeFloatFormat, is_signed: bool) -> FloatConvertOp {
    match (format, is_signed) {
        (IeeeFloatFormat::Binary32, true) => FloatConvertOp::SingleFromLong,
        (IeeeFloatFormat::Binary32, false) => FloatConvertOp::SingleFromUnsignedLong,
        (IeeeFloatFormat::Binary64, true) => FloatConvertOp::DoubleFromLong,
        (IeeeFloatFormat::Binary64, false) => FloatConvertOp::DoubleFromUnsignedLong,
    }
}

const fn float_to_int_convert_op(format: IeeeFloatFormat, is_signed: bool) -> FloatConvertOp {
    match (format, is_signed) {
        (IeeeFloatFormat::Binary32, true) => FloatConvertOp::LongFromSingle,
        (IeeeFloatFormat::Binary32, false) => FloatConvertOp::UnsignedLongFromSingle,
        (IeeeFloatFormat::Binary64, true) => FloatConvertOp::LongFromDouble,
        (IeeeFloatFormat::Binary64, false) => FloatConvertOp::UnsignedLongFromDouble,
    }
}

// Returns `(lower_bits, lower_strict, upper_bits)` for trapping float-to-int
// range checks before `fcvt`. When `-(2^(bits-1)) - 1` cannot be represented
// distinctly from `-2^(bits-1)` in `format` (`i32`/`i64` in f32, `i64` in f64),
// `lower_strict` is `false` so we test `>= -2^(bits-1)` instead of `> lower`.
const fn trapping_float_to_int_bounds(
    format: IeeeFloatFormat,
    is_signed: bool,
    bits: u16,
) -> Option<(i64, bool, i64)> {
    Some(match (format, is_signed, bits) {
        (IeeeFloatFormat::Binary32, false, 8) => (
            (-1.0f32).to_bits() as i32 as i64,
            true,
            256.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, false, 16) => (
            (-1.0f32).to_bits() as i32 as i64,
            true,
            65536.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, false, 32) => (
            (-1.0f32).to_bits() as i32 as i64,
            true,
            4294967296.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, false, 64) => (
            (-1.0f32).to_bits() as i32 as i64,
            true,
            18446744073709551616.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary64, false, 8) => {
            ((-1.0f64).to_bits() as i64, true, 256.0f64.to_bits() as i64)
        }
        (IeeeFloatFormat::Binary64, false, 16) => (
            (-1.0f64).to_bits() as i64,
            true,
            65536.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary64, false, 32) => (
            (-1.0f64).to_bits() as i64,
            true,
            4294967296.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary64, false, 64) => (
            (-1.0f64).to_bits() as i64,
            true,
            18446744073709551616.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary32, true, 8) => (
            (-129.0f32).to_bits() as i32 as i64,
            true,
            128.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, true, 16) => (
            (-32769.0f32).to_bits() as i32 as i64,
            true,
            32768.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, true, 32) => (
            (-2147483648.0f32).to_bits() as i32 as i64,
            false,
            2147483648.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary32, true, 64) => (
            (-9223372036854775808.0f32).to_bits() as i32 as i64,
            false,
            9223372036854775808.0f32.to_bits() as i32 as i64,
        ),
        (IeeeFloatFormat::Binary64, true, 8) => (
            (-129.0f64).to_bits() as i64,
            true,
            128.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary64, true, 16) => (
            (-32769.0f64).to_bits() as i64,
            true,
            32768.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary64, true, 32) => (
            (-2147483649.0f64).to_bits() as i64,
            true,
            2147483648.0f64.to_bits() as i64,
        ),
        (IeeeFloatFormat::Binary64, true, 64) => (
            (-9223372036854775808.0f64).to_bits() as i64,
            false,
            9223372036854775808.0f64.to_bits() as i64,
        ),
        _ => return None,
    })
}

impl Selector<'_> {
    pub(super) fn float_copy(&mut self, destination: Register, source: Register) {
        self.emit(
            Operation::FloatBinary(
                FloatPrecision::Double,
                FloatBinaryOp::SignInject,
                RoundingMode::NearestEven,
            ),
            destination,
            source,
            source,
        );
    }

    pub(super) fn float_constant(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        bits: i64,
    ) {
        self.constant(TEMP, bits);
        let move_op = match format {
            IeeeFloatFormat::Binary32 => FloatMoveOp::SingleFromInt,
            IeeeFloatFormat::Binary64 => FloatMoveOp::DoubleFromInt,
        };
        self.unary(Operation::FloatMove(move_op), destination, TEMP);
    }

    pub(super) fn float_compare(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        comparison: IeeeFloatComparisonOperation,
        left: Register,
        right: Register,
    ) {
        let prec = precision(format);
        match comparison {
            IeeeFloatComparisonOperation::Equal => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Equal),
                    destination,
                    left,
                    right,
                );
            }
            IeeeFloatComparisonOperation::NotEqual => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Equal),
                    TEMP,
                    left,
                    right,
                );
                self.unary(Operation::XorImmediate(1), destination, TEMP);
            }
            IeeeFloatComparisonOperation::Less => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Less),
                    destination,
                    left,
                    right,
                );
            }
            IeeeFloatComparisonOperation::LessOrEqual => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::LessOrEqual),
                    destination,
                    left,
                    right,
                );
            }
            IeeeFloatComparisonOperation::Greater => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Less),
                    destination,
                    right,
                    left,
                );
            }
            IeeeFloatComparisonOperation::GreaterOrEqual => {
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::LessOrEqual),
                    destination,
                    right,
                    left,
                );
            }
        }
    }

    /// Encode the 64-bit `FloatClass` word branchlessly: low 32 bits hold the
    /// 5-case ordinal (`0` NaN, `1` Infinite, `2` Normal, `3` Subnormal,
    /// `4` Zero), and byte 4 (bit 32) holds the sign bit (`1` for negative,
    /// `0` for non-negative and NaN).
    ///
    /// For any masked subset `x = fclass & mask` (`0 <= x <= 0x3ff`),
    /// `(0 - x) >>> 63` is `1` iff `x != 0`, avoiding all 6 branches, 3 jumps,
    /// and the 64-bit `1 << 32` constant materialization.
    pub(super) fn emit_float_classify_word(
        &mut self,
        format: IeeeFloatFormat,
        source: Register,
        destination: Register,
    ) {
        let prec = precision(format);
        // TEMP = 10-bit one-hot RV64 fclass mask:
        // bit 0: -inf, bit 1: -normal, bit 2: -subnormal, bit 3: -0,
        // bit 4: +0,   bit 5: +subnormal, bit 6: +normal, bit 7: +inf,
        // bit 8: sNaN, bit 9: qNaN.
        self.unary(Operation::FloatClassify(prec), TEMP, source);

        // Ordinal bit 2 (Zero: bits 3, 4 = 0x018).
        self.unary(Operation::AndImmediate(0x018), SECOND, TEMP);
        self.emit(Operation::Binary(Alu::Sub), SECOND, NONE, SECOND);
        self.unary(Operation::ShiftRight(63, false), SECOND, SECOND);

        // Ordinal bit 1 (Normal | Subnormal: bits 1, 2, 5, 6 = 0x066).
        self.unary(Operation::AndImmediate(0x066), THIRD, TEMP);
        self.emit(Operation::Binary(Alu::Sub), THIRD, NONE, THIRD);
        self.unary(Operation::ShiftRight(63, false), THIRD, THIRD);
        self.unary(Operation::ShiftLeft(1), SECOND, SECOND);
        self.emit(Operation::Binary(Alu::Or), SECOND, SECOND, THIRD);

        // Ordinal bit 0 (Infinite | Subnormal: bits 0, 2, 5, 7 = 0x0a5).
        self.unary(Operation::AndImmediate(0x0a5), THIRD, TEMP);
        self.emit(Operation::Binary(Alu::Sub), THIRD, NONE, THIRD);
        self.unary(Operation::ShiftRight(63, false), THIRD, THIRD);
        self.unary(Operation::ShiftLeft(1), SECOND, SECOND);
        self.emit(Operation::Binary(Alu::Or), SECOND, SECOND, THIRD);

        // Sign bit into bit 32 when negative (bits 0..=3 = 0x00f); safe even
        // when `destination == TEMP` because `TEMP` is read before being written.
        self.unary(Operation::AndImmediate(0x00f), THIRD, TEMP);
        self.emit(Operation::Binary(Alu::Sub), THIRD, NONE, THIRD);
        self.unary(Operation::ShiftRight(63, false), THIRD, THIRD);
        self.unary(Operation::ShiftLeft(32), THIRD, THIRD);
        self.emit(Operation::Binary(Alu::Or), destination, SECOND, THIRD);
    }

    pub(super) fn float_result_policy(
        &mut self,
        format: IeeeFloatFormat,
        policy: terminal_psi::FloatResultPolicy,
        result: LegalizedValueDefinition,
    ) -> Result<(), String> {
        let prec = precision(format);
        let raw = Value(policy.raw_result());
        let destination = Value(result.value);
        match policy {
            terminal_psi::FloatResultPolicy::Trapping { .. } => {
                // Finite iff fclass bits 1..=6 (0x07e) are nonzero.
                self.unary(Operation::FloatClassify(prec), TEMP, raw);
                self.unary(Operation::AndImmediate(0x07e), TEMP, TEMP);
                let finite = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, finite),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(finite));
                self.float_copy(destination, raw);
            }
            terminal_psi::FloatResultPolicy::Saturating { eligible, .. } => {
                let done = self.label();
                self.float_copy(F_TEMP0, raw);
                self.emit(
                    Operation::Branch(Condition::Equal, done),
                    NONE,
                    Value(eligible),
                    NONE,
                );
                // Saturate +/-Inf (fclass bits 0, 7 = 0x081) to +/-MAX_FINITE by subtracting 1 ulp.
                self.unary(Operation::FloatClassify(prec), TEMP, raw);
                self.unary(Operation::AndImmediate(0x081), TEMP, TEMP);
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                let (to_int, from_int) = match format {
                    IeeeFloatFormat::Binary32 => {
                        (FloatMoveOp::IntFromSingle, FloatMoveOp::SingleFromInt)
                    }
                    IeeeFloatFormat::Binary64 => {
                        (FloatMoveOp::IntFromDouble, FloatMoveOp::DoubleFromInt)
                    }
                };
                self.unary(Operation::FloatMove(to_int), TEMP, raw);
                self.unary(Operation::AddImmediate(-1), TEMP, TEMP);
                self.unary(Operation::FloatMove(from_int), F_TEMP0, TEMP);
                self.simple(Operation::Label(done));
                self.float_copy(destination, F_TEMP0);
            }
        }
        Ok(())
    }

    pub(super) fn nearest_float_arithmetic(
        &mut self,
        realization: NearestIeeeFloatArithmeticRealization,
        arguments: &[ValueId],
        result: LegalizedValueDefinition,
    ) -> Result<(), String> {
        self.nearest_float_arithmetic_to(realization, arguments, Value(result.value))
    }

    fn nearest_float_arithmetic_to(
        &mut self,
        realization: NearestIeeeFloatArithmeticRealization,
        arguments: &[ValueId],
        destination: Register,
    ) -> Result<(), String> {
        if realization.x86_scalar_fma.is_some() {
            return Err("linux_riscv64 does not accept x86 FMA provider receipts".into());
        }
        let format = realization.format;
        let prec = precision(format);
        match realization.operation {
            IeeeFloatArithmeticOperation::Add
            | IeeeFloatArithmeticOperation::Subtract
            | IeeeFloatArithmeticOperation::Multiply
            | IeeeFloatArithmeticOperation::Divide => {
                let [left, right] = *arguments else {
                    return Err("RISC-V float binary requires 2 arguments".into());
                };
                let float_op = match realization.operation {
                    IeeeFloatArithmeticOperation::Add => FloatBinaryOp::Add,
                    IeeeFloatArithmeticOperation::Subtract => FloatBinaryOp::Sub,
                    IeeeFloatArithmeticOperation::Multiply => FloatBinaryOp::Mul,
                    IeeeFloatArithmeticOperation::Divide => FloatBinaryOp::Div,
                    IeeeFloatArithmeticOperation::DirectedBinary { .. }
                    | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                    | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { .. }
                    | IeeeFloatArithmeticOperation::Minimum
                    | IeeeFloatArithmeticOperation::Maximum
                    | IeeeFloatArithmeticOperation::Negate
                    | IeeeFloatArithmeticOperation::SquareRoot
                    | IeeeFloatArithmeticOperation::ConvertFormat
                    | IeeeFloatArithmeticOperation::FromInteger(_)
                    | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                    | IeeeFloatArithmeticOperation::MultiplyThenAdd
                    | IeeeFloatArithmeticOperation::FusedMultiplyAdd
                    | IeeeFloatArithmeticOperation::IsNan
                    | IeeeFloatArithmeticOperation::IsInfinite
                    | IeeeFloatArithmeticOperation::IsFinite
                    | IeeeFloatArithmeticOperation::IsNormal
                    | IeeeFloatArithmeticOperation::IsSubnormal
                    | IeeeFloatArithmeticOperation::Classify
                    | IeeeFloatArithmeticOperation::Compare(_) => unreachable!(),
                };
                self.emit(
                    Operation::FloatBinary(prec, float_op, RoundingMode::NearestEven),
                    destination,
                    Value(left),
                    Value(right),
                );
            }
            IeeeFloatArithmeticOperation::DirectedBinary {
                operation,
                rounding,
            } => {
                let [left, right] = *arguments else {
                    return Err("RISC-V directed float binary requires 2 arguments".into());
                };
                let float_op = match operation {
                    IeeeFloatBinaryOperation::Add => FloatBinaryOp::Add,
                    IeeeFloatBinaryOperation::Subtract => FloatBinaryOp::Sub,
                    IeeeFloatBinaryOperation::Multiply => FloatBinaryOp::Mul,
                    IeeeFloatBinaryOperation::Divide => FloatBinaryOp::Div,
                };
                self.emit(
                    Operation::FloatBinary(prec, float_op, rounding_mode(rounding)),
                    destination,
                    Value(left),
                    Value(right),
                );
            }
            IeeeFloatArithmeticOperation::SquareRoot => {
                let [operand] = *arguments else {
                    return Err("RISC-V float sqrt requires 1 argument".into());
                };
                self.unary(
                    Operation::FloatSqrt(prec, RoundingMode::NearestEven),
                    destination,
                    Value(operand),
                );
            }
            IeeeFloatArithmeticOperation::DirectedSquareRoot { rounding } => {
                let [operand] = *arguments else {
                    return Err("RISC-V directed float sqrt requires 1 argument".into());
                };
                self.unary(
                    Operation::FloatSqrt(prec, rounding_mode(rounding)),
                    destination,
                    Value(operand),
                );
            }
            IeeeFloatArithmeticOperation::Negate => {
                let [operand] = *arguments else {
                    return Err("RISC-V float negate requires 1 argument".into());
                };
                self.emit(
                    Operation::FloatBinary(
                        prec,
                        FloatBinaryOp::SignInjectNegate,
                        RoundingMode::NearestEven,
                    ),
                    destination,
                    Value(operand),
                    Value(operand),
                );
            }
            IeeeFloatArithmeticOperation::Minimum | IeeeFloatArithmeticOperation::Maximum => {
                let [left, right] = *arguments else {
                    return Err("RISC-V float min/max requires 2 arguments".into());
                };
                let done = self.label();
                if realization.operation == IeeeFloatArithmeticOperation::Minimum {
                    self.emit(
                        Operation::FloatCompare(prec, FloatCompareOp::Less),
                        TEMP,
                        Value(left),
                        Value(right),
                    );
                } else {
                    self.emit(
                        Operation::FloatCompare(prec, FloatCompareOp::Less),
                        TEMP,
                        Value(right),
                        Value(left),
                    );
                }
                self.float_copy(F_TEMP0, Value(right));
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.float_copy(F_TEMP0, Value(left));
                self.simple(Operation::Label(done));
                self.float_copy(destination, F_TEMP0);
            }
            IeeeFloatArithmeticOperation::MultiplyThenAdd => {
                let [first, second, third] = *arguments else {
                    return Err("RISC-V multiply-then-add requires 3 arguments".into());
                };
                self.emit(
                    Operation::FloatBinary(prec, FloatBinaryOp::Mul, RoundingMode::NearestEven),
                    F_TEMP0,
                    Value(first),
                    Value(second),
                );
                self.emit(
                    Operation::FloatBinary(prec, FloatBinaryOp::Add, RoundingMode::NearestEven),
                    destination,
                    F_TEMP0,
                    Value(third),
                );
            }
            IeeeFloatArithmeticOperation::FusedMultiplyAdd => {
                let [first, second, third] = *arguments else {
                    return Err("RISC-V fused multiply-add requires 3 arguments".into());
                };
                self.emit4(
                    Operation::FloatFma(prec, RoundingMode::NearestEven),
                    destination,
                    Value(first),
                    Value(second),
                    Value(third),
                );
            }
            IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { rounding } => {
                let [first, second, third] = *arguments else {
                    return Err("RISC-V directed fused multiply-add requires 3 arguments".into());
                };
                self.emit4(
                    Operation::FloatFma(prec, rounding_mode(rounding)),
                    destination,
                    Value(first),
                    Value(second),
                    Value(third),
                );
            }
            IeeeFloatArithmeticOperation::ConvertFormat => {
                let [operand] = *arguments else {
                    return Err("RISC-V float convert format requires 1 argument".into());
                };
                let convert_op = match format {
                    // `format` is the destination format of ConvertFormat.
                    IeeeFloatFormat::Binary32 => FloatConvertOp::SingleFromDouble,
                    IeeeFloatFormat::Binary64 => FloatConvertOp::DoubleFromSingle,
                };
                self.unary(
                    Operation::FloatConvert(convert_op, RoundingMode::NearestEven),
                    destination,
                    Value(operand),
                );
            }
            IeeeFloatArithmeticOperation::FromInteger(carrier) => {
                let [operand] = *arguments else {
                    return Err("RISC-V float from-integer requires 1 argument".into());
                };
                // Narrow integers are already sign- or zero-normalized in 64-bit registers,
                // so converting from 64-bit signed/unsigned is exact for all 8/16/32/64 carriers.
                let convert_op = float_from_int_convert_op(format, carrier.is_signed());
                self.unary(
                    Operation::FloatConvert(convert_op, RoundingMode::NearestEven),
                    destination,
                    Value(operand),
                );
            }
            IeeeFloatArithmeticOperation::TruncateToInteger { target, domain } => {
                let [operand] = *arguments else {
                    return Err("RISC-V float truncate-to-integer requires 1 argument".into());
                };
                self.truncate_float_to_integer(destination, format, target, domain, Value(operand));
            }
            IeeeFloatArithmeticOperation::IsNan
            | IeeeFloatArithmeticOperation::IsInfinite
            | IeeeFloatArithmeticOperation::IsFinite
            | IeeeFloatArithmeticOperation::IsNormal
            | IeeeFloatArithmeticOperation::IsSubnormal => {
                let [operand] = *arguments else {
                    return Err("RISC-V float predicate requires 1 argument".into());
                };
                let mask = float_predicate_mask(realization.operation)
                    .expect("classified float predicate");
                // Branchless booleanization: `0 <= (fclass & mask) <= 0x300`, so
                // `(0 - (fclass & mask)) >>> 63` is `1` iff any masked bit is set.
                self.unary(Operation::FloatClassify(prec), TEMP, Value(operand));
                self.unary(Operation::AndImmediate(mask), TEMP, TEMP);
                self.emit(Operation::Binary(Alu::Sub), TEMP, NONE, TEMP);
                self.unary(Operation::ShiftRight(63, false), destination, TEMP);
            }
            IeeeFloatArithmeticOperation::Classify => {
                let [operand] = *arguments else {
                    return Err("RISC-V float classify requires 1 argument".into());
                };
                self.emit_float_classify_word(format, Value(operand), destination);
            }
            IeeeFloatArithmeticOperation::Compare(comparison) => {
                let [left, right] = *arguments else {
                    return Err("RISC-V float compare requires 2 arguments".into());
                };
                self.float_compare(destination, format, comparison, Value(left), Value(right));
            }
        }
        Ok(())
    }

    fn truncate_float_to_integer(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        target: IeeeFloatIntegerCarrier,
        domain: IeeeFloatToIntegerDomain,
        source: Register,
    ) {
        let prec = precision(format);
        let is_signed = target.is_signed();
        let bits = target.bits();
        let cvt = float_to_int_convert_op(format, is_signed);
        match domain {
            IeeeFloatToIntegerDomain::Exact => {
                self.unary(
                    Operation::FloatConvert(cvt, RoundingMode::TowardZero),
                    TEMP,
                    source,
                );
                self.normalize(
                    destination,
                    TEMP,
                    ClosedScalarType::Integer(
                        semantic_vocabulary::ClosedIntegerType::try_from(target.integer_type())
                            .expect("fixed integer carrier"),
                    ),
                );
            }
            IeeeFloatToIntegerDomain::Saturating => {
                // RISC-V fcvt saturates out-of-range finite/Inf values to [MIN, MAX] for 64-bit,
                // EXCEPT NaN converts to +MAX in hardware, whereas Omega saturates NaN to 0.
                // `feq TEMP, source, source` yields 0 on NaN, so jumping directly to `done`
                // leaves `TEMP == 0` while keeping the common non-NaN path branch-free fallthrough.
                let done = self.label();
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Equal),
                    TEMP,
                    source,
                    source,
                );
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.unary(
                    Operation::FloatConvert(cvt, RoundingMode::TowardZero),
                    TEMP,
                    source,
                );
                if bits < 64 {
                    if is_signed {
                        let minimum_value = -(1i64 << (bits - 1));
                        let maximum_value = (1i64 << (bits - 1)) - 1;
                        let check_max = self.label();
                        self.constant(SECOND, minimum_value);
                        self.emit(
                            Operation::Branch(Condition::GreaterEqual, check_max),
                            NONE,
                            TEMP,
                            SECOND,
                        );
                        self.copy(TEMP, SECOND);
                        self.simple(Operation::Jump(done));
                        self.simple(Operation::Label(check_max));
                        self.constant(SECOND, maximum_value);
                        let in_range = self.label();
                        self.emit(
                            Operation::Branch(Condition::GreaterEqual, in_range),
                            NONE,
                            SECOND,
                            TEMP,
                        );
                        self.copy(TEMP, SECOND);
                        self.simple(Operation::Label(in_range));
                    } else {
                        let maximum_value = ((1u64 << bits) - 1) as i64;
                        self.constant(SECOND, maximum_value);
                        let in_range = self.label();
                        self.emit(
                            Operation::Branch(Condition::GreaterEqualUnsigned, in_range),
                            NONE,
                            SECOND,
                            TEMP,
                        );
                        self.copy(TEMP, SECOND);
                        self.simple(Operation::Label(in_range));
                    }
                }
                self.simple(Operation::Label(done));
                self.copy(destination, TEMP);
            }
            IeeeFloatToIntegerDomain::Trapping => {
                // Check exact range bounds against the float value before truncation:
                // - Unsigned: must have source > -1.0 (i.e., trunc(source) >= 0) and source < 2^bits.
                // - Signed: must have source > -(2^(bits-1)) - 1.0 (for bits < 64, or >= -2^63 for i64)
                //   and source < 2^(bits-1).
                // RV64FD `flt`/`fle` return 0 for NaN, `-Inf` (lower check), and `+Inf` (upper check),
                // so combining both checks with `and` subsumes the finiteness check into a single trap.
                let (lower_bits, lower_strict, upper_bits) =
                    trapping_float_to_int_bounds(format, is_signed, bits)
                        .expect("fixed integer carrier width");
                self.float_constant(F_TEMP0, format, lower_bits);
                let lower_cmp = if lower_strict {
                    FloatCompareOp::Less
                } else {
                    FloatCompareOp::LessOrEqual
                };
                self.emit(
                    Operation::FloatCompare(prec, lower_cmp),
                    SECOND,
                    F_TEMP0,
                    source,
                );

                self.float_constant(F_TEMP0, format, upper_bits);
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Less),
                    TEMP,
                    source,
                    F_TEMP0,
                );
                self.emit(Operation::Binary(Alu::And), TEMP, TEMP, SECOND);
                let in_range = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, in_range),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(in_range));

                self.unary(
                    Operation::FloatConvert(cvt, RoundingMode::TowardZero),
                    destination,
                    source,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_predicate_masks_and_conversion_tables_match_rv64fd() {
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::IsNan),
            Some(0x300)
        );
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::IsInfinite),
            Some(0x081)
        );
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::IsFinite),
            Some(0x07e)
        );
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::IsNormal),
            Some(0x042)
        );
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::IsSubnormal),
            Some(0x024)
        );
        assert_eq!(
            float_predicate_mask(IeeeFloatArithmeticOperation::Add),
            None
        );

        assert_eq!(
            float_from_int_convert_op(IeeeFloatFormat::Binary32, true),
            FloatConvertOp::SingleFromLong
        );
        assert_eq!(
            float_from_int_convert_op(IeeeFloatFormat::Binary64, false),
            FloatConvertOp::DoubleFromUnsignedLong
        );
        assert_eq!(
            float_to_int_convert_op(IeeeFloatFormat::Binary32, false),
            FloatConvertOp::UnsignedLongFromSingle
        );
        assert_eq!(
            float_to_int_convert_op(IeeeFloatFormat::Binary64, true),
            FloatConvertOp::LongFromDouble
        );

        assert_eq!(
            trapping_float_to_int_bounds(IeeeFloatFormat::Binary32, true, 32),
            Some((-822_083_584, false, 1_325_400_064))
        );
        assert_eq!(
            trapping_float_to_int_bounds(IeeeFloatFormat::Binary64, true, 32),
            Some((-4_476_578_029_604_175_872, true, 4_746_794_007_248_502_784))
        );
        assert_eq!(
            trapping_float_to_int_bounds(IeeeFloatFormat::Binary64, false, 64),
            Some((-4_616_189_618_054_758_400, true, 4_895_412_794_951_729_152))
        );
        assert_eq!(
            trapping_float_to_int_bounds(IeeeFloatFormat::Binary64, true, 12),
            None
        );
    }

    fn make_selector<'a>(data: &'a mut Vec<Vec<u8>>) -> Selector<'a> {
        Selector {
            machine: MachineId::new(1).unwrap(),
            code: Vec::new(),
            locals: Vec::new(),
            local_layouts: Vec::new(),
            sret_slot: None,
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values: Vec::new(),
            value_types: Vec::new(),
            resolver: None,
            layouts: None,
            data,
            label_count: 0,
        }
    }

    fn fclass_f64(value: f64) -> u64 {
        if value.is_nan() {
            return if (value.to_bits() & (1u64 << 51)) != 0 {
                1 << 9
            } else {
                1 << 8
            };
        }
        let neg = value.is_sign_negative();
        match value.classify() {
            std::num::FpCategory::Infinite => {
                if neg {
                    1 << 0
                } else {
                    1 << 7
                }
            }
            std::num::FpCategory::Normal => {
                if neg {
                    1 << 1
                } else {
                    1 << 6
                }
            }
            std::num::FpCategory::Subnormal => {
                if neg {
                    1 << 2
                } else {
                    1 << 5
                }
            }
            std::num::FpCategory::Zero => {
                if neg {
                    1 << 3
                } else {
                    1 << 4
                }
            }
            std::num::FpCategory::Nan => unreachable!(),
        }
    }

    fn fclass_f32(value: f32) -> u64 {
        if value.is_nan() {
            return if (value.to_bits() & (1u32 << 22)) != 0 {
                1 << 9
            } else {
                1 << 8
            };
        }
        let neg = value.is_sign_negative();
        match value.classify() {
            std::num::FpCategory::Infinite => {
                if neg {
                    1 << 0
                } else {
                    1 << 7
                }
            }
            std::num::FpCategory::Normal => {
                if neg {
                    1 << 1
                } else {
                    1 << 6
                }
            }
            std::num::FpCategory::Subnormal => {
                if neg {
                    1 << 2
                } else {
                    1 << 5
                }
            }
            std::num::FpCategory::Zero => {
                if neg {
                    1 << 3
                } else {
                    1 << 4
                }
            }
            std::num::FpCategory::Nan => unreachable!(),
        }
    }

    fn sim_selected_float(
        code: &[Selected],
        init_ints: &[(Register, u64)],
        init_floats: &[(Register, u64)],
        out_register: Register,
    ) -> Result<u64, ()> {
        let mut ints = std::collections::HashMap::<usize, u64>::new();
        let mut floats = std::collections::HashMap::<usize, u64>::new();
        let key = |register: Register| -> usize {
            match register {
                Register::Fixed(reg_num) => reg_num as usize,
                Register::FixedFloat(reg_num) => 100 + reg_num as usize,
                Register::Value(id) => 200 + id.get() as usize,
                Register::FixedVector(_) | Register::Parameter(_) => {
                    panic!("unexpected reg {register:?}")
                }
            }
        };
        for &(register, value) in init_ints {
            ints.insert(key(register), value);
        }
        for &(register, value) in init_floats {
            floats.insert(key(register), value);
        }
        let read_int = |ints: &std::collections::HashMap<usize, u64>, register: Register| -> u64 {
            if register == NONE {
                0
            } else {
                *ints.get(&key(register)).unwrap_or(&0)
            }
        };
        let read_float = |floats: &std::collections::HashMap<usize, u64>,
                          register: Register|
         -> u64 { *floats.get(&key(register)).unwrap_or(&0) };
        let mut labels = std::collections::BTreeMap::<Label, usize>::new();
        for (instruction_index, inst) in code.iter().enumerate() {
            if let Operation::Label(label) = inst.operation {
                labels.insert(label, instruction_index);
            }
        }
        let mut pc = 0usize;
        let mut steps = 0usize;
        while pc < code.len() {
            steps += 1;
            assert!(steps < 500, "infinite loop in simulated float code");
            let inst = code[pc];
            match inst.operation {
                Operation::Label(_) => pc += 1,
                Operation::Trap => return Err(()),
                Operation::Jump(label) => pc = labels[&label],
                Operation::Branch(cond, label) => {
                    let left = read_int(&ints, inst.left);
                    let right = read_int(&ints, inst.right);
                    let take = match cond {
                        Condition::Equal => left == right,
                        Condition::NotEqual => left != right,
                        Condition::Less => (left as i64) < (right as i64),
                        Condition::GreaterEqual => (left as i64) >= (right as i64),
                        Condition::LessUnsigned => left < right,
                        Condition::GreaterEqualUnsigned => left >= right,
                    };
                    pc = if take { labels[&label] } else { pc + 1 };
                }
                Operation::Constant(constant) => {
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), constant as u64);
                    }
                    pc += 1;
                }
                Operation::AddImmediate(imm) => {
                    let value = read_int(&ints, inst.left).wrapping_add(imm as u64);
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), value);
                    }
                    pc += 1;
                }
                Operation::AndImmediate(imm) => {
                    let value = read_int(&ints, inst.left) & (imm as i64 as u64);
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), value);
                    }
                    pc += 1;
                }
                Operation::ShiftLeft(sh) => {
                    let value = read_int(&ints, inst.left).wrapping_shl(u32::from(sh));
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), value);
                    }
                    pc += 1;
                }
                Operation::ShiftRight(sh, signed) => {
                    let raw = read_int(&ints, inst.left);
                    let value = if signed {
                        ((raw as i64) >> sh) as u64
                    } else {
                        raw >> sh
                    };
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), value);
                    }
                    pc += 1;
                }
                Operation::Binary(alu) => {
                    let left = read_int(&ints, inst.left);
                    let right = read_int(&ints, inst.right);
                    let value = match alu {
                        Alu::Sub => left.wrapping_sub(right),
                        Alu::And => left & right,
                        Alu::Or => left | right,
                        Alu::Add
                        | Alu::Mul
                        | Alu::Mulh
                        | Alu::Mulhu
                        | Alu::Div
                        | Alu::Divu
                        | Alu::Rem
                        | Alu::Remu
                        | Alu::Xor
                        | Alu::Sll
                        | Alu::Srl
                        | Alu::Sra => panic!("unhandled alu {alu:?}"),
                    };
                    if inst.destination != NONE {
                        ints.insert(key(inst.destination), value);
                    }
                    pc += 1;
                }
                Operation::FloatBinary(_, FloatBinaryOp::SignInject, _) => {
                    let value = read_float(&floats, inst.left);
                    floats.insert(key(inst.destination), value);
                    pc += 1;
                }
                Operation::FloatMove(move_op) => {
                    match move_op {
                        FloatMoveOp::SingleFromInt => {
                            let bits = (read_int(&ints, inst.left) as u32) as u64;
                            floats.insert(key(inst.destination), bits | 0xffff_ffff_0000_0000);
                        }
                        FloatMoveOp::DoubleFromInt => {
                            let bits = read_int(&ints, inst.left);
                            floats.insert(key(inst.destination), bits);
                        }
                        FloatMoveOp::IntFromSingle => {
                            let bits = read_float(&floats, inst.left) as u32 as i32 as i64 as u64;
                            ints.insert(key(inst.destination), bits);
                        }
                        FloatMoveOp::IntFromDouble => {
                            let bits = read_float(&floats, inst.left);
                            ints.insert(key(inst.destination), bits);
                        }
                    }
                    pc += 1;
                }
                Operation::FloatClassify(prec) => {
                    let bits = read_float(&floats, inst.left);
                    let mask = match prec {
                        FloatPrecision::Single => fclass_f32(f32::from_bits(bits as u32)),
                        FloatPrecision::Double => fclass_f64(f64::from_bits(bits)),
                    };
                    ints.insert(key(inst.destination), mask);
                    pc += 1;
                }
                Operation::FloatCompare(prec, cmp) => {
                    let lb = read_float(&floats, inst.left);
                    let rb = read_float(&floats, inst.right);
                    let comparison_result = match prec {
                        FloatPrecision::Single => {
                            let left = f32::from_bits(lb as u32);
                            let right = f32::from_bits(rb as u32);
                            match cmp {
                                FloatCompareOp::Equal => left == right,
                                FloatCompareOp::Less => left < right,
                                FloatCompareOp::LessOrEqual => left <= right,
                            }
                        }
                        FloatPrecision::Double => {
                            let left = f64::from_bits(lb);
                            let right = f64::from_bits(rb);
                            match cmp {
                                FloatCompareOp::Equal => left == right,
                                FloatCompareOp::Less => left < right,
                                FloatCompareOp::LessOrEqual => left <= right,
                            }
                        }
                    };
                    ints.insert(key(inst.destination), u64::from(comparison_result));
                    pc += 1;
                }
                Operation::FloatConvert(convert_op, RoundingMode::TowardZero) => {
                    let bits = read_float(&floats, inst.left);
                    // Hardware RV64FD saturates NaN to +MAX, +/-Inf to +/-MAX (or 0 for unsigned -Inf).
                    let out = match convert_op {
                        FloatConvertOp::LongFromSingle => {
                            let float_value = f32::from_bits(bits as u32);
                            if float_value.is_nan() {
                                i64::MAX as u64
                            } else {
                                (float_value as i64) as u64
                            }
                        }
                        FloatConvertOp::UnsignedLongFromSingle => {
                            let float_value = f32::from_bits(bits as u32);
                            if float_value.is_nan() {
                                u64::MAX
                            } else {
                                float_value as u64
                            }
                        }
                        FloatConvertOp::LongFromDouble => {
                            let float_value = f64::from_bits(bits);
                            if float_value.is_nan() {
                                i64::MAX as u64
                            } else {
                                (float_value as i64) as u64
                            }
                        }
                        FloatConvertOp::UnsignedLongFromDouble => {
                            let float_value = f64::from_bits(bits);
                            if float_value.is_nan() {
                                u64::MAX
                            } else {
                                float_value as u64
                            }
                        }
                        FloatConvertOp::SingleFromDouble
                        | FloatConvertOp::DoubleFromSingle
                        | FloatConvertOp::WordFromSingle
                        | FloatConvertOp::UnsignedWordFromSingle
                        | FloatConvertOp::WordFromDouble
                        | FloatConvertOp::UnsignedWordFromDouble
                        | FloatConvertOp::SingleFromWord
                        | FloatConvertOp::SingleFromUnsignedWord
                        | FloatConvertOp::SingleFromLong
                        | FloatConvertOp::SingleFromUnsignedLong
                        | FloatConvertOp::DoubleFromWord
                        | FloatConvertOp::DoubleFromUnsignedWord
                        | FloatConvertOp::DoubleFromLong
                        | FloatConvertOp::DoubleFromUnsignedLong => {
                            panic!("unhandled convert {convert_op:?}")
                        }
                    };
                    ints.insert(key(inst.destination), out);
                    pc += 1;
                }
                other @ Operation::Enter
                | other @ Operation::Leave
                | other @ Operation::Return
                | other @ Operation::XorImmediate(_)
                | other @ Operation::Load(..)
                | other @ Operation::Store(..)
                | other @ Operation::FloatLoad(..)
                | other @ Operation::FloatStore(..)
                | other @ Operation::FloatBinary(..)
                | other @ Operation::FloatSqrt(..)
                | other @ Operation::FloatFma(..)
                | other @ Operation::FloatConvert(..)
                | other @ Operation::VectorSetLength(..)
                | other @ Operation::VectorLoad(_)
                | other @ Operation::VectorStore(_)
                | other @ Operation::VectorBroadcastInt
                | other @ Operation::VectorBroadcastFloat
                | other @ Operation::VectorMoveFromScalar
                | other @ Operation::VectorMoveToScalar
                | other @ Operation::VectorBinary(_)
                | other @ Operation::LoadLocal(_)
                | other @ Operation::StoreLocal(_)
                | other @ Operation::LoadFloatLocal(_)
                | other @ Operation::StoreFloatLocal(_)
                | other @ Operation::AddressLocal(_)
                | other @ Operation::AddressData(_)
                | other @ Operation::Call(_)
                | other @ Operation::Ecall => panic!("unhandled op {other:?}"),
            }
        }
        Ok(match out_register {
            Register::FixedFloat(_) => read_float(&floats, out_register),
            Register::Fixed(_)
            | Register::FixedVector(_)
            | Register::Value(_)
            | Register::Parameter(_) => {
                if floats.contains_key(&key(out_register)) && !ints.contains_key(&key(out_register))
                {
                    read_float(&floats, out_register)
                } else {
                    read_int(&ints, out_register)
                }
            }
        })
    }

    #[test]
    fn branchless_classify_word_and_predicates_match_ieee754() {
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let source = Value(value_1);
        let destination = Value(value_2);
        let mut data = Vec::new();
        let mut selector = make_selector(&mut data);
        selector.emit_float_classify_word(IeeeFloatFormat::Binary64, source, TEMP);
        assert!(
            selector.code.iter().all(|inst| !matches!(
                inst.operation,
                Operation::Branch(..) | Operation::Jump(_) | Operation::Label(_)
            )),
            "emit_float_classify_word must be branchless"
        );
        assert_eq!(selector.code.len(), 19);

        let f64_cases: &[(f64, u64)] = &[
            (f64::NEG_INFINITY, (1u64 << 32) | 1),
            (-1.5, (1u64 << 32) | 2),
            (-f64::from_bits(1), (1u64 << 32) | 3),
            (-0.0, (1u64 << 32) | 4),
            (0.0, 4),
            (f64::from_bits(1), 3),
            (42.0, 2),
            (f64::INFINITY, 1),
            (f64::from_bits(0x7ff0_0000_0000_0001), 0), // sNaN
            (f64::NAN, 0),                              // qNaN
            (f64::from_bits(0xfff8_0000_0000_0001), 0), // negative qNaN
        ];
        for &(val, expected) in f64_cases {
            let actual =
                sim_selected_float(&selector.code, &[], &[(source, val.to_bits())], TEMP).unwrap();
            assert_eq!(actual, expected, "classify word mismatch for {val:?}");
        }

        let preds: [(IeeeFloatArithmeticOperation, fn(f64) -> bool); 5] = [
            (IeeeFloatArithmeticOperation::IsNan, f64::is_nan),
            (IeeeFloatArithmeticOperation::IsInfinite, f64::is_infinite),
            (IeeeFloatArithmeticOperation::IsFinite, f64::is_finite),
            (IeeeFloatArithmeticOperation::IsNormal, f64::is_normal),
            (IeeeFloatArithmeticOperation::IsSubnormal, f64::is_subnormal),
        ];
        for (operation, expected_fn) in preds {
            let mut data = Vec::new();
            let mut selector = make_selector(&mut data);
            let realization = NearestIeeeFloatArithmeticRealization {
                format: IeeeFloatFormat::Binary64,
                operation,
                x86_scalar_fma: None,
            };
            selector
                .nearest_float_arithmetic_to(realization, &[value_1], destination)
                .unwrap();
            assert_eq!(
                selector.code.len(),
                4,
                "predicate {operation:?} must be 4 branchless ops"
            );
            for &(val, _) in f64_cases {
                let actual = sim_selected_float(
                    &selector.code,
                    &[],
                    &[(source, val.to_bits())],
                    destination,
                )
                .unwrap();
                assert_eq!(
                    actual,
                    u64::from(expected_fn(val)),
                    "predicate {operation:?} mismatch for {val:?}"
                );
            }
        }
    }

    #[test]
    fn optimized_minmax_and_saturating_trapping_truncates_match_semantics() {
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let left = Value(value_1);
        let right = Value(value_2);
        let destination = Value(value_3);

        for (operation, is_min) in [
            (IeeeFloatArithmeticOperation::Minimum, true),
            (IeeeFloatArithmeticOperation::Maximum, false),
        ] {
            let mut data = Vec::new();
            let mut selector = make_selector(&mut data);
            selector
                .nearest_float_arithmetic_to(
                    NearestIeeeFloatArithmeticRealization {
                        format: IeeeFloatFormat::Binary64,
                        operation,
                        x86_scalar_fma: None,
                    },
                    &[value_1, value_2],
                    destination,
                )
                .unwrap();
            assert!(
                selector
                    .code
                    .iter()
                    .all(|inst| !matches!(inst.operation, Operation::Jump(_))),
                "min/max should not emit unconditional jumps"
            );
            for (first, second) in [
                (1.5f64, 3.0),
                (3.0, 1.5),
                (-2.0, -2.0),
                (f64::NAN, 5.0),
                (5.0, f64::NAN),
            ] {
                let pick_left = if is_min {
                    first < second
                } else {
                    second < first
                };
                let expected = if pick_left { first } else { second }.to_bits();
                let actual = sim_selected_float(
                    &selector.code,
                    &[],
                    &[(left, first.to_bits()), (right, second.to_bits())],
                    destination,
                )
                .unwrap();
                assert_eq!(actual, expected, "{operation:?}({first}, {second})");
            }
        }

        // Trapping float-to-int must emit a single Trap and no FloatClassify.
        let mut data = Vec::new();
        let mut selector = make_selector(&mut data);
        selector.truncate_float_to_integer(
            destination,
            IeeeFloatFormat::Binary64,
            IeeeFloatIntegerCarrier::I8,
            IeeeFloatToIntegerDomain::Trapping,
            left,
        );
        assert_eq!(
            selector
                .code
                .iter()
                .filter(|inst| matches!(inst.operation, Operation::Trap))
                .count(),
            1
        );
        assert!(
            selector
                .code
                .iter()
                .all(|inst| !matches!(inst.operation, Operation::FloatClassify(_)))
        );
        for (input, expected) in [
            (-128.999f64, Ok((-128i64) as u64)),
            (127.999, Ok(127u64)),
            (-0.0, Ok(0u64)),
            (-129.0, Err(())),
            (128.0, Err(())),
            (f64::NAN, Err(())),
            (f64::NEG_INFINITY, Err(())),
            (f64::INFINITY, Err(())),
        ] {
            let actual =
                sim_selected_float(&selector.code, &[], &[(left, input.to_bits())], destination);
            assert_eq!(actual, expected, "trapping f64->i8({input})");
        }

        // Saturating f64 -> u64 / i8: NaN saturates to 0, out-of-range clamps cleanly.
        let mut data = Vec::new();
        let mut selector = make_selector(&mut data);
        selector.truncate_float_to_integer(
            destination,
            IeeeFloatFormat::Binary64,
            IeeeFloatIntegerCarrier::U64,
            IeeeFloatToIntegerDomain::Saturating,
            left,
        );
        assert!(
            selector
                .code
                .iter()
                .all(|inst| !matches!(inst.operation, Operation::Jump(_))),
            "64-bit saturating truncate should be jump-free"
        );
        for (input, expected) in [
            (f64::NAN, 0u64),
            (f64::NEG_INFINITY, 0u64),
            (-5.0, 0u64),
            (42.9, 42u64),
            (f64::INFINITY, u64::MAX),
        ] {
            let actual =
                sim_selected_float(&selector.code, &[], &[(left, input.to_bits())], destination)
                    .unwrap();
            assert_eq!(actual, expected, "saturating f64->u64({input})");
        }

        let mut data = Vec::new();
        let mut selector = make_selector(&mut data);
        selector.truncate_float_to_integer(
            destination,
            IeeeFloatFormat::Binary64,
            IeeeFloatIntegerCarrier::I8,
            IeeeFloatToIntegerDomain::Saturating,
            left,
        );
        for (input, expected) in [
            (f64::NAN, 0u64),
            (-999.0, (-128i64) as u64),
            (999.0, 127u64),
            (-42.7, (-42i64) as u64),
        ] {
            let actual =
                sim_selected_float(&selector.code, &[], &[(left, input.to_bits())], destination)
                    .unwrap();
            assert_eq!(actual, expected, "saturating f64->i8({input})");
        }
    }
}
