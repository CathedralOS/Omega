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
        _ => None,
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

    /// Encode the 64-bit `FloatClass` word: low 32 bits hold the 5-case ordinal
    /// (`0` NaN, `1` Infinite, `2` Normal, `3` Subnormal, `4` Zero), and byte 4
    /// (bit 32) holds the sign bit (`1` for negative, `0` for non-negative and NaN).
    pub(super) fn emit_float_classify_word(
        &mut self,
        format: IeeeFloatFormat,
        source: Register,
        destination: Register,
    ) {
        let prec = precision(format);
        // TEMP = 10-bit RV64 fclass mask:
        // bit 0: -inf, bit 1: -normal, bit 2: -subnormal, bit 3: -0,
        // bit 4: +0,   bit 5: +subnormal, bit 6: +normal, bit 7: +inf,
        // bit 8: sNaN, bit 9: qNaN.
        self.unary(Operation::FloatClassify(prec), TEMP, source);

        let not_nan = self.label();
        let not_inf = self.label();
        let not_normal = self.label();
        let not_subnormal = self.label();
        let pack_sign = self.label();
        let done = self.label();

        // Check NaN (bits 8..=9 = 0x300).
        self.unary(Operation::AndImmediate(0x300), SECOND, TEMP);
        self.emit(
            Operation::Branch(Condition::Equal, not_nan),
            NONE,
            SECOND,
            NONE,
        );
        self.constant(SECOND, 0);
        self.simple(Operation::Jump(done));

        // Check Infinite (bits 0, 7 = 0x081).
        self.simple(Operation::Label(not_nan));
        self.unary(Operation::AndImmediate(0x081), SECOND, TEMP);
        self.emit(
            Operation::Branch(Condition::Equal, not_inf),
            NONE,
            SECOND,
            NONE,
        );
        self.constant(SECOND, 1);
        self.simple(Operation::Jump(pack_sign));

        // Check Normal (bits 1, 6 = 0x042).
        self.simple(Operation::Label(not_inf));
        self.unary(Operation::AndImmediate(0x042), SECOND, TEMP);
        self.emit(
            Operation::Branch(Condition::Equal, not_normal),
            NONE,
            SECOND,
            NONE,
        );
        self.constant(SECOND, 2);
        self.simple(Operation::Jump(pack_sign));

        // Check Subnormal (bits 2, 5 = 0x024).
        self.simple(Operation::Label(not_normal));
        self.unary(Operation::AndImmediate(0x024), SECOND, TEMP);
        self.emit(
            Operation::Branch(Condition::Equal, not_subnormal),
            NONE,
            SECOND,
            NONE,
        );
        self.constant(SECOND, 3);
        self.simple(Operation::Jump(pack_sign));

        // Otherwise Zero (bits 3, 4 = 0x018).
        self.simple(Operation::Label(not_subnormal));
        self.constant(SECOND, 4);

        // Pack sign bit into bit 32 when negative (fclass bits 0..=3 = 0x00f).
        self.simple(Operation::Label(pack_sign));
        self.unary(Operation::AndImmediate(0x00f), THIRD, TEMP);
        let non_negative = self.label();
        self.emit(
            Operation::Branch(Condition::Equal, non_negative),
            NONE,
            THIRD,
            NONE,
        );
        self.constant(THIRD, 1i64 << 32);
        self.emit(Operation::Binary(Alu::Or), SECOND, SECOND, THIRD);
        self.simple(Operation::Label(non_negative));
        self.simple(Operation::Label(done));
        self.copy(destination, SECOND);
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
        if realization.x86_scalar_fma.is_some() {
            return Err("linux_riscv64 does not accept x86 FMA provider receipts".into());
        }
        let format = realization.format;
        let prec = precision(format);
        let destination = Value(result.value);
        match realization.operation {
            IeeeFloatArithmeticOperation::Add
            | IeeeFloatArithmeticOperation::Subtract
            | IeeeFloatArithmeticOperation::Multiply
            | IeeeFloatArithmeticOperation::Divide => {
                let [left, right] = *arguments else {
                    return Err("RISC-V float binary requires 2 arguments".into());
                };
                let op = match realization.operation {
                    IeeeFloatArithmeticOperation::Add => FloatBinaryOp::Add,
                    IeeeFloatArithmeticOperation::Subtract => FloatBinaryOp::Sub,
                    IeeeFloatArithmeticOperation::Multiply => FloatBinaryOp::Mul,
                    IeeeFloatArithmeticOperation::Divide => FloatBinaryOp::Div,
                    _ => unreachable!(),
                };
                self.emit(
                    Operation::FloatBinary(prec, op, RoundingMode::NearestEven),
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
                let op = match operation {
                    IeeeFloatBinaryOperation::Add => FloatBinaryOp::Add,
                    IeeeFloatBinaryOperation::Subtract => FloatBinaryOp::Sub,
                    IeeeFloatBinaryOperation::Multiply => FloatBinaryOp::Mul,
                    IeeeFloatBinaryOperation::Divide => FloatBinaryOp::Div,
                };
                self.emit(
                    Operation::FloatBinary(prec, op, rounding_mode(rounding)),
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
                let pick_left = self.label();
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
                self.emit(
                    Operation::Branch(Condition::NotEqual, pick_left),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.float_copy(F_TEMP0, Value(right));
                self.simple(Operation::Jump(done));
                self.simple(Operation::Label(pick_left));
                self.float_copy(F_TEMP0, Value(left));
                self.simple(Operation::Label(done));
                self.float_copy(destination, F_TEMP0);
            }
            IeeeFloatArithmeticOperation::MultiplyThenAdd => {
                let [a, b, c] = *arguments else {
                    return Err("RISC-V multiply-then-add requires 3 arguments".into());
                };
                self.emit(
                    Operation::FloatBinary(prec, FloatBinaryOp::Mul, RoundingMode::NearestEven),
                    F_TEMP0,
                    Value(a),
                    Value(b),
                );
                self.emit(
                    Operation::FloatBinary(prec, FloatBinaryOp::Add, RoundingMode::NearestEven),
                    destination,
                    F_TEMP0,
                    Value(c),
                );
            }
            IeeeFloatArithmeticOperation::FusedMultiplyAdd => {
                let [a, b, c] = *arguments else {
                    return Err("RISC-V fused multiply-add requires 3 arguments".into());
                };
                self.emit4(
                    Operation::FloatFma(prec, RoundingMode::NearestEven),
                    destination,
                    Value(a),
                    Value(b),
                    Value(c),
                );
            }
            IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { rounding } => {
                let [a, b, c] = *arguments else {
                    return Err("RISC-V directed fused multiply-add requires 3 arguments".into());
                };
                self.emit4(
                    Operation::FloatFma(prec, rounding_mode(rounding)),
                    destination,
                    Value(a),
                    Value(b),
                    Value(c),
                );
            }
            IeeeFloatArithmeticOperation::ConvertFormat => {
                let [operand] = *arguments else {
                    return Err("RISC-V float convert format requires 1 argument".into());
                };
                let op = match format {
                    // `format` is the destination format of ConvertFormat.
                    IeeeFloatFormat::Binary32 => FloatConvertOp::SingleFromDouble,
                    IeeeFloatFormat::Binary64 => FloatConvertOp::DoubleFromSingle,
                };
                self.unary(
                    Operation::FloatConvert(op, RoundingMode::NearestEven),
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
                let op = float_from_int_convert_op(format, carrier.is_signed());
                self.unary(
                    Operation::FloatConvert(op, RoundingMode::NearestEven),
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
                self.unary(Operation::FloatClassify(prec), TEMP, Value(operand));
                self.unary(Operation::AndImmediate(mask), TEMP, TEMP);
                let done = self.label();
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.constant(TEMP, 1);
                self.simple(Operation::Label(done));
                self.copy(destination, TEMP);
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
                let not_nan = self.label();
                let done = self.label();
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Equal),
                    TEMP,
                    source,
                    source,
                );
                self.emit(
                    Operation::Branch(Condition::NotEqual, not_nan),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.constant(TEMP, 0);
                self.simple(Operation::Jump(done));

                self.simple(Operation::Label(not_nan));
                self.unary(
                    Operation::FloatConvert(cvt, RoundingMode::TowardZero),
                    TEMP,
                    source,
                );
                if bits < 64 {
                    if is_signed {
                        let min_val = -(1i64 << (bits - 1));
                        let max_val = (1i64 << (bits - 1)) - 1;
                        let check_max = self.label();
                        self.constant(SECOND, min_val);
                        self.emit(
                            Operation::Branch(Condition::GreaterEqual, check_max),
                            NONE,
                            TEMP,
                            SECOND,
                        );
                        self.copy(TEMP, SECOND);
                        self.simple(Operation::Jump(done));
                        self.simple(Operation::Label(check_max));
                        self.constant(SECOND, max_val);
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
                        let max_val = ((1u64 << bits) - 1) as i64;
                        self.constant(SECOND, max_val);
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
                // Reject NaN and Inf first via fclass (bits 1..=6 = 0x07e are finite).
                self.unary(Operation::FloatClassify(prec), TEMP, source);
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

                // Check exact range bounds against the float value before truncation:
                // - Unsigned: must have source > -1.0 (i.e., trunc(source) >= 0) and source < 2^bits.
                // - Signed: must have source > -(2^(bits-1)) - 1.0 (for bits < 64, or >= -2^63 for i64)
                //   and source < 2^(bits-1).
                let (lower_bits, lower_strict, upper_bits) =
                    trapping_float_to_int_bounds(format, is_signed, bits)
                        .expect("fixed integer carrier width");
                // Lower bound check: if strict, require lower < source; else require lower <= source.
                self.float_constant(F_TEMP0, format, lower_bits);
                let lower_cmp = if lower_strict {
                    FloatCompareOp::Less
                } else {
                    FloatCompareOp::LessOrEqual
                };
                self.emit(
                    Operation::FloatCompare(prec, lower_cmp),
                    TEMP,
                    F_TEMP0,
                    source,
                );
                let lower_ok = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, lower_ok),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(lower_ok));

                // Upper bound check: require source < upper.
                self.float_constant(F_TEMP0, format, upper_bits);
                self.emit(
                    Operation::FloatCompare(prec, FloatCompareOp::Less),
                    TEMP,
                    source,
                    F_TEMP0,
                );
                let upper_ok = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, upper_ok),
                    NONE,
                    TEMP,
                    NONE,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(upper_ok));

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
}
