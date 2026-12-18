// Lowers integer arithmetic, comparisons, shifts, saturating/trapping ops, and
// bit-counting onto RV64IM, normalizing sub-64-bit values in 64-bit registers.

use super::*;
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOp,
    LegalizedScalarComparison as Comparison, LegalizedValueDefinition,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerValue, ScalarBitOperation};
use target_vocabulary::{SaturatingCarrier, TrappingForm, TrappingOperation};

const fn signed(ty: ClosedScalarType) -> bool {
    matches!(ty, ClosedScalarType::Integer(integer) if matches!(integer.sign(), IntegerSign::Signed))
}

fn needs_narrow_normalization(ty: ClosedScalarType) -> bool {
    matches!(ty, ClosedScalarType::Integer(integer) if integer.bits() < 64)
}

const fn integer_alu_op(operator: Operator, is_signed: bool) -> Alu {
    match operator {
        Operator::Add => Alu::Add,
        Operator::Subtract => Alu::Sub,
        Operator::Multiply => Alu::Mul,
        Operator::Divide if is_signed => Alu::Div,
        Operator::Divide => Alu::Divu,
        Operator::Remainder if is_signed => Alu::Rem,
        Operator::Remainder => Alu::Remu,
    }
}

const fn shift_alu_op(is_left: bool, is_signed: bool) -> Alu {
    if is_left {
        Alu::Sll
    } else if is_signed {
        Alu::Sra
    } else {
        Alu::Srl
    }
}

/// Returns `(reject_condition, swap_operands)` for `compare`.
const fn compare_reject_branch(predicate: Comparison, both_signed: bool) -> (Condition, bool) {
    match predicate {
        Comparison::Equal => (Condition::NotEqual, false),
        Comparison::LessThan if both_signed => (Condition::GreaterEqual, false),
        Comparison::LessThan => (Condition::GreaterEqualUnsigned, false),
        Comparison::LessOrEqual if both_signed => (Condition::Less, true),
        Comparison::LessOrEqual => (Condition::LessUnsigned, true),
    }
}

/// Returns `(check_signed_narrow_range, check_non_negative, check_unsigned_max)`
/// for trapping integer conversions from `source` to `target`.
const fn trapping_convert_checks(
    source: SaturatingCarrier,
    target: SaturatingCarrier,
) -> (bool, bool, bool) {
    let (src_signed, src_bits, _, _) = carrier_bounds(source);
    let (dst_signed, dst_bits, _, _) = carrier_bounds(target);
    match (src_signed, dst_signed) {
        (true, true) => (src_bits > dst_bits, false, false),
        (true, false) => (false, true, src_bits > dst_bits),
        (false, true) => (false, false, src_bits >= dst_bits),
        (false, false) => (false, false, src_bits > dst_bits),
    }
}

const fn carrier_bounds(carrier: SaturatingCarrier) -> (bool, u8, i64, i64) {
    match carrier {
        SaturatingCarrier::I8 => (true, 8, i8::MIN as i64, i8::MAX as i64),
        SaturatingCarrier::I16 => (true, 16, i16::MIN as i64, i16::MAX as i64),
        SaturatingCarrier::I32 => (true, 32, i32::MIN as i64, i32::MAX as i64),
        SaturatingCarrier::I64 => (true, 64, i64::MIN, i64::MAX),
        SaturatingCarrier::U8 => (false, 8, 0, u8::MAX as i64),
        SaturatingCarrier::U16 => (false, 16, 0, u16::MAX as i64),
        SaturatingCarrier::U32 => (false, 32, 0, u32::MAX as i64),
        SaturatingCarrier::U64 => (false, 64, 0, -1i64),
    }
}

impl Selector<'_> {
    // Keep sub-64-bit integers canonically sign- or zero-extended in 64-bit
    // registers by shifting the high bit to bit 63 and shifting back.
    pub(super) fn normalize(
        &mut self,
        destination: Register,
        source: Register,
        ty: ClosedScalarType,
    ) {
        if let ClosedScalarType::Integer(integer) = ty
            && integer.bits() < 64
        {
            let shift = 64 - integer.bits() as u8;
            self.unary(Operation::ShiftLeft(shift), TEMP, source);
            self.unary(Operation::ShiftRight(shift, signed(ty)), destination, TEMP);
        } else {
            self.copy(destination, source);
        }
    }

    pub(super) fn integer(
        &mut self,
        kind: &Kind,
        result: LegalizedValueDefinition,
    ) -> Result<(), String> {
        let ty = result.scalar_type;
        let destination = Value(result.value);
        let is_signed = signed(ty);
        let (operator, left, right) = match kind {
            Kind::Constant(value) => {
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value),
                    IntegerValue::Unsigned(value) => u64::try_from(value).map(|value| value as i64),
                }
                .map_err(|_| "linux_riscv64 constant exceeds XLEN")?;
                match ty {
                    ClosedScalarType::IeeeFloat(format) => {
                        self.float_constant(destination, format, bits);
                    }
                    _ => self.constant(destination, bits),
                }
                return Ok(());
            }
            Kind::BooleanNot { operand } => {
                self.unary(Operation::XorImmediate(1), destination, Value(*operand));
                return Ok(());
            }
            Kind::BitwiseNot { operand } => {
                if needs_narrow_normalization(ty) {
                    self.unary(Operation::XorImmediate(-1), TEMP, Value(*operand));
                    self.normalize(destination, TEMP, ty);
                } else {
                    self.unary(Operation::XorImmediate(-1), destination, Value(*operand));
                }
                return Ok(());
            }
            Kind::IntegerWiden { operand, .. } | Kind::IntegerExactCast { operand, .. } => {
                self.normalize(destination, Value(*operand), ty);
                return Ok(());
            }
            Kind::ScalarRepresentationView {
                operand,
                source_type,
            } => {
                match (*source_type, ty) {
                    (
                        ClosedScalarType::IeeeFloat(src_fmt),
                        ClosedScalarType::IeeeFloat(dst_fmt),
                    ) => {
                        if src_fmt == dst_fmt {
                            self.float_copy(destination, Value(*operand));
                        } else {
                            return Err(
                                "RISC-V representation view between different float widths".into(),
                            );
                        }
                    }
                    (ClosedScalarType::IeeeFloat(format), _) => {
                        let move_op = match format {
                            IeeeFloatFormat::Binary32 => FloatMoveOp::IntFromSingle,
                            IeeeFloatFormat::Binary64 => FloatMoveOp::IntFromDouble,
                        };
                        if needs_narrow_normalization(ty) {
                            self.unary(Operation::FloatMove(move_op), TEMP, Value(*operand));
                            self.normalize(destination, TEMP, ty);
                        } else {
                            self.unary(Operation::FloatMove(move_op), destination, Value(*operand));
                        }
                    }
                    (_, ClosedScalarType::IeeeFloat(format)) => {
                        let move_op = match format {
                            IeeeFloatFormat::Binary32 => FloatMoveOp::SingleFromInt,
                            IeeeFloatFormat::Binary64 => FloatMoveOp::DoubleFromInt,
                        };
                        self.unary(Operation::FloatMove(move_op), destination, Value(*operand));
                    }
                    _ => {
                        self.normalize(destination, Value(*operand), ty);
                    }
                }
                return Ok(());
            }
            Kind::Compare {
                predicate,
                operand_type,
                right_operand_type,
                left,
                right,
            } => {
                self.compare(
                    destination,
                    *predicate,
                    [*operand_type, *right_operand_type],
                    Value(*left),
                    Value(*right),
                );
                return Ok(());
            }
            Kind::SaturatingBinary {
                operator,
                left,
                right,
            } => {
                self.saturating_binary(destination, ty, *operator, Value(*left), Value(*right))?;
                return Ok(());
            }
            Kind::TrappingBinary { form, left, right } => {
                self.trapping_binary(destination, *form, Value(*left), Value(*right))?;
                return Ok(());
            }
            Kind::TrappingConvert {
                form,
                source,
                operand,
            } => {
                self.trapping_convert(destination, *form, *source, Value(*operand))?;
                return Ok(());
            }
            Kind::BitOp { operation, operand } => {
                self.bit_op(destination, ty, *operation, Value(*operand))?;
                return Ok(());
            }
            Kind::ExactBinary {
                operator,
                left,
                right,
                ..
            } => (integer_alu_op(*operator, is_signed), left, right),
            Kind::WrappingAdd { left, right } => (Alu::Add, left, right),
            Kind::WrappingSubtract { left, right } => (Alu::Sub, left, right),
            Kind::WrappingMultiply { left, right } => (Alu::Mul, left, right),
            Kind::WrappingDivide { left, right, .. } => {
                (integer_alu_op(Operator::Divide, is_signed), left, right)
            }
            Kind::WrappingRemainder { left, right, .. } => {
                (integer_alu_op(Operator::Remainder, is_signed), left, right)
            }
            Kind::BitwiseAnd { left, right } => (Alu::And, left, right),
            Kind::BitwiseOr { left, right } => (Alu::Or, left, right),
            Kind::BitwiseXor { left, right } => (Alu::Xor, left, right),
            Kind::ExactShiftLeft { value, count, .. }
            | Kind::ExactShiftRight { value, count, .. }
            | Kind::WrappingShiftLeft { value, count }
            | Kind::WrappingShiftRight { value, count } => {
                let ClosedScalarType::Integer(integer) = ty else {
                    return Err("RISC-V shift requires an integer".into());
                };
                let shift = shift_alu_op(
                    matches!(
                        kind,
                        Kind::ExactShiftLeft { .. } | Kind::WrappingShiftLeft { .. }
                    ),
                    is_signed,
                );
                if matches!(
                    kind,
                    Kind::WrappingShiftLeft { .. } | Kind::WrappingShiftRight { .. }
                ) {
                    if !integer.bits().is_power_of_two() {
                        return Err(
                            "linux_riscv64 wrapping shifts require a power-of-two width".into()
                        );
                    }
                    self.unary(
                        Operation::AndImmediate(integer.bits() as i16 - 1),
                        SECOND,
                        Value(*count),
                    );
                    if needs_narrow_normalization(ty) {
                        self.emit(Operation::Binary(shift), TEMP, Value(*value), SECOND);
                        self.normalize(destination, TEMP, ty);
                    } else {
                        self.emit(Operation::Binary(shift), destination, Value(*value), SECOND);
                    }
                    return Ok(());
                }
                (shift, value, count)
            }
            _ => {
                return Err(format!(
                    "unsupported linux_riscv64 scalar operation {kind:?}"
                ));
            }
        };
        if needs_narrow_normalization(ty) {
            self.emit(
                Operation::Binary(operator),
                TEMP,
                Value(*left),
                Value(*right),
            );
            self.normalize(destination, TEMP, ty);
        } else {
            self.emit(
                Operation::Binary(operator),
                destination,
                Value(*left),
                Value(*right),
            );
        }
        Ok(())
    }

    fn saturating_binary(
        &mut self,
        destination: Register,
        ty: ClosedScalarType,
        operator: SaturatingOp,
        left: Register,
        right: Register,
    ) -> Result<(), String> {
        let ClosedScalarType::Integer(integer) = ty else {
            return Err("RISC-V saturating op requires integer carrier".into());
        };
        let carrier = SaturatingCarrier::from_integer(integer.into())
            .ok_or("unsupported RISC-V saturating integer carrier")?;
        let (is_signed, bits, min_val, max_val) = carrier_bounds(carrier);
        match operator {
            SaturatingOp::Add => {
                self.emit(Operation::Binary(Alu::Add), TEMP, left, right);
                if bits < 64 {
                    self.clamp_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    // Signed 64-bit overflow iff (left ^ sum) & (right ^ sum) < 0.
                    self.emit(Operation::Binary(Alu::Xor), SECOND, left, TEMP);
                    self.emit(Operation::Binary(Alu::Xor), THIRD, right, TEMP);
                    self.emit(Operation::Binary(Alu::And), SECOND, SECOND, THIRD);
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqual, ok),
                        NONE,
                        SECOND,
                        NONE,
                    );
                    let neg = self.label();
                    self.emit(Operation::Branch(Condition::Less, neg), NONE, left, NONE);
                    self.constant(TEMP, i64::MAX);
                    self.simple(Operation::Jump(ok));
                    self.simple(Operation::Label(neg));
                    self.constant(TEMP, i64::MIN);
                    self.simple(Operation::Label(ok));
                } else {
                    // Unsigned 64-bit overflow iff sum <u left.
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                        NONE,
                        TEMP,
                        left,
                    );
                    self.constant(TEMP, -1);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            SaturatingOp::Subtract => {
                self.emit(Operation::Binary(Alu::Sub), TEMP, left, right);
                if bits < 64 {
                    self.clamp_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    // Signed 64-bit sub overflow iff (left ^ right) & (left ^ diff) < 0.
                    self.emit(Operation::Binary(Alu::Xor), SECOND, left, right);
                    self.emit(Operation::Binary(Alu::Xor), THIRD, left, TEMP);
                    self.emit(Operation::Binary(Alu::And), SECOND, SECOND, THIRD);
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqual, ok),
                        NONE,
                        SECOND,
                        NONE,
                    );
                    let neg = self.label();
                    self.emit(Operation::Branch(Condition::Less, neg), NONE, left, NONE);
                    self.constant(TEMP, i64::MAX);
                    self.simple(Operation::Jump(ok));
                    self.simple(Operation::Label(neg));
                    self.constant(TEMP, i64::MIN);
                    self.simple(Operation::Label(ok));
                } else {
                    // Unsigned 64-bit underflow iff left <u right.
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                        NONE,
                        left,
                        right,
                    );
                    self.constant(TEMP, 0);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            SaturatingOp::Multiply => {
                self.emit(Operation::Binary(Alu::Mul), TEMP, left, right);
                if bits < 64 {
                    self.clamp_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    self.emit(Operation::Binary(Alu::Mulh), SECOND, left, right);
                    self.unary(Operation::ShiftRight(63, true), THIRD, TEMP);
                    let ok = self.label();
                    self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, THIRD);
                    self.emit(Operation::Binary(Alu::Xor), SECOND, left, right);
                    let neg = self.label();
                    self.emit(Operation::Branch(Condition::Less, neg), NONE, SECOND, NONE);
                    self.constant(TEMP, i64::MAX);
                    self.simple(Operation::Jump(ok));
                    self.simple(Operation::Label(neg));
                    self.constant(TEMP, i64::MIN);
                    self.simple(Operation::Label(ok));
                } else {
                    self.emit(Operation::Binary(Alu::Mulhu), SECOND, left, right);
                    let ok = self.label();
                    self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, NONE);
                    self.constant(TEMP, -1);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            SaturatingOp::Divide { .. } => {
                if is_signed {
                    // Signed MIN / -1 saturates to MAX.
                    let normal = self.label();
                    let done = self.label();
                    self.constant(SECOND, min_val);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, normal),
                        NONE,
                        left,
                        SECOND,
                    );
                    self.constant(SECOND, -1);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, normal),
                        NONE,
                        right,
                        SECOND,
                    );
                    self.constant(THIRD, max_val);
                    self.simple(Operation::Jump(done));
                    self.simple(Operation::Label(normal));
                    self.emit(Operation::Binary(Alu::Div), TEMP, left, right);
                    self.normalize(THIRD, TEMP, ty);
                    self.simple(Operation::Label(done));
                    self.copy(destination, THIRD);
                } else if needs_narrow_normalization(ty) {
                    self.emit(Operation::Binary(Alu::Divu), TEMP, left, right);
                    self.normalize(destination, TEMP, ty);
                } else {
                    self.emit(Operation::Binary(Alu::Divu), destination, left, right);
                }
            }
            SaturatingOp::Remainder { .. } => {
                if is_signed {
                    // Signed MIN % -1 saturates to 0.
                    let normal = self.label();
                    let done = self.label();
                    self.constant(SECOND, min_val);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, normal),
                        NONE,
                        left,
                        SECOND,
                    );
                    self.constant(SECOND, -1);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, normal),
                        NONE,
                        right,
                        SECOND,
                    );
                    self.constant(THIRD, 0);
                    self.simple(Operation::Jump(done));
                    self.simple(Operation::Label(normal));
                    self.emit(Operation::Binary(Alu::Rem), TEMP, left, right);
                    self.normalize(THIRD, TEMP, ty);
                    self.simple(Operation::Label(done));
                    self.copy(destination, THIRD);
                } else if needs_narrow_normalization(ty) {
                    self.emit(Operation::Binary(Alu::Remu), TEMP, left, right);
                    self.normalize(destination, TEMP, ty);
                } else {
                    self.emit(Operation::Binary(Alu::Remu), destination, left, right);
                }
            }
        }
        Ok(())
    }

    fn clamp_narrow(&mut self, value: Register, is_signed: bool, min_val: i64, max_val: i64) {
        if is_signed {
            let check_max = self.label();
            let done = self.label();
            self.constant(SECOND, min_val);
            self.emit(
                Operation::Branch(Condition::GreaterEqual, check_max),
                NONE,
                value,
                SECOND,
            );
            self.copy(value, SECOND);
            self.simple(Operation::Jump(done));
            self.simple(Operation::Label(check_max));
            self.constant(SECOND, max_val);
            self.emit(
                Operation::Branch(Condition::GreaterEqual, done),
                NONE,
                SECOND,
                value,
            );
            self.copy(value, SECOND);
            self.simple(Operation::Label(done));
        } else {
            // Note: unsigned sub can go negative in 64-bit signed arithmetic!
            let non_neg = self.label();
            let done = self.label();
            self.emit(
                Operation::Branch(Condition::GreaterEqual, non_neg),
                NONE,
                value,
                NONE,
            );
            self.constant(value, 0);
            self.simple(Operation::Jump(done));
            self.simple(Operation::Label(non_neg));
            self.constant(SECOND, max_val);
            self.emit(
                Operation::Branch(Condition::GreaterEqualUnsigned, done),
                NONE,
                SECOND,
                value,
            );
            self.copy(value, SECOND);
            self.simple(Operation::Label(done));
        }
    }

    fn trap_if_out_of_narrow(
        &mut self,
        value: Register,
        is_signed: bool,
        min_val: i64,
        max_val: i64,
    ) {
        let ok = self.label();
        if is_signed {
            self.constant(SECOND, min_val);
            let check_hi = self.label();
            self.emit(
                Operation::Branch(Condition::GreaterEqual, check_hi),
                NONE,
                value,
                SECOND,
            );
            self.simple(Operation::Trap);
            self.simple(Operation::Label(check_hi));
            self.constant(SECOND, max_val);
            self.emit(
                Operation::Branch(Condition::GreaterEqual, ok),
                NONE,
                SECOND,
                value,
            );
            self.simple(Operation::Trap);
        } else {
            self.constant(SECOND, max_val);
            self.emit(
                Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                NONE,
                SECOND,
                value,
            );
            self.simple(Operation::Trap);
        }
        self.simple(Operation::Label(ok));
    }

    fn trapping_binary(
        &mut self,
        destination: Register,
        form: TrappingForm,
        left: Register,
        right: Register,
    ) -> Result<(), String> {
        let (is_signed, bits, min_val, max_val) = carrier_bounds(form.carrier);
        match form.operation {
            TrappingOperation::Add => {
                self.emit(Operation::Binary(Alu::Add), TEMP, left, right);
                if bits < 64 {
                    self.trap_if_out_of_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    self.emit(Operation::Binary(Alu::Xor), SECOND, left, TEMP);
                    self.emit(Operation::Binary(Alu::Xor), THIRD, right, TEMP);
                    self.emit(Operation::Binary(Alu::And), SECOND, SECOND, THIRD);
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqual, ok),
                        NONE,
                        SECOND,
                        NONE,
                    );
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                } else {
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                        NONE,
                        TEMP,
                        left,
                    );
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            TrappingOperation::Subtract => {
                self.emit(Operation::Binary(Alu::Sub), TEMP, left, right);
                if bits < 64 {
                    self.trap_if_out_of_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    self.emit(Operation::Binary(Alu::Xor), SECOND, left, right);
                    self.emit(Operation::Binary(Alu::Xor), THIRD, left, TEMP);
                    self.emit(Operation::Binary(Alu::And), SECOND, SECOND, THIRD);
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqual, ok),
                        NONE,
                        SECOND,
                        NONE,
                    );
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                } else {
                    let ok = self.label();
                    self.emit(
                        Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                        NONE,
                        left,
                        right,
                    );
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            TrappingOperation::Multiply => {
                self.emit(Operation::Binary(Alu::Mul), TEMP, left, right);
                if bits < 64 {
                    self.trap_if_out_of_narrow(TEMP, is_signed, min_val, max_val);
                } else if is_signed {
                    self.emit(Operation::Binary(Alu::Mulh), SECOND, left, right);
                    self.unary(Operation::ShiftRight(63, true), THIRD, TEMP);
                    let ok = self.label();
                    self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, THIRD);
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                } else {
                    self.emit(Operation::Binary(Alu::Mulhu), SECOND, left, right);
                    let ok = self.label();
                    self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, NONE);
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                }
                self.copy(destination, TEMP);
            }
            TrappingOperation::Divide | TrappingOperation::Remainder => {
                let nonzero = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, nonzero),
                    NONE,
                    right,
                    NONE,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(nonzero));
                if is_signed {
                    let ok = self.label();
                    self.constant(SECOND, min_val);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, ok),
                        NONE,
                        left,
                        SECOND,
                    );
                    self.constant(SECOND, -1);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, ok),
                        NONE,
                        right,
                        SECOND,
                    );
                    self.simple(Operation::Trap);
                    self.simple(Operation::Label(ok));
                }
                let op = match (form.operation, is_signed) {
                    (TrappingOperation::Divide, true) => Alu::Div,
                    (TrappingOperation::Divide, false) => Alu::Divu,
                    (TrappingOperation::Remainder, true) => Alu::Rem,
                    (TrappingOperation::Remainder, false) => Alu::Remu,
                    _ => unreachable!(),
                };
                self.emit(Operation::Binary(op), destination, left, right);
            }
            TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => {
                let ok = self.label();
                self.constant(SECOND, i64::from(bits));
                self.emit(
                    Operation::Branch(Condition::LessUnsigned, ok),
                    NONE,
                    right,
                    SECOND,
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(ok));
                let op = shift_alu_op(form.operation == TrappingOperation::ShiftLeft, is_signed);
                if bits < 64 {
                    self.emit(Operation::Binary(op), TEMP, left, right);
                    self.normalize(
                        destination,
                        TEMP,
                        ClosedScalarType::Integer(
                            semantic_vocabulary::ClosedIntegerType::try_from(
                                form.carrier.integer_type(),
                            )
                            .expect("fixed carrier"),
                        ),
                    );
                } else {
                    self.emit(Operation::Binary(op), destination, left, right);
                }
            }
            TrappingOperation::Convert { .. } => {
                return Err("RISC-V TrappingBinary received Convert form".into());
            }
        }
        Ok(())
    }

    fn trapping_convert(
        &mut self,
        destination: Register,
        form: TrappingForm,
        source: SaturatingCarrier,
        operand: Register,
    ) -> Result<(), String> {
        let (_, _, dst_min, dst_max) = carrier_bounds(form.carrier);
        let (check_signed_narrow, check_non_neg, check_unsigned_max) =
            trapping_convert_checks(source, form.carrier);
        if check_signed_narrow {
            self.trap_if_out_of_narrow(operand, true, dst_min, dst_max);
        }
        if check_non_neg {
            let non_neg = self.label();
            self.emit(
                Operation::Branch(Condition::GreaterEqual, non_neg),
                NONE,
                operand,
                NONE,
            );
            self.simple(Operation::Trap);
            self.simple(Operation::Label(non_neg));
        }
        if check_unsigned_max {
            let ok = self.label();
            self.constant(SECOND, dst_max);
            self.emit(
                Operation::Branch(Condition::GreaterEqualUnsigned, ok),
                NONE,
                SECOND,
                operand,
            );
            self.simple(Operation::Trap);
            self.simple(Operation::Label(ok));
        }
        self.copy(destination, operand);
        Ok(())
    }

    fn bit_op(
        &mut self,
        destination: Register,
        ty: ClosedScalarType,
        operation: ScalarBitOperation,
        operand: Register,
    ) -> Result<(), String> {
        let ClosedScalarType::Integer(integer) = ty else {
            return Err("RISC-V BitOp requires integer carrier".into());
        };
        let bits = integer.bits();
        if bits == 0 || bits > 64 {
            return Err("RISC-V BitOp width out of range".into());
        }
        match operation {
            ScalarBitOperation::LeadingZeros => {
                // Shift operand left so MSB is at bit 63, then count leading 0 bits up to `bits`.
                if bits < 64 {
                    self.unary(Operation::ShiftLeft((64 - bits) as u8), TEMP, operand);
                } else {
                    self.copy(TEMP, operand);
                }
                self.constant(SECOND, 0);
                self.constant(THIRD, i64::from(bits));
                let loop_head = self.label();
                let done = self.label();
                self.simple(Operation::Label(loop_head));
                self.emit(
                    Operation::Branch(Condition::Equal, done),
                    NONE,
                    SECOND,
                    THIRD,
                );
                self.emit(Operation::Branch(Condition::Less, done), NONE, TEMP, NONE);
                self.unary(Operation::ShiftLeft(1), TEMP, TEMP);
                self.unary(Operation::AddImmediate(1), SECOND, SECOND);
                self.simple(Operation::Jump(loop_head));
                self.simple(Operation::Label(done));
                self.copy(destination, SECOND);
            }
            ScalarBitOperation::TrailingZeros => {
                self.copy(TEMP, operand);
                self.constant(SECOND, 0);
                self.constant(THIRD, i64::from(bits));
                let loop_head = self.label();
                let done = self.label();
                self.simple(Operation::Label(loop_head));
                self.emit(
                    Operation::Branch(Condition::Equal, done),
                    NONE,
                    SECOND,
                    THIRD,
                );
                self.unary(Operation::AndImmediate(1), AUX, TEMP);
                self.emit(
                    Operation::Branch(Condition::NotEqual, done),
                    NONE,
                    AUX,
                    NONE,
                );
                self.unary(Operation::ShiftRight(1, false), TEMP, TEMP);
                self.unary(Operation::AddImmediate(1), SECOND, SECOND);
                self.simple(Operation::Jump(loop_head));
                self.simple(Operation::Label(done));
                self.copy(destination, SECOND);
            }
            ScalarBitOperation::SwapBytes => {
                if !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err("RISC-V SwapBytes requires 8/16/32/64-bit carrier".into());
                }
                if bits == 8 {
                    self.copy(destination, operand);
                    return Ok(());
                }
                let byte_count = (bits / 8) as usize;
                self.copy(TEMP, operand);
                for index in 0..byte_count {
                    if index == 0 {
                        self.unary(Operation::AndImmediate(0xff), SECOND, TEMP);
                    } else {
                        self.unary(Operation::ShiftLeft(8), SECOND, SECOND);
                        self.unary(Operation::AndImmediate(0xff), THIRD, TEMP);
                        self.emit(Operation::Binary(Alu::Or), SECOND, SECOND, THIRD);
                    }
                    if index + 1 < byte_count {
                        self.unary(Operation::ShiftRight(8, false), TEMP, TEMP);
                    }
                }
                self.normalize(destination, SECOND, ty);
            }
        }
        Ok(())
    }

    fn compare(
        &mut self,
        destination: Register,
        predicate: Comparison,
        types: [ClosedScalarType; 2],
        left: Register,
        right: Register,
    ) {
        let done = self.label();
        let [left_signed, right_signed] = types.map(signed);
        if left_signed != right_signed {
            // Negative signed operands sort before every unsigned value,
            // including the unsigned value with the very same bit pattern.
            self.constant(
                TEMP,
                i64::from(predicate != Comparison::Equal && left_signed),
            );
            self.emit(
                Operation::Branch(Condition::Less, done),
                NONE,
                if left_signed { left } else { right },
                NONE,
            );
        }
        let both_signed = left_signed && right_signed;
        let (reject, swap_operands) = compare_reject_branch(predicate, both_signed);
        let (first, second) = if swap_operands {
            (right, left)
        } else {
            (left, right)
        };
        self.constant(TEMP, 0);
        self.emit(Operation::Branch(reject, done), NONE, first, second);
        self.constant(TEMP, 1);
        self.simple(Operation::Label(done));
        self.copy(destination, TEMP);
    }
}

#[cfg(test)]
mod tests {
    // Lowers integer arithmetic, comparisons, shifts, saturating/trapping ops, and
    // bit-counting onto RV64IM, normalizing sub-64-bit values in 64-bit registers.

    use super::*;

    #[test]
    fn integer_selection_tables_and_trapping_convert_checks_match_rv64() {
        assert_eq!(integer_alu_op(Operator::Divide, true), Alu::Div);
        assert_eq!(integer_alu_op(Operator::Divide, false), Alu::Divu);
        assert_eq!(integer_alu_op(Operator::Remainder, true), Alu::Rem);
        assert_eq!(integer_alu_op(Operator::Remainder, false), Alu::Remu);
        assert_eq!(shift_alu_op(true, true), Alu::Sll);
        assert_eq!(shift_alu_op(false, true), Alu::Sra);
        assert_eq!(shift_alu_op(false, false), Alu::Srl);

        assert_eq!(
            compare_reject_branch(Comparison::Equal, false),
            (Condition::NotEqual, false)
        );
        assert_eq!(
            compare_reject_branch(Comparison::LessThan, true),
            (Condition::GreaterEqual, false)
        );
        assert_eq!(
            compare_reject_branch(Comparison::LessOrEqual, false),
            (Condition::LessUnsigned, true)
        );

        // Widening conversions require no range checks (except signed->unsigned non-negative).
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::I8, SaturatingCarrier::I16),
            (false, false, false)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::U8, SaturatingCarrier::U32),
            (false, false, false)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::U8, SaturatingCarrier::I16),
            (false, false, false)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::I8, SaturatingCarrier::U16),
            (false, true, false)
        );
        // Narrowing and same-width unsigned->signed conversions require exact checks.
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::I32, SaturatingCarrier::I16),
            (true, false, false)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::I32, SaturatingCarrier::U8),
            (false, true, true)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::U16, SaturatingCarrier::I16),
            (false, false, true)
        );
        assert_eq!(
            trapping_convert_checks(SaturatingCarrier::U32, SaturatingCarrier::U16),
            (false, false, true)
        );
    }
}
