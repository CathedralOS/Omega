// Lowers integer arithmetic, comparisons, shifts, saturating/trapping ops, and
// bit-counting onto RV64IM, normalizing sub-64-bit values in 64-bit registers.

use super::*;
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedSaturatingOperator as SaturatingOp,
    LegalizedScalarComparison as Comparison, LegalizedValueDefinition,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerValue, ScalarBitOperation};
use target_vocabulary::{SaturatingCarrier, TrappingForm, TrappingOperation};

const fn signed(value_type: ClosedScalarType) -> bool {
    matches!(value_type, ClosedScalarType::Integer(integer) if matches!(integer.sign(), IntegerSign::Signed))
}

fn needs_narrow_normalization(value_type: ClosedScalarType) -> bool {
    matches!(value_type, ClosedScalarType::Integer(integer) if integer.bits() < 64)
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
        value_type: ClosedScalarType,
    ) {
        if let ClosedScalarType::Integer(integer) = value_type
            && integer.bits() < 64
        {
            let shift = 64 - integer.bits() as u8;
            self.unary(Operation::ShiftLeft(shift), TEMP, source);
            self.unary(
                Operation::ShiftRight(shift, signed(value_type)),
                destination,
                TEMP,
            );
        } else {
            self.copy(destination, source);
        }
    }

    pub(super) fn integer(
        &mut self,
        kind: &Kind,
        result: LegalizedValueDefinition,
    ) -> Result<(), String> {
        let value_type = result.scalar_type;
        let destination = Value(result.value);
        let is_signed = signed(value_type);
        let (operator, left, right) = match kind {
            Kind::Constant(value) => {
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value),
                    IntegerValue::Unsigned(value) => u64::try_from(value).map(|value| value as i64),
                }
                .map_err(|_| "linux_riscv64 constant exceeds XLEN")?;
                match value_type {
                    ClosedScalarType::IeeeFloat(format) => {
                        self.float_constant(destination, format, bits);
                    }
                    ClosedScalarType::UnsizedBoolean
                    | ClosedScalarType::BooleanBits(_)
                    | ClosedScalarType::Integer(_)
                    | ClosedScalarType::Callable(_) => self.constant(destination, bits),
                }
                return Ok(());
            }
            Kind::WideIntegerConstant { .. } => {
                return Err("linux_riscv64 wide integer constant exceeds XLEN".into());
            }
            Kind::BooleanNot { operand } => {
                self.unary(Operation::XorImmediate(1), destination, Value(*operand));
                return Ok(());
            }
            Kind::BitwiseNot { operand } => {
                if needs_narrow_normalization(value_type) {
                    self.unary(Operation::XorImmediate(-1), TEMP, Value(*operand));
                    self.normalize(destination, TEMP, value_type);
                } else {
                    self.unary(Operation::XorImmediate(-1), destination, Value(*operand));
                }
                return Ok(());
            }
            Kind::IntegerWiden { operand, .. } | Kind::IntegerExactCast { operand, .. } => {
                self.normalize(destination, Value(*operand), value_type);
                return Ok(());
            }
            Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. } => {
                return Err(
                    "RISC-V target lacks an admitted DIT/DOIT hardware timing model for secret data"
                        .to_owned(),
                );
            }
            Kind::ScalarRepresentationView {
                operand,
                source_type,
            } => {
                match (*source_type, value_type) {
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
                        if needs_narrow_normalization(value_type) {
                            self.unary(Operation::FloatMove(move_op), TEMP, Value(*operand));
                            self.normalize(destination, TEMP, value_type);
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
                        self.normalize(destination, Value(*operand), value_type);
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
                self.saturating_binary(
                    destination,
                    value_type,
                    *operator,
                    Value(*left),
                    Value(*right),
                )?;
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
                self.bit_op(destination, value_type, *operation, Value(*operand))?;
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
                let ClosedScalarType::Integer(integer) = value_type else {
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
                    if needs_narrow_normalization(value_type) {
                        self.emit(Operation::Binary(shift), TEMP, Value(*value), SECOND);
                        self.normalize(destination, TEMP, value_type);
                    } else {
                        self.emit(Operation::Binary(shift), destination, Value(*value), SECOND);
                    }
                    return Ok(());
                }
                (shift, value, count)
            }
            Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ObserveStorageLocation { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::AtomicAccess { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishScalarArray { .. }
            | Kind::EstablishRecord { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::EstablishCase { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::ElementViewFixedArray { .. }
            | Kind::BorrowAt { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::EstablishReference { .. }
            | Kind::ReleaseReference { .. }
            | Kind::EstablishPrimitiveLocal { .. }
            | Kind::PrimitiveLocalStore { .. }
            | Kind::PrimitiveScalarRead { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::StructuralCaseMembership { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::StoreStructuralField { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::WriteOnlyPrimitiveStore { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::StructuralScalarFieldStore { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::ByteSequenceSubslice { .. }
            | Kind::ByteSequenceWrite { .. }
            | Kind::ByteSequenceRead { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ByteSequencePredicate { .. }
            | Kind::ByteSequenceEqual { .. }
            | Kind::EstablishElementView { .. }
            | Kind::ElementViewWrite { .. }
            | Kind::ElementViewSubslice { .. }
            | Kind::ElementViewRead { .. }
            | Kind::ElementViewLength { .. }
            | Kind::Call(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_) => {
                return Err(format!(
                    "unsupported linux_riscv64 scalar operation {kind:?}"
                ));
            }
        };
        if needs_narrow_normalization(value_type) {
            self.emit(
                Operation::Binary(operator),
                TEMP,
                Value(*left),
                Value(*right),
            );
            self.normalize(destination, TEMP, value_type);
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
        value_type: ClosedScalarType,
        operator: SaturatingOp,
        left: Register,
        right: Register,
    ) -> Result<(), String> {
        let ClosedScalarType::Integer(integer) = value_type else {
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
                    self.normalize(THIRD, TEMP, value_type);
                    self.simple(Operation::Label(done));
                    self.copy(destination, THIRD);
                } else if needs_narrow_normalization(value_type) {
                    self.emit(Operation::Binary(Alu::Divu), TEMP, left, right);
                    self.normalize(destination, TEMP, value_type);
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
                    self.normalize(THIRD, TEMP, value_type);
                    self.simple(Operation::Label(done));
                    self.copy(destination, THIRD);
                } else if needs_narrow_normalization(value_type) {
                    self.emit(Operation::Binary(Alu::Remu), TEMP, left, right);
                    self.normalize(destination, TEMP, value_type);
                } else {
                    self.emit(Operation::Binary(Alu::Remu), destination, left, right);
                }
            }
        }
        Ok(())
    }

    fn clamp_narrow(
        &mut self,
        value: Register,
        is_signed: bool,
        minimum_value: i64,
        maximum_value: i64,
    ) {
        if is_signed {
            let check_max = self.label();
            let done = self.label();
            self.constant(SECOND, minimum_value);
            self.emit(
                Operation::Branch(Condition::GreaterEqual, check_max),
                NONE,
                value,
                SECOND,
            );
            self.copy(value, SECOND);
            self.simple(Operation::Jump(done));
            self.simple(Operation::Label(check_max));
            self.constant(SECOND, maximum_value);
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
            self.constant(SECOND, maximum_value);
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

    fn trap_if_out_of_narrow(&mut self, value: Register, bits: u8, is_signed: bool) {
        let ok = self.label();
        if is_signed {
            let shift = 64 - bits;
            self.unary(Operation::ShiftLeft(shift), SECOND, value);
            self.unary(Operation::ShiftRight(shift, true), SECOND, SECOND);
            self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, value);
        } else {
            self.unary(Operation::ShiftRight(bits, false), SECOND, value);
            self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, NONE);
        }
        self.simple(Operation::Trap);
        self.simple(Operation::Label(ok));
    }

    fn trapping_binary(
        &mut self,
        destination: Register,
        form: TrappingForm,
        left: Register,
        right: Register,
    ) -> Result<(), String> {
        let (is_signed, bits, min_val, _max_val) = carrier_bounds(form.carrier);
        match form.operation {
            TrappingOperation::Add => {
                self.emit(Operation::Binary(Alu::Add), TEMP, left, right);
                if bits < 64 {
                    self.trap_if_out_of_narrow(TEMP, bits, is_signed);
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
                    self.trap_if_out_of_narrow(TEMP, bits, is_signed);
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
                    self.trap_if_out_of_narrow(TEMP, bits, is_signed);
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
                let alu_op = match (form.operation, is_signed) {
                    (TrappingOperation::Divide, true) => Alu::Div,
                    (TrappingOperation::Divide, false) => Alu::Divu,
                    (TrappingOperation::Remainder, true) => Alu::Rem,
                    (TrappingOperation::Remainder, false) => Alu::Remu,
                    _ => unreachable!(),
                };
                self.emit(Operation::Binary(alu_op), destination, left, right);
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
                let alu_op =
                    shift_alu_op(form.operation == TrappingOperation::ShiftLeft, is_signed);
                if bits < 64 {
                    self.emit(Operation::Binary(alu_op), TEMP, left, right);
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
                    self.emit(Operation::Binary(alu_op), destination, left, right);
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
        let (dst_signed, dst_bits, _, _) = carrier_bounds(form.carrier);
        let (check_signed_narrow, check_non_neg, check_unsigned_max) =
            trapping_convert_checks(source, form.carrier);
        if check_signed_narrow {
            self.trap_if_out_of_narrow(operand, dst_bits, true);
        }
        // When `check_unsigned_max` is active, `(operand >>u shift) == 0` already rejects negatives.
        if check_non_neg && !check_unsigned_max {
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
            if dst_signed && dst_bits == 64 {
                self.emit(
                    Operation::Branch(Condition::GreaterEqual, ok),
                    NONE,
                    operand,
                    NONE,
                );
            } else {
                let shift = if dst_signed { dst_bits - 1 } else { dst_bits };
                self.unary(Operation::ShiftRight(shift, false), SECOND, operand);
                self.emit(Operation::Branch(Condition::Equal, ok), NONE, SECOND, NONE);
            }
            self.simple(Operation::Trap);
            self.simple(Operation::Label(ok));
        }
        self.copy(destination, operand);
        Ok(())
    }

    fn bit_op(
        &mut self,
        destination: Register,
        value_type: ClosedScalarType,
        operation: ScalarBitOperation,
        operand: Register,
    ) -> Result<(), String> {
        let ClosedScalarType::Integer(integer) = value_type else {
            return Err("RISC-V BitOp requires integer carrier".into());
        };
        let bits = integer.bits();
        if bits == 0 || bits > 64 {
            return Err("RISC-V BitOp width out of range".into());
        }
        match operation {
            ScalarBitOperation::LeadingZeros => {
                // O(log W) binary search: move MSB to bit 63, fast-path zero, then bisect.
                let done = self.label();
                if bits < 64 {
                    self.unary(Operation::ShiftLeft((64 - bits) as u8), TEMP, operand);
                } else {
                    self.copy(TEMP, operand);
                }
                self.constant(SECOND, i64::from(bits));
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.constant(SECOND, 0);
                for (width, check_shift) in [(32u16, 32u8), (16, 48), (8, 56), (4, 60), (2, 62)] {
                    if bits > width {
                        let skip = self.label();
                        self.unary(Operation::ShiftRight(check_shift, false), THIRD, TEMP);
                        self.emit(
                            Operation::Branch(Condition::NotEqual, skip),
                            NONE,
                            THIRD,
                            NONE,
                        );
                        self.unary(Operation::AddImmediate(i64::from(width)), SECOND, SECOND);
                        self.unary(Operation::ShiftLeft(width as u8), TEMP, TEMP);
                        self.simple(Operation::Label(skip));
                    }
                }
                if bits > 1 {
                    self.emit(Operation::Branch(Condition::Less, done), NONE, TEMP, NONE);
                    self.unary(Operation::AddImmediate(1), SECOND, SECOND);
                }
                self.simple(Operation::Label(done));
                self.copy(destination, SECOND);
            }
            ScalarBitOperation::TrailingZeros => {
                // O(log W) binary search: mask to `bits`, fast-path zero, then bisect.
                let done = self.label();
                if bits < 64 {
                    let shift = (64 - bits) as u8;
                    self.unary(Operation::ShiftLeft(shift), TEMP, operand);
                    self.unary(Operation::ShiftRight(shift, false), TEMP, TEMP);
                } else {
                    self.copy(TEMP, operand);
                }
                self.constant(SECOND, i64::from(bits));
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.constant(SECOND, 0);
                for (width, check_shift) in [(32u16, 32u8), (16, 48), (8, 56), (4, 60), (2, 62)] {
                    if bits > width {
                        let skip = self.label();
                        self.unary(Operation::ShiftLeft(check_shift), THIRD, TEMP);
                        self.emit(
                            Operation::Branch(Condition::NotEqual, skip),
                            NONE,
                            THIRD,
                            NONE,
                        );
                        self.unary(Operation::AddImmediate(i64::from(width)), SECOND, SECOND);
                        self.unary(Operation::ShiftRight(width as u8, false), TEMP, TEMP);
                        self.simple(Operation::Label(skip));
                    }
                }
                if bits > 1 {
                    self.unary(Operation::AndImmediate(1), THIRD, TEMP);
                    self.emit(
                        Operation::Branch(Condition::NotEqual, done),
                        NONE,
                        THIRD,
                        NONE,
                    );
                    self.unary(Operation::AddImmediate(1), SECOND, SECOND);
                }
                self.simple(Operation::Label(done));
                self.copy(destination, SECOND);
            }
            ScalarBitOperation::CountOnes => {
                let loop_head = self.label();
                let done = self.label();
                if bits < 64 {
                    let shift = (64 - bits) as u8;
                    self.unary(Operation::ShiftLeft(shift), TEMP, operand);
                    self.unary(Operation::ShiftRight(shift, false), TEMP, TEMP);
                } else {
                    self.copy(TEMP, operand);
                }
                self.emit(Operation::Constant(0), SECOND, NONE, NONE);
                self.simple(Operation::Label(loop_head));
                self.emit(Operation::Branch(Condition::Equal, done), NONE, TEMP, NONE);
                self.unary(Operation::AddImmediate(-1), THIRD, TEMP);
                self.emit(Operation::Binary(Alu::And), TEMP, TEMP, THIRD);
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
                self.normalize(destination, SECOND, value_type);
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

    fn eval_selected(code: &[Selected], input_val: i64) -> Result<i64, &'static str> {
        let src_v = ValueId::new(1).unwrap();
        let dst_v = ValueId::new(2).unwrap();
        let mut regs = [0i64; 32];
        let mut v_dst = 0i64;
        let read = |register: Register, regs: &[i64; 32], dst_val: i64| -> i64 {
            match register {
                Fixed(0) => 0,
                Fixed(reg_num) => regs[reg_num as usize],
                Value(value_id) if value_id == src_v => input_val,
                Value(value_id) if value_id == dst_v => dst_val,
                FixedFloat(_) | Register::FixedVector(_) | Value(_) | Parameter(_) => {
                    panic!("unexpected read {register:?}")
                }
            }
        };
        let mut pc = 0usize;
        while pc < code.len() {
            let instruction = code[pc];
            let mut next_pc = pc + 1;
            let write = |register: Register, value: i64, regs: &mut [i64; 32], v_dst: &mut i64| {
                match register {
                    Fixed(0) => {}
                    Fixed(reg_num) => regs[reg_num as usize] = value,
                    Value(value_id) if value_id == dst_v => *v_dst = value,
                    FixedFloat(_) | Register::FixedVector(_) | Value(_) | Parameter(_) => {
                        panic!("unexpected write {register:?}")
                    }
                }
            };
            match instruction.operation {
                Operation::Label(_) => {}
                Operation::Trap => return Err("trap"),
                Operation::Constant(constant) => {
                    write(instruction.destination, constant, &mut regs, &mut v_dst)
                }
                Operation::AddImmediate(imm) => {
                    let value = read(instruction.left, &regs, v_dst).wrapping_add(imm);
                    write(instruction.destination, value, &mut regs, &mut v_dst);
                }
                Operation::AndImmediate(imm) => {
                    let value = read(instruction.left, &regs, v_dst) & i64::from(imm);
                    write(instruction.destination, value, &mut regs, &mut v_dst);
                }
                Operation::ShiftLeft(sh) => {
                    let value = ((read(instruction.left, &regs, v_dst) as u64) << sh) as i64;
                    write(instruction.destination, value, &mut regs, &mut v_dst);
                }
                Operation::ShiftRight(sh, signed) => {
                    let left = read(instruction.left, &regs, v_dst);
                    let value = if signed {
                        left >> sh
                    } else {
                        ((left as u64) >> sh) as i64
                    };
                    write(instruction.destination, value, &mut regs, &mut v_dst);
                }
                Operation::Branch(cond, label) => {
                    let left = read(instruction.left, &regs, v_dst);
                    let right = read(instruction.right, &regs, v_dst);
                    let take = match cond {
                        Condition::Equal => left == right,
                        Condition::NotEqual => left != right,
                        Condition::Less => left < right,
                        Condition::GreaterEqual => left >= right,
                        Condition::LessUnsigned => (left as u64) < (right as u64),
                        Condition::GreaterEqualUnsigned => (left as u64) >= (right as u64),
                    };
                    if take {
                        next_pc = code
                            .iter()
                            .position(|instruction| {
                                instruction.operation == Operation::Label(label)
                            })
                            .expect("branch target");
                    }
                }
                other @ Operation::Enter
                | other @ Operation::Leave
                | other @ Operation::Return
                | other @ Operation::XorImmediate(_)
                | other @ Operation::Binary(_)
                | other @ Operation::Load(..)
                | other @ Operation::Store(..)
                | other @ Operation::FloatLoad(..)
                | other @ Operation::FloatStore(..)
                | other @ Operation::FloatBinary(..)
                | other @ Operation::FloatSqrt(..)
                | other @ Operation::FloatFma(..)
                | other @ Operation::FloatCompare(..)
                | other @ Operation::FloatClassify(_)
                | other @ Operation::FloatConvert(..)
                | other @ Operation::FloatMove(_)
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
                | other @ Operation::Jump(_)
                | other @ Operation::Call(_)
                | other @ Operation::Ecall => panic!("unexpected op {other:?}"),
            }
            pc = next_pc;
        }
        Ok(v_dst)
    }

    #[test]
    fn shift_range_traps_and_log_bit_counts_match_rust_semantics() {
        use semantic_vocabulary::ClosedIntegerType;
        let machine = MachineId::new(1).unwrap();
        let source = Value(ValueId::new(1).unwrap());
        let destination = Value(ValueId::new(2).unwrap());

        fn make_selector<'a>(machine: MachineId, data: &'a mut Vec<Vec<u8>>) -> Selector<'a> {
            Selector {
                machine,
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

        // 1. Trapping conversions: i32->u8, u64->i64, i32->i16, u16->i16.
        for (src_c, dst_c, samples) in [
            (
                SaturatingCarrier::I32,
                SaturatingCarrier::U8,
                vec![
                    (-1i64, false),
                    (0, true),
                    (255, true),
                    (256, false),
                    (i32::MIN as i64, false),
                ],
            ),
            (
                SaturatingCarrier::U64,
                SaturatingCarrier::I64,
                vec![(0, true), (i64::MAX, true), (i64::MIN, false), (-1, false)],
            ),
            (
                SaturatingCarrier::I32,
                SaturatingCarrier::I16,
                vec![
                    (-32769, false),
                    (-32768, true),
                    (0, true),
                    (32767, true),
                    (32768, false),
                ],
            ),
            (
                SaturatingCarrier::U16,
                SaturatingCarrier::I16,
                vec![(0, true), (32767, true), (32768, false), (65535, false)],
            ),
        ] {
            let mut data = Vec::new();
            let mut sel = make_selector(machine, &mut data);
            let form = TrappingForm {
                carrier: dst_c,
                operation: TrappingOperation::Convert {
                    source: if carrier_bounds(src_c).0 {
                        IntegerSign::Signed
                    } else {
                        IntegerSign::Unsigned
                    },
                },
            };
            sel.trapping_convert(destination, form, src_c, source)
                .unwrap();
            assert!(
                sel.code
                    .iter()
                    .filter(|inst| matches!(inst.operation, Operation::Trap))
                    .count()
                    <= 1
            );
            for (input, should_pass) in samples {
                let eval_result = eval_selected(&sel.code, input);
                assert_eq!(
                    eval_result.is_ok(),
                    should_pass,
                    "{src_c:?}->{dst_c:?} on {input}"
                );
                if should_pass {
                    assert_eq!(eval_result.unwrap(), input);
                }
            }
        }

        // 2. O(log W) LeadingZeros & TrailingZeros across widths 1, 8, 16, 32, 64.
        for bits in [1u16, 8, 16, 32, 64] {
            let ty = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
            );
            let mask: u64 = if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            let mut samples = vec![0u64, 1, mask, 1u64 << (bits - 1)];
            if bits >= 8 {
                samples.extend([0x10, 0x80, 0x55]);
            }
            if bits >= 32 {
                samples.extend([0x0001_0000, 0x8000_0000]);
            }
            if bits == 64 {
                samples.extend([1u64 << 32, 1u64 << 62, 0x0000_0001_0000_0000]);
            }
            let mut data = Vec::new();
            let mut clz_sel = make_selector(machine, &mut data);
            clz_sel
                .bit_op(destination, ty, ScalarBitOperation::LeadingZeros, source)
                .unwrap();
            assert!(
                !clz_sel
                    .code
                    .iter()
                    .any(|inst| matches!(inst.operation, Operation::Jump(_)))
            );
            let mut data2 = Vec::new();
            let mut ctz_sel = make_selector(machine, &mut data2);
            ctz_sel
                .bit_op(destination, ty, ScalarBitOperation::TrailingZeros, source)
                .unwrap();
            assert!(
                !ctz_sel
                    .code
                    .iter()
                    .any(|inst| matches!(inst.operation, Operation::Jump(_)))
            );
            for raw in samples {
                let masked = raw & mask;
                let expected_clz = if masked == 0 {
                    i64::from(bits)
                } else {
                    i64::from((masked << (64 - bits)).leading_zeros())
                };
                let expected_ctz = if masked == 0 {
                    i64::from(bits)
                } else {
                    i64::from(masked.trailing_zeros())
                };
                assert_eq!(
                    eval_selected(&clz_sel.code, masked as i64).unwrap(),
                    expected_clz,
                    "clz{bits}({masked:#x})"
                );
                assert_eq!(
                    eval_selected(&ctz_sel.code, masked as i64).unwrap(),
                    expected_ctz,
                    "ctz{bits}({masked:#x})"
                );
            }
        }
    }
}
