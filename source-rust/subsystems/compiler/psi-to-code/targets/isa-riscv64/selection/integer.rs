use super::*;
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedScalarComparison as Comparison,
    LegalizedValueDefinition,
};
use semantic_vocabulary::IntegerValue;

fn signed(ty: ClosedScalarType) -> bool {
    matches!(ty,ClosedScalarType::Integer(integer) if integer.sign()==IntegerSign::Signed)
}

impl Selector {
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
        let arithmetic = |operator| match operator {
            Operator::Add => Alu::Add,
            Operator::Subtract => Alu::Sub,
            Operator::Multiply => Alu::Mul,
            Operator::Divide if signed(ty) => Alu::Div,
            Operator::Divide => Alu::Divu,
            Operator::Remainder if signed(ty) => Alu::Rem,
            Operator::Remainder => Alu::Remu,
        };
        let (operator, left, right) = match kind {
            Kind::Constant(value) => {
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value),
                    IntegerValue::Unsigned(value) => u64::try_from(value).map(|value| value as i64),
                }
                .map_err(|_| "linux_riscv64 constant exceeds XLEN")?;
                self.constant(destination, bits);
                return Ok(());
            }
            Kind::BooleanNot { operand } => {
                self.unary(Operation::XorImmediate(1), destination, Value(*operand));
                return Ok(());
            }
            Kind::BitwiseNot { operand } => {
                self.unary(Operation::XorImmediate(-1), TEMP, Value(*operand));
                self.normalize(destination, TEMP, ty);
                return Ok(());
            }
            Kind::IntegerWiden { operand, .. }
            | Kind::IntegerExactCast { operand, .. }
            | Kind::ScalarRepresentationView { operand, .. } => {
                self.normalize(destination, Value(*operand), ty);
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
            Kind::ExactBinary {
                operator,
                left,
                right,
                ..
            } => (arithmetic(*operator), left, right),
            Kind::WrappingAdd { left, right } => (Alu::Add, left, right),
            Kind::WrappingSubtract { left, right } => (Alu::Sub, left, right),
            Kind::WrappingMultiply { left, right } => (Alu::Mul, left, right),
            Kind::WrappingDivide { left, right, .. } => (arithmetic(Operator::Divide), left, right),
            Kind::WrappingRemainder { left, right, .. } => {
                (arithmetic(Operator::Remainder), left, right)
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
                let shift = if matches!(
                    kind,
                    Kind::ExactShiftLeft { .. } | Kind::WrappingShiftLeft { .. }
                ) {
                    Alu::Sll
                } else if signed(ty) {
                    Alu::Sra
                } else {
                    Alu::Srl
                };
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
                    self.emit(Operation::Binary(shift), TEMP, Value(*value), SECOND);
                    self.normalize(destination, TEMP, ty);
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
        self.emit(
            Operation::Binary(operator),
            TEMP,
            Value(*left),
            Value(*right),
        );
        self.normalize(destination, TEMP, ty);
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
        let (reject, first, second) = match predicate {
            Comparison::Equal => (Condition::NotEqual, left, right),
            Comparison::LessThan if both_signed => (Condition::GreaterEqual, left, right),
            Comparison::LessThan => (Condition::GreaterEqualUnsigned, left, right),
            Comparison::LessOrEqual if both_signed => (Condition::Less, right, left),
            Comparison::LessOrEqual => (Condition::LessUnsigned, right, left),
        };
        self.constant(TEMP, 0);
        self.emit(Operation::Branch(reject, done), NONE, first, second);
        self.constant(TEMP, 1);
        self.simple(Operation::Label(done));
        self.copy(destination, TEMP);
    }
}
