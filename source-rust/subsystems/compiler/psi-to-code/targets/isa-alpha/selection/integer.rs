use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedScalarComparison as Comparison,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign};

use super::{
    AUXILIARY, Instruction, IntegerType, RIGHT_SCRATCH, SCRATCH, Selector, Value, ValueId,
};

pub(super) fn width(integer: IntegerType) -> Result<u16, String> {
    integer
        .bits()
        .filter(|bits| (1..=64).contains(bits))
        .ok_or_else(|| format!("Alpha requires a fixed 1..64 bit integer, got {integer:?}"))
}

impl Selector {
    pub(super) fn compare(
        &mut self,
        predicate: Comparison,
        types: [ClosedScalarType; 2],
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let equal = predicate == Comparison::Equal;
        let invert = predicate == Comparison::LessOrEqual;
        let done = self.label();
        let (mut left_register, mut right_register) = (Value(left), Value(right));

        if let [
            ClosedScalarType::Integer(left_type),
            ClosedScalarType::Integer(right_type),
        ] = types
        {
            let left_signed = left_type.as_checking().sign() == IntegerSign::Signed;
            let right_signed = right_type.as_checking().sign() == IntegerSign::Signed;
            if left_signed != right_signed {
                // A negative signed operand orders before every unsigned value.
                // Otherwise compare the original bits as unsigned.
                let negative = if left_signed {
                    left_register
                } else {
                    right_register
                };
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Imm(AUXILIARY, u64::from(!equal && left_signed)),
                    Instruction::JumpLess(negative, SCRATCH, done),
                ]);
            }
            if !(equal || left_signed && right_signed) {
                // Toggling the high bit maps unsigned order to Alpha's signed JLT.
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1 << 63),
                    Instruction::Imm(RIGHT_SCRATCH, 1 << 63),
                    Instruction::Add(SCRATCH, left_register),
                    Instruction::Add(RIGHT_SCRATCH, right_register),
                ]);
                (left_register, right_register) = (SCRATCH, RIGHT_SCRATCH);
            }
        }

        // a <= b is !(b < a). Keep the boolean in scratch until both sources
        // have been read because the allocator may reuse one of their homes.
        self.code
            .push(Instruction::Imm(AUXILIARY, u64::from(!invert)));
        self.code.push(if equal {
            Instruction::JumpEqual(left_register, right_register, done)
        } else if invert {
            Instruction::JumpLess(right_register, left_register, done)
        } else {
            Instruction::JumpLess(left_register, right_register, done)
        });
        self.code.extend([
            Instruction::Imm(AUXILIARY, u64::from(invert)),
            Instruction::Label(done),
            Instruction::Mov(Value(result), AUXILIARY),
        ]);
        Ok(())
    }

    pub(super) fn arithmetic(
        &mut self,
        operator: Operator,
        wrapping: bool,
        integer: IntegerType,
        result: ValueId,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let bits = width(integer)?;
        let signed = integer.sign() == IntegerSign::Signed;
        self.code.push(Instruction::Mov(SCRATCH, Value(left)));
        let instruction = match operator {
            Operator::Add => Instruction::Add(SCRATCH, Value(right)),
            Operator::Subtract => Instruction::Sub(SCRATCH, Value(right)),
            Operator::Multiply => Instruction::Mul(SCRATCH, Value(right)),
            Operator::Divide => Instruction::Div(SCRATCH, Value(right)),
            Operator::Remainder => Instruction::Mod(SCRATCH, Value(right)),
        };
        if bits == 64 && matches!(operator, Operator::Divide | Operator::Remainder) {
            if !signed {
                return Err("Alpha does not support unsigned 64-bit division".into());
            }
            // Alpha traps on MIN / -1 and MIN % -1. Omega wrapping division
            // negates modulo 2^64, and even an exact remainder is zero.
            let minus_one = self.label();
            let done = self.label();
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::JumpEqual(Value(right), AUXILIARY, minus_one),
                instruction,
                Instruction::Jump(done),
                Instruction::Label(minus_one),
                if operator == Operator::Divide {
                    Instruction::Mul(SCRATCH, AUXILIARY)
                } else {
                    Instruction::Imm(SCRATCH, 0)
                },
                Instruction::Label(done),
            ]);
        } else {
            self.code.push(instruction);
        }
        if bits < 64 && wrapping {
            self.wrap(bits, signed);
        }
        self.code.push(Instruction::Mov(Value(result), SCRATCH));
        Ok(())
    }

    fn wrap(&mut self, bits: u16, signed: bool) {
        // MOD leaves a dividend-signed remainder. First lift it into [0,2^n),
        // then sign extend from bit n-1 if the destination is signed.
        let nonnegative = self.label();
        let modulus = 1u64 << bits;
        self.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, modulus),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, u64::MAX),
            Instruction::JumpLess(AUXILIARY, SCRATCH, nonnegative),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(nonnegative),
        ]);
        if signed {
            let done = self.label();
            self.code.extend([
                Instruction::Imm(AUXILIARY, modulus / 2),
                Instruction::JumpLess(SCRATCH, AUXILIARY, done),
                Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
                Instruction::Label(done),
            ]);
        }
    }
}
