// Lowers binary integer arithmetic and bitwise operations, checking operand
// type compatibility and folding non-proof-bearing immediates when scalar
// cleanup is enabled.

use super::{KnownInteger, KnownScalar};
use crate::target_lowering::control_flow::observations::ScalarValues;
use crate::target_lowering::{IntegerOperandMismatchKind, LoweringError};
use abstract_operations::{IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy};
use semantic_vocabulary::{IntegerType, IntegerValue, ValueId};
use target_operations::TargetIntegerExpression;

#[derive(Clone, Copy)]
pub(crate) enum IntegerBinaryKind {
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Arithmetic(IntegerArithmetic),
}

pub(crate) fn lower_integer_binary(
    values: &ScalarValues<'_>,
    result: ValueId,
    scalar_type: IntegerType,
    left_id: ValueId,
    right_id: ValueId,
    kind: IntegerBinaryKind,
    psi_operation: semantic_vocabulary::OperationId,
    allow_scalar_cleanup: bool,
) -> Result<KnownInteger, LoweringError> {
    let operand = |operand_id| match values.get(&operand_id) {
        Some(KnownScalar::Integer {
            scalar_type: operand_type,
            value,
        }) => Ok((operand_type, value)),
        Some(_) => Err(kind.mismatch(result)),
        None => Err(LoweringError::UnknownValue(operand_id)),
    };
    let (left_type, left) = operand(left_id)?;
    let (right_type, right) = operand(right_id)?;
    if !kind.operands_match(scalar_type, left_type, right_type) {
        return Err(kind.mismatch(result));
    }
    match (left, right) {
        // Proof-bearing operations must retain their obligation even for constants.
        (KnownInteger::Immediate(left), KnownInteger::Immediate(right))
            if allow_scalar_cleanup && !kind.is_proof_bearing() =>
        {
            kind.fold(scalar_type, left, right)
                .map(KnownInteger::Immediate)
                .ok_or_else(|| kind.mismatch(result))
        }
        (left, right) => Ok(KnownInteger::Runtime(kind.expression(
            psi_operation,
            left.into_expression(left_id),
            right.into_expression(right_id),
        ))),
    }
}

impl IntegerBinaryKind {
    fn operands_match(self, result: IntegerType, left: IntegerType, right: IntegerType) -> bool {
        use IntegerArithmeticOperator::{Add, Subtract};
        use IntegerOverflowPolicy::Exact;

        match self {
            Self::Arithmetic(arithmetic) if arithmetic.is(Exact, Add) => {
                result.admits_exact_add_operands(left, right)
            }
            Self::Arithmetic(arithmetic) if arithmetic.is(Exact, Subtract) => {
                result.admits_exact_subtract_operands(left, right)
            }
            Self::BitwiseAnd | Self::BitwiseOr | Self::BitwiseXor | Self::Arithmetic(_) => {
                left == result && right == result
            }
        }
    }

    fn mismatch(self, result: ValueId) -> LoweringError {
        let operation = match self {
            Self::BitwiseAnd | Self::BitwiseOr | Self::BitwiseXor => {
                IntegerOperandMismatchKind::Bitwise
            }
            Self::Arithmetic(arithmetic) => IntegerOperandMismatchKind::Arithmetic(arithmetic),
        };
        LoweringError::IntegerOperandTypeMismatch {
            operation,
            value: result,
        }
    }

    fn fold(
        self,
        scalar_type: IntegerType,
        left: IntegerValue,
        right: IntegerValue,
    ) -> Option<IntegerValue> {
        match self {
            Self::BitwiseAnd => scalar_type.bitwise_and(left, right),
            Self::BitwiseOr => scalar_type.bitwise_or(left, right),
            Self::BitwiseXor => scalar_type.bitwise_xor(left, right),
            Self::Arithmetic(arithmetic) => arithmetic.evaluate(scalar_type, left, right),
        }
    }

    fn expression(
        self,
        psi_operation: semantic_vocabulary::OperationId,
        left: TargetIntegerExpression,
        right: TargetIntegerExpression,
    ) -> TargetIntegerExpression {
        let left = Box::new(left);
        let right = Box::new(right);
        match self {
            Self::BitwiseAnd => TargetIntegerExpression::BitwiseAnd {
                psi_operation,
                left,
                right,
            },
            Self::BitwiseOr => TargetIntegerExpression::BitwiseOr {
                psi_operation,
                left,
                right,
            },
            Self::BitwiseXor => TargetIntegerExpression::BitwiseXor {
                psi_operation,
                left,
                right,
            },
            Self::Arithmetic(arithmetic) => TargetIntegerExpression::Arithmetic {
                psi_operation,
                arithmetic,
                left,
                right,
            },
        }
    }

    fn is_proof_bearing(self) -> bool {
        match self {
            Self::BitwiseAnd | Self::BitwiseOr | Self::BitwiseXor => false,
            Self::Arithmetic(arithmetic) => arithmetic.obligation().is_some(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use IntegerArithmeticOperator::{Add, Multiply, Subtract};
    use IntegerOverflowPolicy::{Saturating, Wrapping};
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

    #[test]
    fn exact_arithmetic_requires_explicit_widening() {
        let byte = IntegerType::new(Unsigned, 8).unwrap();
        let signed_byte = IntegerType::new(Signed, 8).unwrap();
        let wide = IntegerType::new(Signed, 16).unwrap();
        let count = IntegerType::new(Unsigned, 64).unwrap();
        let address = IntegerType::address(64).unwrap();
        let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
        for operator in [Add, Subtract] {
            let arithmetic =
                IntegerArithmetic::new(IntegerOverflowPolicy::Exact, operator, Some(obligation))
                    .unwrap();
            let kind = IntegerBinaryKind::Arithmetic(arithmetic);
            assert!(kind.is_proof_bearing());
            assert!(kind.operands_match(byte, byte, byte));
            assert!(kind.operands_match(wide, wide, wide));
            assert!(!kind.operands_match(wide, byte, byte));
            assert!(!kind.operands_match(wide, wide, byte));
            assert!(!kind.operands_match(wide, byte, wide));
            assert!(!kind.operands_match(byte, byte, signed_byte));
            assert!(kind.operands_match(address, address, count));
            assert_eq!(
                kind.operands_match(address, count, address),
                operator == Add
            );
            assert_eq!(
                kind.operands_match(count, address, address),
                operator == Subtract
            );
        }
        let value = IntegerValue::Unsigned(250);
        assert_eq!(byte.widen_value_to(byte, value), None);
        assert_eq!(byte.widen_value_to(signed_byte, value), None);
        assert_eq!(
            byte.widen_value_to(wide, value),
            Some(IntegerValue::Signed(250))
        );
        assert_eq!(byte.widen_value_to(count, value), Some(value));
        assert!(!signed_byte.can_widen_to(count));
    }

    #[test]
    fn arithmetic_overflow_policies() {
        let minimum = i128::from(i64::MIN);
        let maximum = i128::from(i64::MAX);
        let unsigned_maximum = i128::from(u64::MAX);
        for (operator, sign, width, left, right, wrapped, saturated) in [
            (Add, Unsigned, 8, 250, 10, 4, 255),
            (Subtract, Unsigned, 8, 0, 1, 255, 0),
            (Multiply, Unsigned, 13, 4096, 2, 0, 8191),
            (Add, Signed, 8, 127, 1, -128, 127),
            (Subtract, Signed, 8, -128, 1, 127, -128),
            (Multiply, Signed, 13, -2049, 2, 4094, -4096),
            (Multiply, Signed, 64, minimum, -1, minimum, maximum),
            (
                Multiply,
                Unsigned,
                64,
                unsigned_maximum,
                unsigned_maximum,
                1,
                unsigned_maximum,
            ),
            (Add, Unsigned, 64, unsigned_maximum, 1, 0, unsigned_maximum),
            (Subtract, Unsigned, 64, 0, 1, unsigned_maximum, 0),
            (Multiply, Signed, 8, -5, 3, -15, -15),
            (Multiply, Signed, 1, -1, -1, -1, 0),
        ] {
            let scalar_type = IntegerType::new(sign, width).unwrap();
            let value = |number| IntegerValue::for_sign(sign, number).unwrap();
            for (policy, expected) in [(Wrapping, wrapped), (Saturating, saturated)] {
                let arithmetic = IntegerArithmetic::new(policy, operator, None).unwrap();
                let kind = IntegerBinaryKind::Arithmetic(arithmetic);
                assert!(!kind.is_proof_bearing());
                assert_eq!(
                    kind.fold(scalar_type, value(left), value(right)),
                    Some(value(expected)),
                    "{scalar_type:?} {left} {policy:?} {operator:?} {right}",
                );
            }
        }
    }
}
