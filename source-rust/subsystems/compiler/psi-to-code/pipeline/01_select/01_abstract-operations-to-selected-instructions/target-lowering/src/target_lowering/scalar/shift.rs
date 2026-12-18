// Lower integer shift operations into target expressions, folding constant wrapping shifts only when scalar cleanup is enabled.

use super::{KnownInteger, KnownScalar};
use crate::target_lowering::control_flow::observations::ScalarValues;
use crate::target_lowering::{IntegerOperandMismatchKind, LoweringError};
use abstract_operations::{IntegerShiftDirection, IntegerShiftPolicy};
use semantic_vocabulary::{IntegerType, ValueId};
use target_operations::TargetIntegerExpression;

pub(in crate::target_lowering::scalar) fn lower_shift(
    values: &ScalarValues<'_>,
    result: ValueId,
    value_type: IntegerType,
    count_type: IntegerType,
    value_id: ValueId,
    count_id: ValueId,
    policy: IntegerShiftPolicy,
    direction: IntegerShiftDirection,
    psi_operation: semantic_vocabulary::OperationId,
    allow_scalar_cleanup: bool,
) -> Result<KnownInteger, LoweringError> {
    let mismatch = || LoweringError::IntegerOperandTypeMismatch {
        operation: IntegerOperandMismatchKind::Shift(policy),
        value: result,
    };
    let operand = |operand_id, expected_type| match values.get(&operand_id) {
        Some(KnownScalar::Integer { scalar_type, value }) if scalar_type == expected_type => {
            Ok(value)
        }
        Some(_) => Err(mismatch()),
        None => Err(LoweringError::UnknownValue(operand_id)),
    };
    let value = operand(value_id, value_type)?;
    let count = operand(count_id, count_type)?;
    match (policy, value, count) {
        (
            IntegerShiftPolicy::Wrapping,
            KnownInteger::Immediate(value),
            KnownInteger::Immediate(count),
        ) if allow_scalar_cleanup => policy
            .evaluate(direction, value_type, value, count_type, count)
            .map(KnownInteger::Immediate)
            .ok_or_else(mismatch),
        // Exact shifts carry a proof obligation even when both operands are constants.
        (_, value, count) => Ok(KnownInteger::Runtime(TargetIntegerExpression::Shift {
            psi_operation,
            policy,
            direction,
            count_type,
            value: Box::new(value.into_expression(value_id)),
            count: Box::new(count.into_expression(count_id)),
        })),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerValue};

    #[test]
    fn signed_wrapping_shift_counts_use_the_value_width() {
        let unsigned_24 = IntegerType::new(IntegerSign::Unsigned, 24).unwrap();
        let signed_64 = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let signed_byte = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let minimum = i128::from(i64::MIN);
        let shift_one = |count_type, count| {
            IntegerShiftPolicy::Wrapping.evaluate(
                IntegerShiftDirection::Left,
                unsigned_24,
                IntegerValue::Unsigned(1),
                count_type,
                IntegerValue::Signed(count),
            )
        };
        assert_eq!(
            shift_one(signed_64, minimum),
            Some(IntegerValue::Unsigned(65536))
        );
        assert_eq!(shift_one(signed_64, -24), Some(IntegerValue::Unsigned(1)));
        assert_eq!(shift_one(signed_byte, minimum), None);

        for count in [2, -6] {
            assert_eq!(
                IntegerShiftPolicy::Wrapping.evaluate(
                    IntegerShiftDirection::Right,
                    signed_byte,
                    IntegerValue::Signed(-16),
                    signed_64,
                    IntegerValue::Signed(count),
                ),
                Some(IntegerValue::Signed(-4)),
            );
        }
    }
}
