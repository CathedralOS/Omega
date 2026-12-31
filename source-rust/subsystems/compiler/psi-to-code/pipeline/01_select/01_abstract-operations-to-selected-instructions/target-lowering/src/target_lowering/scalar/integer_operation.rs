// Dispatches integer constants, arithmetic, bitwise ops, bit-counting/swap
// intrinsics, widens, exact casts, and shifts into `KnownScalar` entries.

use super::{IntegerBinaryKind, KnownInteger, KnownScalar, lower_integer_binary, lower_shift};
use crate::target_lowering::control_flow::observations::ScalarValues;
use crate::target_lowering::scalar::expressions::insert_value;
use crate::target_lowering::{IntegerOperandMismatchKind, LoweringError};
use abstract_operations::AbstractOperation;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarBitOperation};
use target_operations::TargetIntegerExpression;

fn fold_bit_op(
    operation: ScalarBitOperation,
    scalar_type: IntegerType,
    value: IntegerValue,
) -> Option<IntegerValue> {
    use ScalarBitOperation::{CountOnes, LeadingZeros, SwapBytes, TrailingZeros};

    let IntegerValue::Unsigned(bits) = value else {
        return None;
    };
    if !scalar_type.is_computational() || scalar_type.sign() != IntegerSign::Unsigned {
        return None;
    }
    let folded = match scalar_type.bits()? {
        32 => {
            let word = u32::try_from(bits).ok()?;
            u64::from(match operation {
                TrailingZeros => word.trailing_zeros(),
                LeadingZeros => word.leading_zeros(),
                SwapBytes => word.swap_bytes(),
                CountOnes => word.count_ones(),
            })
        }
        64 => {
            let word = u64::try_from(bits).ok()?;
            match operation {
                TrailingZeros => u64::from(word.trailing_zeros()),
                LeadingZeros => u64::from(word.leading_zeros()),
                SwapBytes => word.swap_bytes(),
                CountOnes => u64::from(word.count_ones()),
            }
        }
        _ => return None,
    };
    Some(IntegerValue::Unsigned(u128::from(folded)))
}

pub(crate) fn try_lower_integer_operation(
    operation: &AbstractOperation,
    values: &mut ScalarValues<'_>,
    provenance: &mut Vec<semantic_vocabulary::OperationId>,
    allow_scalar_cleanup: bool,
) -> Result<bool, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let Some((psi_operation, result, scalar_type, value)) = (match operation {
        AbstractOperation::IntegerConstant {
            psi_operation,
            result,
            scalar_type,
            value,
            ..
        } => {
            let Some(integer_type) = scalar_type.as_integer() else {
                return Err(LoweringError::IntegerConstantHasNonIntegerType(*result));
            };
            if !integer_type.admits(*value) {
                return Err(LoweringError::IntegerConstantOutsideType(*result));
            }
            Some((
                *psi_operation,
                *result,
                integer_type,
                KnownInteger::Immediate(*value),
            ))
        }
        AbstractOperation::WideIntegerConstant {
            psi_operation,
            result,
            scalar_type,
            limbs,
        } => {
            let Some(integer_type) = scalar_type.as_integer() else {
                return Err(LoweringError::IntegerConstantHasNonIntegerType(*result));
            };
            if !abstract_operations::wide_integer_limbs_valid(integer_type, limbs) {
                return Err(LoweringError::IntegerConstantOutsideType(*result));
            }
            Some((
                *psi_operation,
                *result,
                integer_type,
                KnownInteger::WideImmediate(std::sync::Arc::clone(limbs)),
            ))
        }
        AbstractOperation::IntegerArithmetic {
            psi_operation,
            result,
            scalar_type,
            arithmetic,
            left,
            right,
        } => Some((
            *psi_operation,
            *result,
            *scalar_type,
            lower_integer_binary(
                values,
                *result,
                *scalar_type,
                *left,
                *right,
                IntegerBinaryKind::Arithmetic(*arithmetic),
                *psi_operation,
                allow_scalar_cleanup,
            )?,
        )),
        AbstractOperation::IntegerBitwiseNot {
            psi_operation,
            result,
            scalar_type,
            operand,
        } => {
            let operand_value = match values.get(operand) {
                Some(KnownScalar::Integer {
                    scalar_type: operand_type,
                    value,
                }) if operand_type == *scalar_type => value,
                Some(_) => {
                    return Err(LoweringError::IntegerOperandTypeMismatch {
                        operation: IntegerOperandMismatchKind::Bitwise,
                        value: *result,
                    });
                }
                None => return Err(LoweringError::UnknownValue(*operand)),
            };
            let value = match operand_value {
                KnownInteger::Immediate(value) if allow_scalar_cleanup => {
                    KnownInteger::Immediate(scalar_type.bitwise_not(value).ok_or(
                        LoweringError::IntegerOperandTypeMismatch {
                            operation: IntegerOperandMismatchKind::Bitwise,
                            value: *result,
                        },
                    )?)
                }
                operand_value @ KnownInteger::Immediate(_)
                | operand_value @ KnownInteger::WideImmediate(_)
                | operand_value @ KnownInteger::Runtime(_) => {
                    KnownInteger::Runtime(TargetIntegerExpression::BitwiseNot {
                        psi_operation: *psi_operation,
                        operand: operand_value.into_operand(*operand)?,
                    })
                }
            };
            Some((*psi_operation, *result, *scalar_type, value))
        }
        AbstractOperation::IntegerBitOp {
            psi_operation,
            result,
            scalar_type,
            operation: bit_op,
            operand,
        } => {
            let mismatch = || LoweringError::IntegerOperandTypeMismatch {
                operation: IntegerOperandMismatchKind::Bitwise,
                value: *result,
            };
            let operand_value = match values.get(operand) {
                Some(KnownScalar::Integer {
                    scalar_type: operand_type,
                    value,
                }) if operand_type == *scalar_type => value,
                Some(_) => return Err(mismatch()),
                None => return Err(LoweringError::UnknownValue(*operand)),
            };
            let value = match operand_value {
                KnownInteger::Immediate(value) if allow_scalar_cleanup => KnownInteger::Immediate(
                    fold_bit_op(*bit_op, *scalar_type, value).ok_or_else(mismatch)?,
                ),
                operand_value @ KnownInteger::Immediate(_)
                | operand_value @ KnownInteger::WideImmediate(_)
                | operand_value @ KnownInteger::Runtime(_) => {
                    KnownInteger::Runtime(TargetIntegerExpression::BitOp {
                        psi_operation: *psi_operation,
                        operation: *bit_op,
                        operand: operand_value.into_operand(*operand)?,
                    })
                }
            };
            Some((*psi_operation, *result, *scalar_type, value))
        }
        AbstractOperation::IntegerWiden {
            psi_operation,
            result,
            source_type,
            target_type,
            operand,
        } => {
            let mismatch = || LoweringError::IntegerOperandTypeMismatch {
                operation: IntegerOperandMismatchKind::Widen,
                value: *result,
            };
            let operand_value = match values.get(operand) {
                Some(KnownScalar::Integer {
                    scalar_type: operand_type,
                    value,
                }) if operand_type == *source_type => value,
                Some(_) => return Err(mismatch()),
                None => return Err(LoweringError::UnknownValue(*operand)),
            };
            let value = match operand_value {
                KnownInteger::Immediate(value) if allow_scalar_cleanup => KnownInteger::Immediate(
                    source_type
                        .widen_value_to(*target_type, value)
                        .ok_or_else(mismatch)?,
                ),
                operand_value if source_type.can_widen_to(*target_type) => {
                    KnownInteger::Runtime(TargetIntegerExpression::IntegerWiden {
                        psi_operation: *psi_operation,
                        source_type: *source_type,
                        operand: operand_value.into_operand(*operand)?,
                    })
                }
                KnownInteger::Immediate(_)
                | KnownInteger::WideImmediate(_)
                | KnownInteger::Runtime(_) => return Err(mismatch()),
            };
            Some((*psi_operation, *result, *target_type, value))
        }
        AbstractOperation::IntegerExactCast {
            psi_operation,
            obligation,
            result,
            source_type,
            target_type,
            operand,
        } => {
            let operand_value = match values.get(operand) {
                Some(KnownScalar::Integer {
                    scalar_type: operand_type,
                    value,
                }) if operand_type == *source_type
                    && source_type.can_exact_cast_to(*target_type) =>
                {
                    value
                }
                Some(_) => {
                    return Err(LoweringError::IntegerOperandTypeMismatch {
                        operation: IntegerOperandMismatchKind::ExactCast,
                        value: *result,
                    });
                }
                None => return Err(LoweringError::UnknownValue(*operand)),
            };
            let value = KnownInteger::Runtime(TargetIntegerExpression::IntegerExactCast {
                psi_operation: *psi_operation,
                obligation: *obligation,
                source_type: *source_type,
                operand: operand_value.into_operand(*operand)?,
            });
            Some((*psi_operation, *result, *target_type, value))
        }
        AbstractOperation::IntegerBitwiseAnd {
            psi_operation,
            result,
            scalar_type,
            left,
            right,
        }
        | abstract_operations::bitwise_or_xor_pair_pattern!(
            psi_operation,
            result,
            scalar_type,
            left,
            right,
            ..
        ) => {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 100+ variant operation catalog"
            )]
            let kind = match operation {
                AbstractOperation::IntegerBitwiseAnd { .. } => IntegerBinaryKind::BitwiseAnd,
                AbstractOperation::IntegerBitwiseOr { .. } => IntegerBinaryKind::BitwiseOr,
                AbstractOperation::IntegerBitwiseXor { .. } => IntegerBinaryKind::BitwiseXor,
                _ => unreachable!(),
            };
            Some((
                *psi_operation,
                *result,
                *scalar_type,
                lower_integer_binary(
                    values,
                    *result,
                    *scalar_type,
                    *left,
                    *right,
                    kind,
                    *psi_operation,
                    allow_scalar_cleanup,
                )?,
            ))
        }
        AbstractOperation::IntegerShift {
            psi_operation,
            result,
            value_type,
            count_type,
            policy,
            direction,
            value,
            count,
        } => Some((
            *psi_operation,
            *result,
            *value_type,
            lower_shift(
                values,
                *result,
                *value_type,
                *count_type,
                *value,
                *count,
                *policy,
                *direction,
                *psi_operation,
                allow_scalar_cleanup,
            )?,
        )),
        _ => None,
    }) else {
        return Ok(false);
    };
    insert_value(values, result, KnownScalar::Integer { scalar_type, value })?;
    provenance.push(psi_operation);
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ScalarBitOperation::{LeadingZeros, SwapBytes, TrailingZeros};

    #[test]
    fn scalar_bit_operations_use_the_declared_word_width() {
        for (width, bits, trailing, leading, swapped) in [
            (32, 0, 32, 32, 0),
            (64, 0, 64, 64, 0),
            (32, 0x8000_0000, 31, 0, 0x80),
            (64, 0x8000_0000_0000_0000, 63, 0, 0x80),
            (32, 0x1234_5678, 3, 3, 0x7856_3412),
            (64, 0x0123_4567_89ab_cdef, 0, 7, 0xefcd_ab89_6745_2301),
        ] {
            let scalar_type = IntegerType::new(IntegerSign::Unsigned, width).unwrap();
            for (operation, expected) in [
                (TrailingZeros, trailing),
                (LeadingZeros, leading),
                (SwapBytes, swapped),
            ] {
                assert_eq!(
                    fold_bit_op(operation, scalar_type, IntegerValue::Unsigned(bits)),
                    Some(IntegerValue::Unsigned(expected)),
                    "{operation:?} on {bits:#x} as u{width}",
                );
            }
        }
    }

    #[test]
    fn scalar_bit_operations_require_an_unsigned_word_that_fits() {
        let narrow = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
        let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let word = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let address = IntegerType::address(64).unwrap();
        let one = IntegerValue::Unsigned(1);
        assert!(narrow.is_computational());
        assert!(
            IntegerType::new(IntegerSign::Signed, 4096)
                .unwrap()
                .is_computational()
        );
        assert_eq!(fold_bit_op(LeadingZeros, narrow, one), None);
        assert_eq!(
            fold_bit_op(LeadingZeros, signed, IntegerValue::Signed(1)),
            None
        );
        assert_eq!(fold_bit_op(LeadingZeros, address, one), None);
        assert_eq!(
            fold_bit_op(SwapBytes, word, IntegerValue::Unsigned(1 << 32)),
            None
        );
    }
}
