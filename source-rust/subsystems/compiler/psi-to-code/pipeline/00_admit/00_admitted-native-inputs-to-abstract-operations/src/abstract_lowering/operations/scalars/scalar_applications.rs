// Support module in `operations::scalars` that lowers `ReadScalarApplication` into a constant `AbstractOperation` from the admitted build-time scalar values, materializing compact and `<=4096`-bit fixed-width wide integer constants while failing closed on unbounded, out-of-range, or unmaterializable results.

use abstract_operations::{AbstractOperation, wide_integer_limbs_valid};
use psi_scalar_applications::ScalarApplicationValues;
use semantic_vocabulary::{
    IntegerCarrier, IntegerType, MAXIMUM_FIXED_INTEGER_WIDTH, ScalarApplicationId,
};
use std::sync::Arc;
use terminal_psi::Operation;
use terminal_semantics::entry_values::TerminalScalarValue;

use crate::abstract_lowering::operations::LoweringError;

/// Encodes a fixed-width (`1..=4096`-bit) integer already verified by
/// `IntegerType::admits_big` into canonical little-endian two's-complement
/// 64-bit limbs matching `WideEmitter::canonicalize_top_limb`.
fn encode_wide_integer_limbs(
    scalar_type: IntegerType,
    magnitude_words: &[u64],
    is_negative: bool,
) -> Option<Arc<[u64]>> {
    if scalar_type.carrier() != IntegerCarrier::Fixed {
        return None;
    }
    let bits = scalar_type.bits()?;
    if bits <= 64 || bits > MAXIMUM_FIXED_INTEGER_WIDTH {
        return None;
    }
    let limb_count = usize::from(bits.div_ceil(64));
    if magnitude_words.len() > limb_count {
        return None;
    }
    let mut limbs = vec![0u64; limb_count];
    limbs[..magnitude_words.len()].copy_from_slice(magnitude_words);
    if is_negative {
        let mut carry = 1u64;
        for limb in &mut limbs {
            let (sum, overflowed) = (!*limb).overflowing_add(carry);
            *limb = sum;
            carry = u64::from(overflowed);
        }
    }
    if !wide_integer_limbs_valid(scalar_type, &limbs) {
        return None;
    }
    Some(Arc::from(limbs))
}

pub(crate) fn lower(
    operation: &Operation,
    application: ScalarApplicationId,
    values: Option<&ScalarApplicationValues>,
) -> Result<AbstractOperation, LoweringError> {
    let value = values
        .and_then(|values| values.value(application))
        .ok_or(LoweringError::UnclosedScalarApplication(application))?;
    lower_value(operation, application, value)
}

fn lower_value(
    operation: &Operation,
    application: ScalarApplicationId,
    value: TerminalScalarValue,
) -> Result<AbstractOperation, LoweringError> {
    let result = operation
        .result
        .scalar()
        .filter(|result| result.scalar_type == value.scalar_type())
        .ok_or(LoweringError::ScalarApplicationCarrierMismatch(
            operation.id,
        ))?;
    Ok(match value {
        TerminalScalarValue::Callable { .. } => {
            // Source scalar applications currently publish primitive results.
            // Callable results also need retained code and call dependencies.
            return Err(LoweringError::UnadmittedCallableScalarApplication {
                operation: operation.id,
                application,
            });
        }
        TerminalScalarValue::HostAddress { .. } => {
            return Err(LoweringError::UnmaterializableScalarApplication {
                reason: "a host address names storage in the evaluating process",
                operation: operation.id,
                application,
            });
        }
        TerminalScalarValue::UndeterminedNaN(_) => {
            return Err(LoweringError::UnmaterializableScalarApplication {
                operation: operation.id,
                application,
                reason: "compile-time arithmetic did not determine NaN representation bits",
            });
        }
        TerminalScalarValue::UnsizedBoolean(value) | TerminalScalarValue::BooleanBits(value, _) => {
            AbstractOperation::BooleanConstant {
                result_type: operation.result.expect_scalar().scalar_type,
                psi_operation: operation.id,
                result: result.id,
                value,
            }
        }
        TerminalScalarValue::WideInteger { scalar_type, value } => {
            if scalar_type.carrier() != IntegerCarrier::Fixed {
                return Err(LoweringError::UnmaterializableScalarApplication {
                    operation: operation.id,
                    application,
                    reason: "unbounded or non-fixed compile-time wide integer constants cannot materialize natively",
                });
            }
            let Some(bits) = scalar_type.bits() else {
                return Err(LoweringError::UnmaterializableScalarApplication {
                    operation: operation.id,
                    application,
                    reason: "unbounded or symbolic-width wide integer constants cannot materialize natively",
                });
            };
            if bits > MAXIMUM_FIXED_INTEGER_WIDTH {
                return Err(LoweringError::UnmaterializableScalarApplication {
                    operation: operation.id,
                    application,
                    reason: "wide compile-time integer constant exceeds the 4096-bit native limit",
                });
            }
            if !scalar_type.admits_big(&value) {
                return Err(LoweringError::UnmaterializableScalarApplication {
                    operation: operation.id,
                    application,
                    reason: "wide compile-time integer constant is outside its fixed integer carrier range",
                });
            }
            if let Some(compact) = scalar_type.compact_literal(&value) {
                AbstractOperation::IntegerConstant {
                    observed: None,
                    psi_operation: operation.id,
                    result: result.id,
                    scalar_type: result.scalar_type,
                    value: compact,
                }
            } else {
                let limbs = encode_wide_integer_limbs(
                    scalar_type,
                    value.magnitude_words(),
                    value.is_negative(),
                )
                .ok_or(LoweringError::UnmaterializableScalarApplication {
                    operation: operation.id,
                    application,
                    reason: "wide compile-time integer constant could not be encoded canonically",
                })?;
                AbstractOperation::WideIntegerConstant {
                    psi_operation: operation.id,
                    result: result.id,
                    scalar_type: result.scalar_type,
                    limbs,
                }
            }
        }
        TerminalScalarValue::Integer { value, .. } => AbstractOperation::IntegerConstant {
            observed: None,
            psi_operation: operation.id,
            result: result.id,
            scalar_type: result.scalar_type,
            value,
        },
        TerminalScalarValue::IeeeFloat(value) => AbstractOperation::IeeeFloatConstant {
            psi_operation: operation.id,
            result: result.id,
            value,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerValue, OperationId, ScalarType, ValueId};
    use terminal_psi::{OperationKind, OperationResult, ValueDeclaration};

    fn scalar_read_operation(scalar_type: ScalarType) -> Operation {
        let application = ScalarApplicationId::new(1).expect("non-zero scalar application id");
        Operation::unsuspended(
            OperationId::new(1).expect("non-zero operation id"),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(1).expect("non-zero value id"),
                scalar_type,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::ReadScalarApplication { application },
        )
    }

    #[test]
    fn encodes_signed_and_unsigned_wide_integer_boundary_limbs_canonically() {
        let unsigned_256 = IntegerType::new(IntegerSign::Unsigned, 256).expect("u256");
        let u256_max_limbs =
            encode_wide_integer_limbs(unsigned_256, &[u64::MAX; 4], false).expect("u256::MAX");
        assert_eq!(u256_max_limbs.as_ref(), &[u64::MAX; 4]);

        let signed_256 = IntegerType::new(IntegerSign::Signed, 256).expect("i256");
        let i256_min_limbs =
            encode_wide_integer_limbs(signed_256, &[0, 0, 0, 1u64 << 63], true).expect("i256::MIN");
        assert_eq!(i256_min_limbs.as_ref(), &[0, 0, 0, 1u64 << 63]);

        let neg_one_i256_limbs = encode_wide_integer_limbs(signed_256, &[1], true).expect("-1i256");
        assert_eq!(neg_one_i256_limbs.as_ref(), &[u64::MAX; 4]);

        // Non-word-aligned signed i129::MIN = -2^128 must sign-extend the top limb.
        let signed_129 = IntegerType::new(IntegerSign::Signed, 129).expect("i129");
        let i129_min_limbs =
            encode_wide_integer_limbs(signed_129, &[0, 0, 1], true).expect("i129::MIN");
        assert_eq!(i129_min_limbs.as_ref(), &[0, 0, u64::MAX]);

        // Non-word-aligned unsigned u130::MAX = 2^130 - 1 must zero-extend the top limb.
        let unsigned_130 = IntegerType::new(IntegerSign::Unsigned, 130).expect("u130");
        let u130_max_limbs =
            encode_wide_integer_limbs(unsigned_130, &[u64::MAX, u64::MAX, 3], false)
                .expect("u130::MAX");
        assert_eq!(u130_max_limbs.as_ref(), &[u64::MAX, u64::MAX, 3]);

        // Non-word-aligned signed i193::MIN = -2^192 and unsigned u200::MAX.
        let signed_193 = IntegerType::new(IntegerSign::Signed, 193).expect("i193");
        let i193_min_limbs =
            encode_wide_integer_limbs(signed_193, &[0, 0, 0, 1], true).expect("i193::MIN");
        assert_eq!(i193_min_limbs.as_ref(), &[0, 0, 0, u64::MAX]);

        let unsigned_200 = IntegerType::new(IntegerSign::Unsigned, 200).expect("u200");
        let u200_max_limbs =
            encode_wide_integer_limbs(unsigned_200, &[u64::MAX, u64::MAX, u64::MAX, 0xff], false)
                .expect("u200::MAX");
        assert_eq!(
            u200_max_limbs.as_ref(),
            &[u64::MAX, u64::MAX, u64::MAX, 0xff]
        );

        // 4096-bit signed minimum -2^4095 (64 limbs).
        let signed_4096 = IntegerType::new(IntegerSign::Signed, 4096).expect("i4096");
        let mut min_4096_magnitude = vec![0u64; 64];
        min_4096_magnitude[63] = 1u64 << 63;
        let i4096_min_limbs =
            encode_wide_integer_limbs(signed_4096, &min_4096_magnitude, true).expect("i4096::MIN");
        assert_eq!(i4096_min_limbs.len(), 64);
        assert!(i4096_min_limbs[..63].iter().all(|&word| word == 0));
        assert_eq!(i4096_min_limbs[63], 1u64 << 63);
    }

    #[test]
    fn lowers_wide_scalar_applications_and_fails_closed_on_unbounded_or_out_of_range() {
        let application = ScalarApplicationId::new(1).expect("non-zero scalar application id");
        let one = IntegerType::big_from_compact(IntegerValue::Unsigned(1));

        // Positive twin 1: u256::MAX lowers to WideIntegerConstant with 4 all-ones limbs.
        let unsigned_256 = IntegerType::new(IntegerSign::Unsigned, 256).expect("u256");
        let u256_max_value =
            TerminalScalarValue::from_integer_big(unsigned_256, one.shl_bits(256).sub(&one))
                .expect("u256::MAX value");
        let operation = scalar_read_operation(ScalarType::Integer(unsigned_256));
        let lowered =
            lower_value(&operation, application, u256_max_value.clone()).expect("u256::MAX lowers");
        assert_eq!(
            lowered,
            AbstractOperation::WideIntegerConstant {
                psi_operation: operation.id,
                result: ValueId::new(1).expect("value id"),
                scalar_type: ScalarType::Integer(unsigned_256),
                limbs: Arc::from([u64::MAX; 4]),
            }
        );

        // Positive twin 2: i256::MIN lowers to [0, 0, 0, 1<<63].
        let signed_256 = IntegerType::new(IntegerSign::Signed, 256).expect("i256");
        let i256_min_big = one.shl_bits(255).negate();
        let i256_operation = scalar_read_operation(ScalarType::Integer(signed_256));
        let lowered_i256 = lower_value(
            &i256_operation,
            application,
            TerminalScalarValue::WideInteger {
                scalar_type: signed_256,
                value: Arc::new(i256_min_big),
            },
        )
        .expect("i256::MIN lowers");
        assert_eq!(
            lowered_i256,
            AbstractOperation::WideIntegerConstant {
                psi_operation: i256_operation.id,
                result: ValueId::new(1).expect("value id"),
                scalar_type: ScalarType::Integer(signed_256),
                limbs: Arc::from([0u64, 0u64, 0u64, 1u64 << 63]),
            }
        );

        // Positive twin 3: compact -1i256 in WideInteger lowers to IntegerConstant(-1).
        let neg_one_i256 = lower_value(
            &i256_operation,
            application,
            TerminalScalarValue::WideInteger {
                scalar_type: signed_256,
                value: Arc::new(one.negate()),
            },
        )
        .expect("-1i256 lowers");
        assert_eq!(
            neg_one_i256,
            AbstractOperation::IntegerConstant {
                observed: None,
                psi_operation: i256_operation.id,
                result: ValueId::new(1).expect("value id"),
                scalar_type: ScalarType::Integer(signed_256),
                value: IntegerValue::Signed(-1),
            }
        );

        // Positive twin 4: i129::MIN lowers to sign-extended 3 limbs [0, 0, u64::MAX].
        let signed_129 = IntegerType::new(IntegerSign::Signed, 129).expect("i129");
        let i129_min_big = one.shl_bits(128).negate();
        let i129_operation = scalar_read_operation(ScalarType::Integer(signed_129));
        let lowered_i129 = lower_value(
            &i129_operation,
            application,
            TerminalScalarValue::WideInteger {
                scalar_type: signed_129,
                value: Arc::new(i129_min_big),
            },
        )
        .expect("i129::MIN lowers");
        assert_eq!(
            lowered_i129,
            AbstractOperation::WideIntegerConstant {
                psi_operation: i129_operation.id,
                result: ValueId::new(1).expect("value id"),
                scalar_type: ScalarType::Integer(signed_129),
                limbs: Arc::from([0u64, 0u64, u64::MAX]),
            }
        );

        // Negative twin 1: unbounded signed `i` wide constant fails closed.
        let unbounded_signed = IntegerType::unbounded(IntegerSign::Signed);
        let unbounded_big = one.shl_bits(200);
        let unbounded_operation = scalar_read_operation(ScalarType::Integer(unbounded_signed));
        assert!(matches!(
            lower_value(
                &unbounded_operation,
                application,
                TerminalScalarValue::WideInteger {
                    scalar_type: unbounded_signed,
                    value: Arc::new(unbounded_big.clone()),
                },
            ),
            Err(LoweringError::UnmaterializableScalarApplication { .. })
        ));

        // Negative twin 2: unbounded unsigned `u` wide constant fails closed.
        let unbounded_unsigned = IntegerType::unbounded(IntegerSign::Unsigned);
        let unbounded_u_operation = scalar_read_operation(ScalarType::Integer(unbounded_unsigned));
        assert!(matches!(
            lower_value(
                &unbounded_u_operation,
                application,
                TerminalScalarValue::WideInteger {
                    scalar_type: unbounded_unsigned,
                    value: Arc::new(unbounded_big),
                },
            ),
            Err(LoweringError::UnmaterializableScalarApplication { .. })
        ));

        // Negative twin 3: out-of-range BigInt for u256 (`2^256`) fails closed.
        let out_of_range_big = one.shl_bits(256);
        assert!(matches!(
            lower_value(
                &operation,
                application,
                TerminalScalarValue::WideInteger {
                    scalar_type: unsigned_256,
                    value: Arc::new(out_of_range_big),
                },
            ),
            Err(LoweringError::UnmaterializableScalarApplication { .. })
        ));

        // Negative twin 4: carrier mismatch (`u256` value vs `i256` operation result) fails closed.
        assert!(matches!(
            lower_value(&i256_operation, application, u256_max_value),
            Err(LoweringError::ScalarApplicationCarrierMismatch(_))
        ));
    }
}
