// Computes unconditional `[min, max]` target bounds from a checked affine form whose endpoint steps pass through a total-image operation.

use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError,
};
use bignum::BigInt;
use semantic_vocabulary::{IntegerSign, Proposition, ScalarTerm};

pub fn integer_affine_truth_bounds(
    form: &CheckedIntegerAffineForm,
) -> Result<Vec<Proposition>, IntegerAffineBoundConversionError> {
    let integer = form.integer_type();
    let carrier_minimum = integer
        .minimum_big()
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let carrier_maximum = integer
        .maximum_big()
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let (mut minimum, mut maximum) = (carrier_minimum.clone(), carrier_maximum.clone());
    // We require at least one step that maps the entire carrier into a bounded
    // total image (e.g., saturating add, division, remainder, right shift,
    // bitwise mask, or multiply by zero); pure exact shifts/additions do not
    // independently prove their own overflow-free image from `Truth`.
    let mut saw_total_image = false;
    for step in &form.endpoint_steps {
        match step {
            CheckedIntegerEndpointStep::Add(value) => {
                let operand = BigInt::from_i128(*value);
                minimum = minimum.add(&operand);
                maximum = maximum.add(&operand);
            }
            CheckedIntegerEndpointStep::SaturatingAdd(value) => {
                let delta = BigInt::from_i128(*value);
                let next_minimum = minimum.add(&delta);
                minimum = if next_minimum < carrier_minimum {
                    carrier_minimum.clone()
                } else if next_minimum > carrier_maximum {
                    carrier_maximum.clone()
                } else {
                    next_minimum
                };
                let next_maximum = maximum.add(&delta);
                maximum = if next_maximum < carrier_minimum {
                    carrier_minimum.clone()
                } else if next_maximum > carrier_maximum {
                    carrier_maximum.clone()
                } else {
                    next_maximum
                };
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::Subtract(value) => {
                let operand = BigInt::from_i128(*value);
                minimum = minimum.sub(&operand);
                maximum = maximum.sub(&operand);
            }
            CheckedIntegerEndpointStep::Multiply(value) => {
                let operand = BigInt::from_i128(*value);
                let left = minimum.mul(&operand);
                let right = maximum.mul(&operand);
                (minimum, maximum) = if left <= right {
                    (left, right)
                } else {
                    (right, left)
                };
                if *value == 0 {
                    saw_total_image = true;
                }
            }
            CheckedIntegerEndpointStep::Divide(value) => {
                if form.integer_type().sign() == IntegerSign::Signed && *value == -1 {
                    return Err(IntegerAffineBoundConversionError::NonTotalDivisionImage);
                }
                let divisor = BigInt::from_i128(*value);
                let left = carrier_minimum
                    .div_rem(&divisor)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                    .0;
                let right = carrier_maximum
                    .div_rem(&divisor)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                    .0;
                (minimum, maximum) = if left <= right {
                    (left, right)
                } else {
                    (right, left)
                };
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::Remainder(value) => {
                maximum = BigInt::from_i128(*value).abs().sub(&BigInt::from_i64(1));
                minimum = if integer.sign() == IntegerSign::Signed {
                    maximum.negate()
                } else {
                    BigInt::zero()
                };
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::ShiftLeft(count) => {
                if *count == 0 {
                    minimum = carrier_minimum.clone();
                    maximum = carrier_maximum.clone();
                    saw_total_image = true;
                    continue;
                }
                minimum = minimum.shl_bits(*count as usize);
                maximum = maximum.shl_bits(*count as usize);
            }
            CheckedIntegerEndpointStep::ShiftRight(count) => {
                minimum = carrier_minimum.shr_bits(*count as usize);
                maximum = carrier_maximum.shr_bits(*count as usize);
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::BitwiseAndMask(mask) => {
                minimum = BigInt::zero();
                maximum = mask.clone();
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::BitwiseOrLiteralImage(_) => {
                return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
            }
            CheckedIntegerEndpointStep::MultipleRemainder { required_bounds } => {
                if !required_bounds.is_empty() {
                    return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
                }
                minimum = BigInt::zero();
                maximum = BigInt::zero();
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::WrappingAdd { .. }
            | CheckedIntegerEndpointStep::WrappingAddBackward { .. }
            | CheckedIntegerEndpointStep::CorrelatedAdd { .. }
            | CheckedIntegerEndpointStep::CorrelatedSubtractLower
            | CheckedIntegerEndpointStep::CorrelatedSubtractUpper
            | CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract
            | CheckedIntegerEndpointStep::CorrelatedUnsignedRemainder
            | CheckedIntegerEndpointStep::CorrelatedSignedRemainder { .. }
            | CheckedIntegerEndpointStep::RemainderWithinDividend { .. }
            | CheckedIntegerEndpointStep::QuotientAtMostDividend { .. }
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum => {
                return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
            }
        }
    }
    if !saw_total_image {
        return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
    }
    let minimum = ScalarTerm::integer_literal(integer, minimum)
        .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let maximum = ScalarTerm::integer_literal(integer, maximum)
        .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    Ok(vec![
        Proposition::LessOrEqual(minimum, form.target().clone()),
        Proposition::LessOrEqual(form.target().clone(), maximum),
    ])
}
