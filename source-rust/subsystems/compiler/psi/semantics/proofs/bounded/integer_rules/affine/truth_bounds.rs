use crate::integer_rules::fixed_integer::{fixed_integer_term, integer_value_as_i128};
use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError,
};
use semantic_vocabulary::{IntegerSign, Proposition};

pub fn integer_affine_truth_bounds(
    form: &CheckedIntegerAffineForm,
) -> Result<Vec<Proposition>, IntegerAffineBoundConversionError> {
    let mut minimum = form
        .integer_type()
        .minimum_value()
        .and_then(integer_value_as_i128)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let mut maximum = form
        .integer_type()
        .maximum_value()
        .and_then(integer_value_as_i128)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let carrier_minimum = minimum;
    let carrier_maximum = maximum;
    let mut saw_total_image = false;
    for step in &form.endpoint_steps {
        match step {
            CheckedIntegerEndpointStep::Add(value) => {
                minimum = minimum
                    .checked_add(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                maximum = maximum
                    .checked_add(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
            }
            CheckedIntegerEndpointStep::SaturatingAdd(value) => {
                minimum = minimum
                    .checked_add(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                    .clamp(carrier_minimum, carrier_maximum);
                maximum = maximum
                    .checked_add(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                    .clamp(carrier_minimum, carrier_maximum);
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::Subtract(value) => {
                minimum = minimum
                    .checked_sub(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                maximum = maximum
                    .checked_sub(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
            }
            CheckedIntegerEndpointStep::Multiply(value) => {
                let left = minimum
                    .checked_mul(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                let right = maximum
                    .checked_mul(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                (minimum, maximum) = (left.min(right), left.max(right));
                if *value == 0 {
                    saw_total_image = true;
                }
            }
            CheckedIntegerEndpointStep::Divide(value) => {
                if form.integer_type().sign() == IntegerSign::Signed && *value == -1 {
                    return Err(IntegerAffineBoundConversionError::NonTotalDivisionImage);
                }
                let left = carrier_minimum
                    .checked_div(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                let right = carrier_maximum
                    .checked_div(*value)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                (minimum, maximum) = (left.min(right), left.max(right));
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::Remainder(value) => {
                let magnitude = value
                    .checked_abs()
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                minimum = if form.integer_type().sign() == IntegerSign::Signed {
                    1_i128
                        .checked_sub(magnitude)
                        .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                } else {
                    0
                };
                maximum = magnitude
                    .checked_sub(1)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::ShiftLeft(count) => {
                if *count == 0 {
                    minimum = carrier_minimum;
                    maximum = carrier_maximum;
                    saw_total_image = true;
                    continue;
                }
                let scale = 1_i128
                    .checked_shl(*count)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                minimum = minimum
                    .checked_mul(scale)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                maximum = maximum
                    .checked_mul(scale)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
            }
            CheckedIntegerEndpointStep::ShiftRight(count) => {
                minimum = carrier_minimum >> count;
                maximum = carrier_maximum >> count;
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::BitwiseAndMask(mask) => {
                minimum = 0;
                maximum = *mask;
                saw_total_image = true;
            }
            CheckedIntegerEndpointStep::BitwiseOrLiteralImage(_) => {
                return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
            }
            CheckedIntegerEndpointStep::MultipleRemainder { required_bounds } => {
                if !required_bounds.is_empty() {
                    return Err(IntegerAffineBoundConversionError::TruthRootWithoutTotalImage);
                }
                minimum = 0;
                maximum = 0;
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
    let minimum = fixed_integer_term(form.integer_type(), minimum)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let maximum = fixed_integer_term(form.integer_type(), maximum)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    Ok(vec![
        Proposition::LessOrEqual(minimum, form.target().clone()),
        Proposition::LessOrEqual(form.target().clone(), maximum),
    ])
}
