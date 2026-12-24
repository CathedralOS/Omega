// Matches individual equality axioms in an integer affine definition chain against forward, inverse, shift, and literal-bitwise endpoint steps.

use super::*;

pub(super) fn apply_definition<'a>(
    target: &'a ScalarTerm,
    expression: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
    landed: Option<&LandedInteger<'_>>,
) -> Option<
    Result<
        (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
        IntegerAffineWitnessError,
    >,
> {
    if !matches!(target, ScalarTerm::Value { .. })
        || target.scalar_type() != ScalarType::Integer(integer_type)
    {
        return None;
    }
    let transformed = match expression {
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type => {
            let operand = if left.as_ref() == current {
                right
            } else if right.as_ref() == current {
                left
            } else {
                return None;
            };
            let (literal, used_landing) = signed_literal(operand, integer_type, landed)?;
            (
                Some(coefficient),
                offset.checked_add(literal),
                used_landing,
                CheckedIntegerEndpointStep::Add(literal),
            )
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && left.as_ref() == current => {
            let (literal, used_landing) = signed_literal(right, integer_type, landed)?;
            (
                Some(coefficient),
                offset.checked_sub(literal),
                used_landing,
                CheckedIntegerEndpointStep::Subtract(literal),
            )
        }
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type => {
            let sibling = if left.as_ref() == current {
                right
            } else if right.as_ref() == current {
                left
            } else {
                return None;
            };
            let (literal, used_landing) = signed_literal(sibling, integer_type, landed)?;
            (
                coefficient.checked_mul(literal),
                offset.checked_mul(literal),
                used_landing,
                CheckedIntegerEndpointStep::Multiply(literal),
            )
        }
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && left.as_ref() == current => {
            let (literal, used_landing) = signed_literal(right, integer_type, landed)?;
            if literal == 0 {
                return Some(Err(IntegerAffineWitnessError::ZeroDivisionLiteral));
            }
            let step = match expression {
                ScalarTerm::ExactIntegerDivide { .. } => {
                    CheckedIntegerEndpointStep::Divide(literal)
                }
                ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. } => {
                    // MIN / -1 can wrap or saturate. Its ordinary quotient is
                    // outside the signed carrier used by this endpoint map.
                    if integer_type.carrier() != IntegerCarrier::Fixed
                        || (integer_type.sign() == IntegerSign::Signed && literal == -1)
                    {
                        return None;
                    }
                    CheckedIntegerEndpointStep::Divide(literal)
                }
                ScalarTerm::WrappingIntegerRemainder { .. } => {
                    if integer_type.carrier() != IntegerCarrier::Fixed {
                        return None;
                    }
                    CheckedIntegerEndpointStep::Remainder(literal)
                }
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => {
                    CheckedIntegerEndpointStep::Remainder(literal)
                }
            };
            (Some(coefficient), Some(offset), used_landing, step)
        }
        ScalarTerm::IntegerBitwiseAnd { .. } | ScalarTerm::IntegerBitwiseOr { .. } => {
            let (used_landing, step) =
                match literal_bitwise_step(expression, current, integer_type, landed)? {
                    Ok(step) => step,
                    Err(error) => return Some(Err(error)),
                };
            (Some(coefficient), Some(offset), used_landing, step)
        }
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type && integer_type.carrier() == IntegerCarrier::Fixed => {
            let (sibling, current_operand) = if left.as_ref() == current {
                (right, left)
            } else if right.as_ref() == current {
                (left, right)
            } else {
                return None;
            };
            let (literal, used_landing) = signed_literal(sibling, integer_type, landed)?;
            let Some(next_offset) = offset.checked_add(literal) else {
                return Some(Err(IntegerAffineWitnessError::CoefficientOverflow));
            };
            (
                Some(coefficient),
                Some(next_offset),
                used_landing,
                policy_add_step(expression, current_operand, literal),
            )
        }
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer_type
            && integer_type.carrier() == IntegerCarrier::Fixed
            && left.as_ref() == current =>
        {
            let (literal, used_landing) = signed_literal(right, integer_type, landed)?;
            let neg_literal = literal.checked_neg()?;
            let Some(next_offset) = offset.checked_sub(literal) else {
                return Some(Err(IntegerAffineWitnessError::CoefficientOverflow));
            };
            (
                Some(coefficient),
                Some(next_offset),
                used_landing,
                policy_add_step(expression, left, neg_literal),
            )
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return None,
    };
    Some(match transformed {
        (Some(coefficient), Some(offset), used_landing, endpoint_step) => {
            Ok((target, coefficient, offset, used_landing, endpoint_step))
        }
        _ => Err(IntegerAffineWitnessError::CoefficientOverflow),
    })
}

pub(super) fn literal_bitwise_step(
    expression: &ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    landed: Option<&LandedInteger<'_>>,
) -> Option<Result<(bool, CheckedIntegerEndpointStep), IntegerAffineWitnessError>> {
    if integer_type.carrier() != IntegerCarrier::Fixed {
        return None;
    }
    let (actual_type, left, right, and) = match expression {
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, true),
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, false),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return None,
    };
    if actual_type != integer_type {
        return None;
    }
    let sibling = if left.as_ref() == current {
        right
    } else if right.as_ref() == current {
        left
    } else {
        return None;
    };
    let (literal, used_landing) = literal_operand(sibling, landed);
    let (actual_type, mask) = literal.integer_big()?;
    if actual_type != integer_type {
        return None;
    }
    if mask.is_negative() {
        return Some(Err(if and {
            IntegerAffineWitnessError::NegativeBitwiseAndMask
        } else {
            IntegerAffineWitnessError::NegativeBitwiseOrSibling
        }));
    }
    let step = if and {
        CheckedIntegerEndpointStep::BitwiseAndMask(mask)
    } else {
        CheckedIntegerEndpointStep::BitwiseOrLiteralImage(mask)
    };
    Some(Ok((used_landing, step)))
}

pub(super) fn apply_shift_definition<'a>(
    target: &'a ScalarTerm,
    expression: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    landed: Option<&LandedInteger<'_>>,
    definition_index: usize,
) -> Option<
    Result<
        (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
        IntegerAffineWitnessError,
    >,
> {
    if !matches!(target, ScalarTerm::Value { .. })
        || target.scalar_type() != ScalarType::Integer(integer_type)
    {
        return None;
    }
    let (count_type, count, left) = match expression {
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } if *value_type == integer_type && value.as_ref() == current => {
            (*count_type, count.as_ref(), true)
        }
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } if *value_type == integer_type && value.as_ref() == current => {
            (*count_type, count.as_ref(), false)
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return None,
    };
    let Some((count, used_landing)) = nonnegative_count(count, count_type, landed) else {
        return Some(Err(IntegerAffineWitnessError::ShiftCountNotLanded(
            definition_index,
        )));
    };
    let Ok(count) = u32::try_from(count) else {
        return Some(Err(IntegerAffineWitnessError::ShiftCountOutsideValueWidth(
            definition_index,
        )));
    };
    if !integer_type
        .bits()
        .is_some_and(|bits| count < u32::from(bits))
    {
        return Some(Err(IntegerAffineWitnessError::ShiftCountOutsideValueWidth(
            definition_index,
        )));
    }
    let step = if left {
        CheckedIntegerEndpointStep::ShiftLeft(count)
    } else {
        CheckedIntegerEndpointStep::ShiftRight(count)
    };
    Some(Ok((target, 1, 0, used_landing, step)))
}

fn nonnegative_count(
    term: &ScalarTerm,
    count_type: IntegerType,
    landed: Option<&LandedInteger<'_>>,
) -> Option<(u128, bool)> {
    let (literal, used_landing) = literal_operand(term, landed);
    let (actual_type, value) = literal.integer_value()?;
    if actual_type != count_type || actual_type.carrier() != IntegerCarrier::Fixed {
        return None;
    }
    match value {
        IntegerValue::Signed(value) => u128::try_from(value)
            .ok()
            .map(|value| (value, used_landing)),
        IntegerValue::Unsigned(value) => Some((value, used_landing)),
    }
}

fn apply_add_inverse<'a>(
    defined: &'a ScalarTerm,
    expression: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
    landed: Option<&LandedInteger<'_>>,
    definition_index: usize,
    matcher: TermMatcher,
    step: fn(&ScalarTerm, i128) -> CheckedIntegerEndpointStep,
) -> Option<
    Result<
        (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
        IntegerAffineWitnessError,
    >,
> {
    if !matches!(defined, ScalarTerm::Value { .. }) || defined != current {
        return None;
    }
    let (scalar_type, left, right) = matcher(expression)?;
    if *scalar_type != integer_type {
        return None;
    }
    let left_operand = if matches!(left, ScalarTerm::Value { .. }) {
        signed_literal(right, integer_type, landed)
    } else {
        None
    };
    let right_operand = if matches!(right, ScalarTerm::Value { .. }) {
        signed_literal(left, integer_type, landed)
    } else {
        None
    };
    let (operand, literal, used_landing) = match (left_operand, right_operand) {
        (Some((literal, used)), None) => (left, literal, used),
        (None, Some((literal, used))) => (right, literal, used),
        (None, None) => return None,
        (Some(_), Some(_)) => {
            return Some(Err(IntegerAffineWitnessError::AmbiguousDefinition(
                definition_index,
            )));
        }
    };
    Some(match offset.checked_sub(literal) {
        Some(offset) => Ok((
            operand,
            coefficient,
            offset,
            used_landing,
            step(operand, literal),
        )),
        None => Err(IntegerAffineWitnessError::CoefficientOverflow),
    })
}

pub(super) fn apply_wrapping_add_inverse<'a>(
    defined: &'a ScalarTerm,
    expression: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
    landed: Option<&LandedInteger<'_>>,
    definition_index: usize,
) -> Option<
    Result<
        (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
        IntegerAffineWitnessError,
    >,
> {
    apply_add_inverse(
        defined,
        expression,
        current,
        integer_type,
        coefficient,
        offset,
        landed,
        definition_index,
        wrapping_integer_add,
        |operand, literal| CheckedIntegerEndpointStep::WrappingAddBackward {
            operand: operand.clone(),
            literal,
        },
    )
}

pub(super) fn apply_exact_add_inverse<'a>(
    defined: &'a ScalarTerm,
    expression: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
    landed: Option<&LandedInteger<'_>>,
    definition_index: usize,
) -> Option<
    Result<
        (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
        IntegerAffineWitnessError,
    >,
> {
    apply_add_inverse(
        defined,
        expression,
        current,
        integer_type,
        coefficient,
        offset,
        landed,
        definition_index,
        exact_integer_add,
        |_, literal| CheckedIntegerEndpointStep::Subtract(literal),
    )
}

pub(super) type DefinitionStep<'a> = Result<
    (&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep),
    IntegerAffineWitnessError,
>;

pub(super) fn match_definition_equality<'a>(
    left: &'a ScalarTerm,
    right: &'a ScalarTerm,
    current: &ScalarTerm,
    integer_type: IntegerType,
    coefficient: i128,
    offset: i128,
    landed: Option<&LandedInteger<'_>>,
    index: usize,
) -> Result<(&'a ScalarTerm, i128, i128, bool, CheckedIntegerEndpointStep), IntegerAffineWitnessError>
{
    // Equality axioms are symmetric, so we probe both `(left, right)` and
    // `(right, left)` and fail closed with `AmbiguousDefinition` if more than
    // one orientation or forward/inverse reading matches.
    let mut matched: Option<DefinitionStep<'a>> = None;
    let mut record =
        |candidate: Option<DefinitionStep<'a>>| -> Result<(), IntegerAffineWitnessError> {
            if let Some(step) = candidate {
                if matched.is_some() {
                    return Err(IntegerAffineWitnessError::AmbiguousDefinition(index));
                }
                matched = Some(step);
            }
            Ok(())
        };
    for (first, second) in [(left, right), (right, left)] {
        if !matches!(first, ScalarTerm::Value { .. }) {
            continue;
        }
        match second {
            ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. } => {
                record(apply_shift_definition(
                    first,
                    second,
                    current,
                    integer_type,
                    landed,
                    index,
                ))?;
            }
            ScalarTerm::ExactIntegerAdd { .. } => {
                record(apply_definition(
                    first,
                    second,
                    current,
                    integer_type,
                    coefficient,
                    offset,
                    landed,
                ))?;
                if first == current {
                    record(apply_exact_add_inverse(
                        first,
                        second,
                        current,
                        integer_type,
                        coefficient,
                        offset,
                        landed,
                        index,
                    ))?;
                }
            }
            ScalarTerm::WrappingIntegerAdd { .. } => {
                record(apply_definition(
                    first,
                    second,
                    current,
                    integer_type,
                    coefficient,
                    offset,
                    landed,
                ))?;
                if first == current {
                    record(apply_wrapping_add_inverse(
                        first,
                        second,
                        current,
                        integer_type,
                        coefficient,
                        offset,
                        landed,
                        index,
                    ))?;
                }
            }
            ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. } => {
                record(apply_definition(
                    first,
                    second,
                    current,
                    integer_type,
                    coefficient,
                    offset,
                    landed,
                ))?;
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {}
        }
    }
    matched.ok_or(IntegerAffineWitnessError::DefinitionShapeMismatch(index))?
}
