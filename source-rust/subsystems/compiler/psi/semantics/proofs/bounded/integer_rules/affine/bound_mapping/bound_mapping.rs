use crate::integer_rules::fixed_integer::{
    fixed_integer_as_i128, fixed_integer_term, integer_value_as_i128,
};
use crate::integer_rules::integer_affine::CheckedIntegerAffineForm;
use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition,
    ScalarTerm, ScalarType,
};

#[path = "relative_translation/relative_translation.rs"]
mod relative_translation;

pub fn check_integer_affine_bound_conversion(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
    conclusion: &Proposition,
) -> Result<(), IntegerAffineBoundConversionError> {
    if let Some(required) = form.multiple_remainder_bounds() {
        return super::remainder::check_multiple_bound(form, required, root_bound, conclusion);
    }
    let expected = map_integer_affine_bound(form, root_bound);
    if expected
        .as_ref()
        .is_ok_and(|expected| conclusion == expected)
    {
        return Ok(());
    }
    if map_integer_affine_bound_with_remainder_policy(
        form,
        root_bound,
        RemainderUpperBound::TotalImage,
    )
    .as_ref()
    .is_ok_and(|legacy| conclusion == legacy)
    {
        return Ok(());
    }
    expected?;
    Err(IntegerAffineBoundConversionError::ConclusionMismatch)
}

#[derive(Clone, Copy)]
enum RemainderUpperBound {
    DividendIntersection,
    TotalImage,
}

pub fn map_integer_affine_bound(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    map_integer_affine_bound_with_remainder_policy(
        form,
        root_bound,
        RemainderUpperBound::DividendIntersection,
    )
}

#[derive(Clone, Copy)]
enum BoundRoute {
    Remainder,
    RemainderWithinDividend,
    QuotientAtMostDividend,
    MultipleRemainder,
    CorrelatedAdd,
    CorrelatedSubtract,
    CorrelatedMultiply,
    DirectAdd,
    DirectSubtract,
    DirectMultiply,
    DirectDivide,
    DirectShift,
    Chain,
}

fn bound_route(form: &CheckedIntegerAffineForm) -> BoundRoute {
    match form.endpoint_steps.as_slice() {
        [CheckedIntegerEndpointStep::CorrelatedUnsignedRemainder]
        | [CheckedIntegerEndpointStep::CorrelatedSignedRemainder { .. }] => BoundRoute::Remainder,
        [CheckedIntegerEndpointStep::RemainderWithinDividend { .. }] => {
            BoundRoute::RemainderWithinDividend
        }
        [CheckedIntegerEndpointStep::QuotientAtMostDividend { .. }] => {
            BoundRoute::QuotientAtMostDividend
        }
        [CheckedIntegerEndpointStep::MultipleRemainder { .. }] => BoundRoute::MultipleRemainder,
        [CheckedIntegerEndpointStep::CorrelatedAdd { .. }] => BoundRoute::CorrelatedAdd,
        [CheckedIntegerEndpointStep::CorrelatedSubtractLower]
        | [CheckedIntegerEndpointStep::CorrelatedSubtractUpper]
        | [CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract] => {
            BoundRoute::CorrelatedSubtract
        }
        [CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum]
        | [CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum] => BoundRoute::CorrelatedMultiply,
        [] => match form.target() {
            ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. } => BoundRoute::DirectAdd,
            ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. } => BoundRoute::DirectSubtract,
            ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. } => BoundRoute::DirectMultiply,
            ScalarTerm::ExactIntegerDivide { .. } => BoundRoute::DirectDivide,
            ScalarTerm::ExactIntegerShiftLeft { .. } => BoundRoute::DirectShift,
            _ => BoundRoute::Chain,
        },
        _ => BoundRoute::Chain,
    }
}

struct ChainWalk {
    mapped: i128,
    reverses_order: bool,
    required_evidence: Vec<Proposition>,
}

fn walk_endpoint_steps(
    form: &CheckedIntegerAffineForm,
    strict: bool,
    root_is_lower_endpoint: bool,
    bound: &ScalarTerm,
    remainder_upper_bound: RemainderUpperBound,
) -> Result<ChainWalk, IntegerAffineBoundConversionError> {
    let mut mapped = fixed_integer_as_i128(bound, form.integer_type())
        .ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)?;
    let mut reverses_order = false;
    let mut required_evidence = Vec::new();
    for step in &form.endpoint_steps {
        let current_is_lower = root_is_lower_endpoint ^ reverses_order;
        if strict && !step.preserves_strict_endpoint() {
            return Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation);
        }
        mapped = match step {
            CheckedIntegerEndpointStep::Add(value) => mapped.checked_add(*value),
            CheckedIntegerEndpointStep::SaturatingAdd(value) => {
                let minimum = form
                    .integer_type()
                    .minimum_value()
                    .and_then(integer_value_as_i128)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
                let maximum = form
                    .integer_type()
                    .maximum_value()
                    .and_then(integer_value_as_i128)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
                mapped
                    .checked_add(*value)
                    .map(|endpoint| endpoint.clamp(minimum, maximum))
            }
            CheckedIntegerEndpointStep::Subtract(value) => mapped.checked_sub(*value),
            CheckedIntegerEndpointStep::Multiply(value) => {
                if *value < 0 {
                    reverses_order = !reverses_order;
                }
                mapped.checked_mul(*value)
            }
            CheckedIntegerEndpointStep::Divide(value) => {
                if *value < 0 {
                    reverses_order = !reverses_order;
                }
                mapped.checked_div(*value)
            }
            CheckedIntegerEndpointStep::Remainder(value) => {
                let magnitude = value
                    .checked_abs()
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                Some(
                    if current_is_lower && form.integer_type().sign() == IntegerSign::Signed {
                        if mapped >= 0 {
                            0
                        } else {
                            1_i128
                                .checked_sub(magnitude)
                                .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                        }
                    } else if current_is_lower
                        || (form.integer_type().sign() == IntegerSign::Signed && mapped <= 0)
                    {
                        0
                    } else {
                        let image_maximum = magnitude
                            .checked_sub(1)
                            .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
                        if form.integer_type().sign() == IntegerSign::Unsigned
                            && matches!(
                                remainder_upper_bound,
                                RemainderUpperBound::DividendIntersection
                            )
                        {
                            mapped.min(image_maximum)
                        } else {
                            image_maximum
                        }
                    },
                )
            }
            CheckedIntegerEndpointStep::ShiftLeft(count) => mapped.checked_mul(
                1_i128
                    .checked_shl(*count)
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?,
            ),
            CheckedIntegerEndpointStep::ShiftRight(count) => Some(mapped >> count),
            CheckedIntegerEndpointStep::BitwiseAndMask(mask) => {
                Some(if current_is_lower { 0 } else { *mask })
            }
            CheckedIntegerEndpointStep::BitwiseOrLiteralImage(literal) => {
                Some(if current_is_lower {
                    mapped
                } else if mapped < 0 {
                    -1
                } else {
                    bitwise_or_image_maximum(mapped, *literal)
                        .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                })
            }
            CheckedIntegerEndpointStep::WrappingAdd { operand, literal } => {
                if wrapping_side_needs_evidence(current_is_lower, *literal) {
                    push_wrapping_evidence(
                        &mut required_evidence,
                        form.integer_type(),
                        operand,
                        *literal,
                    )?;
                }
                mapped.checked_add(*literal)
            }
            CheckedIntegerEndpointStep::WrappingAddBackward { operand, literal } => {
                if wrapping_side_needs_evidence(!current_is_lower, *literal) {
                    push_wrapping_evidence(
                        &mut required_evidence,
                        form.integer_type(),
                        operand,
                        *literal,
                    )?;
                }
                mapped.checked_sub(*literal)
            }
            CheckedIntegerEndpointStep::CorrelatedAdd { .. }
            | CheckedIntegerEndpointStep::CorrelatedSubtractLower
            | CheckedIntegerEndpointStep::CorrelatedSubtractUpper
            | CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract
            | CheckedIntegerEndpointStep::CorrelatedUnsignedRemainder
            | CheckedIntegerEndpointStep::CorrelatedSignedRemainder { .. }
            | CheckedIntegerEndpointStep::RemainderWithinDividend { .. }
            | CheckedIntegerEndpointStep::QuotientAtMostDividend { .. }
            | CheckedIntegerEndpointStep::MultipleRemainder { .. }
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum
            | CheckedIntegerEndpointStep::CorrelatedMultiplyMaximum => {
                return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
            }
        }
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
    }
    Ok(ChainWalk {
        mapped,
        reverses_order,
        required_evidence,
    })
}

fn map_integer_affine_bound_with_remainder_policy(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
    remainder_upper_bound: RemainderUpperBound,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    match bound_route(form) {
        BoundRoute::Remainder => return super::remainder::map_bound(form, root_bound),
        BoundRoute::RemainderWithinDividend => {
            return super::remainder::map_dividend_bound(form, root_bound);
        }
        BoundRoute::QuotientAtMostDividend => {
            return super::remainder::map_quotient_relation(form, root_bound);
        }
        BoundRoute::MultipleRemainder => {
            return super::remainder::map_multiple_bound(form, root_bound);
        }
        BoundRoute::CorrelatedAdd => return map_correlated_add_bound(form, root_bound),
        BoundRoute::CorrelatedSubtract => {
            return map_correlated_subtract_bound(form, root_bound);
        }
        BoundRoute::CorrelatedMultiply => {
            return map_correlated_multiply_bound(form, root_bound);
        }
        BoundRoute::DirectAdd => return map_direct_add_bound(form, root_bound),
        BoundRoute::DirectSubtract => return map_direct_subtract_bound(form, root_bound),
        BoundRoute::DirectMultiply => return map_direct_multiply_bound(form, root_bound),
        BoundRoute::DirectDivide => return map_direct_divide_bound(form, root_bound),
        BoundRoute::DirectShift => return map_direct_shift_left_bound(form, root_bound),
        BoundRoute::Chain => {}
    }
    let ChainRootBound {
        strict,
        bound,
        root_is_lower_endpoint,
        evidence_members,
    } = destructure_chain_root_bound(form, root_bound)?;
    if relative_translation::applies(form, strict, bound) {
        return relative_translation::map(form, &evidence_members);
    }
    let mut walk = walk_endpoint_steps(
        form,
        strict,
        root_is_lower_endpoint,
        bound,
        remainder_upper_bound,
    )?;
    for member in evidence_members {
        let Some(position) = walk
            .required_evidence
            .iter()
            .position(|required| required == member)
        else {
            return Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected);
        };
        walk.required_evidence.remove(position);
    }
    if !walk.required_evidence.is_empty() {
        return Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing);
    }
    let mapped = fixed_integer_term(form.integer_type(), walk.mapped)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;

    let target_is_left = if walk.reverses_order {
        root_is_lower_endpoint
    } else {
        !root_is_lower_endpoint
    };
    Ok(match (strict, target_is_left) {
        (false, true) => Proposition::LessOrEqual(form.target().clone(), mapped),
        (false, false) => Proposition::LessOrEqual(mapped, form.target().clone()),
        (true, true) => Proposition::LessThan(form.target().clone(), mapped),
        (true, false) => Proposition::LessThan(mapped, form.target().clone()),
    })
}

struct ChainRootBound<'a> {
    strict: bool,
    bound: &'a ScalarTerm,
    root_is_lower_endpoint: bool,
    evidence_members: Vec<&'a Proposition>,
}

fn destructure_chain_root_bound<'a>(
    form: &CheckedIntegerAffineForm,
    root_bound: &'a Proposition,
) -> Result<ChainRootBound<'a>, IntegerAffineBoundConversionError> {
    let (relation, evidence_members) = match root_bound {
        Proposition::Conjunction(members) => {
            let Some((relation, evidence)) = members.split_first() else {
                return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual);
            };
            (relation, evidence.iter().collect::<Vec<_>>())
        }
        _ => (root_bound, Vec::new()),
    };
    let (strict, bound_left, bound_right) = match relation {
        Proposition::LessOrEqual(left, right) => (false, left, right),
        Proposition::LessThan(left, right) => (true, left, right),
        _ => return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual),
    };
    let (bound, root_is_lower_endpoint) = if bound_left == form.root() {
        (bound_right, false)
    } else if bound_right == form.root() {
        (bound_left, true)
    } else {
        return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
    };
    Ok(ChainRootBound {
        strict,
        bound,
        root_is_lower_endpoint,
        evidence_members,
    })
}

pub fn integer_affine_wrapping_evidence(
    form: &CheckedIntegerAffineForm,
    relation: &Proposition,
) -> Result<Vec<Proposition>, IntegerAffineBoundConversionError> {
    let ChainRootBound {
        strict,
        bound,
        root_is_lower_endpoint,
        evidence_members,
    } = destructure_chain_root_bound(form, relation)?;
    if !evidence_members.is_empty() {
        return Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected);
    }
    if relative_translation::applies(form, strict, bound) {
        return relative_translation::evidence(form);
    }
    let BoundRoute::Chain = bound_route(form) else {
        return Ok(Vec::new());
    };
    Ok(walk_endpoint_steps(
        form,
        strict,
        root_is_lower_endpoint,
        bound,
        RemainderUpperBound::DividendIntersection,
    )?
    .required_evidence)
}

fn wrapping_side_needs_evidence(current_is_lower: bool, literal: i128) -> bool {
    (literal > 0 && current_is_lower) || (literal < 0 && !current_is_lower)
}

fn push_wrapping_evidence(
    required_evidence: &mut Vec<Proposition>,
    integer_type: IntegerType,
    operand: &ScalarTerm,
    literal: i128,
) -> Result<(), IntegerAffineBoundConversionError> {
    let maximum = integer_type
        .maximum_value()
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let evidence = match maximum {
        IntegerValue::Unsigned(_) if literal < 0 => {
            let floor =
                ScalarTerm::integer(integer_type, IntegerValue::Unsigned(literal.unsigned_abs()))
                    .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
            Proposition::LessOrEqual(floor, operand.clone())
        }
        IntegerValue::Unsigned(maximum) => {
            let headroom = maximum
                .checked_sub(u128::try_from(literal).unwrap_or(u128::MAX))
                .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
            let bound = ScalarTerm::integer(integer_type, IntegerValue::Unsigned(headroom))
                .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
            Proposition::LessOrEqual(operand.clone(), bound)
        }
        IntegerValue::Signed(maximum) => {
            let Some(IntegerValue::Signed(minimum)) = integer_type.minimum_value() else {
                return Err(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier);
            };
            let signed_bound = |value: Option<i128>| {
                value
                    .and_then(|value| {
                        ScalarTerm::integer(integer_type, IntegerValue::Signed(value)).ok()
                    })
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
            };
            if literal > 0 {
                Proposition::LessOrEqual(
                    operand.clone(),
                    signed_bound(maximum.checked_sub(literal))?,
                )
            } else {
                Proposition::LessOrEqual(
                    signed_bound(minimum.checked_sub(literal))?,
                    operand.clone(),
                )
            }
        }
    };
    if !required_evidence.contains(&evidence) {
        required_evidence.push(evidence);
    }
    Ok(())
}

fn map_correlated_add_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let ScalarTerm::ExactIntegerAdd { left, right, .. } = form.target() else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    let [CheckedIntegerEndpointStep::CorrelatedAdd { endpoint }] = form.endpoint_steps.as_slice()
    else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    let lower = match evidence {
        Proposition::LessOrEqual(low, high) if low == form.root() && high == left.as_ref() => true,
        Proposition::LessOrEqual(low, high) if high == form.root() && low == left.as_ref() => false,
        _ => return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
    };
    let sum = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectAddEvidenceMismatch,
        |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right)),
    )?;
    let endpoint = direct_math_leaf(endpoint, form.integer_type())
        .ok_or(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)?;
    Ok(if lower {
        Proposition::IntegerMathLessOrEqual(endpoint, sum)
    } else {
        Proposition::IntegerMathLessOrEqual(sum, endpoint)
    })
}

fn map_correlated_subtract_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let ScalarTerm::ExactIntegerSubtract { left, right, .. } = form.target() else {
        return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
    };
    let lower = matches!(
        form.endpoint_steps.as_slice(),
        [CheckedIntegerEndpointStep::CorrelatedSubtractLower]
            | [CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract]
    );
    let unsigned = matches!(
        form.endpoint_steps.as_slice(),
        [CheckedIntegerEndpointStep::CorrelatedUnsignedSubtract]
    );
    let expected = if unsigned {
        Proposition::LessOrEqual(right.as_ref().clone(), left.as_ref().clone())
    } else if lower {
        Proposition::LessOrEqual(form.root().clone(), left.as_ref().clone())
    } else {
        Proposition::LessOrEqual(left.as_ref().clone(), form.root().clone())
    };
    if evidence != &expected {
        return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
    }
    let difference = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch,
        |left, right| IntegerMathTerm::Subtract(Box::new(left), Box::new(right)),
    )?;
    carrier_endpoint_image(form, difference, lower)
}

fn map_correlated_multiply_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let ScalarTerm::ExactIntegerMultiply { left, right, .. } = form.target() else {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    };
    let Proposition::Conjunction(parts) = evidence else {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    };
    let [sign_evidence, bound_evidence] = parts.as_slice() else {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    };
    // `i1` holds neither 1 nor -2, so no sign premise names its operand and the rule
    // declines below.
    let one = ScalarTerm::integer(form.integer_type(), form.integer_type().one()).ok();
    let positive = one
        .is_some_and(|one| sign_evidence == &Proposition::LessOrEqual(one, right.as_ref().clone()));
    let negative_two = ScalarTerm::integer(form.integer_type(), IntegerValue::Signed(-2)).ok();
    let negative = negative_two.is_some_and(|negative_two| {
        sign_evidence == &Proposition::LessOrEqual(right.as_ref().clone(), negative_two)
    });
    if !positive && !negative {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let endpoint_minimum = matches!(
        form.endpoint_steps.as_slice(),
        [CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum]
    );
    let lower = endpoint_minimum;
    let expected_bound = if lower == positive {
        Proposition::LessOrEqual(form.root().clone(), left.as_ref().clone())
    } else {
        Proposition::LessOrEqual(left.as_ref().clone(), form.root().clone())
    };
    if bound_evidence != &expected_bound {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let product = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch,
        |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right)),
    )?;
    carrier_endpoint_image(form, product, lower)
}

fn carrier_bound_proposition(
    target: &ScalarTerm,
    scalar_type: IntegerType,
    bound: IntegerValue,
    lower: bool,
    overflow_error: IntegerAffineBoundConversionError,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let literal = ScalarTerm::integer(scalar_type, bound).map_err(|_| overflow_error)?;
    Ok(if lower {
        Proposition::LessOrEqual(literal, target.clone())
    } else {
        Proposition::LessOrEqual(target.clone(), literal)
    })
}

fn extract_four_bound_corners(
    form: &CheckedIntegerAffineForm,
    left: &ScalarTerm,
    right: &ScalarTerm,
    evidence: &Proposition,
    mismatch: IntegerAffineBoundConversionError,
) -> Result<
    (
        bool,
        IntegerMathLiteral,
        IntegerMathLiteral,
        IntegerMathLiteral,
        IntegerMathLiteral,
    ),
    IntegerAffineBoundConversionError,
> {
    let Proposition::Conjunction(parts) = evidence else {
        return Err(mismatch);
    };
    let [left_first, left_second, right_first, right_second] = parts.as_slice() else {
        return Err(mismatch);
    };
    let left_first = direct_operand_endpoint(left, left_first, form.integer_type())?;
    let left_second = direct_operand_endpoint(left, left_second, form.integer_type())?;
    let right_first = direct_operand_endpoint(right, right_first, form.integer_type())?;
    let right_second = direct_operand_endpoint(right, right_second, form.integer_type())?;
    let pair_orientation = |first: &DirectAddEndpoint,
                            second: &DirectAddEndpoint|
     -> Result<Option<bool>, IntegerAffineBoundConversionError> {
        match (first.orientation(), second.orientation()) {
            (Some(first), Some(second)) if first != second => Ok(Some(first)),
            (Some(first), None) if matches!(second, DirectAddEndpoint::Carrier) => Ok(Some(first)),
            (None, Some(second)) if matches!(first, DirectAddEndpoint::Carrier) => {
                Ok(Some(!second))
            }
            (None, None)
                if matches!(
                    (first, second),
                    (DirectAddEndpoint::Exact(left), DirectAddEndpoint::Exact(right)) if left == right
                ) || matches!(
                    (first, second),
                    (DirectAddEndpoint::Carrier, DirectAddEndpoint::Carrier)
                ) =>
            {
                Ok(None)
            }
            _ => Err(mismatch.clone()),
        }
    };
    let left_orientation = pair_orientation(&left_first, &left_second)?;
    let right_orientation = pair_orientation(&right_first, &right_second)?;
    let lower = match (left_orientation, right_orientation) {
        (Some(left), Some(right)) if left == right => left,
        (Some(left), None) => left,
        (None, Some(right)) => right,
        _ => return Err(mismatch),
    };
    let (left_lower, left_upper, right_lower, right_upper) = if lower {
        (
            left_first.literal(form.integer_type(), true)?,
            left_second.literal(form.integer_type(), false)?,
            right_first.literal(form.integer_type(), true)?,
            right_second.literal(form.integer_type(), false)?,
        )
    } else {
        (
            left_second.literal(form.integer_type(), true)?,
            left_first.literal(form.integer_type(), false)?,
            right_second.literal(form.integer_type(), true)?,
            right_first.literal(form.integer_type(), false)?,
        )
    };
    Ok((lower, left_lower, left_upper, right_lower, right_upper))
}

fn map_direct_add_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    if let ScalarTerm::WrappingIntegerAdd {
        scalar_type,
        left,
        right,
    } = form.target()
    {
        if *scalar_type != form.integer_type() {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        let (lower, left_lower, left_upper, right_lower, right_upper) = extract_four_bound_corners(
            form,
            left,
            right,
            evidence,
            IntegerAffineBoundConversionError::DirectAddEvidenceMismatch,
        )?;
        let low = add_math_literals(left_lower, right_lower)?
            .as_integer_value(*scalar_type)
            .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)?;
        let high = add_math_literals(left_upper, right_upper)?
            .as_integer_value(*scalar_type)
            .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)?;
        return carrier_bound_proposition(
            form.target(),
            *scalar_type,
            if lower { low } else { high },
            lower,
            IntegerAffineBoundConversionError::DirectAddBoundOverflow,
        );
    }
    let Proposition::Conjunction(parts) = evidence else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    let [left_evidence, right_evidence] = parts.as_slice() else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    let (scalar_type, left, right, saturating) = match form.target() {
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, false),
        ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, true),
        _ => return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
    };
    if scalar_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    }
    let left_endpoint = direct_operand_endpoint(left, left_evidence, form.integer_type())?;
    let right_endpoint = direct_operand_endpoint(right, right_evidence, form.integer_type())?;
    let lower = match (left_endpoint.orientation(), right_endpoint.orientation()) {
        (Some(left), Some(right)) if left == right => left,
        (None, Some(right)) => right,
        (Some(left), None) => left,
        (None, None) => {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        _ => return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
    };
    let left_bound = left_endpoint.literal(form.integer_type(), lower)?;
    let right_bound = right_endpoint.literal(form.integer_type(), lower)?;
    if saturating {
        let clamped = saturating_add_math_literals(left_bound, right_bound, scalar_type)?;
        return carrier_bound_proposition(
            form.target(),
            scalar_type,
            clamped,
            lower,
            IntegerAffineBoundConversionError::DirectAddBoundOverflow,
        );
    }
    let bound = add_math_literals(left_bound, right_bound)?;
    let sum = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectAddEvidenceMismatch,
        |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right)),
    )?;
    Ok(literal_endpoint_image(sum, bound, lower))
}

fn map_direct_subtract_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    if let ScalarTerm::WrappingIntegerSubtract {
        scalar_type,
        left,
        right,
    } = form.target()
    {
        if *scalar_type != form.integer_type() {
            return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
        }
        let (lower, left_lower, left_upper, right_lower, right_upper) = extract_four_bound_corners(
            form,
            left,
            right,
            evidence,
            IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch,
        )?;
        let low = subtract_math_literals(left_lower, right_upper)?
            .as_integer_value(*scalar_type)
            .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)?;
        let high = subtract_math_literals(left_upper, right_lower)?
            .as_integer_value(*scalar_type)
            .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)?;
        return carrier_bound_proposition(
            form.target(),
            *scalar_type,
            if lower { low } else { high },
            lower,
            IntegerAffineBoundConversionError::DirectSubtractBoundOverflow,
        );
    }
    let Proposition::Conjunction(parts) = evidence else {
        return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
    };
    let [left_evidence, right_evidence] = parts.as_slice() else {
        return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
    };
    let (scalar_type, left, right, saturating) = match form.target() {
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, false),
        ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, true),
        _ => return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch),
    };
    if scalar_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
    }
    let left_endpoint = direct_operand_endpoint(left, left_evidence, form.integer_type())?;
    let right_endpoint = direct_operand_endpoint(right, right_evidence, form.integer_type())?;
    let lower = match (left_endpoint.orientation(), right_endpoint.orientation()) {
        (Some(left), Some(right)) if left != right => left,
        (None, Some(right)) => !right,
        (Some(left), None) => left,
        (None, None)
            if matches!(
                (&left_endpoint, &right_endpoint),
                (DirectAddEndpoint::Exact(left), DirectAddEndpoint::Carrier)
                    if left.as_integer_value(form.integer_type())
                        == form.integer_type().maximum_value()
                        && form.integer_type().maximum_value().is_some()
            ) =>
        {
            true
        }
        (None, None)
            if matches!(
                (&left_endpoint, &right_endpoint),
                (DirectAddEndpoint::Exact(left), DirectAddEndpoint::Carrier)
                    if left.as_integer_value(form.integer_type())
                        == form.integer_type().minimum_value()
                        && form.integer_type().minimum_value().is_some()
            ) =>
        {
            false
        }
        (None, None) => {
            return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
        }
        _ => return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch),
    };
    let left_bound = left_endpoint.literal(form.integer_type(), lower)?;
    let right_bound = right_endpoint.literal(form.integer_type(), !lower)?;
    if saturating {
        let clamped = saturating_subtract_math_literals(left_bound, right_bound, scalar_type)?;
        return carrier_bound_proposition(
            form.target(),
            scalar_type,
            clamped,
            lower,
            IntegerAffineBoundConversionError::DirectSubtractBoundOverflow,
        );
    }
    let bound = subtract_math_literals(left_bound, right_bound)?;
    let difference = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch,
        |left, right| IntegerMathTerm::Subtract(Box::new(left), Box::new(right)),
    )?;
    Ok(literal_endpoint_image(difference, bound, lower))
}

fn map_direct_multiply_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let (scalar_type, left, right, wrapping, saturating) = match form.target() {
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, false, false),
        ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, true, false),
        ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left, right, false, true),
        _ => return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch),
    };
    if scalar_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let (lower, left_lower, left_upper, right_lower, right_upper) = extract_four_bound_corners(
        form,
        left,
        right,
        evidence,
        IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch,
    )?;
    if saturating {
        let corners = [
            saturating_multiply_math_literals(left_lower, right_lower, scalar_type)?,
            saturating_multiply_math_literals(left_lower, right_upper, scalar_type)?,
            saturating_multiply_math_literals(left_upper, right_lower, scalar_type)?,
            saturating_multiply_math_literals(left_upper, right_upper, scalar_type)?,
        ];
        let chosen = corners
            .into_iter()
            .reduce(|current, candidate| {
                let ord = scalar_type.compare(candidate, current);
                if (lower && ord == Some(std::cmp::Ordering::Less))
                    || (!lower && ord == Some(std::cmp::Ordering::Greater))
                {
                    candidate
                } else {
                    current
                }
            })
            .expect("four product corners");
        return carrier_bound_proposition(
            form.target(),
            scalar_type,
            chosen,
            lower,
            IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow,
        );
    }
    let products = [
        multiply_math_literals(left_lower, right_lower)?,
        multiply_math_literals(left_lower, right_upper)?,
        multiply_math_literals(left_upper, right_lower)?,
        multiply_math_literals(left_upper, right_upper)?,
    ];
    if wrapping
        && products
            .iter()
            .any(|corner| corner.as_integer_value(scalar_type).is_none())
    {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow);
    }
    let bound = products
        .into_iter()
        .reduce(|current, candidate| {
            if (lower && math_literal_less(candidate, current))
                || (!lower && math_literal_less(current, candidate))
            {
                candidate
            } else {
                current
            }
        })
        .expect("four product corners");
    if wrapping {
        let bound = bound
            .as_integer_value(scalar_type)
            .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
        return carrier_bound_proposition(
            form.target(),
            scalar_type,
            bound,
            lower,
            IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow,
        );
    }
    let product = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch,
        |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right)),
    )?;
    Ok(literal_endpoint_image(product, bound, lower))
}

fn map_direct_divide_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let ScalarTerm::ExactIntegerDivide {
        scalar_type,
        left,
        right,
    } = form.target()
    else {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    };
    if *scalar_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let (lower, left_lower, left_upper, right_lower, right_upper) = extract_four_bound_corners(
        form,
        left,
        right,
        evidence,
        IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch,
    )?;
    let zero = IntegerMathLiteral::new(false, 0)
        .map_err(|_| IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
    // Truncating division is monotone on `[left_lower, left_upper] x [right_lower, right_upper]`
    // only when the divisor interval excludes zero (`0 < right_lower` or `right_upper < 0`).
    if !math_literal_less(zero, right_lower) && !math_literal_less(right_upper, zero) {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let quotients = [
        divide_math_literals(left_lower, right_lower)?,
        divide_math_literals(left_lower, right_upper)?,
        divide_math_literals(left_upper, right_lower)?,
        divide_math_literals(left_upper, right_upper)?,
    ];
    // Reject signed `MIN / -1` (any corner whose quotient overflows the carrier).
    if quotients
        .iter()
        .any(|corner| corner.as_integer_value(*scalar_type).is_none())
    {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow);
    }
    let bound = quotients
        .into_iter()
        .reduce(|current, candidate| {
            if (lower && math_literal_less(candidate, current))
                || (!lower && math_literal_less(current, candidate))
            {
                candidate
            } else {
                current
            }
        })
        .expect("four quotient corners")
        .as_integer_value(*scalar_type)
        .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
    carrier_bound_proposition(
        form.target(),
        *scalar_type,
        bound,
        lower,
        IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow,
    )
}

enum DirectAddEndpoint {
    Exact(IntegerMathLiteral),
    Oriented {
        literal: IntegerMathLiteral,
        lower: bool,
    },
    Carrier,
}

impl DirectAddEndpoint {
    fn orientation(&self) -> Option<bool> {
        match self {
            Self::Oriented { lower, .. } => Some(*lower),
            Self::Exact(_) | Self::Carrier => None,
        }
    }

    /// A carrier endpoint exists only at a closed width.
    fn literal(
        &self,
        integer_type: IntegerType,
        lower: bool,
    ) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
        match self {
            Self::Exact(literal) | Self::Oriented { literal, .. } => Ok(*literal),
            Self::Carrier => if lower {
                integer_type.minimum_value()
            } else {
                integer_type.maximum_value()
            }
            .map(IntegerMathLiteral::from_integer_value)
            .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier),
        }
    }
}

fn direct_operand_endpoint(
    operand: &ScalarTerm,
    evidence: &Proposition,
    integer_type: IntegerType,
) -> Result<DirectAddEndpoint, IntegerAffineBoundConversionError> {
    if let ScalarTerm::Integer { scalar_type, value } = operand {
        if *scalar_type != integer_type || evidence != &Proposition::Truth {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        return Ok(DirectAddEndpoint::Exact(
            IntegerMathLiteral::from_integer_value(*value),
        ));
    }
    if evidence == &Proposition::Truth {
        return Ok(DirectAddEndpoint::Carrier);
    }
    if let Proposition::Equal(left, right) = evidence {
        let literal = if left == operand {
            right
        } else if right == operand {
            left
        } else {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        };
        let (actual, value) = literal
            .integer_value()
            .ok_or(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)?;
        if actual != integer_type {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        return Ok(DirectAddEndpoint::Exact(
            IntegerMathLiteral::from_integer_value(value),
        ));
    }
    let Proposition::LessOrEqual(left, right) = evidence else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    if left == right {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    }
    let (bound, lower) = if right == operand {
        (left, true)
    } else if left == operand {
        (right, false)
    } else {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    };
    let (actual, value) = bound
        .integer_value()
        .ok_or(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)?;
    if actual != integer_type {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    }
    Ok(DirectAddEndpoint::Oriented {
        literal: IntegerMathLiteral::from_integer_value(value),
        lower,
    })
}

fn add_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let (negative, magnitude) = if left.negative() == right.negative() {
        (
            left.negative(),
            left.magnitude()
                .checked_add(right.magnitude())
                .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)?,
        )
    } else {
        match left.magnitude().cmp(&right.magnitude()) {
            std::cmp::Ordering::Less => (right.negative(), right.magnitude() - left.magnitude()),
            std::cmp::Ordering::Equal => (false, 0),
            std::cmp::Ordering::Greater => (left.negative(), left.magnitude() - right.magnitude()),
        }
    };
    IntegerMathLiteral::new(negative, magnitude)
        .map_err(|_| IntegerAffineBoundConversionError::DirectAddBoundOverflow)
}

fn subtract_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let (negative, magnitude) = if left.negative() != right.negative() {
        (
            left.negative(),
            left.magnitude()
                .checked_add(right.magnitude())
                .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)?,
        )
    } else {
        match left.magnitude().cmp(&right.magnitude()) {
            std::cmp::Ordering::Less => (!left.negative(), right.magnitude() - left.magnitude()),
            std::cmp::Ordering::Equal => (false, 0),
            std::cmp::Ordering::Greater => (left.negative(), left.magnitude() - right.magnitude()),
        }
    };
    IntegerMathLiteral::new(negative, magnitude)
        .map_err(|_| IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)
}

fn multiply_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let magnitude = left
        .magnitude()
        .checked_mul(right.magnitude())
        .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
    IntegerMathLiteral::new(
        magnitude != 0 && left.negative() != right.negative(),
        magnitude,
    )
    .map_err(|_| IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
}

fn clamp_math_literal(
    value: IntegerMathLiteral,
    integer_type: IntegerType,
    overflow_error: IntegerAffineBoundConversionError,
) -> Result<IntegerValue, IntegerAffineBoundConversionError> {
    let min = integer_type
        .minimum_value()
        .ok_or_else(|| overflow_error.clone())?;
    let max = integer_type
        .maximum_value()
        .ok_or_else(|| overflow_error.clone())?;
    let min_math = IntegerMathLiteral::from_integer_value(min);
    let max_math = IntegerMathLiteral::from_integer_value(max);
    if math_literal_less(value, min_math) {
        Ok(min)
    } else if math_literal_less(max_math, value) {
        Ok(max)
    } else {
        value.as_integer_value(integer_type).ok_or(overflow_error)
    }
}

fn saturating_add_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
    integer_type: IntegerType,
) -> Result<IntegerValue, IntegerAffineBoundConversionError> {
    match add_math_literals(left, right) {
        Ok(sum) => clamp_math_literal(
            sum,
            integer_type,
            IntegerAffineBoundConversionError::DirectAddBoundOverflow,
        ),
        Err(_) => {
            if left.negative() {
                integer_type
                    .minimum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)
            } else {
                integer_type
                    .maximum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)
            }
        }
    }
}

fn saturating_subtract_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
    integer_type: IntegerType,
) -> Result<IntegerValue, IntegerAffineBoundConversionError> {
    match subtract_math_literals(left, right) {
        Ok(diff) => clamp_math_literal(
            diff,
            integer_type,
            IntegerAffineBoundConversionError::DirectSubtractBoundOverflow,
        ),
        Err(_) => {
            if left.negative() {
                integer_type
                    .minimum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)
            } else {
                integer_type
                    .maximum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)
            }
        }
    }
}

fn saturating_multiply_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
    integer_type: IntegerType,
) -> Result<IntegerValue, IntegerAffineBoundConversionError> {
    match multiply_math_literals(left, right) {
        Ok(prod) => clamp_math_literal(
            prod,
            integer_type,
            IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow,
        ),
        Err(_) => {
            if left.negative() != right.negative() {
                integer_type
                    .minimum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
            } else {
                integer_type
                    .maximum_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
            }
        }
    }
}

fn divide_math_literals(
    left: IntegerMathLiteral,
    right: IntegerMathLiteral,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let divisor = right.magnitude();
    if divisor == 0 {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let quotient = left.magnitude() / divisor;
    IntegerMathLiteral::new(
        quotient != 0 && left.negative() != right.negative(),
        quotient,
    )
    .map_err(|_| IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
}

fn math_literal_less(left: IntegerMathLiteral, right: IntegerMathLiteral) -> bool {
    match (left.negative(), right.negative()) {
        (true, false) => true,
        (false, true) => false,
        (true, true) => left.magnitude() > right.magnitude(),
        (false, false) => left.magnitude() < right.magnitude(),
    }
}

pub(crate) fn direct_math_leaf(
    term: &ScalarTerm,
    expected: IntegerType,
) -> Option<IntegerMathTerm> {
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(actual),
        } if *actual == expected => Some(IntegerMathTerm::MathValue {
            source_type: expected,
            value: *id,
        }),
        ScalarTerm::Integer { scalar_type, value } if *scalar_type == expected => {
            Some(IntegerMathTerm::literal(*value))
        }
        _ => None,
    }
}

fn directed_op_term(
    form: &CheckedIntegerAffineForm,
    left: &ScalarTerm,
    right: &ScalarTerm,
    error: IntegerAffineBoundConversionError,
    operation: impl FnOnce(IntegerMathTerm, IntegerMathTerm) -> IntegerMathTerm,
) -> Result<IntegerMathTerm, IntegerAffineBoundConversionError> {
    let left = direct_math_leaf(left, form.integer_type()).ok_or(error.clone())?;
    let right = direct_math_leaf(right, form.integer_type()).ok_or(error)?;
    Ok(operation(left, right))
}

fn carrier_endpoint_image(
    form: &CheckedIntegerAffineForm,
    term: IntegerMathTerm,
    lower: bool,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let integer_type = form.integer_type();
    let endpoint = if lower {
        integer_type.minimum_value()
    } else {
        integer_type.maximum_value()
    }
    .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    Ok(if lower {
        Proposition::IntegerMathLessOrEqual(IntegerMathTerm::literal(endpoint), term)
    } else {
        Proposition::IntegerMathLessOrEqual(term, IntegerMathTerm::literal(endpoint))
    })
}

fn literal_endpoint_image(
    term: IntegerMathTerm,
    literal: IntegerMathLiteral,
    lower: bool,
) -> Proposition {
    if lower {
        Proposition::IntegerMathLessOrEqual(IntegerMathTerm::IntegerLiteral(literal), term)
    } else {
        Proposition::IntegerMathLessOrEqual(term, IntegerMathTerm::IntegerLiteral(literal))
    }
}

fn map_direct_shift_left_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let ScalarTerm::ExactIntegerShiftLeft {
        value_type,
        count_type,
        value,
        count,
    } = form.target()
    else {
        return Err(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch);
    };
    let count: &ScalarTerm = count;
    let shifted_operand = direct_math_leaf(value, *value_type)
        .ok_or(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch)?;
    let shifted_count = direct_math_leaf(count, *count_type)
        .ok_or(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch)?;
    let parts = match evidence {
        Proposition::Conjunction(parts) => parts.as_slice(),
        proposition => std::slice::from_ref(proposition),
    };
    let mut root_bound = None;
    let mut exact_count = None;
    let mut count_lower = count_type.sign() == IntegerSign::Unsigned;
    let mut count_upper = None;
    for part in parts {
        match part {
            Proposition::LessOrEqual(left, right)
                if left == form.root() || right == form.root() =>
            {
                if root_bound.replace(part).is_some() {
                    return Err(IntegerAffineBoundConversionError::AmbiguousDirectShiftEvidence);
                }
            }
            Proposition::Equal(left, right) if left == count || right == count => {
                let literal = if left == count { right } else { left };
                let (actual, value) = literal
                    .integer_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch)?;
                if actual != *count_type || exact_count.replace(value).is_some() {
                    return Err(IntegerAffineBoundConversionError::AmbiguousDirectShiftEvidence);
                }
            }
            Proposition::LessOrEqual(left, right) if right == count => {
                let (actual, value) = left
                    .integer_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch)?;
                if actual == *count_type && integer_value_to_u128(value) == Some(0) {
                    count_lower = true;
                }
            }
            Proposition::LessOrEqual(left, right) if left == count => {
                let (actual, value) = right
                    .integer_value()
                    .ok_or(IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch)?;
                if actual != *count_type || count_upper.replace(value).is_some() {
                    return Err(IntegerAffineBoundConversionError::AmbiguousDirectShiftEvidence);
                }
            }
            _ => {
                return Err(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch);
            }
        }
    }
    let root_bound =
        root_bound.ok_or(IntegerAffineBoundConversionError::DirectShiftRootBoundMissing)?;
    let (minimum_count, maximum_count) = if let Some((actual, embedded)) = count.integer_value() {
        if actual != *count_type || exact_count.is_some() || count_upper.is_some() {
            return Err(IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch);
        }
        (embedded, embedded)
    } else if let Some(exact) = exact_count {
        if count_upper.is_some() {
            return Err(IntegerAffineBoundConversionError::AmbiguousDirectShiftEvidence);
        }
        (exact, exact)
    } else if let Some(upper) = count_upper {
        if !count_lower {
            return Err(IntegerAffineBoundConversionError::DirectShiftCountLowerMissing);
        }
        (count_type.zero(), upper)
    } else {
        if !count_lower {
            return Err(IntegerAffineBoundConversionError::DirectShiftCountLowerMissing);
        }
        (
            count_type.zero(),
            count_type
                .maximum_value()
                .ok_or(IntegerAffineBoundConversionError::DirectShiftCountOutsideValueWidth)?,
        )
    };
    let minimum_count = integer_value_to_u128(minimum_count)
        .and_then(|count| u32::try_from(count).ok())
        .filter(|count| {
            form.integer_type()
                .bits()
                .is_some_and(|bits| *count < u32::from(bits))
        })
        .ok_or(IntegerAffineBoundConversionError::DirectShiftCountOutsideValueWidth)?;
    let maximum_count = integer_value_to_u128(maximum_count)
        .and_then(|count| u32::try_from(count).ok())
        .filter(|count| {
            form.integer_type()
                .bits()
                .is_some_and(|bits| *count < u32::from(bits))
        })
        .ok_or(IntegerAffineBoundConversionError::DirectShiftCountOutsideValueWidth)?;
    if minimum_count > maximum_count {
        return Err(IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch);
    }

    let Proposition::LessOrEqual(bound_left, bound_right) = root_bound else {
        return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual);
    };
    let (bound, root_is_lower_endpoint) = if bound_left == form.root() {
        (bound_right, false)
    } else if bound_right == form.root() {
        (bound_left, true)
    } else {
        return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
    };
    let (actual_type, bound) = bound
        .integer_value()
        .ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)?;
    if actual_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral);
    }
    let negative = matches!(bound, IntegerValue::Signed(value) if value < 0);
    let count = match (root_is_lower_endpoint, negative) {
        (true, true) | (false, false) => maximum_count,
        (true, false) | (false, true) => minimum_count,
    };
    let shifted_bound = shift_math_literal(bound, count)?;
    let shifted = IntegerMathTerm::ShiftLeft {
        value: Box::new(shifted_operand),
        count: Box::new(shifted_count),
    };
    Ok(literal_endpoint_image(
        shifted,
        shifted_bound,
        root_is_lower_endpoint,
    ))
}

fn integer_value_to_u128(value: IntegerValue) -> Option<u128> {
    match value {
        IntegerValue::Signed(value) => u128::try_from(value).ok(),
        IntegerValue::Unsigned(value) => Some(value),
    }
}

fn bitwise_or_image_maximum(left_upper: i128, right_upper: i128) -> Option<i128> {
    let wider = left_upper.max(right_upper);
    if wider < 0 {
        return None;
    }
    let width = 128 - (wider as u128).leading_zeros();
    i128::try_from((1_u128 << width) - 1).ok()
}

fn shift_math_literal(
    value: IntegerValue,
    count: u32,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let literal = IntegerMathLiteral::from_integer_value(value);
    let magnitude = literal
        .magnitude()
        .checked_shl(count)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?;
    IntegerMathLiteral::new(literal.negative(), magnitude)
        .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOverflow)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerAffineBoundConversionError {
    RootBoundNotLessOrEqual,
    RootBoundMismatch,
    RootBoundNotTypedLiteral,
    MappedBoundOverflow,
    MappedBoundOutsideCarrier,
    TruthRootWithoutTotalImage,
    NonTotalDivisionImage,
    DirectShiftEvidenceMismatch,
    DirectShiftRootBoundMissing,
    DirectShiftCountEvidenceMismatch,
    DirectShiftCountLowerMissing,
    DirectShiftCountOutsideValueWidth,
    AmbiguousDirectShiftEvidence,
    DirectAddEvidenceMismatch,
    DirectAddBoundOverflow,
    DirectSubtractEvidenceMismatch,
    DirectSubtractBoundOverflow,
    DirectMultiplyEvidenceMismatch,
    DirectMultiplyBoundOverflow,
    StrictBoundNotTranslation,
    NonProgressingTranslation,
    WrappingEvidenceMissing,
    WrappingEvidenceUnexpected,
    ConclusionMismatch,
}

crate::debug_display!(IntegerAffineBoundConversionError);

impl std::error::Error for IntegerAffineBoundConversionError {}
