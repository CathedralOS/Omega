// Bound-mapping engine for `CheckedIntegerAffineForm` witnesses.
//
// We dispatch each checked affine form through `bound_route` to its exact
// mapping rule: remainder/quotient/multiple-remainder (`super::remainder`),
// correlated add/subtract/multiply, direct exact/wrapping/saturating binary
// operations (2-endpoint or 4-corner interval images), direct shifts, bitwise
// prefix images (`super::bitwise_prefix`), relative additive translation
// (`relative_translation`), or the general endpoint-step chain
// (`walk_endpoint_steps`). As we walk a chain, we track order reversal across
// negative multiplications/divisions and collect every wrapping headroom guard
// that `integer_affine_wrapping_evidence` expects in the root conjunction.

// Scope boundary: we compute only the exact image determined by the witness
// and root premise — never silently relaxing a tighter bound to a looser one
// (callers compose order transitivity explicitly). Wrapping additive and
// multiply bounds require both ends of the interval to fit in the carrier so
// wraparound cannot invert the bound.

// Provenance: unit tests live in `../tests/bound_mapping.rs` and
// `relative_translation/tests.rs`.

use crate::integer_rules::integer_affine::CheckedIntegerAffineForm;
use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use bignum::BigInt;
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
    let expected = map_integer_affine_bound(form, root_bound)?;
    if conclusion == &expected {
        return Ok(());
    }
    Err(IntegerAffineBoundConversionError::ConclusionMismatch)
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
    DirectWrappingAdditive,
    DirectMultiply,
    DirectDivision,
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
            ScalarTerm::ExactIntegerAdd { .. } | ScalarTerm::SaturatingIntegerAdd { .. } => {
                BoundRoute::DirectAdd
            }
            ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. } => BoundRoute::DirectSubtract,
            ScalarTerm::WrappingIntegerAdd { .. } | ScalarTerm::WrappingIntegerSubtract { .. } => {
                BoundRoute::DirectWrappingAdditive
            }
            ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. } => BoundRoute::DirectMultiply,
            ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. } => BoundRoute::DirectDivision,
            ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. } => BoundRoute::DirectShift,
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
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => BoundRoute::Chain,
        },
        _ => BoundRoute::Chain,
    }
}

struct ChainWalk {
    mapped: BigInt,
    reverses_order: bool, // Flips whenever a step multiplies or divides by a negative literal.
    required_evidence: Vec<Proposition>, // Wrapping headroom guards that must match the root conjunction.
}

fn walk_endpoint_steps(
    form: &CheckedIntegerAffineForm,
    strict: bool,
    root_is_lower_endpoint: bool,
    bound: &ScalarTerm,
) -> Result<ChainWalk, IntegerAffineBoundConversionError> {
    let (integer, mut mapped) = bound
        .integer_big()
        .filter(|(integer, _)| *integer == form.integer_type())
        .ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)?;
    let mut reverses_order = false;
    let mut required_evidence = Vec::new();
    for step in &form.endpoint_steps {
        let current_is_lower = root_is_lower_endpoint ^ reverses_order;
        if strict && !step.preserves_strict_endpoint() {
            return Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation);
        }
        mapped = match step {
            CheckedIntegerEndpointStep::Add(value) => mapped.add(&BigInt::from_i128(*value)),
            CheckedIntegerEndpointStep::SaturatingAdd(value) => {
                mapped.add(&BigInt::from_i128(*value)).clamp(
                    integer
                        .minimum_big()
                        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?,
                    integer
                        .maximum_big()
                        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?,
                )
            }
            CheckedIntegerEndpointStep::Subtract(value) => mapped.sub(&BigInt::from_i128(*value)),
            CheckedIntegerEndpointStep::Multiply(value) => {
                reverses_order ^= *value < 0;
                mapped.mul(&BigInt::from_i128(*value))
            }
            CheckedIntegerEndpointStep::Divide(value) => {
                reverses_order ^= *value < 0;
                mapped
                    .div_rem(&BigInt::from_i128(*value))
                    .ok_or(IntegerAffineBoundConversionError::MappedBoundOverflow)?
                    .0
            }
            CheckedIntegerEndpointStep::Remainder(value) => {
                let maximum = BigInt::from_i128(*value).abs().sub(&BigInt::from_i64(1));
                if current_is_lower {
                    if integer.sign() == IntegerSign::Signed && mapped.is_negative() {
                        maximum.negate()
                    } else {
                        BigInt::zero()
                    }
                } else if integer.sign() == IntegerSign::Signed
                    && (mapped.is_negative() || mapped.is_zero())
                {
                    BigInt::zero()
                } else if integer.sign() == IntegerSign::Unsigned {
                    mapped.min(maximum)
                } else {
                    maximum
                }
            }
            CheckedIntegerEndpointStep::ShiftLeft(count) => mapped.shl_bits(*count as usize),
            CheckedIntegerEndpointStep::ShiftRight(count) => mapped.shr_bits(*count as usize),
            CheckedIntegerEndpointStep::BitwiseAndMask(mask) => {
                if current_is_lower {
                    BigInt::zero()
                } else {
                    mask.clone()
                }
            }
            CheckedIntegerEndpointStep::BitwiseOrLiteralImage(literal) => {
                if current_is_lower {
                    mapped
                } else if mapped.is_negative() {
                    BigInt::from_i64(-1)
                } else {
                    let width = mapped.bit_length().max(literal.bit_length());
                    let one = BigInt::from_i64(1);
                    one.shl_bits(width).sub(&one)
                }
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
                mapped.add(&BigInt::from_i128(*literal))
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
                mapped.sub(&BigInt::from_i128(*literal))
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
        };
    }
    Ok(ChainWalk {
        mapped,
        reverses_order,
        required_evidence,
    })
}

pub fn map_integer_affine_bound(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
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
        BoundRoute::DirectWrappingAdditive => return map_wrapping_additive_bound(form, root_bound),
        BoundRoute::DirectMultiply => return map_direct_multiply_bound(form, root_bound),
        BoundRoute::DirectDivision => return map_direct_division_bound(form, root_bound),
        BoundRoute::DirectShift => return map_direct_shift_bound(form, root_bound),
        BoundRoute::Chain => {}
    }
    if super::bitwise_prefix::applies(form, root_bound) {
        return super::bitwise_prefix::map(form, root_bound);
    }
    let ChainRootBound {
        strict,
        bound,
        root_is_lower_endpoint,
        evidence_members,
    } = destructure_chain_root_bound(form, root_bound)?;
    if relative_translation::applies(form, strict, bound) {
        return relative_translation::map(form, evidence_members);
    }
    let mut walk = walk_endpoint_steps(form, strict, root_is_lower_endpoint, bound)?;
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
    let mapped = ScalarTerm::integer_literal(form.integer_type(), walk.mapped)
        .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;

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
    root_is_lower_endpoint: bool, // True for `bound <= root` (or `<`), false for `root <= bound`.
    evidence_members: &'a [Proposition], // Trailing conjuncts after the root relation (wrapping guards).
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
            (relation, evidence)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => (root_bound, &[][..]),
    };
    let (strict, bound_left, bound_right) = match relation {
        Proposition::LessOrEqual(left, right) => (false, left, right),
        Proposition::LessThan(left, right) => (true, left, right),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {
            return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual);
        }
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
    Ok(walk_endpoint_steps(form, strict, root_is_lower_endpoint, bound)?.required_evidence)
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
    // Existing unsigned zero-add proof evidence records cite the upper carrier bound.
    let upper = literal > 0 || (literal == 0 && integer_type.sign() == IntegerSign::Unsigned);
    let endpoint = if upper {
        integer_type.maximum_big()
    } else {
        integer_type.minimum_big()
    }
    .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let headroom =
        ScalarTerm::integer_literal(integer_type, endpoint.sub(&BigInt::from_i128(literal)))
            .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    let evidence = if upper {
        Proposition::LessOrEqual(operand.clone(), headroom)
    } else {
        Proposition::LessOrEqual(headroom, operand.clone())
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
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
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
    let (expected_low, expected_high) = if unsigned {
        (right.as_ref(), left.as_ref())
    } else if lower {
        (form.root(), left.as_ref())
    } else {
        (left.as_ref(), form.root())
    };
    if !matches!(
        evidence,
        Proposition::LessOrEqual(low, high) if low == expected_low && high == expected_high
    ) {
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
    let Proposition::LessOrEqual(sign_low, sign_high) = sign_evidence else {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    };
    // `i1` holds neither 1 nor -2, so no sign premise names its operand and the rule
    // declines below.
    let positive = sign_high == right.as_ref()
        && ScalarTerm::integer(form.integer_type(), form.integer_type().one())
            .is_ok_and(|one| sign_low == &one);
    let negative = !positive
        && sign_low == right.as_ref()
        && ScalarTerm::integer(form.integer_type(), IntegerValue::Signed(-2))
            .is_ok_and(|negative_two| sign_high == &negative_two);
    if !positive && !negative {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let endpoint_minimum = matches!(
        form.endpoint_steps.as_slice(),
        [CheckedIntegerEndpointStep::CorrelatedMultiplyMinimum]
    );
    let lower = endpoint_minimum;
    let (expected_low, expected_high) = if lower == positive {
        (form.root(), left.as_ref())
    } else {
        (left.as_ref(), form.root())
    };
    if !matches!(
        bound_evidence,
        Proposition::LessOrEqual(low, high) if low == expected_low && high == expected_high
    ) {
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

fn extract_four_bound_corners(
    form: &CheckedIntegerAffineForm,
    left: &ScalarTerm,
    right: &ScalarTerm,
    evidence: &Proposition,
    mismatch: IntegerAffineBoundConversionError,
) -> Result<(bool, BigInt, BigInt, BigInt, BigInt), IntegerAffineBoundConversionError> {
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
            left_first.big(form.integer_type(), true)?,
            left_second.big(form.integer_type(), false)?,
            right_first.big(form.integer_type(), true)?,
            right_second.big(form.integer_type(), false)?,
        )
    } else {
        (
            left_second.big(form.integer_type(), true)?,
            left_first.big(form.integer_type(), false)?,
            right_second.big(form.integer_type(), true)?,
            right_first.big(form.integer_type(), false)?,
        )
    };
    Ok((lower, left_lower, left_upper, right_lower, right_upper))
}

fn map_direct_add_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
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
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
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
    if saturating {
        let literal = saturating_additive_endpoint(
            scalar_type,
            &left_endpoint,
            &right_endpoint,
            lower,
            false,
        )
        .ok_or(IntegerAffineBoundConversionError::DirectAddBoundOverflow)?;
        let target = form.target().clone();
        return Ok(if lower {
            Proposition::LessOrEqual(literal, target)
        } else {
            Proposition::LessOrEqual(target, literal)
        });
    }
    let left_literal = left_endpoint.literal(form.integer_type(), lower);
    let right_literal = right_endpoint.literal(form.integer_type(), lower);
    let bound = match left_literal.and_then(|left| add_math_literals(left, right_literal?)) {
        Ok(bound) => IntegerMathTerm::IntegerLiteral(bound),
        Err(_) => {
            let left_bound = left_endpoint.big(form.integer_type(), lower)?;
            let right_bound = right_endpoint.big(form.integer_type(), lower)?;
            IntegerMathTerm::big_literal(&left_bound.add(&right_bound))
        }
    };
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
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
        }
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
                    if form.integer_type().maximum_big().as_ref() == Some(left)
            ) =>
        {
            true
        }
        (None, None)
            if matches!(
                (&left_endpoint, &right_endpoint),
                (DirectAddEndpoint::Exact(left), DirectAddEndpoint::Carrier)
                    if form.integer_type().minimum_big().as_ref() == Some(left)
            ) =>
        {
            false
        }
        (None, None) => {
            return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch);
        }
        _ => return Err(IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch),
    };
    if saturating {
        let literal =
            saturating_additive_endpoint(scalar_type, &left_endpoint, &right_endpoint, lower, true)
                .ok_or(IntegerAffineBoundConversionError::DirectSubtractBoundOverflow)?;
        let target = form.target().clone();
        return Ok(if lower {
            Proposition::LessOrEqual(literal, target)
        } else {
            Proposition::LessOrEqual(target, literal)
        });
    }
    let left_literal = left_endpoint.literal(form.integer_type(), lower);
    let right_literal = right_endpoint.literal(form.integer_type(), !lower);
    let bound = match left_literal.and_then(|left| subtract_math_literals(left, right_literal?)) {
        Ok(bound) => IntegerMathTerm::IntegerLiteral(bound),
        Err(_) => {
            let left_bound = left_endpoint.big(form.integer_type(), lower)?;
            let right_bound = right_endpoint.big(form.integer_type(), !lower)?;
            IntegerMathTerm::big_literal(&left_bound.sub(&right_bound))
        }
    };
    let difference = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectSubtractEvidenceMismatch,
        |left, right| IntegerMathTerm::Subtract(Box::new(left), Box::new(right)),
    )?;
    Ok(literal_endpoint_image(difference, bound, lower))
}

fn map_wrapping_additive_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    use IntegerAffineBoundConversionError::{
        DirectAddBoundOverflow, DirectAddEvidenceMismatch, DirectSubtractBoundOverflow,
        DirectSubtractEvidenceMismatch,
    };
    let (integer, left, right, subtract, mismatch, overflow) = match form.target() {
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } => (
            *scalar_type,
            left,
            right,
            false,
            DirectAddEvidenceMismatch,
            DirectAddBoundOverflow,
        ),
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => (
            *scalar_type,
            left,
            right,
            true,
            DirectSubtractEvidenceMismatch,
            DirectSubtractBoundOverflow,
        ),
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
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return Err(DirectAddEvidenceMismatch),
    };
    if integer != form.integer_type() {
        return Err(mismatch);
    }
    let (lower, left_lower, left_upper, right_lower, right_upper) =
        extract_four_bound_corners(form, left, right, evidence, mismatch)?;
    let (minimum, maximum) = if subtract {
        (left_lower.sub(&right_upper), left_upper.sub(&right_lower))
    } else {
        (left_lower.add(&right_lower), left_upper.add(&right_upper))
    };
    // A bound at one end is sound only if neither end of the interval wraps.
    if !integer.admits_big(&minimum) || !integer.admits_big(&maximum) {
        return Err(overflow);
    }
    let bound = if lower { minimum } else { maximum };
    let literal = ScalarTerm::integer_literal(integer, bound).map_err(|_| overflow)?;
    Ok(if lower {
        Proposition::LessOrEqual(literal, form.target().clone())
    } else {
        Proposition::LessOrEqual(form.target().clone(), literal)
    })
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
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
        }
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
    let products = [
        left_lower.mul(&right_lower),
        left_lower.mul(&right_upper),
        left_upper.mul(&right_lower),
        left_upper.mul(&right_upper),
    ];
    if wrapping && products.iter().any(|value| !scalar_type.admits_big(value)) {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow);
    }
    let corners = products.into_iter();
    let endpoint = if lower { corners.min() } else { corners.max() }.expect("four product corners");
    if wrapping || saturating {
        let bound = if saturating {
            scalar_type
                .saturate_big(&endpoint)
                .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?
        } else {
            endpoint
        };
        let literal = ScalarTerm::integer_literal(scalar_type, bound)
            .map_err(|_| IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
        return Ok(if lower {
            Proposition::LessOrEqual(literal, form.target().clone())
        } else {
            Proposition::LessOrEqual(form.target().clone(), literal)
        });
    }
    let product = directed_op_term(
        form,
        left,
        right,
        IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch,
        |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right)),
    )?;
    Ok(literal_endpoint_image(
        product,
        IntegerMathTerm::big_literal(&endpoint),
        lower,
    ))
}

fn map_direct_division_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let (scalar_type, left, right, remainder) = match form.target() {
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } => (scalar_type, left, right, false),
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => (scalar_type, left, right, true),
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
        | ScalarTerm::IeeeFloatBits { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
        }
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
    if (right_lower.is_negative() || right_lower.is_zero()) && !right_upper.is_negative() {
        return Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch);
    }
    let endpoint = if remainder {
        // The dividend supplies the sign and one magnitude limit. The
        // remainder's magnitude is also strictly below the divisor's.
        if scalar_type.sign() == IntegerSign::Signed
            && right_upper.to_i64() == Some(-1)
            && !scalar_type
                .minimum_big()
                .is_some_and(|minimum| left_lower > minimum)
        {
            return Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow);
        }
        if lower {
            if left_lower.is_negative() {
                let one = BigInt::from_i64(1);
                let magnitude = right_lower.abs().max(right_upper.abs()).sub(&one);
                left_lower.max(magnitude.negate())
            } else {
                BigInt::zero()
            }
        } else if left_upper.is_negative() {
            BigInt::zero()
        } else {
            let one = BigInt::from_i64(1);
            let magnitude = right_lower.abs().max(right_upper.abs()).sub(&one);
            left_upper.min(magnitude)
        }
    } else {
        // A constant-sign divisor makes the four corners bound every
        // truncating quotient.
        let divide = |dividend, divisor| {
            scalar_type
                .exact_div_big(dividend, divisor)
                .ok_or(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
        };
        let quotients = [
            divide(&left_lower, &right_lower)?,
            divide(&left_lower, &right_upper)?,
            divide(&left_upper, &right_lower)?,
            divide(&left_upper, &right_upper)?,
        ]
        .into_iter();
        if lower {
            quotients.min()
        } else {
            quotients.max()
        }
        .expect("four quotient corners")
    };
    let literal = ScalarTerm::integer_literal(*scalar_type, endpoint)
        .map_err(|_| IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)?;
    Ok(if lower {
        Proposition::LessOrEqual(literal, form.target().clone())
    } else {
        Proposition::LessOrEqual(form.target().clone(), literal)
    })
}

enum DirectAddEndpoint {
    Exact(BigInt),
    Oriented { literal: BigInt, lower: bool },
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
            Self::Exact(value) | Self::Oriented { literal: value, .. } => {
                big_to_math_literal(value)
            }
            Self::Carrier => {
                let host_value = if lower {
                    integer_type.minimum_value()
                } else {
                    integer_type.maximum_value()
                };
                if let Some(value) = host_value {
                    return Ok(IntegerMathLiteral::from_integer_value(value));
                }
                let value = self.big(integer_type, lower)?;
                big_to_math_literal(&value)
            }
        }
    }

    fn big(
        &self,
        integer_type: IntegerType,
        lower: bool,
    ) -> Result<BigInt, IntegerAffineBoundConversionError> {
        match self {
            Self::Exact(literal) | Self::Oriented { literal, .. } => Ok(literal.clone()),
            Self::Carrier => if lower {
                integer_type.minimum_big()
            } else {
                integer_type.maximum_big()
            }
            .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier),
        }
    }
}

fn big_to_math_literal(
    value: &BigInt,
) -> Result<IntegerMathLiteral, IntegerAffineBoundConversionError> {
    let magnitude = if value.is_negative() {
        value
            .to_i128()
            .map(i128::unsigned_abs)
            .or_else(|| value.abs().to_u128())
    } else {
        value.to_u128()
    };
    magnitude
        .and_then(|magnitude| IntegerMathLiteral::new(value.is_negative(), magnitude).ok())
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
}

fn direct_operand_endpoint(
    operand: &ScalarTerm,
    evidence: &Proposition,
    integer_type: IntegerType,
) -> Result<DirectAddEndpoint, IntegerAffineBoundConversionError> {
    if let Some((scalar_type, value)) = operand.integer_big() {
        if scalar_type != integer_type || evidence != &Proposition::Truth {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        return Ok(DirectAddEndpoint::Exact(value));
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
            .integer_big()
            .ok_or(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)?;
        if actual != integer_type {
            return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
        }
        return Ok(DirectAddEndpoint::Exact(value));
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
        .integer_big()
        .ok_or(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)?;
    if actual != integer_type {
        return Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch);
    }
    Ok(DirectAddEndpoint::Oriented {
        literal: value,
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

fn saturating_additive_endpoint(
    integer: IntegerType,
    left: &DirectAddEndpoint,
    right: &DirectAddEndpoint,
    lower: bool,
    subtract: bool,
) -> Option<ScalarTerm> {
    let right_lower = lower ^ subtract;
    if integer.bits()? <= 128 {
        let left = left
            .literal(integer, lower)
            .ok()?
            .as_integer_value(integer)?;
        let right = right
            .literal(integer, right_lower)
            .ok()?
            .as_integer_value(integer)?;
        let result = if subtract {
            integer.saturating_sub(left, right)?
        } else {
            integer.saturating_add(left, right)?
        };
        return ScalarTerm::integer(integer, result).ok();
    }
    let left = left.big(integer, lower).ok()?;
    let right = right.big(integer, right_lower).ok()?;
    let result = if subtract {
        integer.saturating_sub_big(&left, &right)?
    } else {
        integer.saturating_add_big(&left, &right)?
    };
    ScalarTerm::integer_literal(integer, result).ok()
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
        semantic_vocabulary::scalar_integer_literal!()
            if term.scalar_type().as_integer() == Some(expected) =>
        {
            IntegerMathTerm::embed(term.clone())
        }
        semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
        | semantic_vocabulary::ScalarTerm::Application { .. }
        | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
        | semantic_vocabulary::ScalarTerm::Value { .. }
        | semantic_vocabulary::ScalarTerm::BooleanField { .. }
        | semantic_vocabulary::ScalarTerm::IntegerField { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
        | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
        | semantic_vocabulary::ScalarTerm::Boolean(_)
        | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
        | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
        | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
        | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::Integer { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
        | semantic_vocabulary::ScalarTerm::WideInteger { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => None,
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
    literal: IntegerMathTerm,
    lower: bool,
) -> Proposition {
    if lower {
        Proposition::IntegerMathLessOrEqual(literal, term)
    } else {
        Proposition::IntegerMathLessOrEqual(term, literal)
    }
}

fn map_direct_shift_bound(
    form: &CheckedIntegerAffineForm,
    evidence: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let (value_type, count_type, value, count, left_shift) = match form.target() {
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => (value_type, count_type, value, count, true),
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => (value_type, count_type, value, count, false),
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
        | ScalarTerm::IeeeFloatBits { .. } => {
            return Err(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch);
        }
    };
    let count: &ScalarTerm = count;
    let shifted_operand = direct_math_leaf(value, *value_type)
        .ok_or(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch)?;
    let shifted_count = direct_math_leaf(count, *count_type)
        .ok_or(IntegerAffineBoundConversionError::DirectShiftEvidenceMismatch)?;
    let parts = match evidence {
        Proposition::Conjunction(parts) => parts.as_slice(),
        proposition @ Proposition::Truth
        | proposition @ Proposition::Falsehood
        | proposition @ Proposition::Atom(_)
        | proposition @ Proposition::CpuSupports(_)
        | proposition @ Proposition::Equal(..)
        | proposition @ Proposition::LessThan(..)
        | proposition @ Proposition::LessOrEqual(..)
        | proposition @ Proposition::IntegerMathEqual(..)
        | proposition @ Proposition::IntegerMathLessThan(..)
        | proposition @ Proposition::IntegerMathLessOrEqual(..)
        | proposition @ Proposition::IeeeFloatComparison { .. }
        | proposition @ Proposition::ScalarIeeeFloatComparison { .. }
        | proposition @ Proposition::StructuralCaseMembership { .. }
        | proposition @ Proposition::Disjunction(_)
        | proposition @ Proposition::Implication { .. }
        | proposition @ Proposition::ContentConservation(_)
        | proposition @ Proposition::FloatIntegerConversion(_)
        | proposition @ Proposition::IeeeFloatIntegerExact { .. }
        | proposition @ Proposition::IntegerIeeeFloatExact { .. }
        | proposition @ Proposition::DeclarationIdentity(_)
        | proposition @ Proposition::IsMere(_)
        | proposition @ Proposition::Squash(_)
        | proposition @ Proposition::Boxed(_)
        | proposition @ Proposition::Universal { .. }
        | proposition @ Proposition::PortWritten { .. }
        | proposition @ Proposition::ModelSpecificWritten { .. } => {
            std::slice::from_ref(proposition)
        }
    };
    let mut root_bound = None;
    let mut exact_count = None;
    let mut count_lower = (count_type.sign() == IntegerSign::Unsigned).then(|| count_type.zero());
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
                if actual != *count_type || integer_value_to_u128(value).is_none() {
                    return Err(
                        IntegerAffineBoundConversionError::DirectShiftCountEvidenceMismatch,
                    );
                }
                if !count_lower.is_some_and(|prior| {
                    count_type.compare(prior, value) != Some(std::cmp::Ordering::Less)
                }) {
                    count_lower = Some(value);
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
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {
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
    } else {
        (
            count_lower.ok_or(IntegerAffineBoundConversionError::DirectShiftCountLowerMissing)?,
            count_upper
                .or_else(|| count_type.maximum_value())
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
        .integer_big()
        .ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)?;
    if actual_type != form.integer_type() {
        return Err(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral);
    }
    // Left shift increases magnitude as the count grows, and right shift
    // decreases it. The endpoint's sign determines which count is extremal.
    let use_maximum_count = (root_is_lower_endpoint == bound.is_negative()) == left_shift;
    let count = if use_maximum_count {
        maximum_count
    } else {
        minimum_count
    };
    if !left_shift {
        let literal = ScalarTerm::integer_literal(*value_type, bound.shr_bits(count as usize))
            .map_err(|_| IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
        return Ok(if root_is_lower_endpoint {
            Proposition::LessOrEqual(literal, form.target().clone())
        } else {
            Proposition::LessOrEqual(form.target().clone(), literal)
        });
    }
    let shifted_bound = IntegerMathTerm::big_literal(&bound.shl_bits(count as usize));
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
