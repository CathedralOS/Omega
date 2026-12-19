// Bitwise-within-prefix form of `IntegerAffineBound`: one bitwise AND or OR
// with a nonnegative literal over an operand proved between two nonnegative
// literals (`L <= root` and `root <= U`).
//
// Every value in `L..=U` shares the high prefix `P = L & !low` above the
// highest differing bit `k = bit_len(L ^ U)` (where `low = 2^k - 1`). Those
// shared prefix bits pass through `& m` or `| c` unchanged, giving tight lower
// and upper images where one-endpoint steps know only `0 <= x & m <= m` and
// `x <= x | c`.

// Scope boundary: applies only to a single bitwise AND/OR literal step paired
// with a 2-member nonstrict literal conjunction on the root. Negative bounds,
// empty ranges (`U < L`), strict bounds, negative literals, and masks past
// `i128::MAX` are refused so the bit arithmetic never overflows.

// Provenance: exhaustive `u8` range-and-literal oracle tests live in `tests.rs`.

use super::witness_checking::CheckedIntegerEndpointStep;
use super::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitnessError,
};
use crate::integer_rules::fixed_integer::{fixed_integer_as_i128, fixed_integer_term};
use semantic_vocabulary::{
    IntegerCarrier, Proposition, PropositionContext, ScalarTerm, ScalarType,
};
use terminal_psi::IntegerAffineWitness;

/// A witness whose target is the operation itself, `root & literal` or
/// `root | literal` in either operand order, with no definition to cite:
/// the one bitwise step, as a result equation `result == root & literal`
/// gives it. The literal is written in the term, so nothing is landed.
///
/// `None` when the target is another term; a negative literal is refused as
/// the cited-definition step refuses it.
pub(super) fn check_direct_witness(
    context: &PropositionContext,
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() {
        return Ok(None);
    }
    let (integer_type, left, right, and) = match &witness.target {
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left.as_ref(), right.as_ref(), true),
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => (*scalar_type, left.as_ref(), right.as_ref(), false),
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
        | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
    };
    let ScalarTerm::Value {
        scalar_type: root_scalar_type,
        ..
    } = witness.root
    else {
        return Ok(None);
    };
    if root_scalar_type != ScalarType::Integer(integer_type)
        || integer_type.carrier() != IntegerCarrier::Fixed
        || !integer_type.is_computational()
    {
        return Ok(None);
    }
    let sibling = if left == &witness.root {
        right
    } else if right == &witness.root {
        left
    } else {
        return Ok(None);
    };
    let Some(literal) = fixed_integer_as_i128(sibling, integer_type) else {
        return Ok(None);
    };
    if literal < 0 {
        return Err(if and {
            IntegerAffineWitnessError::NegativeBitwiseAndMask
        } else {
            IntegerAffineWitnessError::NegativeBitwiseOrSibling
        });
    }
    context
        .validate(&Proposition::Equal(
            witness.target.clone(),
            witness.target.clone(),
        ))
        .map_err(IntegerAffineWitnessError::MalformedProposition)?;
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: vec![if and {
            CheckedIntegerEndpointStep::BitwiseAndMask(bignum::BigInt::from_i128(literal))
        } else {
            CheckedIntegerEndpointStep::BitwiseOrLiteralImage(bignum::BigInt::from_i128(literal))
        }],
    }))
}

/// Whether `root_bound` asks for this form: the chain is exactly one bitwise
/// AND or OR literal step and the child is a conjunction of two members.
/// The one-endpoint chain accepts no second member for such a step, so no
/// proof evidence matches both.
pub(super) fn applies(form: &CheckedIntegerAffineForm, root_bound: &Proposition) -> bool {
    matches!(
        form.endpoint_steps.as_slice(),
        [CheckedIntegerEndpointStep::BitwiseAndMask(_)
            | CheckedIntegerEndpointStep::BitwiseOrLiteralImage(_)]
    ) && matches!(root_bound, Proposition::Conjunction(parts) if parts.len() == 2)
}

/// The inclusive image of `L..=U` under `x & literal` (`and`) or
/// `x | literal`, for `0 <= L <= U` and `0 <= literal`.
///
/// Let `k` be the bit length of `L ^ U`, `low = 2^k - 1`, and `P` be `L`
/// with its low `k` bits cleared. `L` and `U` agree above bit `k`, so every
/// `x` in `L..=U` is `P | (x & low)`. Then:
///
/// - `x & m` is `(P & m) | (x & low & m)`, between `P & m` and
///   `(P & m) | (m & low)`.
/// - `x | c` is `P | c | (x & low)`, between `P | c` and `P | c | low`, and
///   never below `x`, so never below `L`.
///
/// Every operand is nonnegative and below `2^127`, so each result is too and
/// nothing here overflows.
pub(super) fn image(lower: i128, upper: i128, literal: i128, and: bool) -> Option<(i128, i128)> {
    if lower < 0 || upper < lower || literal < 0 {
        return None;
    }
    let differing_bits = 128 - (lower ^ upper).leading_zeros();
    let low = if differing_bits >= 127 {
        i128::MAX
    } else {
        (1i128 << differing_bits) - 1
    };
    let prefix = lower & !low;
    Some(if and {
        (prefix & literal, (prefix & literal) | (literal & low))
    } else {
        ((prefix | literal).max(lower), prefix | literal | low)
    })
}

/// The image of the child's first member. The child is the conjunction of
/// two nonstrict literal bounds on the root, one `L <= root` and one
/// `root <= U`, in either order: the first is the bound to map and the
/// second supplies the other end of the range. `L <= root` first concludes
/// the lower image and `root <= U` first the upper one.
///
/// A strict bound, a bound on another value, two bounds on the same side, a
/// negative `L`, or `U < L` rejects.
///
/// Checked (`AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix`): the
/// mathematical core derives this bound via checked bitwise block splitting.
pub(super) fn map(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let mismatch = IntegerAffineBoundConversionError::RootBoundMismatch;
    let (literal, and) = match form.endpoint_steps.as_slice() {
        [CheckedIntegerEndpointStep::BitwiseAndMask(mask)] => (mask.to_i128(), true),
        [CheckedIntegerEndpointStep::BitwiseOrLiteralImage(literal)] => (literal.to_i128(), false),
        _ => return Err(mismatch),
    };
    // A full-width mask past `i128` has no image this rule computes.
    let Some(literal) = literal else {
        return Err(mismatch);
    };
    let Proposition::Conjunction(parts) = root_bound else {
        return Err(mismatch);
    };
    let [mapped, other] = parts.as_slice() else {
        return Err(mismatch);
    };
    let integer_type = form.integer_type();
    // `Some(true)` for `L <= root`, `Some(false)` for `root <= U`.
    let side = |bound: &Proposition| -> Result<(bool, i128), IntegerAffineBoundConversionError> {
        let Proposition::LessOrEqual(left, right) = bound else {
            return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual);
        };
        let (endpoint, lower) = if right == form.root() {
            (left, true)
        } else if left == form.root() {
            (right, false)
        } else {
            return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
        };
        fixed_integer_as_i128(endpoint, integer_type)
            .map(|value| (lower, value))
            .ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)
    };
    let (mapped_is_lower, mapped_endpoint) = side(mapped)?;
    let (other_is_lower, other_endpoint) = side(other)?;
    if mapped_is_lower == other_is_lower {
        return Err(mismatch);
    }
    let (lower, upper) = if mapped_is_lower {
        (mapped_endpoint, other_endpoint)
    } else {
        (other_endpoint, mapped_endpoint)
    };
    let (image_lower, image_upper) = image(lower, upper, literal, and).ok_or(mismatch)?;
    let term = |endpoint: i128| {
        fixed_integer_term(integer_type, endpoint)
            .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
    };
    Ok(if mapped_is_lower {
        Proposition::LessOrEqual(term(image_lower)?, form.target().clone())
    } else {
        Proposition::LessOrEqual(form.target().clone(), term(image_upper)?)
    })
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
