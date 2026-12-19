// Remainder, quotient-at-most-dividend, and polynomial multiple-divisibility
// witness checkers and bound mappers for `IntegerAffineBound`.
//
// We handle four witness forms here:
// 1. Correlated remainder (`check_witness` / `map_bound`): `dividend % divisor < divisor`
//    rooted at variable `divisor`, requiring `0 < divisor` (or `1 <= divisor`) for
//    unsigned carriers and `0 <= dividend /\ 0 < divisor` for signed exact remainder.
// 2. Remainder-within-dividend (`check_dividend_witness` / `map_dividend_bound`):
//    `min(L, 0) <= dividend % divisor` and `dividend % divisor <= max(U, 0)` rooted
//    at `dividend` under `0 < divisor` or `divisor < -1`.
// 3. Quotient-at-most-dividend (`check_dividend_witness` / `map_quotient_relation`):
//    `dividend / divisor <= dividend` (under `0 <= dividend /\ 0 < divisor`) or
//    `< dividend` (under `0 < dividend /\ 1 < divisor`).
// 4. Multiple remainder (`check_multiple_witness` / `map_multiple_bound` /
//    `check_multiple_bound`): expands `dividend` over exact add, subtract, multiply,
//    widen, and exact cast into a normalized sparse polynomial (capped at depth 32,
//    64 nodes, 64 monomials) and verifies that every monomial either has a
//    coefficient divisible by the nonzero literal divisor or cites a provably
//    divisible factor, certifying `result == 0`.

// Scope boundary: signed `-1` divisors are excluded to avoid `MIN % -1` and
// `MIN / -1` overflow. Inline partial operations inside a multiple-remainder
// dividend must carry explicit carrier bounds in `root_bound`, and every cited
// definition or math-equality axiom must actually be consumed by the expansion.

// Provenance: unit tests live in `tests.rs`.

use super::witness_checking::CheckedIntegerEndpointStep;
use super::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitnessError,
};
use crate::integer_rules::closed_integer::big_integer_literal;
use crate::integer_rules::fixed_integer::{fixed_integer_as_i128, fixed_integer_term};
use bignum::BigInt;
use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition,
    PropositionContext, ScalarTerm, ScalarType,
};
use terminal_psi::IntegerAffineWitness;

pub(super) fn check_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    let (expression, definition) = if witness.target.integer_remainder_operands().is_some() {
        (&witness.target, None)
    } else if let [position] = witness.definition_axioms.as_slice()
        && let Some(Proposition::Equal(result, expression)) = semantic_axioms.get(*position)
        && result == &witness.target
        && matches!(result, ScalarTerm::Value { .. })
    {
        (expression, Some(*position))
    } else {
        return Ok(None);
    };
    let Some((integer_type, dividend, divisor)) = expression.integer_remainder_operands() else {
        return Ok(None);
    };
    if divisor != &witness.root {
        return Ok(None);
    }
    if !integer_type.is_computational() {
        return Ok(None);
    }
    if integer_type.sign() == IntegerSign::Signed
        && (definition.is_none() || !matches!(expression, ScalarTerm::ExactIntegerRemainder { .. }))
    {
        return Ok(None);
    }
    if !matches!(witness.root, ScalarTerm::Value { .. }) {
        return Err(IntegerAffineWitnessError::RootNotValue);
    }
    if !matches!(
        dividend,
        ScalarTerm::Value { .. } | ScalarTerm::Integer { .. }
    ) {
        return Err(IntegerAffineWitnessError::TargetMismatch);
    }
    match definition {
        None if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() => {
            return Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch);
        }
        Some(position) => {
            if witness.literal_axioms.as_slice() != [None] {
                return Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch);
            }
            if witness.target == witness.root || &witness.target == dividend {
                return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(position));
            }
        }
        None => {}
    }
    if witness.root.scalar_type() != ScalarType::Integer(integer_type)
        || witness.target.scalar_type() != ScalarType::Integer(integer_type)
    {
        return Err(IntegerAffineWitnessError::TargetTypeMismatch);
    }
    context
        .validate(&Proposition::Equal(
            witness.root.clone(),
            expression.clone(),
        ))
        .map_err(IntegerAffineWitnessError::MalformedProposition)?;
    if let Some(position) = definition {
        context
            .validate(&semantic_axioms[position])
            .map_err(IntegerAffineWitnessError::MalformedProposition)?;
    }
    let step = match integer_type.sign() {
        IntegerSign::Unsigned => CheckedIntegerEndpointStep::CorrelatedUnsignedRemainder,
        IntegerSign::Signed => CheckedIntegerEndpointStep::CorrelatedSignedRemainder {
            dividend: dividend.clone(),
        },
    };
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: vec![step],
    }))
}

pub(super) fn map_bound(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    if let [CheckedIntegerEndpointStep::CorrelatedSignedRemainder { dividend }] =
        form.endpoint_steps.as_slice()
    {
        let Proposition::Conjunction(parts) = root_bound else {
            return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
        };
        let [dividend_nonneg, divisor_pos] = parts.as_slice() else {
            return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
        };
        let nonneg_ok = match dividend_nonneg {
            Proposition::Truth => matches!(
                dividend,
                ScalarTerm::Integer { scalar_type, value: IntegerValue::Signed(v) }
                    if *scalar_type == form.integer_type() && *v >= 0
            ),
            Proposition::LessOrEqual(lower, term) => {
                term == dividend
                    && matches!(
                        lower,
                        ScalarTerm::Integer { scalar_type, value: IntegerValue::Signed(v) }
                            if *scalar_type == form.integer_type() && *v >= 0
                    )
            }
            Proposition::LessThan(lower, term) => {
                term == dividend
                    && matches!(
                        lower,
                        ScalarTerm::Integer { scalar_type, value: IntegerValue::Signed(v) }
                            if *scalar_type == form.integer_type() && *v >= -1
                    )
            }
            Proposition::Falsehood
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
            | Proposition::ModelSpecificWritten { .. } => false,
        };
        let pos_ok = match divisor_pos {
            Proposition::LessThan(lower, divisor) => {
                divisor == form.root()
                    && matches!(
                        lower,
                        ScalarTerm::Integer { scalar_type, value: IntegerValue::Signed(v) }
                            if *scalar_type == form.integer_type() && *v >= 0
                    )
            }
            Proposition::LessOrEqual(lower, divisor) => {
                divisor == form.root()
                    && matches!(
                        lower,
                        ScalarTerm::Integer { scalar_type, value: IntegerValue::Signed(v) }
                            if *scalar_type == form.integer_type() && *v >= 1
                    )
            }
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
            | Proposition::ModelSpecificWritten { .. } => false,
        };
        if !nonneg_ok || !pos_ok {
            return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
        }
        return Ok(Proposition::LessThan(
            form.target().clone(),
            form.root().clone(),
        ));
    }
    let (lower, divisor, expected) = match root_bound {
        Proposition::LessThan(lower, divisor) => (lower, divisor, 0),
        Proposition::LessOrEqual(lower, divisor) => (lower, divisor, 1),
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
            return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
        }
    };
    if divisor != form.root()
        || !matches!(lower, ScalarTerm::Integer { scalar_type, value }
        if *scalar_type == form.integer_type() && *value == IntegerValue::Unsigned(expected))
    {
        return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
    }
    Ok(Proposition::LessThan(
        form.target().clone(),
        form.root().clone(),
    ))
}

/// Checks the remainder-within-dividend proof form: `result = dividend % divisor`
/// for a variable divisor, rooted at `dividend`.
///
/// A truncating remainder is zero or shares the dividend's sign with no larger
/// magnitude, so `min(dividend, 0) <= result <= max(dividend, 0)` holds for any
/// fixed-width integer type where the remainder is defined, without overflow.
/// `map_dividend_bound` requires `0 < divisor` or `divisor < -1`, ruling out
/// zero and `-1` (including signed `MIN % -1`).
///
/// Derived in the checked `IntegerDivLaws` theory (`AcceptedProofRule::IntegerRemainderWithinDividend`).
/// Literal divisors use the endpoint chain's `Remainder` step instead. Also handles
/// exact quotients (`map_quotient_relation`).
pub(super) fn check_dividend_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    let ([position], [None]) = (
        witness.definition_axioms.as_slice(),
        witness.literal_axioms.as_slice(),
    ) else {
        return Ok(None);
    };
    let Some(Proposition::Equal(result, expression)) = semantic_axioms.get(*position) else {
        return Ok(None);
    };
    let (scalar_type, left, right, quotient) = match expression {
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => (scalar_type, left, right, false),
        ScalarTerm::ExactIntegerDivide {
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
    let (dividend, divisor) = (left.as_ref(), right.as_ref());
    let is_value = |term: &ScalarTerm| matches!(term, ScalarTerm::Value { .. });
    if result != &witness.target
        || dividend != &witness.root
        || !is_value(result)
        || !is_value(dividend)
        || !is_value(divisor)
        || !scalar_type.is_computational()
    {
        return Ok(None);
    }
    if result == dividend || result == divisor || dividend == divisor {
        return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(
            *position,
        ));
    }
    let carrier = ScalarType::Integer(*scalar_type);
    if [result, dividend, divisor]
        .iter()
        .any(|term| term.scalar_type() != carrier)
    {
        return Err(IntegerAffineWitnessError::TargetTypeMismatch);
    }
    context
        .validate(&semantic_axioms[*position])
        .map_err(IntegerAffineWitnessError::MalformedProposition)?;
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type: *scalar_type,
        coefficient: 1,
        offset: 0,
        endpoint_steps: vec![if quotient {
            CheckedIntegerEndpointStep::QuotientAtMostDividend {
                divisor: divisor.clone(),
            }
        } else {
            CheckedIntegerEndpointStep::RemainderWithinDividend {
                divisor: divisor.clone(),
            }
        }],
    }))
}

/// Maps `result = dividend / divisor` (variable divisor) to `result <= dividend`
/// or `result < dividend`, using proofs checked by `check_dividend_witness`.
///
/// Requires the conjunction of `L <= dividend` (literal `L >= 0`) and
/// `0 < divisor`, or `0 < dividend` and `1 < divisor` for strict decrease.
/// The lower bound on `dividend` prevents negative signed quotients from
/// exceeding the dividend (`-4 / 2 == -2`) and is required for unsigned types
/// too; `0 < divisor` excludes zero, negatives, and signed `MIN / -1`.
///
/// Derived in the checked `IntegerDivLaws` theory (`AcceptedProofRule::IntegerQuotientAtMostDividend`).
pub(super) fn map_quotient_relation(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let mismatch = IntegerAffineBoundConversionError::RootBoundMismatch;
    let [CheckedIntegerEndpointStep::QuotientAtMostDividend { divisor }] =
        form.endpoint_steps.as_slice()
    else {
        return Err(mismatch);
    };
    let Proposition::Conjunction(parts) = root_bound else {
        return Err(mismatch);
    };
    let literal = |term: &ScalarTerm| fixed_integer_as_i128(term, form.integer_type());
    let dividend = form.root();
    match parts.as_slice() {
        [
            Proposition::LessOrEqual(lower, numerator),
            Proposition::LessThan(zero, denominator),
        ] if numerator == dividend
            && denominator == divisor
            && literal(lower).is_some_and(|value| value >= 0)
            && literal(zero) == Some(0) =>
        {
            Ok(Proposition::LessOrEqual(
                form.target().clone(),
                dividend.clone(),
            ))
        }
        [
            Proposition::LessThan(zero, numerator),
            Proposition::LessThan(one, denominator),
        ] if numerator == dividend
            && denominator == divisor
            && literal(zero) == Some(0)
            && literal(one) == Some(1) =>
        {
            Ok(Proposition::LessThan(
                form.target().clone(),
                dividend.clone(),
            ))
        }
        _ => Err(mismatch),
    }
}

/// Maps a dividend bound to a remainder bound. Expects the conjunction of
/// `dividend <= U` or `L <= dividend` (literal endpoint) and `0 < divisor` or
/// `divisor < -1`, in that order. Returns `result <= max(U, 0)` or
/// `min(L, 0) <= result`; rejects strict bounds or weaker divisor premises.
pub(super) fn map_dividend_bound(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let mismatch = IntegerAffineBoundConversionError::RootBoundMismatch;
    let [CheckedIntegerEndpointStep::RemainderWithinDividend { divisor }] =
        form.endpoint_steps.as_slice()
    else {
        return Err(mismatch);
    };
    let Proposition::Conjunction(parts) = root_bound else {
        return Err(mismatch);
    };
    let [dividend_bound, Proposition::LessThan(below, above)] = parts.as_slice() else {
        return Err(mismatch);
    };
    let integer_type = form.integer_type();
    let literal = |term: &ScalarTerm| fixed_integer_as_i128(term, integer_type);
    let positive = literal(below) == Some(0) && above == divisor;
    let below_minus_one = below == divisor && literal(above) == Some(-1);
    if !positive && !below_minus_one {
        return Err(mismatch);
    }
    let Proposition::LessOrEqual(left, right) = dividend_bound else {
        return Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual);
    };
    let term = |endpoint: i128| {
        fixed_integer_term(integer_type, endpoint)
            .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
    };
    let endpoint = |term: &ScalarTerm| {
        literal(term).ok_or(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral)
    };
    if left == form.root() {
        let upper = endpoint(right)?;
        Ok(Proposition::LessOrEqual(
            form.target().clone(),
            term(upper.max(0))?,
        ))
    } else if right == form.root() {
        let lower = endpoint(left)?;
        Ok(Proposition::LessOrEqual(
            term(lower.min(0))?,
            form.target().clone(),
        ))
    } else {
        Err(mismatch)
    }
}

type VariableKey = (IntegerType, semantic_vocabulary::ValueId);
type Polynomial = Vec<(Vec<VariableKey>, BigInt)>;

const MAXIMUM_MULTIPLE_DEPTH: usize = 32;
const MAXIMUM_MULTIPLE_NODES: usize = 64;
const MAXIMUM_MULTIPLE_MONOMIALS: usize = 64;

fn normalize_polynomial(mut terms: Polynomial) -> Option<Polynomial> {
    if terms.len() > 1 {
        terms.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    let mut write = 0usize;
    for read in 0..terms.len() {
        if terms[read].1.is_zero() {
            continue;
        }
        if write > 0 && terms[write - 1].0 == terms[read].0 {
            let total = terms[write - 1].1.add(&terms[read].1);
            if total.is_zero() {
                write -= 1;
            } else {
                terms[write - 1].1 = total;
            }
        } else {
            if write != read {
                terms.swap(write, read);
            }
            write += 1;
        }
    }
    terms.truncate(write);
    (terms.len() <= MAXIMUM_MULTIPLE_MONOMIALS).then_some(terms)
}

fn combine_polynomials(left: Polynomial, right: Polynomial, subtract: bool) -> Option<Polynomial> {
    let mut terms = left;
    terms.reserve(right.len());
    for (monomial, coefficient) in right {
        let signed = if subtract {
            BigInt::zero().sub(&coefficient)
        } else {
            coefficient
        };
        terms.push((monomial, signed));
    }
    normalize_polynomial(terms)
}

fn multiply_polynomials(left: &Polynomial, right: &Polynomial) -> Option<Polynomial> {
    if left.is_empty() || right.is_empty() {
        return Some(Vec::new());
    }
    if left.len().saturating_mul(right.len()) > MAXIMUM_MULTIPLE_MONOMIALS * 4 {
        return None;
    }
    let mut terms = Vec::with_capacity(left.len() * right.len());
    for (left_vars, left_coeff) in left {
        for (right_vars, right_coeff) in right {
            let mut vars = Vec::with_capacity(left_vars.len() + right_vars.len());
            vars.extend_from_slice(left_vars);
            vars.extend_from_slice(right_vars);
            if !left_vars.is_empty() && !right_vars.is_empty() && !vars.is_sorted() {
                vars.sort_unstable();
            }
            terms.push((vars, left_coeff.mul(right_coeff)));
        }
    }
    normalize_polynomial(terms)
}

fn push_carrier_bounds(
    required: &mut Vec<Proposition>,
    carrier: IntegerType,
    term: &IntegerMathTerm,
) -> Option<()> {
    let minimum = carrier.minimum_value()?;
    let maximum = carrier.maximum_value()?;
    for bound in [
        Proposition::IntegerMathLessOrEqual(IntegerMathTerm::literal(minimum), term.clone()),
        Proposition::IntegerMathLessOrEqual(term.clone(), IntegerMathTerm::literal(maximum)),
    ] {
        if !required.contains(&bound) {
            required.push(bound);
        }
    }
    Some(())
}

/// Checks the integer-multiple remainder form: for `dividend % divisor` with a
/// nonzero literal divisor (excluding signed `-1`), if `dividend` expands over
/// exact add, subtract, multiply, widen, and exact cast into a polynomial whose
/// terms each have a divisible coefficient or a provably divisible factor,
/// then `result == 0`.
///
/// Derived in the checked integer ring and `IntegerDivLaws` theory
/// (`AcceptedProofRule::IntegerMultipleRemainder`). Operations in
/// `definition_axioms` already ran in their types; inline partial ops in
/// `dividend` require type bounds in `root_bound`.
pub(super) fn check_multiple_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerAffineWitness,
    root_bound: Option<&Proposition>,
) -> Result<Option<CheckedIntegerAffineForm>, IntegerAffineWitnessError> {
    if witness.root != witness.target {
        return Ok(None);
    }
    let (scalar_type, dividend, divisor, upper_axiom, mark_last) = match &witness.target {
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => (
            *scalar_type,
            left.as_ref(),
            right.as_ref(),
            usize::MAX,
            false,
        ),
        ScalarTerm::Value { .. } => {
            let Some(&last_index) = witness.definition_axioms.last() else {
                return Ok(None);
            };
            let Some(Proposition::Equal(
                result,
                ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                },
            )) = semantic_axioms.get(last_index)
            else {
                return Ok(None);
            };
            if result != &witness.target {
                return Ok(None);
            }
            if result == left.as_ref() || result == right.as_ref() {
                return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(
                    last_index,
                ));
            }
            (
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                last_index,
                true,
            )
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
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
    if !scalar_type.is_computational() {
        return Ok(None);
    }
    if witness.literal_axioms.len() != witness.definition_axioms.len() {
        return Err(IntegerAffineWitnessError::LiteralAxiomCountMismatch);
    }
    if let Some((slot, _)) = witness
        .literal_axioms
        .iter()
        .enumerate()
        .find(|(_, landing)| landing.is_some())
    {
        return Err(IntegerAffineWitnessError::UnusedLiteralAxiom(
            witness.definition_axioms[slot],
        ));
    }
    if witness
        .definition_axioms
        .windows(2)
        .any(|indices| indices[0] >= indices[1])
    {
        return Err(IntegerAffineWitnessError::NonCanonicalDefinitionOrder);
    }
    let mut definitions: Vec<(usize, &ScalarTerm, &ScalarTerm)> =
        Vec::with_capacity(witness.definition_axioms.len());
    for &index in &witness.definition_axioms {
        let proposition = semantic_axioms
            .get(index)
            .ok_or(IntegerAffineWitnessError::UnknownSemanticAxiom(index))?;
        context
            .validate(proposition)
            .map_err(IntegerAffineWitnessError::MalformedProposition)?;
        let Proposition::Equal(left, right) = proposition else {
            return Err(IntegerAffineWitnessError::DefinitionNotEquality(index));
        };
        if !matches!(left, ScalarTerm::Value { .. }) || left == right {
            return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(index));
        }
        definitions.push((index, left, right));
    }
    let carrier = ScalarType::Integer(scalar_type);
    if [(&witness.target), dividend, divisor]
        .into_iter()
        .any(|term| term.scalar_type() != carrier)
    {
        return Err(IntegerAffineWitnessError::TargetTypeMismatch);
    }
    context
        .validate(&Proposition::Equal(
            witness.target.clone(),
            witness.target.clone(),
        ))
        .map_err(IntegerAffineWitnessError::MalformedProposition)?;

    let mut used = vec![false; definitions.len()];
    if mark_last && let Some(last) = used.last_mut() {
        *last = true;
    }
    let divisor_value = match divisor {
        ScalarTerm::Integer {
            scalar_type: actual,
            value,
        } if *actual == scalar_type => *value,
        ScalarTerm::Value { .. } => {
            let Some((
                slot,
                (
                    _,
                    _,
                    ScalarTerm::Integer {
                        scalar_type: actual,
                        value,
                    },
                ),
            )) = definitions
                .iter()
                .enumerate()
                .find(|(_, (index, left, _))| *index < upper_axiom && *left == divisor)
            else {
                return Ok(None);
            };
            if *actual != scalar_type {
                return Err(IntegerAffineWitnessError::TargetTypeMismatch);
            }
            used[slot] = true;
            *value
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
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
        | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
    };
    let divisor_big = big_integer_literal(IntegerMathLiteral::from_integer_value(divisor_value));
    if divisor_big.is_zero() {
        return Err(IntegerAffineWitnessError::ZeroDivisionLiteral);
    }
    if scalar_type.sign() == IntegerSign::Signed
        && divisor_big.is_negative()
        && divisor_big.magnitude_words() == [1]
    {
        return Ok(None);
    }

    let mut math_definitions: Vec<(&Proposition, &IntegerMathTerm, &IntegerMathTerm)> = Vec::new();
    if let Some(root_bound) = root_bound {
        let conjuncts: &[Proposition] = match root_bound {
            Proposition::Truth => &[],
            Proposition::Conjunction(parts) => parts.as_slice(),
            single @ Proposition::Falsehood
            | single @ Proposition::Atom(_)
            | single @ Proposition::CpuSupports(_)
            | single @ Proposition::Equal(..)
            | single @ Proposition::LessThan(..)
            | single @ Proposition::LessOrEqual(..)
            | single @ Proposition::IntegerMathEqual(..)
            | single @ Proposition::IntegerMathLessThan(..)
            | single @ Proposition::IntegerMathLessOrEqual(..)
            | single @ Proposition::IeeeFloatComparison { .. }
            | single @ Proposition::ScalarIeeeFloatComparison { .. }
            | single @ Proposition::StructuralCaseMembership { .. }
            | single @ Proposition::Disjunction(_)
            | single @ Proposition::Implication { .. }
            | single @ Proposition::ContentConservation(_)
            | single @ Proposition::FloatIntegerConversion(_)
            | single @ Proposition::IeeeFloatIntegerExact { .. }
            | single @ Proposition::IntegerIeeeFloatExact { .. }
            | single @ Proposition::DeclarationIdentity(_)
            | single @ Proposition::IsMere(_)
            | single @ Proposition::Squash(_)
            | single @ Proposition::Boxed(_)
            | single @ Proposition::Universal { .. }
            | single @ Proposition::PortWritten { .. }
            | single @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(single),
        };
        for proposition in conjuncts {
            if let Proposition::IntegerMathEqual(left, right) = proposition {
                context
                    .validate(proposition)
                    .map_err(IntegerAffineWitnessError::MalformedProposition)?;
                math_definitions.push((proposition, left, right));
            }
        }
    }

    struct Walk<'a> {
        definitions: &'a [(usize, &'a ScalarTerm, &'a ScalarTerm)],
        used: &'a mut [bool],
        math_definitions: &'a [(&'a Proposition, &'a IntegerMathTerm, &'a IntegerMathTerm)],
        used_math: &'a mut [bool],
        active_math: &'a mut [bool],
        required_bounds: Vec<Proposition>,
        nodes: usize,
    }

    impl Walk<'_> {
        fn fixed_non_address(carrier: IntegerType) -> bool {
            carrier.is_computational()
        }

        fn expand_var(
            &mut self,
            ty: IntegerType,
            id: semantic_vocabulary::ValueId,
            upper_axiom: usize,
            depth: usize,
        ) -> Option<(IntegerMathTerm, Polynomial)> {
            let scalar = ScalarTerm::value(id, ScalarType::Integer(ty));
            if let Some((slot, &(index, _, rhs))) = self
                .definitions
                .iter()
                .enumerate()
                .find(|(_, (index, left, _))| *index < upper_axiom && *left == &scalar)
            {
                self.used[slot] = true;
                return self.expand(rhs, true, index, depth + 1);
            }
            let math_value = IntegerMathTerm::MathValue {
                source_type: ty,
                value: id,
            };
            for (slot, &(_, left, right)) in self.math_definitions.iter().enumerate() {
                if self.active_math[slot] {
                    continue;
                }
                let other = if left == &math_value && right != &math_value {
                    right
                } else if right == &math_value && left != &math_value {
                    left
                } else {
                    continue;
                };
                self.active_math[slot] = true;
                self.used_math[slot] = true;
                let expanded = self.expand_math(other, upper_axiom, depth + 1);
                self.active_math[slot] = false;
                return expanded;
            }
            let key = (ty, id);
            Some((math_value, vec![(vec![key], BigInt::from_u64(1))]))
        }

        fn expand_math(
            &mut self,
            term: &IntegerMathTerm,
            upper_axiom: usize,
            depth: usize,
        ) -> Option<(IntegerMathTerm, Polynomial)> {
            self.nodes = self.nodes.checked_add(1)?;
            if self.nodes > MAXIMUM_MULTIPLE_NODES || depth > MAXIMUM_MULTIPLE_DEPTH {
                return None;
            }
            match term {
                IntegerMathTerm::MathValue { source_type, value }
                    if Self::fixed_non_address(*source_type) =>
                {
                    self.expand_var(*source_type, *value, upper_axiom, depth)
                }
                IntegerMathTerm::IntegerLiteral(literal) => {
                    let constant = big_integer_literal(*literal);
                    let poly = if constant.is_zero() {
                        Vec::new()
                    } else {
                        vec![(Vec::new(), constant)]
                    };
                    Some((term.clone(), poly))
                }
                IntegerMathTerm::Embed(scalar) => {
                    self.expand(scalar, false, upper_axiom, depth + 1)
                }
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right) => {
                    let (left_math, left_poly) = self.expand_math(left, upper_axiom, depth + 1)?;
                    let (right_math, right_poly) =
                        self.expand_math(right, upper_axiom, depth + 1)?;
                    match term {
                        IntegerMathTerm::Add(..) => Some((
                            IntegerMathTerm::Add(Box::new(left_math), Box::new(right_math)),
                            combine_polynomials(left_poly, right_poly, false)?,
                        )),
                        IntegerMathTerm::Subtract(..) => Some((
                            IntegerMathTerm::Subtract(Box::new(left_math), Box::new(right_math)),
                            combine_polynomials(left_poly, right_poly, true)?,
                        )),
                        IntegerMathTerm::Multiply(..) => Some((
                            IntegerMathTerm::Multiply(Box::new(left_math), Box::new(right_math)),
                            multiply_polynomials(&left_poly, &right_poly)?,
                        )),
                        IntegerMathTerm::IntegerLiteral(_)
                        | IntegerMathTerm::MathValue { .. }
                        | IntegerMathTerm::Embed(_)
                        | IntegerMathTerm::ShiftLeft { .. }
                        | IntegerMathTerm::Quotient(..)
                        | IntegerMathTerm::Remainder(..) => unreachable!(),
                    }
                }
                IntegerMathTerm::MathValue { .. }
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => None,
            }
        }

        fn expand(
            &mut self,
            term: &ScalarTerm,
            authenticated: bool,
            upper_axiom: usize,
            depth: usize,
        ) -> Option<(IntegerMathTerm, Polynomial)> {
            self.nodes = self.nodes.checked_add(1)?;
            if self.nodes > MAXIMUM_MULTIPLE_NODES || depth > MAXIMUM_MULTIPLE_DEPTH {
                return None;
            }
            match term {
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(ty),
                } if Self::fixed_non_address(*ty) => self.expand_var(*ty, *id, upper_axiom, depth),
                ScalarTerm::Integer {
                    scalar_type: ty,
                    value,
                } if Self::fixed_non_address(*ty) => {
                    let constant =
                        big_integer_literal(IntegerMathLiteral::from_integer_value(*value));
                    let poly = if constant.is_zero() {
                        Vec::new()
                    } else {
                        vec![(Vec::new(), constant)]
                    };
                    Some((IntegerMathTerm::literal(*value), poly))
                }
                ScalarTerm::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                } if Self::fixed_non_address(*source_type)
                    && Self::fixed_non_address(*target_type)
                    && source_type != target_type
                    && source_type.can_widen_to(*target_type)
                    && operand.scalar_type() == ScalarType::Integer(*source_type) =>
                {
                    self.expand(operand, false, upper_axiom, depth + 1)
                }
                ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                } if Self::fixed_non_address(*source_type)
                    && Self::fixed_non_address(*target_type)
                    && source_type.minimum_value().is_some()
                    && target_type.minimum_value().is_some()
                    && source_type != target_type
                    && source_type.can_exact_cast_to(*target_type)
                    && !source_type.can_widen_to(*target_type)
                    && operand.scalar_type() == ScalarType::Integer(*source_type) =>
                {
                    let (math, poly) = self.expand(operand, false, upper_axiom, depth + 1)?;
                    if !authenticated {
                        push_carrier_bounds(&mut self.required_bounds, *target_type, &math)?;
                    }
                    Some((math, poly))
                }
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: ty,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerSubtract {
                    scalar_type: ty,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerMultiply {
                    scalar_type: ty,
                    left,
                    right,
                } if Self::fixed_non_address(*ty)
                    && ty.minimum_value().is_some()
                    && left.scalar_type() == ScalarType::Integer(*ty)
                    && right.scalar_type() == ScalarType::Integer(*ty) =>
                {
                    let (left_math, left_poly) =
                        self.expand(left, false, upper_axiom, depth + 1)?;
                    let (right_math, right_poly) =
                        self.expand(right, false, upper_axiom, depth + 1)?;
                    let (math, poly) = match term {
                        ScalarTerm::ExactIntegerAdd { .. } => (
                            IntegerMathTerm::Add(Box::new(left_math), Box::new(right_math)),
                            combine_polynomials(left_poly, right_poly, false)?,
                        ),
                        ScalarTerm::ExactIntegerSubtract { .. } => (
                            IntegerMathTerm::Subtract(Box::new(left_math), Box::new(right_math)),
                            combine_polynomials(left_poly, right_poly, true)?,
                        ),
                        ScalarTerm::ExactIntegerMultiply { .. } => (
                            IntegerMathTerm::Multiply(Box::new(left_math), Box::new(right_math)),
                            multiply_polynomials(&left_poly, &right_poly)?,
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
                        | ScalarTerm::IeeeFloatBits { .. } => unreachable!(),
                    };
                    if !authenticated {
                        push_carrier_bounds(&mut self.required_bounds, *ty, &math)?;
                    }
                    Some((math, poly))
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
                | ScalarTerm::IeeeFloatBits { .. } => None,
            }
        }
    }

    let mut used_math = vec![false; math_definitions.len()];
    let mut active_math = vec![false; math_definitions.len()];
    let mut walk = Walk {
        definitions: &definitions,
        used: &mut used,
        math_definitions: &math_definitions,
        used_math: &mut used_math,
        active_math: &mut active_math,
        required_bounds: Vec::new(),
        nodes: 0,
    };
    let Some((_, poly)) = walk.expand(dividend, false, upper_axiom, 0) else {
        return Ok(None);
    };
    let walk_required_bounds = walk.required_bounds;
    if let Some(slot) = used.iter().position(|used| !*used) {
        return Err(IntegerAffineWitnessError::DefinitionShapeMismatch(
            witness.definition_axioms[slot],
        ));
    }
    if used_math.iter().any(|used| !*used) {
        return Ok(None);
    }
    let mut required_bounds: Vec<Proposition> =
        Vec::with_capacity(math_definitions.len() + walk_required_bounds.len());
    required_bounds.extend(math_definitions.iter().map(|(prop, _, _)| (*prop).clone()));
    for bound in walk_required_bounds {
        if !required_bounds.contains(&bound) {
            required_bounds.push(bound);
        }
    }
    let divisor_literal = ScalarTerm::Integer {
        scalar_type,
        value: divisor_value,
    };
    let zero = ScalarTerm::Integer {
        scalar_type,
        value: scalar_type.zero(),
    };
    for (mut factors, coefficient) in poly {
        if coefficient
            .div_rem(&divisor_big)
            .is_some_and(|(_, remainder)| remainder.is_zero())
        {
            continue;
        }
        // One divisible factor suffices for this monomial. Keep its proof
        // alongside the carrier bounds so the receiver checks both.
        factors.dedup();
        let mut alternatives = Vec::new();
        for (ty, id) in factors {
            let factor = ScalarTerm::value(id, ScalarType::Integer(ty));
            if ty != scalar_type || &factor == dividend {
                continue;
            }
            let remainder =
                ScalarTerm::exact_integer_remainder(ty, factor, divisor_literal.clone())
                    .map_err(|_| IntegerAffineWitnessError::TargetTypeMismatch)?;
            alternatives.push(Proposition::Equal(remainder, zero.clone()));
        }
        let premise = match alternatives.len() {
            0 => return Ok(None),
            1 => alternatives.pop().expect("one factor premise"),
            _ => Proposition::Disjunction(alternatives),
        };
        if !required_bounds.contains(&premise) {
            required_bounds.push(premise);
        }
    }
    Ok(Some(CheckedIntegerAffineForm {
        root: witness.root.clone(),
        target: witness.target.clone(),
        integer_type: scalar_type,
        coefficient: 0,
        offset: 0,
        endpoint_steps: vec![CheckedIntegerEndpointStep::MultipleRemainder { required_bounds }],
    }))
}

fn check_multiple_premise(
    required: &[Proposition],
    root_bound: &Proposition,
) -> Result<(), IntegerAffineBoundConversionError> {
    let matches = match required {
        [] => *root_bound == Proposition::Truth,
        [single] => root_bound == single,
        many => {
            matches!(root_bound, Proposition::Conjunction(parts) if parts.as_slice() == many)
        }
    };
    matches
        .then_some(())
        .ok_or(IntegerAffineBoundConversionError::RootBoundMismatch)
}

pub(super) fn map_multiple_bound(
    form: &CheckedIntegerAffineForm,
    root_bound: &Proposition,
) -> Result<Proposition, IntegerAffineBoundConversionError> {
    let Some(required) = form.multiple_remainder_bounds() else {
        return Err(IntegerAffineBoundConversionError::RootBoundMismatch);
    };
    check_multiple_premise(required, root_bound)?;
    let zero = fixed_integer_term(form.integer_type(), 0)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    Ok(Proposition::LessOrEqual(form.target().clone(), zero))
}

pub(super) fn check_multiple_bound(
    form: &CheckedIntegerAffineForm,
    required: &[Proposition],
    root_bound: &Proposition,
    conclusion: &Proposition,
) -> Result<(), IntegerAffineBoundConversionError> {
    check_multiple_premise(required, root_bound)?;
    let zero = fixed_integer_term(form.integer_type(), 0)
        .ok_or(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)?;
    if let Proposition::LessOrEqual(left, right) = conclusion
        && ((left == form.target() && right == &zero) || (left == &zero && right == form.target()))
    {
        Ok(())
    } else {
        Err(IntegerAffineBoundConversionError::ConclusionMismatch)
    }
}

#[cfg(test)]
mod tests;
