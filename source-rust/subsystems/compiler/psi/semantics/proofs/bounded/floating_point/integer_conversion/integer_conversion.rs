// Exactness and conversion-rule checker for integer/IEEE-float casts.
//
// We check four things without invoking rounded converters as evidence:
// 1. `closed_float_integer_relation` decides closed `IeeeFloatIntegerExact`
//    (finite, integral, in-range, and not `-0.0`) and closed
//    `FloatIntegerConversion` graphs under a 4096-bit endpoint budget.
// 2. `float_integer_conversion_substitution` rewrites a goal across an IEEE
//    equality to a finite nonzero literal by reusing scalar substitution inside
//    this checked rule without publishing a raw bit-identity node.
// 3. `check_float_integer_conversion` verifies either that an exact-eligibility
//    premise entails a converter precondition, or that a transported goal matches
//    the independently proved substituted premise.
// 4. `check_integer_float_exact` admits integer-to-float casts when either the
//    entire source carrier fits within `(precision, maximum_exponent)` or a
//    literal's stripped significand fits.

// Scope boundary: IEEE equality transports float-source goals only at a finite
// nonzero literal, because a finite nonzero value has a unique bit encoding in
// its format whereas zero equality (`-0.0 == +0.0`) would erase a negative zero
// sign. Total conversion graphs keep their named converter semantics separately
// from exactness obligations, and resource limits propagate as errors rather
// than folding to `false`.

// Provenance: exhaustive miniature-format and literal-boundary tests live in `tests.rs`.

use crate::float_meaning::meaning;
use numerics::float_semantics::{FloatMeaning, FloatSemanticEvaluationError};
use semantic_vocabulary::{
    IeeeFloatComparisonKind, IeeeFloatValue, IntegerValue, Proposition, PropositionContext,
    PropositionError, ScalarTerm,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FloatIntegerError {
    Malformed(std::sync::Arc<PropositionError>),
    Semantic(FloatSemanticEvaluationError),
    Transport(crate::PredicateDenotationError),
    Unsupported(&'static str),
    NotEstablished,
}

/// A closed leaf decision, shared by the explicit proof evidence primitive and
/// guard consumers. Unknown inputs remain unknown; only semantic conversion
/// failure makes a graph false. Resource/internal failures retain their error.
pub fn closed_float_integer_relation(
    proposition: &Proposition,
) -> Result<Option<bool>, FloatIntegerError> {
    closed_with_endpoint_budget(proposition, 4096)
}

fn closed_with_endpoint_budget(
    proposition: &Proposition,
    maximum_endpoint_bits: u64,
) -> Result<Option<bool>, FloatIntegerError> {
    proposition
        .validate()
        .map_err(|error| FloatIntegerError::Malformed(std::sync::Arc::new(error)))?;
    match proposition {
        Proposition::IeeeFloatIntegerExact { source, target } => {
            let ScalarTerm::IeeeFloatLiteral(source) = source else {
                return Ok(None);
            };
            let target = semantic_vocabulary::fixed_integer_type(*target)
                .map_err(FloatIntegerError::Unsupported)?;
            Ok(Some(match meaning(*source) {
                FloatMeaning::FiniteNonZero(value) => value
                    .to_integer_exact()
                    .is_some_and(|value| target.admits(&value)),
                FloatMeaning::Zero { negative } => !negative,
                FloatMeaning::NaN | FloatMeaning::Infinity { .. } => false,
            }))
        }
        Proposition::FloatIntegerConversion(clause) => {
            closed_predicates::closed_float_integer_conversion(
                clause,
                &|_| None,
                maximum_endpoint_bits,
            )
            .map_err(FloatIntegerError::Semantic)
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
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => Ok(None),
    }
}

fn finite_literal_equality(equality: &Proposition) -> Option<(&ScalarTerm, IeeeFloatValue)> {
    let Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format,
        left,
        right,
    } = equality
    else {
        return None;
    };
    let (subject, literal) = match (left, right) {
        (subject, ScalarTerm::IeeeFloatLiteral(value))
        | (ScalarTerm::IeeeFloatLiteral(value), subject)
            if matches!(meaning(*value), FloatMeaning::FiniteNonZero(_)) =>
        {
            (subject, *value)
        }
        _ => return None,
    };
    (literal.format() == *format
        && subject.scalar_type() == semantic_vocabulary::ScalarType::IeeeFloat(*format))
    .then_some((subject, literal))
}

/// Inventory a usable equality once. This does not prove its truth; the
/// conversion rule still checks the actual cited proof evidence and both goals.
pub fn float_integer_equality_subject(equality: &Proposition) -> Option<&ScalarTerm> {
    finite_literal_equality(equality).map(|(subject, _)| subject)
}

/// Compute the required second premise of the conversion rule. The first
/// premise is an independently checked IEEE equality at this same source.
/// This function performs no proof search and publishes no raw identity fact.
pub fn float_integer_conversion_substitution(
    context: &PropositionContext,
    goal: &Proposition,
    equality: &Proposition,
) -> Result<Proposition, FloatIntegerError> {
    if !matches!(
        goal,
        Proposition::IeeeFloatIntegerExact { .. } | Proposition::ScalarIeeeFloatComparison { .. }
    ) {
        return Err(FloatIntegerError::Unsupported(
            "integer conversion transport has a different goal family",
        ));
    }
    context
        .validate(equality)
        .map_err(|error| FloatIntegerError::Malformed(std::sync::Arc::new(error)))?;
    let (subject, literal) =
        finite_literal_equality(equality).ok_or(FloatIntegerError::Unsupported(
            "integer conversion needs an IEEE equality to a finite nonzero literal",
        ))?;
    // A finite nonzero IEEE value has a unique encoding in its permanent
    // format. Reuse exact scalar substitution inside this checked semantic
    // rule, without adding an unproved raw-equality node to its proof evidence.
    let equation = Proposition::Equal(subject.clone(), ScalarTerm::IeeeFloatLiteral(literal));
    let substituted = crate::check_value_equality_substitution(context, goal, [&equation])
        .map_err(FloatIntegerError::Transport)?;
    if substituted == *goal {
        return Err(FloatIntegerError::NotEstablished);
    }
    Ok(substituted)
}

/// The caller has checked every supplied child and its dependency closure.
/// Exact eligibility entails only its converter conditions; equality transport
/// requires a separate proof of the exact substituted goal.
pub fn check_float_integer_conversion(
    context: &PropositionContext,
    goal: &Proposition,
    premise: &Proposition,
    computed: Option<&Proposition>,
) -> Result<(), FloatIntegerError> {
    if computed.is_none() {
        context
            .validate(premise)
            .map_err(|error| FloatIntegerError::Malformed(std::sync::Arc::new(error)))?;
        context
            .validate(goal)
            .map_err(|error| FloatIntegerError::Malformed(std::sync::Arc::new(error)))?;
        let Proposition::IeeeFloatIntegerExact { source, target } = premise else {
            return Err(FloatIntegerError::NotEstablished);
        };
        let carrier = semantic_vocabulary::fixed_integer_type(*target)
            .map_err(FloatIntegerError::Unsupported)?;
        let requirements =
            semantic_vocabulary::float_integer_preconditions(source.clone(), carrier)
                .map_err(FloatIntegerError::Unsupported)?;
        return if requirements.contains(goal) {
            Ok(())
        } else {
            Err(FloatIntegerError::NotEstablished)
        };
    }
    let expected = float_integer_conversion_substitution(context, goal, premise)?;
    if Some(&expected) == computed {
        Ok(())
    } else {
        Err(FloatIntegerError::NotEstablished)
    }
}

// Strip trailing powers of two so `bits - trailing_zeros` is the exact
// significand width; `bits - 1` is the unbiased exponent of the leading bit.
fn integer_magnitude_exact(magnitude: u128, precision: u64, maximum_exponent: u64) -> bool {
    magnitude == 0 || {
        let bits = u64::from(u128::BITS - magnitude.leading_zeros());
        bits - u64::from(magnitude.trailing_zeros()) <= precision && bits - 1 <= maximum_exponent
    }
}

/// The complete source carrier embeds, or this particular integer has at
/// most the target precision's significant bits after removing powers of two.
/// No rounded conversion result is used as evidence. The canonical formats
/// represent every integer quantum; only precision and maximum exponent matter.
pub fn check_integer_float_exact(
    context: &PropositionContext,
    goal: &Proposition,
) -> Result<(), FloatIntegerError> {
    context
        .validate(goal)
        .map_err(|error| FloatIntegerError::Malformed(std::sync::Arc::new(error)))?;
    let Proposition::IntegerIeeeFloatExact { source, target } = goal else {
        return Err(FloatIntegerError::NotEstablished);
    };
    let carrier = source
        .scalar_type()
        .as_integer()
        .ok_or(FloatIntegerError::NotEstablished)?;
    let carrier =
        semantic_vocabulary::fixed_integer_type(carrier).map_err(FloatIntegerError::Unsupported)?;
    let (precision, maximum_exponent) = match target {
        semantic_vocabulary::IeeeFloatFormat::Binary32 => (24u64, 127u64),
        semantic_vocabulary::IeeeFloatFormat::Binary64 => (53, 1023),
    };
    let all_values = carrier.width() - u64::from(carrier.is_signed()) <= precision
        && carrier.width() - 1 <= maximum_exponent;
    let exact = if let ScalarTerm::Integer { value, .. } = source {
        let magnitude = match value {
            IntegerValue::Signed(value) => value.unsigned_abs(),
            IntegerValue::Unsigned(value) => *value,
        };
        integer_magnitude_exact(magnitude, precision, maximum_exponent)
    } else {
        all_values
            && matches!(
                source,
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
            )
    };
    exact.then_some(()).ok_or(FloatIntegerError::NotEstablished)
}

#[cfg(test)]
mod tests;
