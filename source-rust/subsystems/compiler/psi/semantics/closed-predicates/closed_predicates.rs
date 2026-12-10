//! Evaluate published predicates over concrete operands under the same resource
//! limits during compilation and interpretation. A deciding child ends guard
//! evaluation, even when another operand is unknown.
#![forbid(unsafe_code)]

mod budget;
mod ieee;
mod integer;

pub use budget::{PredicateBudget, PredicateSizeLimit, check_predicate_evaluation_size};
pub use ieee::{closed_float_integer_conversion, closed_ieee_relation};
pub use integer::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
    check_integer_math_term_size,
};

use numerics::float_semantics::FloatMeaning;
use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType};

/// Decide `proposition`.
///
/// `leaf` is called only for a proposition that is not a conjunction,
/// disjunction, or implication. A deciding child ends the walk, so a later
/// sibling is not visited.
pub fn closed_guard_with<E>(
    proposition: &Proposition,
    mut leaf: impl FnMut(&Proposition) -> Result<Option<bool>, E>,
) -> Result<Option<bool>, E> {
    walk(proposition, &mut leaf)
}

/// Decide a closed proposition from literals and closed integer terms.
pub fn closed_guard(
    proposition: &Proposition,
    integers: &mut ClosedIntegerEvaluator,
) -> Result<Option<bool>, ClosedIntegerEvaluationError> {
    closed_guard_with_float_meanings(proposition, integers, &|_| None)
}

/// A float observation can have a mathematical meaning without established
/// representation bits. Only IEEE comparisons and meaning projections consult it.
pub fn closed_guard_with_float_meanings(
    proposition: &Proposition,
    integers: &mut ClosedIntegerEvaluator,
    observe: &impl Fn(&ScalarTerm) -> Option<FloatMeaning>,
) -> Result<Option<bool>, ClosedIntegerEvaluationError> {
    closed_guard_with(proposition, |leaf| closed_leaf(leaf, integers, observe))
}

fn walk<E>(
    proposition: &Proposition,
    leaf: &mut impl FnMut(&Proposition) -> Result<Option<bool>, E>,
) -> Result<Option<bool>, E> {
    match proposition {
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            let identity = matches!(proposition, Proposition::Conjunction(_));
            let mut unknown = false;
            for child in children {
                match walk(child, leaf)? {
                    Some(value) if value != identity => return Ok(Some(value)),
                    Some(_) => {}
                    None => unknown = true,
                }
            }
            Ok((!unknown).then_some(identity))
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => match walk(premise, leaf)? {
            Some(false) => Ok(Some(true)),
            Some(true) => walk(conclusion, leaf),
            None => Ok(walk(conclusion, leaf)?.filter(|value| *value)),
        },
        other => leaf(other),
    }
}

fn closed_leaf(
    proposition: &Proposition,
    integers: &mut ClosedIntegerEvaluator,
    observe: &impl Fn(&ScalarTerm) -> Option<FloatMeaning>,
) -> Result<Option<bool>, ClosedIntegerEvaluationError> {
    Ok(match proposition {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::DeclarationIdentity(clause) => {
            if let Some(identical) = clause.raw_float_literal_identity() {
                Some(identical)
            } else if clause.is_float_meaning() {
                crate::check_predicate_evaluation_size([proposition])
                    .map_err(|_| ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                crate::ieee::closed_float_meaning_equality(clause, observe)
            } else {
                None
            }
        }
        Proposition::ScalarIeeeFloatComparison { .. } => {
            crate::ieee::ieee_relation(proposition, observe)
        }
        Proposition::FloatIntegerConversion(clause) => {
            use numerics::float_semantics::{FloatSemanticEvaluationError, FloatToIntegerError};
            match crate::closed_float_integer_conversion(clause, observe, 4096) {
                Ok(truth) => truth,
                Err(FloatSemanticEvaluationError::IntegerConversion(
                    FloatToIntegerError::MaterializationLimit { .. },
                )) => {
                    return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
                }
                Err(_) => None,
            }
        }
        Proposition::Equal(left, right) if left.scalar_type() == ScalarType::Boolean => left
            .boolean_value()
            .zip(right.boolean_value())
            .map(|(left, right)| left == right),
        semantic_vocabulary::ordered_comparison_operands!(left, right) => {
            if left.scalar_type() != right.scalar_type() {
                return Ok(None);
            }
            let ordering = match (left, right) {
                (
                    ScalarTerm::Integer {
                        scalar_type,
                        value: left,
                    },
                    ScalarTerm::Integer { value: right, .. },
                ) => scalar_type.compare(*left, *right),
                _ => left.integer_big().zip(right.integer_big()).and_then(
                    |((ty, left), (right_ty, right))| ty.compare_big_with(&left, right_ty, &right),
                ),
            };
            ordering.map(|ordering| match proposition {
                Proposition::Equal(..) => ordering.is_eq(),
                Proposition::LessThan(..) => ordering.is_lt(),
                _ => !ordering.is_gt(),
            })
        }
        semantic_vocabulary::integer_math_comparison_operands!(left, right) => integers
            .compare(left, right)?
            .map(|ordering| match proposition {
                Proposition::IntegerMathEqual(..) => ordering.is_eq(),
                Proposition::IntegerMathLessThan(..) => ordering.is_lt(),
                _ => !ordering.is_gt(),
            }),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, ScalarTerm,
    };

    fn literal(value: IeeeFloatValue) -> ScalarTerm {
        ScalarTerm::IeeeFloatLiteral(value)
    }

    #[test]
    fn closed_guard_compares_wide_literals_at_their_declared_width() {
        use semantic_vocabulary::{IntegerSign, IntegerType};
        let ty = IntegerType::new(IntegerSign::Unsigned, 257).unwrap();
        let one = bignum::BigInt::from_u64(1);
        let high = one.shl_bits(256);
        let left = ScalarTerm::integer_literal(ty, high.clone()).unwrap();
        let right = ScalarTerm::integer_literal(ty, high.add(&one)).unwrap();
        let mut evaluator = ClosedIntegerEvaluator::default();
        for (guard, expected) in [
            (Proposition::LessThan(left.clone(), right.clone()), true),
            (Proposition::LessOrEqual(right.clone(), left.clone()), false),
            (Proposition::Equal(left.clone(), left), true),
        ] {
            assert_eq!(
                closed_guard(&guard, &mut evaluator).unwrap(),
                Some(expected)
            );
        }
    }

    #[test]
    fn mismatched_float_formats_stay_unknown() {
        let mut integers = ClosedIntegerEvaluator::default();
        let guard = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessThan,
            format: IeeeFloatFormat::Binary32,
            left: literal(IeeeFloatValue::Binary32(0x3f80_0000)),
            right: literal(IeeeFloatValue::Binary64(0x4000_0000_0000_0000)),
        };
        assert_eq!(closed_guard(&guard, &mut integers).unwrap(), None);
    }
}
