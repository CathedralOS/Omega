#![deny(clippy::wildcard_enum_match_arm)]
// Evaluates published `Proposition` trees over concrete operands under shared
// resource limits so compilation and interpretation agree on every closed guard.
//
// `walk` implements three-valued Kleene short-circuiting over `Conjunction`,
// `Disjunction`, and `Implication`: as soon as one child settles the connective
// (a `false` conjunct, a `true` disjunct, a `false` premise, or a `true`
// conclusion), we return immediately without visiting remaining siblings, even
// when another operand is open/unknown. `closed_leaf` then dispatches each
// atomic proposition to raw float bit-identity, IEEE float semantics (optionally
// consulting a caller-supplied `FloatMeaning` observer for values whose math
// meaning is known without fixed representation bits), fixed-width integer
// comparison, or the bounded `ClosedIntegerEvaluator`.
//
// Scope boundary: this crate only decides predicates that reduce to concrete
// literals, closed integer math terms, or caller-observed float meanings. Open
// variables, mismatched scalar/float formats, and non-closed declarations return
// `Ok(None)` so callers fall back to symbolic proving or runtime checks. Budget
// exhaustion returns `Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)`
// instead of silently downgrading an oversized predicate to unknown.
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
            // `identity` is the neutral element (`true` for conjunction, `false` for
            // disjunction). Any child that disagrees with `identity` is absorbing and
            // decides the whole node immediately; otherwise we return `Some(identity)`
            // only if every child resolved without hitting `None`.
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
        } => {
            if let Some(premise_value) = walk(premise, leaf)? {
                if premise_value {
                    walk(conclusion, leaf)
                } else {
                    Ok(Some(true))
                }
            } else {
                Ok(walk(conclusion, leaf)?.filter(|value| *value))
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
        | Proposition::ModelSpecificWritten { .. } => leaf(proposition),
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
            // Cap endpoint materialization at 4096 bits to match the maximum fixed-width
            // integer; only materialization exhaustion is a resource error, while other
            // conversion errors stay unknown (`None`).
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
        Proposition::Equal(left, right)
            if left.scalar_type()
                == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) =>
        {
            left.boolean_value()
                .zip(right.boolean_value())
                .map(|(left, right)| left == right)
        }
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
                Proposition::LessOrEqual(..) => !ordering.is_gt(),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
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
                    unreachable!("ordered comparison operands only match ordered propositions")
                }
            })
        }
        semantic_vocabulary::integer_math_comparison_operands!(left, right) => integers
            .compare(left, right)?
            .map(|ordering| match proposition {
                Proposition::IntegerMathEqual(..) => ordering.is_eq(),
                Proposition::IntegerMathLessThan(..) => ordering.is_lt(),
                Proposition::IntegerMathLessOrEqual(..) => !ordering.is_gt(),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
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
                    unreachable!(
                        "integer math comparison operands only match integer math propositions"
                    )
                }
            }),
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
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
        let integer_type = IntegerType::new(IntegerSign::Unsigned, 257).unwrap();
        let one = bignum::BigInt::from_u64(1);
        let high = one.shl_bits(256);
        let left = ScalarTerm::integer_literal(integer_type, high.clone()).unwrap();
        let right = ScalarTerm::integer_literal(integer_type, high.add(&one)).unwrap();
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
