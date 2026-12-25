// Local checker for `IntegerOrderDiscreteness`, bridging strict (`<`) and non-strict (`<=`) integer bounds via +/-1 adjacency or open `+ 1` math terms.

use semantic_vocabulary::{IntegerMathTerm, IntegerValue, Proposition, ScalarTerm};

use super::ProofError;

pub(crate) fn check(relation: &Proposition, conclusion: &Proposition) -> Result<(), ProofError> {
    // The same law with open endpoints, stated over the mathematical
    // integers: `a < b` gives `a + 1 <= b`. A scalar `a < b` is cited in
    // its mathematical reading. A rigid width's range is this shape:
    // `value < limit` keeps `value + 1` at most `limit`.
    if let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(left, one), right) = conclusion
    {
        let lifted;
        let Some(Proposition::IntegerMathLessThan(strict_left, strict_right)) = (match relation {
            Proposition::IntegerMathLessThan(..) => Some(relation),
            Proposition::LessThan(..) => {
                lifted = super::integer_math_normalization::lift_fixed_integer_relation(relation);
                lifted.as_ref()
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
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
            | Proposition::ModelSpecificWritten { .. } => None,
        }) else {
            return Err(ProofError::RulePremiseMismatch(
                "integer order discreteness",
            ));
        };
        return (strict_left == left.as_ref()
            && strict_right == right
            && **one == IntegerMathTerm::literal(IntegerValue::Unsigned(1)))
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch);
    }
    match (relation, conclusion) {
        (
            Proposition::LessOrEqual(left, right),
            Proposition::LessThan(strict_left, strict_right),
        ) => {
            same_carrier(left, right)?;
            ((right == strict_right && is_adjacent(left, strict_left, false))
                || (left == strict_left && is_adjacent(right, strict_right, true)))
            .then_some(())
            .ok_or(ProofError::IntegerOrderConclusionMismatch)
        }
        (Proposition::LessThan(left, right), Proposition::LessOrEqual(bound_left, bound_right)) => {
            same_carrier(left, right)?;
            ((right == bound_right && is_adjacent(left, bound_left, true))
                || (left == bound_left && is_adjacent(right, bound_right, false)))
            .then_some(())
            .ok_or(ProofError::IntegerOrderConclusionMismatch)
        }
        (Proposition::LessOrEqual(_, _) | Proposition::LessThan(_, _), _) => {
            Err(ProofError::IntegerOrderConclusionMismatch)
        }
        _ => Err(ProofError::RulePremiseMismatch(
            "integer order discreteness",
        )),
    }
}

fn same_carrier(left: &ScalarTerm, right: &ScalarTerm) -> Result<(), ProofError> {
    (left.scalar_type() == right.scalar_type())
        .then_some(())
        .ok_or(ProofError::RulePremiseMismatch(
            "integer order discreteness",
        ))
}

// Checks whether `candidate` is `literal + 1` (when `increasing`) or `literal - 1` on the
// same computational carrier without wrapping. Uses checked native arithmetic for compact
// literals and falls back to `BigInt` + `integer_literal` round-tripping for >128-bit carriers.
fn is_adjacent(literal: &ScalarTerm, candidate: &ScalarTerm, increasing: bool) -> bool {
    if literal.scalar_type() != candidate.scalar_type() {
        return false;
    }
    if let (
        ScalarTerm::Integer {
            scalar_type,
            value: lit_val,
        },
        ScalarTerm::Integer {
            value: cand_val, ..
        },
    ) = (literal, candidate)
    {
        if !scalar_type.is_computational() || !scalar_type.admits(*cand_val) {
            return false;
        }
        return match (*lit_val, *cand_val) {
            (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                if increasing {
                    left_value.checked_add(1) == Some(right_value)
                } else {
                    left_value.checked_sub(1) == Some(right_value)
                }
            }
            (IntegerValue::Unsigned(left_value), IntegerValue::Unsigned(right_value)) => {
                if increasing {
                    left_value.checked_add(1) == Some(right_value)
                } else {
                    left_value.checked_sub(1) == Some(right_value)
                }
            }
            _ => false,
        };
    }
    let (Some((integer_type, value)), Some((cand_type, cand_value))) =
        (literal.integer_big(), candidate.integer_big())
    else {
        return false;
    };
    if integer_type != cand_type || !integer_type.is_computational() {
        return false;
    }
    let step = bignum::BigInt::from_i128(if increasing { 1 } else { -1 });
    let expected = value.add(&step);
    expected == cand_value
        && ScalarTerm::integer_literal(integer_type, expected)
            .ok()
            .as_ref()
            == Some(candidate)
}

#[cfg(test)]
fn adjacent(literal: &ScalarTerm, increasing: bool) -> Option<ScalarTerm> {
    let (integer_type, value) = literal.integer_big()?;
    if !integer_type.is_computational() {
        return None;
    }
    let step = bignum::BigInt::from_i128(if increasing { 1 } else { -1 });
    ScalarTerm::integer_literal(integer_type, value.add(&step)).ok()
}

#[cfg(test)]
#[path = "tests/discreteness.rs"]
mod tests;
