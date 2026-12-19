// Local checker for `IntegerPowerOfTwoOrder`: `c <= k |- (1 << c) <= (1 << k)` for a nonnegative literal exponent `c`.

use semantic_vocabulary::{IntegerMathTerm, IntegerValue, Proposition};

use super::ProofError;
use super::integer_math_normalization::lift_fixed_integer_relation;

/// `1 << count`.
#[cfg(test)]
pub(crate) fn power(count: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::ShiftLeft {
        value: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        count: Box::new(count),
    }
}

pub(crate) fn check(order: &Proposition, conclusion: &Proposition) -> Result<(), ProofError> {
    let lifted;
    let Some(Proposition::IntegerMathLessOrEqual(low, high)) = (match order {
        Proposition::IntegerMathLessOrEqual(..) => Some(order),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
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
            lifted = lift_fixed_integer_relation(order);
            lifted.as_ref()
        }
    }) else {
        return Err(ProofError::RulePremiseMismatch("power-of-two order"));
    };
    let IntegerMathTerm::IntegerLiteral(literal) = low else {
        return Err(ProofError::RulePremiseMismatch(
            "power-of-two order from a literal exponent",
        ));
    };
    // Requiring a nonnegative literal `low` ensures `0 <= low <= high`, so both powers
    // `1 << low` and `1 << high` denote ordinary nonnegative mathematical powers of two.
    if literal.negative() {
        return Err(ProofError::RulePremiseMismatch(
            "power-of-two order from a negative exponent",
        ));
    }
    let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
    matches!(
        conclusion,
        Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::ShiftLeft { value: lv, count: lc },
            IntegerMathTerm::ShiftLeft { value: hv, count: hc },
        ) if **lv == one && **lc == *low && **hv == one && **hc == *high
    )
    .then_some(())
    .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

#[cfg(test)]
#[path = "tests/power_of_two.rs"]
mod tests;
