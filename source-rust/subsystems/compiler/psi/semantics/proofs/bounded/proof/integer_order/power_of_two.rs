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
        _ => {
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
