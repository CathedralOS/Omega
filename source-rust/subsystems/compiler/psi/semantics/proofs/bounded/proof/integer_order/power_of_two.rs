use semantic_vocabulary::{IntegerMathTerm, IntegerValue, Proposition};

use super::ProofError;
use super::integer_math_normalization::lift_fixed_integer_relation;

/// `1 << count`.
pub(crate) fn power(count: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::ShiftLeft {
        value: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        count: Box::new(count),
    }
}

pub(crate) fn check(order: &Proposition, conclusion: &Proposition) -> Result<(), ProofError> {
    let lifted = lift_fixed_integer_relation(order);
    let Some(Proposition::IntegerMathLessOrEqual(low, high)) = (match order {
        Proposition::IntegerMathLessOrEqual(..) => Some(order),
        _ => lifted.as_ref(),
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
    (conclusion == &Proposition::IntegerMathLessOrEqual(power(low.clone()), power(high.clone())))
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

#[cfg(test)]
#[path = "tests/power_of_two.rs"]
mod tests;
