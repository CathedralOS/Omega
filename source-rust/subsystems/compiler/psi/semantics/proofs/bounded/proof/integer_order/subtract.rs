// Local checker for `IntegerSubtractOrder`: `result == left - right` and `0 < right` yield `result < left` on a computational carrier.

use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ScalarType};

use super::ProofError;

pub(crate) fn check(
    difference: &Proposition,
    positive: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    let Proposition::Equal(
        result,
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        },
    ) = difference
    else {
        return Err(ProofError::RulePremiseMismatch("integer subtraction order"));
    };
    let Proposition::LessThan(zero, decrement) = positive else {
        return Err(ProofError::RulePremiseMismatch(
            "integer subtraction positivity",
        ));
    };
    if !scalar_type.is_computational()
        || result.scalar_type() != ScalarType::Integer(*scalar_type)
        || zero.scalar_type() != ScalarType::Integer(*scalar_type)
        || decrement != right.as_ref()
        || !matches!(
            zero.integer_value(),
            Some((_, IntegerValue::Signed(0) | IntegerValue::Unsigned(0)))
        )
    {
        return Err(ProofError::RulePremiseMismatch("integer subtraction order"));
    }
    matches!(conclusion, Proposition::LessThan(a, b) if a == result && b == left.as_ref())
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}
