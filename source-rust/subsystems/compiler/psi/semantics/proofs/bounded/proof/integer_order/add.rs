// Local checker for `IntegerAddOrder`: `result == left + right` and `0 < right` yield `left < result` on a computational carrier.

use semantic_vocabulary::{IntegerValue, Proposition, ScalarTerm, ScalarType};

use super::ProofError;

pub(crate) fn check(
    sum: &Proposition,
    positive: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    let Proposition::Equal(
        result,
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        },
    ) = sum
    else {
        return Err(ProofError::RulePremiseMismatch("integer addition order"));
    };
    let Proposition::LessThan(zero, increment) = positive else {
        return Err(ProofError::RulePremiseMismatch(
            "integer addition positivity",
        ));
    };
    if !scalar_type.is_computational()
        || result.scalar_type() != ScalarType::Integer(*scalar_type)
        || zero.scalar_type() != ScalarType::Integer(*scalar_type)
        || increment != right.as_ref()
        || !matches!(
            zero.integer_value(),
            Some((_, IntegerValue::Signed(0) | IntegerValue::Unsigned(0)))
        )
    {
        return Err(ProofError::RulePremiseMismatch("integer addition order"));
    }
    matches!(conclusion, Proposition::LessThan(a, b) if a == left.as_ref() && b == result)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}
