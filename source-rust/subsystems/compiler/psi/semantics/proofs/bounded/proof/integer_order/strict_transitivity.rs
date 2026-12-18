// Local checker for `IntegerStrictOrderTransitivity`: composes two same-domain integer order edges (at least one strict) into `<`.

use semantic_vocabulary::{Proposition, ScalarType};

use super::{ProofError, mathematical_order, scalar_order};

pub(crate) fn check(
    left_to_middle: &Proposition,
    middle_to_right: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    if let (Some(first), Some(second), Proposition::LessThan(left, right)) = (
        scalar_order(left_to_middle),
        scalar_order(middle_to_right),
        conclusion,
    ) {
        let scalar_type = first.1.scalar_type();
        if !matches!(scalar_type, ScalarType::Integer(_))
            || [first.2, second.1, second.2, left, right]
                .iter()
                .any(|term| term.scalar_type() != scalar_type)
        {
            return Err(ProofError::RulePremiseMismatch(
                "strict integer order carrier",
            ));
        }
        return endpoints(first, second, left, right);
    }
    if let (Some(first), Some(second), Proposition::IntegerMathLessThan(left, right)) = (
        mathematical_order(left_to_middle),
        mathematical_order(middle_to_right),
        conclusion,
    ) {
        return endpoints(first, second, left, right);
    }
    Err(ProofError::RulePremiseMismatch(
        "strict integer order transitivity",
    ))
}

fn endpoints<Term: Eq>(
    first: (bool, &Term, &Term),
    second: (bool, &Term, &Term),
    left: &Term,
    right: &Term,
) -> Result<(), ProofError> {
    // Composing two weak (`<=`) edges cannot yield a strict (`<`) conclusion.
    if !first.0 && !second.0 {
        return Err(ProofError::RulePremiseMismatch("strict integer order edge"));
    }
    if first.2 != second.1 {
        return Err(ProofError::IntegerOrderMiddleMismatch);
    }
    (first.1 == left && second.2 == right)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}

#[cfg(test)]
#[path = "tests/strict_transitivity.rs"]
mod tests;
