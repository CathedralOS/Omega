// Positive IEEE floating-point order and equality chain checker (`<`, `<=`, `==`).
//
// We walk the caller's cited premises in order, verifying that every step stays
// in the goal's permanent `IeeeFloatFormat` and joins complete `ScalarTerm`
// subjects end-to-end. Because IEEE equality is symmetric and implies both
// `a <= b` and `b <= a` (for non-NaN values), we track both forward and reverse
// frontiers when the conclusion is symmetric and allow equality edges to traverse
// in either direction. A strict `<` conclusion requires at least one strict edge.

// Scope boundary: comparison meaning is kept separate from stored-bit identity
// (`-0.0 == +0.0` holds; `NaN == NaN` is false). An empty chain establishes
// nothing — in particular, never reflexivity for a possibly-NaN operand.
// NaN-inclusive complements (`!=`, `!<`, `!<=`) supply no positive order edge,
// and an `Equal` conclusion accepts equality premises only, never `<=` or `<`.

// Provenance: exhaustive 32-encoding / 32,768-triple miniature IEEE oracle and
// proof-evidence controls live in `model.rs` and `tests.rs`.

use semantic_vocabulary::{
    IeeeFloatComparisonKind, IeeeFloatFormat, Proposition, ScalarTerm, ScalarType,
};

use crate::ProofError;

#[cfg(test)]
mod tests;

struct Order<'a> {
    format: IeeeFloatFormat,
    left: &'a ScalarTerm,
    right: &'a ScalarTerm,
    strict: bool, // True only for `<`; at least one strict edge is needed for a `<` goal.
    symmetric: bool, // True only for `==`; allows traversing the edge in either direction.
}

fn order(proposition: &Proposition) -> Option<Order<'_>> {
    let Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    } = proposition
    else {
        return None;
    };
    let (strict, symmetric) = match kind {
        IeeeFloatComparisonKind::LessThan => (true, false),
        IeeeFloatComparisonKind::LessOrEqual => (false, false),
        IeeeFloatComparisonKind::Equal => (false, true),
        IeeeFloatComparisonKind::NotEqual
        | IeeeFloatComparisonKind::NotLessThan
        | IeeeFloatComparisonKind::NotLessOrEqual => return None,
    };
    let operand = ScalarType::IeeeFloat(*format);
    (left.scalar_type() == operand && right.scalar_type() == operand).then_some(Order {
        format: *format,
        left,
        right,
        strict,
        symmetric,
    })
}

/// Every premise is independently checked by the proof evidence traversal first.
/// Positive IEEE order is transitive, including infinities and equal signed
/// zeros; IEEE equality supplies a non-strict edge in either direction because
/// `a == b` implies both `a <= b` and `b <= a` for every IEEE value (false for
/// NaN). A strict conclusion needs a strict edge; an empty chain establishes
/// nothing, in particular no reflexive fact about a possibly-NaN value.
///
/// An equality conclusion needs a chain of equalities alone. IEEE equality
/// holds only between two non-NaN values with the same real value (so `-0.0
/// == 0.0`), which makes it symmetric and transitive; an order premise such as
/// `a <= b` would not carry equality on.
pub(crate) fn check_chain<'a>(
    conclusion: &Proposition,
    premises: impl IntoIterator<Item = &'a Proposition>,
) -> Result<(), ProofError> {
    let invalid = ProofError::IeeeFloatOrderMismatch;
    let goal = order(conclusion).ok_or_else(|| invalid("conclusion is not positive IEEE order"))?;
    let equality_only = |premise: &Order<'_>| !goal.symmetric || premise.symmetric;
    let mut premises = premises.into_iter();
    let step_from = |current: &ScalarTerm, edge: &Order<'a>| -> Option<&'a ScalarTerm> {
        if edge.left == current {
            Some(edge.right)
        } else if edge.symmetric && edge.right == current {
            Some(edge.left)
        } else {
            None
        }
    };
    let first = premises
        .next()
        .and_then(order)
        .ok_or_else(|| invalid("chain has no positive ordered premise"))?;
    if !equality_only(&first) {
        return Err(invalid("an equality chain cites an order premise"));
    }
    if first.format != goal.format {
        return Err(invalid("first premise changes the format or subject"));
    }
    // Equality has canonical endpoint order. The submitted chain can run
    // from either endpoint, even when its first edge touches both of them.
    let mut forward = step_from(goal.left, &first);
    let mut reverse = goal
        .symmetric
        .then(|| step_from(goal.right, &first))
        .flatten();
    if forward.is_none() && reverse.is_none() {
        return Err(invalid("first premise changes the format or subject"));
    }
    let mut strict = first.strict;
    for premise in premises {
        let next = order(premise).ok_or_else(|| invalid("premise is not positive IEEE order"))?;
        if !equality_only(&next) {
            return Err(invalid("an equality chain cites an order premise"));
        }
        if next.format != goal.format {
            return Err(invalid("middle subject or format does not rejoin"));
        }
        forward = forward.and_then(|from| step_from(from, &next));
        reverse = reverse.and_then(|from| step_from(from, &next));
        if forward.is_none() && reverse.is_none() {
            return Err(invalid("middle subject or format does not rejoin"));
        }
        strict |= next.strict;
    }
    if forward != Some(goal.right) && reverse != Some(goal.left) {
        return Err(invalid("last premise changes the result subject"));
    }
    if goal.strict && !strict {
        return Err(invalid("no premise establishes strict order"));
    }
    Ok(())
}
