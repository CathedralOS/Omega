// Local checker for `IntegerSubtractAntitone`, covering both unsigned saturating/exact difference monotonicity and exact subtraction antitonicity.

use semantic_vocabulary::{IntegerSign, Proposition, ScalarTerm, ScalarType};

use super::ProofError;

/// The value of an unsigned subtraction on its admitted inputs. An exact
/// difference has the same value as a clamped difference wherever it
/// forms. A value's reflexive equation supplies the difference from zero.
pub struct UnsignedDifference<'a> {
    pub result: &'a ScalarTerm,  // Defined unsigned output term.
    pub minuend: &'a ScalarTerm, // Left operand (or `result` itself for a reflexive `x == x` premise).
    pub subtrahend: ScalarTerm,  // Right operand (or carrier zero for a reflexive premise).
    pub saturated: bool,         // True iff defined by `SaturatingIntegerSubtract` (clamps at 0).
}

pub fn unsigned_difference(premise: &Proposition) -> Option<UnsignedDifference<'_>> {
    let Proposition::Equal(result, definition) = premise else {
        return None;
    };
    let ScalarType::Integer(integer) = result.scalar_type() else {
        return None;
    };
    if !integer.is_computational() || integer.sign() != IntegerSign::Unsigned {
        return None;
    }
    let (minuend, subtrahend, saturated) = match definition {
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer
            && left.scalar_type() == result.scalar_type()
            && right.scalar_type() == result.scalar_type() =>
        {
            (
                left.as_ref(),
                right.as_ref().clone(),
                matches!(definition, ScalarTerm::SaturatingIntegerSubtract { .. }),
            )
        }
        other if other == result => (
            result,
            ScalarTerm::integer(integer, integer.zero()).ok()?,
            false,
        ),
        _ => return None,
    };
    Some(UnsignedDifference {
        result,
        minuend,
        subtrahend,
        saturated,
    })
}

pub(crate) fn check(
    smaller: &Proposition,
    larger: &Proposition,
    order: &Proposition,
    conclusion: &Proposition,
) -> Result<(), ProofError> {
    if let (Some(after), Some(before)) = (unsigned_difference(smaller), unsigned_difference(larger))
        && (after.saturated || before.saturated)
    {
        let invalid = ProofError::RulePremiseMismatch("unsigned saturating subtraction order");
        if after.result.scalar_type() != before.result.scalar_type() {
            return Err(invalid);
        }
        let (smaller, smaller_minuend, smaller_subtrahend) =
            (after.result, after.minuend, &after.subtrahend);
        let (larger, larger_minuend, larger_subtrahend) =
            (before.result, before.minuend, &before.subtrahend);
        let Proposition::Conjunction(parts) = order else {
            return Err(invalid);
        };
        let ordered = |part: &Proposition, left: &ScalarTerm, right: &ScalarTerm| match part {
            Proposition::LessThan(a, b) if a == left && b == right => Some(true),
            Proposition::LessOrEqual(a, b) if a == left && b == right => Some(false),
            _ => None,
        };
        let [minuends, subtrahends, strict_premises @ ..] = parts.as_slice() else {
            return Err(invalid);
        };
        let minuends =
            ordered(minuends, smaller_minuend, larger_minuend).ok_or_else(|| invalid.clone())?;
        let subtrahends = ordered(subtrahends, larger_subtrahend, smaller_subtrahend)
            .ok_or_else(|| invalid.clone())?;
        // Increasing the minuend or decreasing the subtrahend cannot
        // shrink a clamped difference. Strict operand order matters
        // only when the larger difference is above the zero plateau.
        match strict_premises {
            [] if matches!(conclusion, Proposition::LessOrEqual(a, b) if a == smaller && b == larger) =>
            {
                return Ok(());
            }
            [positive]
                if (minuends || subtrahends)
                    && ordered(positive, larger_subtrahend, larger_minuend) == Some(true)
                    && matches!(conclusion, Proposition::LessThan(a, b) if a == smaller && b == larger) =>
            {
                return Ok(());
            }
            _ => return Err(invalid),
        }
    }
    fn difference(
        proposition: &Proposition,
    ) -> Option<(
        &ScalarTerm,
        semantic_vocabulary::IntegerType,
        &ScalarTerm,
        &ScalarTerm,
    )> {
        match proposition {
            Proposition::Equal(
                result,
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                },
            ) => Some((result, *scalar_type, left.as_ref(), right.as_ref())),
            _ => None,
        }
    }
    let (
        Some((smaller_result, scalar_type, minuend, large)),
        Some((larger_result, larger_type, larger_minuend, small)),
    ) = (difference(smaller), difference(larger))
    else {
        return Err(ProofError::RulePremiseMismatch(
            "integer subtraction antitonicity",
        ));
    };
    if !scalar_type.is_computational()
        || larger_type != scalar_type
        || larger_minuend != minuend
        || smaller_result.scalar_type() != ScalarType::Integer(scalar_type)
        || larger_result.scalar_type() != ScalarType::Integer(scalar_type)
        || !matches!(order, Proposition::LessThan(a, b) if a == small && b == large)
    {
        return Err(ProofError::RulePremiseMismatch(
            "integer subtraction antitonicity",
        ));
    }
    matches!(conclusion, Proposition::LessThan(a, b) if a == smaller_result && b == larger_result)
        .then_some(())
        .ok_or(ProofError::IntegerOrderConclusionMismatch)
}
