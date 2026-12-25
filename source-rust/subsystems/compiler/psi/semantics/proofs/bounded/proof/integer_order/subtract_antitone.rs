// Local checker for `IntegerSubtractAntitone`, covering both unsigned saturating/exact difference monotonicity and exact subtraction antitonicity.

use semantic_vocabulary::{IntegerSign, IntegerValue, Proposition, ScalarTerm, ScalarType};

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
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {
            if definition == result {
                (
                    result,
                    ScalarTerm::integer(integer, integer.zero()).ok()?,
                    false,
                )
            } else {
                return None;
            }
        }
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
            Proposition::LessThan(term_left, term_right)
                if term_left == left && term_right == right =>
            {
                Some(true)
            }
            Proposition::LessOrEqual(term_left, term_right)
                if term_left == left && term_right == right =>
            {
                Some(false)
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
        };
        let [minuends, subtrahends, strict_premises @ ..] = parts.as_slice() else {
            return Err(invalid);
        };
        let minuends =
            ordered(minuends, smaller_minuend, larger_minuend).ok_or_else(|| invalid.clone())?;
        let subtrahends = ordered(subtrahends, larger_subtrahend, smaller_subtrahend)
            .ok_or_else(|| invalid.clone())?;
        // Increasing the minuend or decreasing the subtrahend cannot
        // shrink a clamped difference. When the smaller side is clamped
        // at zero while the larger side is an unclamped exact difference,
        // `0 <= larger` holds only when `larger` is provably non-negative
        // (declared value, structural read, integer field, view extent, or
        // non-negative integer literal). Strict operand order matters only
        // when the larger difference is above the zero plateau.
        let larger_nonnegative = matches!(
            larger,
            ScalarTerm::Value { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::Integer {
                    value: IntegerValue::Unsigned(_) | IntegerValue::Signed(0..),
                    ..
                }
        );
        match strict_premises {
            [] if (!after.saturated || before.saturated || larger_nonnegative)
                && matches!(conclusion, Proposition::LessOrEqual(a, b) if a == smaller && b == larger) =>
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
