// Sound kernel decision rules for mathematical integer quotient/remainder bounds, monotonicity/antitonicity implications, and truncating division reconstruction (`x == (x / d) * d + x % d`).

use bignum::BigInt;
use closed_predicates::ClosedIntegerEvaluator;
use semantic_vocabulary::{IntegerMathTerm, Proposition};

use super::KernelError;

fn eval_closed(term: &IntegerMathTerm) -> Result<Option<BigInt>, KernelError> {
    ClosedIntegerEvaluator::default()
        .evaluate_closed(term)
        .map_err(KernelError::ClosedIntegerEvaluation)
}

/// Checks unconditional remainder bounds for any closed nonzero divisor `d`:
/// `-(|d| - 1) <= Remainder(x, d) <= |d| - 1` (and strict `<` equivalents).
pub(crate) fn unconditional_remainder_bound(prop: &Proposition) -> Result<bool, KernelError> {
    let (left, right, strict) = match prop {
        Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
            (left_term, right_term, false)
        }
        Proposition::IntegerMathLessThan(left_term, right_term) => (left_term, right_term, true),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => return Ok(false),
    };
    if let IntegerMathTerm::Remainder(_, divisor) = left
        && let Some(divisor_value) = eval_closed(divisor)?
        && !divisor_value.is_zero()
        && let Some(bound) = eval_closed(right)?
    {
        let max_rem = divisor_value.abs().sub(&BigInt::from_u64(1));
        return Ok(if strict {
            max_rem < bound
        } else {
            max_rem <= bound
        });
    }
    if let IntegerMathTerm::Remainder(_, divisor) = right
        && let Some(divisor_value) = eval_closed(divisor)?
        && !divisor_value.is_zero()
        && let Some(bound) = eval_closed(left)?
    {
        let min_rem = divisor_value.abs().sub(&BigInt::from_u64(1)).negate();
        return Ok(if strict {
            bound < min_rem
        } else {
            bound <= min_rem
        });
    }
    Ok(false)
}

/// Extract closed lower/upper bounds on `subject` from `premise` without
/// flattening nested conjunctions into a temporary vector.
fn visit_dividend_bounds(
    subject: &IntegerMathTerm,
    prop: &Proposition,
    one: &BigInt,
    lower: &mut Option<BigInt>,
    upper: &mut Option<BigInt>,
) -> Result<(), KernelError> {
    match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                visit_dividend_bounds(subject, part, one, lower, upper)?;
            }
        }
        Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
            if left_term == subject
                && let Some(bound_value) = eval_closed(right_term)?
                && !upper
                    .as_ref()
                    .is_some_and(|current_bound| bound_value >= *current_bound)
            {
                *upper = Some(bound_value);
            }
            if right_term == subject
                && let Some(bound_value) = eval_closed(left_term)?
                && !lower
                    .as_ref()
                    .is_some_and(|current_bound| bound_value <= *current_bound)
            {
                *lower = Some(bound_value);
            }
        }
        Proposition::IntegerMathLessThan(left_term, right_term) => {
            if left_term == subject
                && let Some(bound_value) = eval_closed(right_term)?
            {
                let upper_bound = bound_value.sub(one);
                if !upper
                    .as_ref()
                    .is_some_and(|current_bound| upper_bound >= *current_bound)
                {
                    *upper = Some(upper_bound);
                }
            }
            if right_term == subject
                && let Some(bound_value) = eval_closed(left_term)?
            {
                let lower_bound = bound_value.add(one);
                if !lower
                    .as_ref()
                    .is_some_and(|current_bound| lower_bound <= *current_bound)
                {
                    *lower = Some(lower_bound);
                }
            }
        }
        Proposition::IntegerMathEqual(left_term, right_term) => {
            let bound = if left_term == subject {
                eval_closed(right_term)?
            } else if right_term == subject {
                eval_closed(left_term)?
            } else {
                None
            };
            if let Some(bound_value) = bound {
                if !lower
                    .as_ref()
                    .is_some_and(|current_bound| bound_value <= *current_bound)
                {
                    *lower = Some(bound_value.clone());
                }
                if !upper
                    .as_ref()
                    .is_some_and(|current_bound| bound_value >= *current_bound)
                {
                    *upper = Some(bound_value);
                }
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => {}
    }
    Ok(())
}

/// Sound kernel rules for bounded quotient/remainder implications over any
/// closed nonzero divisor `d`:
/// - Truncating quotient monotonicity (`d > 0`) and antitonicity (`d < 0`):
///   `lo <= x => lo/d <= x/d` and `x <= hi => x/d <= hi/d` (swapped for `d < 0`).
/// - Remainder sign bounds: `x >= 0 => 0 <= x % d <= |d| - 1` and
///   `x <= 0 => -(|d| - 1) <= x % d <= 0`.
/// - Same-quotient-bucket remainder window: when `lo <= x <= hi`, `lo` and `hi`
///   have the same sign (or zero), and `lo / d == hi / d`, then
///   `lo % d <= x % d <= hi % d` (since `x = q * d + r` is monotone in `x`
///   within one truncating quotient bucket!).
pub(crate) fn quotient_or_remainder_implication(
    premise: &Proposition,
    conclusion: &Proposition,
) -> Result<bool, KernelError> {
    let (left, right, strict) = match conclusion {
        Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
            (left_term, right_term, false)
        }
        Proposition::IntegerMathLessThan(left_term, right_term) => (left_term, right_term, true),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => return Ok(false),
    };
    let Some((is_quotient, dividend, divisor, bound, term_on_left)) = (match (left, right) {
        (IntegerMathTerm::Quotient(dividend_term, divisor_term), other) => {
            let Some(bound_value) = eval_closed(other)? else {
                return Ok(false);
            };
            Some((
                true,
                dividend_term.as_ref(),
                divisor_term.as_ref(),
                bound_value,
                true,
            ))
        }
        (other, IntegerMathTerm::Quotient(dividend_term, divisor_term)) => {
            let Some(bound_value) = eval_closed(other)? else {
                return Ok(false);
            };
            Some((
                true,
                dividend_term.as_ref(),
                divisor_term.as_ref(),
                bound_value,
                false,
            ))
        }
        (IntegerMathTerm::Remainder(dividend_term, divisor_term), other) => {
            let Some(bound_value) = eval_closed(other)? else {
                return Ok(false);
            };
            Some((
                false,
                dividend_term.as_ref(),
                divisor_term.as_ref(),
                bound_value,
                true,
            ))
        }
        (other, IntegerMathTerm::Remainder(dividend_term, divisor_term)) => {
            let Some(bound_value) = eval_closed(other)? else {
                return Ok(false);
            };
            Some((
                false,
                dividend_term.as_ref(),
                divisor_term.as_ref(),
                bound_value,
                false,
            ))
        }
        _ => None,
    }) else {
        return Ok(false);
    };
    let Some(divisor_term) = eval_closed(divisor)? else {
        return Ok(false);
    };
    if divisor_term.is_zero() {
        return Ok(false);
    }
    let one = BigInt::from_u64(1);
    let mut lower = None;
    let mut upper = None;
    visit_dividend_bounds(dividend, premise, &one, &mut lower, &mut upper)?;
    if let (Some(lower_bound), Some(upper_bound)) = (&lower, &upper)
        && lower_bound > upper_bound
    {
        return Ok(false);
    }
    if is_quotient {
        let positive = !divisor_term.is_negative();
        if term_on_left {
            let endpoint = if positive {
                upper.as_ref()
            } else {
                lower.as_ref()
            };
            let Some(ep) = endpoint else {
                return Ok(false);
            };
            let (quotient, _) = ep.div_rem(&divisor_term).expect("nonzero divisor");
            return Ok(if strict {
                quotient < bound
            } else {
                quotient <= bound
            });
        } else {
            let endpoint = if positive {
                lower.as_ref()
            } else {
                upper.as_ref()
            };
            let Some(ep) = endpoint else {
                return Ok(false);
            };
            let (quotient, _) = ep.div_rem(&divisor_term).expect("nonzero divisor");
            return Ok(if strict {
                bound < quotient
            } else {
                bound <= quotient
            });
        }
    }

    // Remainder bounds from dividend interval `[lower, upper]`.
    let nonneg = |value: &BigInt| !value.is_negative();
    let nonpos = |value: &BigInt| value.is_negative() || value.is_zero();
    if let (Some(lower_bound), Some(upper_bound)) = (&lower, &upper) {
        let same_sign = (nonneg(lower_bound) && nonneg(upper_bound))
            || (nonpos(lower_bound) && nonpos(upper_bound));
        if same_sign {
            let (q_lo, r_lo) = lower_bound.div_rem(&divisor_term).expect("nonzero divisor");
            let (q_hi, r_hi) = upper_bound.div_rem(&divisor_term).expect("nonzero divisor");
            if q_lo == q_hi {
                return Ok(if term_on_left {
                    if strict { r_hi < bound } else { r_hi <= bound }
                } else if strict {
                    bound < r_lo
                } else {
                    bound <= r_lo
                });
            }
        }
    }
    let lo_nonneg = lower.as_ref().is_some_and(nonneg);
    let hi_nonpos = upper.as_ref().is_some_and(nonpos);
    if term_on_left {
        let rem_max = if hi_nonpos {
            BigInt::zero()
        } else {
            divisor_term.abs().sub(&one)
        };
        Ok(if strict {
            rem_max < bound
        } else {
            rem_max <= bound
        })
    } else {
        let rem_min = if lo_nonneg {
            BigInt::zero()
        } else {
            divisor_term.abs().sub(&one).negate()
        };
        Ok(if strict {
            bound < rem_min
        } else {
            bound <= rem_min
        })
    }
}

/// Truncating integer division, including a negative dividend or divisor,
/// satisfies dividend = quotient * divisor + remainder. Require the same
/// mathematical operands throughout and a provably nonzero closed divisor.
/// Formation of the dividend is checked independently, as for reflexivity.
pub(crate) fn reconstruction(proposition: &Proposition) -> Result<bool, KernelError> {
    let Some(parts) = reconstruction_parts(proposition) else {
        return Ok(false);
    };
    Ok(eval_closed(parts.divisor)?.is_some_and(|value| !value.is_zero()))
}

pub(crate) struct Reconstruction<'term> {
    pub dividend: &'term IntegerMathTerm, // Dividend term `x` appearing identically across `x`, `x / d`, and `x % d`.
    pub divisor: &'term IntegerMathTerm, // Divisor term `d`; caller must separately check that it evaluates closed and nonzero.
    pub dividend_first: bool,            // True when `x` is on the LHS of `IntegerMathEqual`.
    pub remainder_first: bool,           // True when `x % d` is the first operand of `Add`.
    pub divisor_first: bool, // True when `d` is the first operand of `Multiply` (`d * (x / d)`).
}

/// Preserve the written orientation for elaboration. The caller separately
/// checks the divisor before using this shape as evidence.
pub(crate) fn reconstruction_parts(proposition: &Proposition) -> Option<Reconstruction<'_>> {
    let Proposition::IntegerMathEqual(left, right) = proposition else {
        return None;
    };
    for (dividend, expression, dividend_first) in [(left, right, true), (right, left, false)] {
        let IntegerMathTerm::Add(first, second) = expression else {
            continue;
        };
        for (product, remainder, remainder_first) in [(first, second, false), (second, first, true)]
        {
            let IntegerMathTerm::Remainder(subject, divisor) = remainder.as_ref() else {
                continue;
            };
            let IntegerMathTerm::Multiply(factor, other) = product.as_ref() else {
                continue;
            };
            if subject.as_ref() != dividend {
                continue;
            }
            for (quotient, multiplier, divisor_first) in
                [(factor, other, false), (other, factor, true)]
            {
                if let IntegerMathTerm::Quotient(numerator, denominator) = quotient.as_ref()
                    && numerator == subject
                    && denominator == divisor
                    && multiplier == divisor
                {
                    return Some(Reconstruction {
                        dividend,
                        divisor,
                        dividend_first,
                        remainder_first,
                        divisor_first,
                    });
                }
            }
        }
    }
    None
}
