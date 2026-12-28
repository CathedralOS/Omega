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

fn math_order_parts(
    proposition: &Proposition,
) -> Option<(&IntegerMathTerm, &IntegerMathTerm, bool)> {
    if let Proposition::IntegerMathLessOrEqual(left_term, right_term) = proposition {
        Some((left_term, right_term, false))
    } else if let Proposition::IntegerMathLessThan(left_term, right_term) = proposition {
        Some((left_term, right_term, true))
    } else {
        None
    }
}

fn satisfies_order(left: &BigInt, right: &BigInt, strict: bool) -> bool {
    if strict { left < right } else { left <= right }
}

fn tighten_lower(current: &mut Option<BigInt>, candidate: BigInt) {
    if !current
        .as_ref()
        .is_some_and(|existing| candidate <= *existing)
    {
        *current = Some(candidate);
    }
}

fn tighten_upper(current: &mut Option<BigInt>, candidate: BigInt) {
    if !current
        .as_ref()
        .is_some_and(|existing| candidate >= *existing)
    {
        *current = Some(candidate);
    }
}

/// Checks unconditional remainder bounds for any closed nonzero divisor `d`:
/// `-(|d| - 1) <= Remainder(x, d) <= |d| - 1` (and strict `<` equivalents).
pub(crate) fn unconditional_remainder_bound(
    proposition: &Proposition,
) -> Result<bool, KernelError> {
    let Some((left, right, strict)) = math_order_parts(proposition) else {
        return Ok(false);
    };
    if let IntegerMathTerm::Remainder(_, divisor) = left
        && let Some(divisor_value) = eval_closed(divisor)?
        && !divisor_value.is_zero()
        && let Some(bound) = eval_closed(right)?
    {
        let maximum_remainder = divisor_value.abs().sub(&BigInt::from_u64(1));
        return Ok(satisfies_order(&maximum_remainder, &bound, strict));
    }
    if let IntegerMathTerm::Remainder(_, divisor) = right
        && let Some(divisor_value) = eval_closed(divisor)?
        && !divisor_value.is_zero()
        && let Some(bound) = eval_closed(left)?
    {
        let minimum_remainder = divisor_value.abs().sub(&BigInt::from_u64(1)).negate();
        return Ok(satisfies_order(&bound, &minimum_remainder, strict));
    }
    Ok(false)
}

/// Extract closed lower/upper bounds on `subject` from `premise` without
/// flattening nested conjunctions into a temporary vector.
fn visit_dividend_bounds(
    subject: &IntegerMathTerm,
    proposition: &Proposition,
    one: &BigInt,
    lower: &mut Option<BigInt>,
    upper: &mut Option<BigInt>,
) -> Result<(), KernelError> {
    if let Proposition::Conjunction(parts) = proposition {
        for part in parts {
            visit_dividend_bounds(subject, part, one, lower, upper)?;
        }
    } else if let Some((left_term, right_term, strict)) = math_order_parts(proposition) {
        if left_term == subject
            && let Some(bound_value) = eval_closed(right_term)?
        {
            let upper_bound = if strict {
                bound_value.sub(one)
            } else {
                bound_value
            };
            tighten_upper(upper, upper_bound);
        }
        if right_term == subject
            && let Some(bound_value) = eval_closed(left_term)?
        {
            let lower_bound = if strict {
                bound_value.add(one)
            } else {
                bound_value
            };
            tighten_lower(lower, lower_bound);
        }
    } else if let Proposition::IntegerMathEqual(left_term, right_term) = proposition {
        let bound = if left_term == subject {
            eval_closed(right_term)?
        } else if right_term == subject {
            eval_closed(left_term)?
        } else {
            None
        };
        if let Some(bound_value) = bound {
            tighten_lower(lower, bound_value.clone());
            tighten_upper(upper, bound_value);
        }
    }
    Ok(())
}

fn quotient_or_remainder_operands(
    term: &IntegerMathTerm,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    if let IntegerMathTerm::Quotient(dividend_term, divisor_term) = term {
        Some((true, dividend_term.as_ref(), divisor_term.as_ref()))
    } else if let IntegerMathTerm::Remainder(dividend_term, divisor_term) = term {
        Some((false, dividend_term.as_ref(), divisor_term.as_ref()))
    } else {
        None
    }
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
    let Some((left, right, strict)) = math_order_parts(conclusion) else {
        return Ok(false);
    };
    let (is_quotient, dividend, divisor, other_term, term_on_left) =
        if let Some((is_quotient, dividend, divisor)) = quotient_or_remainder_operands(left) {
            (is_quotient, dividend, divisor, right, true)
        } else if let Some((is_quotient, dividend, divisor)) = quotient_or_remainder_operands(right)
        {
            (is_quotient, dividend, divisor, left, false)
        } else {
            return Ok(false);
        };
    let Some(bound) = eval_closed(other_term)? else {
        return Ok(false);
    };
    let Some(divisor_value) = eval_closed(divisor)? else {
        return Ok(false);
    };
    if divisor_value.is_zero() {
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
        let positive = !divisor_value.is_negative();
        let endpoint = if term_on_left == positive {
            upper.as_ref()
        } else {
            lower.as_ref()
        };
        let Some(endpoint) = endpoint else {
            return Ok(false);
        };
        let (quotient, _) = endpoint.div_rem(&divisor_value).expect("nonzero divisor");
        return Ok(if term_on_left {
            satisfies_order(&quotient, &bound, strict)
        } else {
            satisfies_order(&bound, &quotient, strict)
        });
    }

    // Remainder bounds from dividend interval `[lower, upper]`.
    let is_nonnegative = |value: &BigInt| !value.is_negative();
    let is_nonpositive = |value: &BigInt| value.is_negative() || value.is_zero();
    if let (Some(lower_bound), Some(upper_bound)) = (&lower, &upper) {
        let same_sign = (is_nonnegative(lower_bound) && is_nonnegative(upper_bound))
            || (is_nonpositive(lower_bound) && is_nonpositive(upper_bound));
        if same_sign {
            let (lower_quotient, lower_remainder) = lower_bound
                .div_rem(&divisor_value)
                .expect("nonzero divisor");
            let (upper_quotient, upper_remainder) = upper_bound
                .div_rem(&divisor_value)
                .expect("nonzero divisor");
            if lower_quotient == upper_quotient {
                return Ok(if term_on_left {
                    satisfies_order(&upper_remainder, &bound, strict)
                } else {
                    satisfies_order(&bound, &lower_remainder, strict)
                });
            }
        }
    }
    if term_on_left {
        let maximum_remainder = if upper.as_ref().is_some_and(is_nonpositive) {
            BigInt::zero()
        } else {
            divisor_value.abs().sub(&one)
        };
        Ok(satisfies_order(&maximum_remainder, &bound, strict))
    } else {
        let minimum_remainder = if lower.as_ref().is_some_and(is_nonnegative) {
            BigInt::zero()
        } else {
            divisor_value.abs().sub(&one).negate()
        };
        Ok(satisfies_order(&bound, &minimum_remainder, strict))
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
