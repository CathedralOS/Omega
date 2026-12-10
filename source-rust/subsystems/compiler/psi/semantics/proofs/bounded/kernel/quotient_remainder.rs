//! Sound kernel decision rules for mathematical integer quotient and remainder
//! bounds (`unconditional_remainder_bound` and `quotient_or_remainder_implication`).

use bignum::BigInt;
use closed_predicates::ClosedIntegerEvaluator;
use semantic_vocabulary::{IntegerMathTerm, Proposition};

use super::KernelError;

fn collect_conjuncts<'a>(prop: &'a Proposition, out: &mut Vec<&'a Proposition>) {
    match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_conjuncts(part, out);
            }
        }
        other => out.push(other),
    }
}

fn eval_closed(term: &IntegerMathTerm) -> Result<Option<BigInt>, KernelError> {
    ClosedIntegerEvaluator::default()
        .evaluate_closed(term)
        .map_err(KernelError::ClosedIntegerEvaluation)
}

/// Checks unconditional remainder bounds for any closed nonzero divisor `d`:
/// `-(|d| - 1) <= Remainder(x, d) <= |d| - 1` (and strict `<` equivalents).
pub(crate) fn unconditional_remainder_bound(prop: &Proposition) -> Result<bool, KernelError> {
    let (left, right, strict) = match prop {
        Proposition::IntegerMathLessOrEqual(l, r) => (l, r, false),
        Proposition::IntegerMathLessThan(l, r) => (l, r, true),
        _ => return Ok(false),
    };
    if let IntegerMathTerm::Remainder(_, divisor) = left
        && let Some(d) = eval_closed(divisor)?
        && !d.is_zero()
        && let Some(bound) = eval_closed(right)?
    {
        let max_rem = d.abs().sub(&BigInt::from_u64(1));
        return Ok(if strict {
            max_rem < bound
        } else {
            max_rem <= bound
        });
    }
    if let IntegerMathTerm::Remainder(_, divisor) = right
        && let Some(d) = eval_closed(divisor)?
        && !d.is_zero()
        && let Some(bound) = eval_closed(left)?
    {
        let min_rem = d.abs().sub(&BigInt::from_u64(1)).negate();
        return Ok(if strict {
            bound < min_rem
        } else {
            bound <= min_rem
        });
    }
    Ok(false)
}

/// Extract closed lower/upper bounds on `subject` from `conjuncts`.
fn extract_dividend_bounds(
    subject: &IntegerMathTerm,
    conjuncts: &[&Proposition],
) -> Result<(Option<BigInt>, Option<BigInt>), KernelError> {
    let mut lower: Option<BigInt> = None;
    let mut upper: Option<BigInt> = None;
    let one = BigInt::from_u64(1);
    for &c in conjuncts {
        match c {
            Proposition::IntegerMathLessOrEqual(l, r) => {
                if l == subject
                    && let Some(v) = eval_closed(r)?
                {
                    upper = Some(match upper {
                        Some(cur) if cur < v => cur,
                        _ => v,
                    });
                }
                if r == subject
                    && let Some(v) = eval_closed(l)?
                {
                    lower = Some(match lower {
                        Some(cur) if cur > v => cur,
                        _ => v,
                    });
                }
            }
            Proposition::IntegerMathLessThan(l, r) => {
                if l == subject
                    && let Some(v) = eval_closed(r)?
                {
                    let hi = v.sub(&one);
                    upper = Some(match upper {
                        Some(cur) if cur < hi => cur,
                        _ => hi,
                    });
                }
                if r == subject
                    && let Some(v) = eval_closed(l)?
                {
                    let lo = v.add(&one);
                    lower = Some(match lower {
                        Some(cur) if cur > lo => cur,
                        _ => lo,
                    });
                }
            }
            Proposition::IntegerMathEqual(l, r) => {
                let bound = if l == subject {
                    eval_closed(r)?
                } else if r == subject {
                    eval_closed(l)?
                } else {
                    None
                };
                if let Some(v) = bound {
                    lower = Some(match lower {
                        Some(cur) if cur > v => cur,
                        _ => v.clone(),
                    });
                    upper = Some(match upper {
                        Some(cur) if cur < v => cur,
                        _ => v,
                    });
                }
            }
            _ => {}
        }
    }
    Ok((lower, upper))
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
        Proposition::IntegerMathLessOrEqual(l, r) => (l, r, false),
        Proposition::IntegerMathLessThan(l, r) => (l, r, true),
        _ => return Ok(false),
    };
    let (is_quotient, dividend, divisor, bound, term_on_left) = match (left, right) {
        (IntegerMathTerm::Quotient(x, d), other) => {
            let Some(b) = eval_closed(other)? else {
                return Ok(false);
            };
            (true, x.as_ref(), d.as_ref(), b, true)
        }
        (other, IntegerMathTerm::Quotient(x, d)) => {
            let Some(b) = eval_closed(other)? else {
                return Ok(false);
            };
            (true, x.as_ref(), d.as_ref(), b, false)
        }
        (IntegerMathTerm::Remainder(x, d), other) => {
            let Some(b) = eval_closed(other)? else {
                return Ok(false);
            };
            (false, x.as_ref(), d.as_ref(), b, true)
        }
        (other, IntegerMathTerm::Remainder(x, d)) => {
            let Some(b) = eval_closed(other)? else {
                return Ok(false);
            };
            (false, x.as_ref(), d.as_ref(), b, false)
        }
        _ => return Ok(false),
    };
    let Some(d) = eval_closed(divisor)? else {
        return Ok(false);
    };
    if d.is_zero() {
        return Ok(false);
    }
    let (lower, upper) = if matches!(premise, Proposition::Conjunction(_)) {
        let mut conjuncts = Vec::new();
        collect_conjuncts(premise, &mut conjuncts);
        extract_dividend_bounds(dividend, &conjuncts)?
    } else {
        extract_dividend_bounds(dividend, &[premise])?
    };
    if let (Some(lo), Some(hi)) = (&lower, &upper)
        && lo > hi
    {
        return Ok(false);
    }
    if is_quotient {
        let positive = !d.is_negative();
        if term_on_left {
            let endpoint = if positive {
                upper.as_ref()
            } else {
                lower.as_ref()
            };
            let Some(ep) = endpoint else {
                return Ok(false);
            };
            let (q, _) = ep.div_rem(&d).expect("nonzero divisor");
            return Ok(if strict { q < bound } else { q <= bound });
        } else {
            let endpoint = if positive {
                lower.as_ref()
            } else {
                upper.as_ref()
            };
            let Some(ep) = endpoint else {
                return Ok(false);
            };
            let (q, _) = ep.div_rem(&d).expect("nonzero divisor");
            return Ok(if strict { bound < q } else { bound <= q });
        }
    }

    // Remainder bounds from dividend interval `[lower, upper]`.
    let max_mag = d.abs().sub(&BigInt::from_u64(1));
    let zero = BigInt::zero();
    let (rem_min, rem_max) = match (&lower, &upper) {
        (Some(lo), Some(hi)) => {
            let (q_lo, r_lo) = lo.div_rem(&d).expect("nonzero divisor");
            let (q_hi, r_hi) = hi.div_rem(&d).expect("nonzero divisor");
            let same_sign = (lo >= &zero && hi >= &zero) || (lo <= &zero && hi <= &zero);
            if same_sign && q_lo == q_hi {
                (r_lo, r_hi)
            } else if lo >= &zero {
                (zero, max_mag)
            } else if hi <= &zero {
                (max_mag.negate(), zero)
            } else {
                (max_mag.negate(), max_mag)
            }
        }
        (Some(lo), None) if lo >= &zero => (zero, max_mag),
        (None, Some(hi)) if hi <= &zero => (max_mag.negate(), zero),
        _ => (max_mag.negate(), max_mag),
    };
    if term_on_left {
        Ok(if strict {
            rem_max < bound
        } else {
            rem_max <= bound
        })
    } else {
        Ok(if strict {
            bound < rem_min
        } else {
            bound <= rem_min
        })
    }
}
