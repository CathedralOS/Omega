use std::cmp::Ordering;

use bignum::BigInt;
use semantic_vocabulary::IntegerMathTerm;

use super::closed_integer::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
    check_integer_math_term_size,
};

const MAXIMUM_MONOMIALS: usize = 4_096;

/// Sorted `(atom, exponent)` pairs with strictly increasing atoms and nonzero
/// exponents. Replaces `BTreeMap<IntegerMathTerm, u32>` with contiguous storage.
type Monomial = Vec<(IntegerMathTerm, u32)>;

/// Sorted `(monomial, coefficient)` pairs with strictly increasing monomials
/// and nonzero coefficients. Replaces `BTreeMap<Monomial, BigInt>` with
/// contiguous storage and linear two-pointer merges.
type NormalForm = Vec<(Monomial, BigInt)>;

fn constant(value: BigInt) -> NormalForm {
    if value.is_zero() {
        return Vec::new();
    }
    vec![(Vec::new(), value)]
}

fn atom(term: &IntegerMathTerm) -> NormalForm {
    vec![(vec![(term.clone(), 1)], BigInt::from_u128(1))]
}

fn multiply_monomials(
    left: &Monomial,
    right: &Monomial,
) -> Result<Monomial, ClosedIntegerEvaluationError> {
    if right.is_empty() {
        return Ok(left.clone());
    }
    if left.is_empty() {
        return Ok(right.clone());
    }
    let mut combined = Vec::with_capacity(left.len() + right.len());
    let (mut li, mut ri) = (0, 0);
    while li < left.len() && ri < right.len() {
        match left[li].0.cmp(&right[ri].0) {
            Ordering::Less => {
                combined.push(left[li].clone());
                li += 1;
            }
            Ordering::Greater => {
                combined.push(right[ri].clone());
                ri += 1;
            }
            Ordering::Equal => {
                let exp = left[li]
                    .1
                    .checked_add(right[ri].1)
                    .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                combined.push((left[li].0.clone(), exp));
                li += 1;
                ri += 1;
            }
        }
    }
    if li < left.len() {
        combined.extend_from_slice(&left[li..]);
    }
    if ri < right.len() {
        combined.extend_from_slice(&right[ri..]);
    }
    Ok(combined)
}

#[derive(Default)]
struct Normalizer {
    monomials: usize,
    modulus: Option<BigInt>,
}

impl Normalizer {
    fn coefficient(&self, value: BigInt) -> BigInt {
        let Some(modulus) = &self.modulus else {
            return value;
        };
        if !value.is_negative() && &value < modulus {
            return value;
        }
        let (_, residue) = value.div_rem(modulus).expect("positive wrapping modulus");
        if residue.is_negative() {
            residue.add(modulus)
        } else {
            residue
        }
    }

    fn charge(&mut self, monomials: usize) -> Result<(), ClosedIntegerEvaluationError> {
        self.monomials = self
            .monomials
            .checked_add(monomials)
            .filter(|total| *total <= MAXIMUM_MONOMIALS)
            .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
        Ok(())
    }

    fn merge(
        &mut self,
        difference: &mut NormalForm,
        added: NormalForm,
        negate: bool,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        if added.is_empty() {
            return Ok(());
        }
        self.charge(added.len())?;
        if difference.is_empty() && !negate && self.modulus.is_none() {
            *difference = added;
            return Ok(());
        }
        let left = std::mem::take(difference);
        let mut out = Vec::with_capacity(left.len() + added.len());
        let mut left_iter = left.into_iter().peekable();
        let mut right_iter = added.into_iter().peekable();
        loop {
            match (left_iter.peek(), right_iter.peek()) {
                (Some((lm, _)), Some((rm, _))) => match lm.cmp(rm) {
                    Ordering::Less => out.push(left_iter.next().unwrap()),
                    Ordering::Greater => {
                        let (rm, rc) = right_iter.next().unwrap();
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(rc);
                        if !merged.is_zero() {
                            out.push((rm, merged));
                        }
                    }
                    Ordering::Equal => {
                        let (lm, lc) = left_iter.next().unwrap();
                        let (_, rc) = right_iter.next().unwrap();
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(lc.add(&rc));
                        if !merged.is_zero() {
                            out.push((lm, merged));
                        }
                    }
                },
                (Some(_), None) => {
                    out.extend(left_iter);
                    break;
                }
                (None, Some(_)) => {
                    for (rm, rc) in right_iter {
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(rc);
                        if !merged.is_zero() {
                            out.push((rm, merged));
                        }
                    }
                    break;
                }
                (None, None) => break,
            }
        }
        *difference = out;
        Ok(())
    }

    fn product(
        &mut self,
        left: &NormalForm,
        right: &NormalForm,
    ) -> Result<NormalForm, ClosedIntegerEvaluationError> {
        if left.is_empty() || right.is_empty() {
            return Ok(Vec::new());
        }
        let pairs = left
            .len()
            .checked_mul(right.len())
            .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
        self.charge(pairs)?;
        let mut terms = Vec::with_capacity(pairs);
        for (left_monomial, left_coefficient) in left {
            for (right_monomial, right_coefficient) in right {
                let coefficient = self.coefficient(left_coefficient.mul(right_coefficient));
                if coefficient.is_zero() {
                    continue;
                }
                let monomial = multiply_monomials(left_monomial, right_monomial)?;
                terms.push((monomial, coefficient));
            }
        }
        if terms.len() <= 1 {
            return Ok(terms);
        }
        terms.sort_by(|a, b| a.0.cmp(&b.0));
        let mut result: NormalForm = Vec::with_capacity(terms.len());
        let mut iter = terms.into_iter();
        let (mut cur_m, mut cur_c) = iter.next().unwrap();
        for (m, c) in iter {
            if m == cur_m {
                cur_c = self.coefficient(cur_c.add(&c));
            } else {
                if !cur_c.is_zero() {
                    result.push((cur_m, cur_c));
                }
                cur_m = m;
                cur_c = c;
            }
        }
        if !cur_c.is_zero() {
            result.push((cur_m, cur_c));
        }
        Ok(result)
    }

    fn normalize(
        &mut self,
        term: &IntegerMathTerm,
    ) -> Result<NormalForm, ClosedIntegerEvaluationError> {
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                Ok(constant(self.coefficient(big_integer_literal(*literal))))
            }
            IntegerMathTerm::Add(left, right) => {
                let left = self.normalize(left)?;
                let right = self.normalize(right)?;
                let mut sum = left;
                self.merge(&mut sum, right, false)?;
                Ok(sum)
            }
            IntegerMathTerm::Subtract(left, right) => {
                let left = self.normalize(left)?;
                let right = self.normalize(right)?;
                let mut difference = left;
                self.merge(&mut difference, right, true)?;
                Ok(difference)
            }
            IntegerMathTerm::Multiply(left, right) => {
                let left = self.normalize(left)?;
                let right = self.normalize(right)?;
                self.product(&left, &right)
            }
            _ => {
                if let IntegerMathTerm::Embed(scalar) = term
                    && let Some(expanded) =
                        crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                            scalar,
                        )
                    && &expanded != term
                {
                    return self.normalize(&expanded);
                }
                match ClosedIntegerEvaluator::default().evaluate_closed(term)? {
                    Some(value) => Ok(constant(self.coefficient(value))),
                    None => Ok(atom(term)),
                }
            }
        }
    }
}

/// Recognize a single integer subject plus a constant in the same
/// polynomial form used to check mathematical endpoint equalities.
pub fn integer_subject_offset(
    term: &IntegerMathTerm,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::IntegerType,
    BigInt,
)> {
    if let IntegerMathTerm::MathValue { value, source_type } = term {
        return Some((*value, *source_type, BigInt::zero()));
    }
    if matches!(term, IntegerMathTerm::IntegerLiteral(_)) {
        return None;
    }
    check_integer_math_term_size(term, term).ok()?;
    let form = Normalizer::default().normalize(term).ok()?;
    let (offset_ref, (monomial, coefficient)) = match form.as_slice() {
        [(m0, c0), (m1, c1)] if m0.is_empty() => (Some(c0), (m1, c1)),
        [(m0, c0)] if !m0.is_empty() => (None, (m0, c0)),
        _ => return None,
    };
    if coefficient.to_u64() != Some(1) || monomial.len() != 1 {
        return None;
    }
    let (IntegerMathTerm::MathValue { value, source_type }, 1) = &monomial[0] else {
        return None;
    };
    let offset = offset_ref.cloned().unwrap_or_else(BigInt::zero);
    Some((*value, *source_type, offset))
}

/// The polynomial form `compare_integer_math_terms` reduces a term to, for a
/// caller that compares one term with many. Two terms whose forms differ never
/// compare equal there. Equal forms decide nothing: that comparison also
/// limits the two terms together, so the caller still asks it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerMathNormalForm(NormalForm);

/// `None` when the term alone exceeds the limits of the comparison.
pub fn integer_math_normal_form(term: &IntegerMathTerm) -> Option<IntegerMathNormalForm> {
    check_integer_math_term_size(term, term).ok()?;
    Normalizer::default()
        .normalize(term)
        .ok()
        .map(IntegerMathNormalForm)
}

pub(crate) fn constant_difference(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<Option<BigInt>, ClosedIntegerEvaluationError> {
    check_integer_math_term_size(left, right)?;
    let mut normalizer = Normalizer::default();
    let left = normalizer.normalize(left)?;
    let right = normalizer.normalize(right)?;
    let mut difference = left;
    normalizer.merge(&mut difference, right, true)?;
    Ok(match difference.as_slice() {
        [] => Some(BigInt::zero()),
        [(monomial, coefficient)] if monomial.is_empty() => Some(coefficient.clone()),
        _ => None,
    })
}

pub(crate) fn compare_modulo(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
    bits: u16,
    allow_opposite: bool,
) -> Result<bool, ClosedIntegerEvaluationError> {
    check_integer_math_term_size(left, right)?;
    let mut normalizer = Normalizer {
        modulus: Some(BigInt::from_u64(1).shl_bits(usize::from(bits))),
        ..Normalizer::default()
    };
    let mut left = normalizer.normalize(left)?;
    let right = normalizer.normalize(right)?;
    if left == right {
        return Ok(true);
    }
    if !allow_opposite {
        return Ok(false);
    }
    normalizer.merge(&mut left, right, false)?;
    Ok(left.is_empty())
}

pub(crate) fn constant_difference_ordering(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<Option<Ordering>, ClosedIntegerEvaluationError> {
    Ok(constant_difference(left, right)?.map(|difference| {
        if difference.is_zero() {
            Ordering::Equal
        } else if difference.is_negative() {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }))
}

#[cfg(test)]
mod tests;
