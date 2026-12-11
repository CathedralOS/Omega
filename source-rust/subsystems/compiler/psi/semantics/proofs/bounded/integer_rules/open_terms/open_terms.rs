use std::cmp::Ordering;
use std::collections::BTreeMap;

use bignum::BigInt;
use semantic_vocabulary::IntegerMathTerm;

use super::closed_integer::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
    check_integer_math_term_size,
};

const MAXIMUM_MONOMIALS: usize = 4_096;

type Monomial = BTreeMap<IntegerMathTerm, u32>;

type NormalForm = BTreeMap<Monomial, BigInt>;

fn constant(value: BigInt) -> NormalForm {
    if value.is_zero() {
        return NormalForm::new();
    }
    let mut form = NormalForm::new();
    form.insert(Monomial::new(), value);
    form
}

fn atom(term: &IntegerMathTerm) -> NormalForm {
    let mut monomial = Monomial::new();
    monomial.insert(term.clone(), 1);
    let mut form = NormalForm::new();
    form.insert(monomial, BigInt::from_u128(1));
    form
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
        mut added: NormalForm,
        negate: bool,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        use std::collections::btree_map::Entry;

        if added.is_empty() {
            return Ok(());
        }
        self.charge(added.len())?;
        if !negate && difference.len() < added.len() {
            std::mem::swap(difference, &mut added);
        }
        for (monomial, coefficient) in added {
            let coefficient = if negate {
                coefficient.negate()
            } else {
                coefficient
            };
            match difference.entry(monomial) {
                Entry::Occupied(mut entry) => {
                    let merged = self.coefficient(entry.get().add(&coefficient));
                    if merged.is_zero() {
                        entry.remove();
                    } else {
                        *entry.get_mut() = merged;
                    }
                }
                Entry::Vacant(entry) => {
                    let merged = self.coefficient(coefficient);
                    if !merged.is_zero() {
                        entry.insert(merged);
                    }
                }
            }
        }
        Ok(())
    }

    fn product(
        &mut self,
        left: &NormalForm,
        right: &NormalForm,
    ) -> Result<NormalForm, ClosedIntegerEvaluationError> {
        use std::collections::btree_map::Entry;

        if left.is_empty() || right.is_empty() {
            return Ok(NormalForm::new());
        }
        self.charge(
            left.len()
                .checked_mul(right.len())
                .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?,
        )?;
        let mut result = NormalForm::new();
        for (left_monomial, left_coefficient) in left {
            for (right_monomial, right_coefficient) in right {
                let coefficient = self.coefficient(left_coefficient.mul(right_coefficient));
                if coefficient.is_zero() {
                    continue;
                }
                let monomial = if right_monomial.is_empty() {
                    left_monomial.clone()
                } else if left_monomial.is_empty() {
                    right_monomial.clone()
                } else {
                    let mut combined = left_monomial.clone();
                    for (atom, exponent) in right_monomial {
                        if let Some(existing) = combined.get_mut(atom) {
                            *existing = existing
                                .checked_add(*exponent)
                                .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                        } else {
                            combined.insert(atom.clone(), *exponent);
                        }
                    }
                    combined
                };
                match result.entry(monomial) {
                    Entry::Occupied(mut entry) => {
                        let merged = self.coefficient(entry.get().add(&coefficient));
                        if merged.is_zero() {
                            entry.remove();
                        } else {
                            *entry.get_mut() = merged;
                        }
                    }
                    Entry::Vacant(entry) => {
                        entry.insert(coefficient);
                    }
                }
            }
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
    let mut form = Normalizer::default().normalize(term).ok()?;
    let offset = form.remove(&Monomial::new()).unwrap_or_else(BigInt::zero);
    let (monomial, coefficient) = form.pop_first()?;
    if !form.is_empty() || coefficient != BigInt::from_u64(1) || monomial.len() != 1 {
        return None;
    }
    let (IntegerMathTerm::MathValue { value, source_type }, 1) = monomial.first_key_value()? else {
        return None;
    };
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
    Ok(match difference.len() {
        0 => Some(BigInt::zero()),
        1 => difference
            .pop_first()
            .and_then(|(monomial, coefficient)| monomial.is_empty().then_some(coefficient)),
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
    Ok(constant_difference(left, right)?.map(|difference| difference.cmp(&BigInt::zero())))
}

#[cfg(test)]
mod tests;
