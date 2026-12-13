use std::borrow::Cow;
use std::cmp::Ordering;

use bignum::BigInt;
use semantic_vocabulary::IntegerMathTerm;

use super::closed_integer::{
    ClosedIntegerEvaluationError, ClosedIntegerEvaluator, big_integer_literal,
    check_integer_math_term_size,
};

const MAXIMUM_MONOMIALS: usize = 4_096;

/// Canonical monomial avoiding heap allocation and term cloning for degree-0
/// (constant) and degree-1 (single-atom) terms, which dominate linear/affine
/// proof obligations.
#[derive(Debug, Clone)]
enum Monomial<'a> {
    Constant,
    Single(Cow<'a, IntegerMathTerm>),
    Product(Vec<(Cow<'a, IntegerMathTerm>, u32)>),
}

impl<'a> Monomial<'a> {
    #[inline]
    fn is_constant(&self) -> bool {
        matches!(self, Self::Constant)
    }

    fn into_owned(self) -> Monomial<'static> {
        match self {
            Self::Constant => Monomial::Constant,
            Self::Single(term) => Monomial::Single(Cow::Owned(term.into_owned())),
            Self::Product(factors) => Monomial::Product(
                factors
                    .into_iter()
                    .map(|(term, exp)| (Cow::Owned(term.into_owned()), exp))
                    .collect(),
            ),
        }
    }
}

impl PartialEq for Monomial<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Monomial<'_> {}

impl PartialOrd for Monomial<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Monomial<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Constant, Self::Constant) => Ordering::Equal,
            (Self::Constant, _) => Ordering::Less,
            (_, Self::Constant) => Ordering::Greater,
            (Self::Single(a), Self::Single(b)) => a.as_ref().cmp(b.as_ref()),
            (Self::Single(a), Self::Product(v)) => {
                let first = a
                    .as_ref()
                    .cmp(v[0].0.as_ref())
                    .then_with(|| 1u32.cmp(&v[0].1));
                if first != Ordering::Equal {
                    first
                } else {
                    1usize.cmp(&v.len())
                }
            }
            (Self::Product(v), Self::Single(b)) => {
                let first = v[0]
                    .0
                    .as_ref()
                    .cmp(b.as_ref())
                    .then_with(|| v[0].1.cmp(&1u32));
                if first != Ordering::Equal {
                    first
                } else {
                    v.len().cmp(&1usize)
                }
            }
            (Self::Product(u), Self::Product(v)) => {
                for ((ua, ue), (va, ve)) in u.iter().zip(v.iter()) {
                    let ord = ua.as_ref().cmp(va.as_ref()).then_with(|| ue.cmp(ve));
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                u.len().cmp(&v.len())
            }
        }
    }
}

/// Sorted `(monomial, coefficient)` pairs with strictly increasing monomials
/// and nonzero coefficients.
type NormalForm<'a> = Vec<(Monomial<'a>, BigInt)>;

fn multiply_monomials<'a>(
    left: &Monomial<'a>,
    right: &Monomial<'a>,
) -> Result<Monomial<'a>, ClosedIntegerEvaluationError> {
    match (left, right) {
        (Monomial::Constant, other) | (other, Monomial::Constant) => Ok(other.clone()),
        (Monomial::Single(a), Monomial::Single(b)) => match a.as_ref().cmp(b.as_ref()) {
            Ordering::Equal => Ok(Monomial::Product(vec![(a.clone(), 2)])),
            Ordering::Less => Ok(Monomial::Product(vec![(a.clone(), 1), (b.clone(), 1)])),
            Ordering::Greater => Ok(Monomial::Product(vec![(b.clone(), 1), (a.clone(), 1)])),
        },
        (Monomial::Single(a), Monomial::Product(v))
        | (Monomial::Product(v), Monomial::Single(a)) => {
            let mut combined = Vec::with_capacity(v.len() + 1);
            let mut inserted = false;
            for (atom, exp) in v {
                if !inserted {
                    match a.as_ref().cmp(atom.as_ref()) {
                        Ordering::Less => {
                            combined.push((a.clone(), 1));
                            combined.push((atom.clone(), *exp));
                            inserted = true;
                        }
                        Ordering::Equal => {
                            let new_exp = exp
                                .checked_add(1)
                                .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                            combined.push((atom.clone(), new_exp));
                            inserted = true;
                        }
                        Ordering::Greater => combined.push((atom.clone(), *exp)),
                    }
                } else {
                    combined.push((atom.clone(), *exp));
                }
            }
            if !inserted {
                combined.push((a.clone(), 1));
            }
            Ok(Monomial::Product(combined))
        }
        (Monomial::Product(left), Monomial::Product(right)) => {
            let mut combined = Vec::with_capacity(left.len() + right.len());
            let (mut li, mut ri) = (0, 0);
            while li < left.len() && ri < right.len() {
                match left[li].0.as_ref().cmp(right[ri].0.as_ref()) {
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
            Ok(Monomial::Product(combined))
        }
    }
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

    fn add_term<'a>(
        &mut self,
        acc: &mut NormalForm<'a>,
        monomial: Monomial<'a>,
        raw_coeff: BigInt,
        negate: bool,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        let coeff = self.coefficient(if negate {
            raw_coeff.negate()
        } else {
            raw_coeff
        });
        if coeff.is_zero() {
            return Ok(());
        }
        self.charge(1)?;
        match acc.binary_search_by(|(existing, _)| existing.cmp(&monomial)) {
            Ok(index) => {
                let merged = self.coefficient(acc[index].1.add(&coeff));
                if merged.is_zero() {
                    acc.remove(index);
                } else {
                    acc[index].1 = merged;
                }
            }
            Err(index) => {
                acc.insert(index, (monomial, coeff));
            }
        }
        Ok(())
    }

    fn merge<'a>(
        &mut self,
        difference: &mut NormalForm<'a>,
        added: NormalForm<'a>,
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

    fn product<'a>(
        &mut self,
        left: &NormalForm<'a>,
        right: &NormalForm<'a>,
    ) -> Result<NormalForm<'a>, ClosedIntegerEvaluationError> {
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
        let mut result: NormalForm<'a> = Vec::with_capacity(terms.len());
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

    fn accumulate<'a>(
        &mut self,
        term: &'a IntegerMathTerm,
        negate: bool,
        acc: &mut NormalForm<'a>,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => self.add_term(
                acc,
                Monomial::Constant,
                big_integer_literal(*literal),
                negate,
            ),
            IntegerMathTerm::MathValue { .. } => self.add_term(
                acc,
                Monomial::Single(Cow::Borrowed(term)),
                BigInt::from_u128(1),
                negate,
            ),
            IntegerMathTerm::Add(left, right) => {
                self.accumulate(left, negate, acc)?;
                self.accumulate(right, negate, acc)
            }
            IntegerMathTerm::Subtract(left, right) => {
                self.accumulate(left, negate, acc)?;
                self.accumulate(right, !negate, acc)
            }
            IntegerMathTerm::Multiply(left, right) => {
                let left_form = self.normalize(left)?;
                let right_form = self.normalize(right)?;
                let prod = self.product(&left_form, &right_form)?;
                self.merge(acc, prod, negate)
            }
            _ => {
                if let IntegerMathTerm::Embed(scalar) = term
                    && let Some(expanded) =
                        crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                            scalar,
                        )
                    && &expanded != term
                {
                    let expanded_form = self.normalize(&expanded)?;
                    let owned_form: NormalForm<'a> = expanded_form
                        .into_iter()
                        .map(|(m, c)| (m.into_owned(), c))
                        .collect();
                    return self.merge(acc, owned_form, negate);
                }
                match ClosedIntegerEvaluator::default().evaluate_closed(term)? {
                    Some(value) => self.add_term(acc, Monomial::Constant, value, negate),
                    None => self.add_term(
                        acc,
                        Monomial::Single(Cow::Borrowed(term)),
                        BigInt::from_u128(1),
                        negate,
                    ),
                }
            }
        }
    }

    fn normalize<'a>(
        &mut self,
        term: &'a IntegerMathTerm,
    ) -> Result<NormalForm<'a>, ClosedIntegerEvaluationError> {
        let mut form = Vec::new();
        self.accumulate(term, false, &mut form)?;
        Ok(form)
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
    match term {
        IntegerMathTerm::MathValue { value, source_type } => {
            return Some((*value, *source_type, BigInt::zero()));
        }
        IntegerMathTerm::IntegerLiteral(_) => return None,
        IntegerMathTerm::Add(left, right) => match (left.as_ref(), right.as_ref()) {
            (
                IntegerMathTerm::MathValue { value, source_type },
                IntegerMathTerm::IntegerLiteral(lit),
            )
            | (
                IntegerMathTerm::IntegerLiteral(lit),
                IntegerMathTerm::MathValue { value, source_type },
            ) => {
                return Some((*value, *source_type, big_integer_literal(*lit)));
            }
            _ => {}
        },
        IntegerMathTerm::Subtract(left, right) => {
            if let (
                IntegerMathTerm::MathValue { value, source_type },
                IntegerMathTerm::IntegerLiteral(lit),
            ) = (left.as_ref(), right.as_ref())
            {
                return Some((*value, *source_type, big_integer_literal(*lit).negate()));
            }
        }
        _ => {}
    }
    check_integer_math_term_size(term, term).ok()?;
    let form = Normalizer::default().normalize(term).ok()?;
    let (offset_ref, (monomial, coefficient)) = match form.as_slice() {
        [(m0, c0), (m1, c1)] if m0.is_constant() => (Some(c0), (m1, c1)),
        [(m0, c0)] if !m0.is_constant() => (None, (m0, c0)),
        _ => return None,
    };
    if coefficient.to_u64() != Some(1) {
        return None;
    }
    let Monomial::Single(atom) = monomial else {
        return None;
    };
    let IntegerMathTerm::MathValue { value, source_type } = atom.as_ref() else {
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
pub struct IntegerMathNormalForm(NormalForm<'static>);

/// `None` when the term alone exceeds the limits of the comparison.
pub fn integer_math_normal_form(term: &IntegerMathTerm) -> Option<IntegerMathNormalForm> {
    check_integer_math_term_size(term, term).ok()?;
    Normalizer::default().normalize(term).ok().map(|form| {
        IntegerMathNormalForm(form.into_iter().map(|(m, c)| (m.into_owned(), c)).collect())
    })
}

pub(crate) fn constant_difference(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<Option<BigInt>, ClosedIntegerEvaluationError> {
    check_integer_math_term_size(left, right)?;
    let mut normalizer = Normalizer::default();
    let mut difference = Vec::new();
    normalizer.accumulate(left, false, &mut difference)?;
    normalizer.accumulate(right, true, &mut difference)?;
    Ok(match difference.as_slice() {
        [] => Some(BigInt::zero()),
        [(monomial, coefficient)] if monomial.is_constant() => Some(coefficient.clone()),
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
