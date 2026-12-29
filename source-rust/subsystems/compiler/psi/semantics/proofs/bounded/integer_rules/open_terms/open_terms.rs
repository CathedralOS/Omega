// Budgeted commutative-ring normalizer for open `IntegerMathTerm` expressions
// over Z (exact arithmetic) and Z/2^N Z (modular wrapping equality).
//
// We expand `+`, `-`, and `*` into a canonical `NormalForm` consisting of a
// `constant: BigInt` plus sorted non-constant `(Monomial, BigInt)` pairs with
// nonzero coefficients, charging every accumulated monomial against
// `MAXIMUM_MONOMIALS` (4,096) after checking AST size bounds. Degree-0 and
// degree-1 monomials avoid heap allocation (`Monomial::Constant` / `Single`),
// and up to four non-constant terms stay inline in `TermStorage::Inline`
// because linear/affine proof obligations dominate. Two terms have a constant
// difference (`constant_difference`) when `normalize(left - right)` cancels
// every non-constant monomial; `compare_modulo` runs the same normalizer with
// `modulus = Some(2^bits)` to decide modular congruence (and optionally
// opposite-sign congruence `left + right == 0 (mod 2^bits)`).

// Scope boundary: only ring operations (`+`, `-`, `*`) and embedded exact
// integer terms are expanded; shifts, division, remainder, and wrapping embeds
// remain opaque atoms unless they evaluate closed via `ClosedIntegerEvaluator`.
// No nonlinear inequalities or factorization are attempted here.

// Provenance: unit tests live in `tests.rs`.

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
            (Self::Single(left_atom), Self::Single(right_atom)) => {
                left_atom.as_ref().cmp(right_atom.as_ref())
            }
            (Self::Single(left_atom), Self::Product(right_factors)) => {
                let first = left_atom
                    .as_ref()
                    .cmp(right_factors[0].0.as_ref())
                    .then_with(|| 1u32.cmp(&right_factors[0].1));
                if first != Ordering::Equal {
                    first
                } else {
                    1usize.cmp(&right_factors.len())
                }
            }
            (Self::Product(right_factors), Self::Single(right_atom)) => {
                let first = right_factors[0]
                    .0
                    .as_ref()
                    .cmp(right_atom.as_ref())
                    .then_with(|| right_factors[0].1.cmp(&1u32));
                if first != Ordering::Equal {
                    first
                } else {
                    right_factors.len().cmp(&1usize)
                }
            }
            (Self::Product(left_factors), Self::Product(right_factors)) => {
                for ((ua, ue), (va, ve)) in left_factors.iter().zip(right_factors.iter()) {
                    let ord = ua.as_ref().cmp(va.as_ref()).then_with(|| ue.cmp(ve));
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
                left_factors.len().cmp(&right_factors.len())
            }
        }
    }
}

const INLINE_MONOMIALS: usize = 4;

/// Sorted non-constant `(monomial, coefficient)` pairs with strictly increasing
/// monomials and nonzero coefficients, stored inline for up to four monomials
/// so affine/linear proof obligations avoid heap allocation.
#[derive(Debug, Clone)]
enum TermStorage<'a> {
    Inline {
        len: usize,
        slots: [Option<(Monomial<'a>, BigInt)>; INLINE_MONOMIALS],
    },
    Heap(Vec<(Monomial<'a>, BigInt)>),
}

impl<'a> TermStorage<'a> {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            len: 0,
            slots: [None, None, None, None],
        }
    }

    #[inline]
    fn with_capacity_hint(cap: usize) -> Self {
        if cap <= INLINE_MONOMIALS {
            Self::new()
        } else {
            Self::Heap(Vec::with_capacity(cap))
        }
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Inline { len, .. } => *len,
            Self::Heap(entries) => entries.len(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&(Monomial<'a>, BigInt)> {
        match self {
            Self::Inline { len, slots } => {
                if index < *len {
                    slots[index].as_ref()
                } else {
                    None
                }
            }
            Self::Heap(entries) => entries.get(index),
        }
    }

    #[inline]
    fn push_sorted(&mut self, item: (Monomial<'a>, BigInt)) {
        match self {
            Self::Inline { len, slots } => {
                if *len < INLINE_MONOMIALS {
                    slots[*len] = Some(item);
                    *len += 1;
                } else {
                    let mut vec = Vec::with_capacity(INLINE_MONOMIALS * 2);
                    for slot in slots.iter_mut().take(*len) {
                        vec.push(slot.take().expect("occupied inline slot"));
                    }
                    vec.push(item);
                    *self = Self::Heap(vec);
                }
            }
            Self::Heap(entries) => entries.push(item),
        }
    }

    fn into_owned(self) -> TermStorage<'static> {
        match self {
            Self::Inline { len, mut slots } => {
                let mut out: [Option<(Monomial<'static>, BigInt)>; INLINE_MONOMIALS] =
                    [None, None, None, None];
                for slot_index in 0..len {
                    let (monomial, coefficient) =
                        slots[slot_index].take().expect("occupied inline slot");
                    out[slot_index] = Some((monomial.into_owned(), coefficient));
                }
                TermStorage::Inline { len, slots: out }
            }
            Self::Heap(entries) => TermStorage::Heap(
                entries
                    .into_iter()
                    .map(|(monomial, coefficient)| (monomial.into_owned(), coefficient))
                    .collect(),
            ),
        }
    }

    fn into_iter_terms(self) -> TermStorageIntoIter<'a> {
        match self {
            Self::Inline { len, slots } => TermStorageIntoIter::Inline {
                position: 0,
                len,
                slots,
            },
            Self::Heap(entries) => TermStorageIntoIter::Heap(entries.into_iter()),
        }
    }
}

enum TermStorageIntoIter<'a> {
    Inline {
        position: usize,
        len: usize,
        slots: [Option<(Monomial<'a>, BigInt)>; INLINE_MONOMIALS],
    },
    Heap(std::vec::IntoIter<(Monomial<'a>, BigInt)>),
}

impl<'a> Iterator for TermStorageIntoIter<'a> {
    type Item = (Monomial<'a>, BigInt);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline {
                position,
                len,
                slots,
            } => {
                if *position < *len {
                    let item = slots[*position].take();
                    *position += 1;
                    item
                } else {
                    None
                }
            }
            Self::Heap(iter) => iter.next(),
        }
    }
}

/// Canonical polynomial with its constant term kept separately from sorted
/// non-constant monomials.
#[derive(Debug, Clone)]
struct NormalForm<'a> {
    constant: BigInt, // Degree-0 coefficient; reduced modulo `Normalizer::modulus` when modular.
    terms: TermStorage<'a>, // Strictly ascending non-constant monomials with nonzero (reduced) coefficients.
}

impl<'a> NormalForm<'a> {
    #[inline]
    fn new() -> Self {
        Self {
            constant: BigInt::zero(),
            terms: TermStorage::new(),
        }
    }

    #[inline]
    fn nonzero_len(&self) -> usize {
        usize::from(!self.constant.is_zero()) + self.terms.len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.constant.is_zero() && self.terms.is_empty()
    }

    fn into_owned(self) -> NormalForm<'static> {
        NormalForm {
            constant: self.constant,
            terms: self.terms.into_owned(),
        }
    }
}

impl PartialEq for NormalForm<'_> {
    fn eq(&self, other: &Self) -> bool {
        if self.constant != other.constant || self.terms.len() != other.terms.len() {
            return false;
        }
        for term_index in 0..self.terms.len() {
            if self.terms.get(term_index) != other.terms.get(term_index) {
                return false;
            }
        }
        true
    }
}

impl Eq for NormalForm<'_> {}

fn multiply_monomials<'a>(
    left: &Monomial<'a>,
    right: &Monomial<'a>,
) -> Result<Monomial<'a>, ClosedIntegerEvaluationError> {
    match (left, right) {
        (Monomial::Constant, other) | (other, Monomial::Constant) => Ok(other.clone()),
        (Monomial::Single(left_atom), Monomial::Single(right_atom)) => {
            match left_atom.as_ref().cmp(right_atom.as_ref()) {
                Ordering::Equal => Ok(Monomial::Product(vec![(left_atom.clone(), 2)])),
                Ordering::Less => Ok(Monomial::Product(vec![
                    (left_atom.clone(), 1),
                    (right_atom.clone(), 1),
                ])),
                Ordering::Greater => Ok(Monomial::Product(vec![
                    (right_atom.clone(), 1),
                    (left_atom.clone(), 1),
                ])),
            }
        }
        (Monomial::Single(left_atom), Monomial::Product(factors))
        | (Monomial::Product(factors), Monomial::Single(left_atom)) => {
            let mut combined = Vec::with_capacity(factors.len() + 1);
            let mut inserted = false;
            for (atom, exp) in factors {
                if !inserted {
                    match left_atom.as_ref().cmp(atom.as_ref()) {
                        Ordering::Less => {
                            combined.push((left_atom.clone(), 1));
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
                combined.push((left_atom.clone(), 1));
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
    monomials: usize, // Total monomial operations charged so far; fails closed above `MAXIMUM_MONOMIALS`.
    modulus: Option<BigInt>, // `None` for exact Z; `Some(2^bits)` for modular ring normalization.
}

impl Normalizer {
    #[inline]
    fn coefficient(&self, value: BigInt) -> BigInt {
        let Some(modulus) = &self.modulus else {
            return value;
        };
        Self::reduce_modulus(value, modulus)
    }

    #[cold]
    #[inline(never)]
    fn reduce_modulus(value: BigInt, modulus: &BigInt) -> BigInt {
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

    #[inline]
    fn charge(&mut self, monomials: usize) -> Result<(), ClosedIntegerEvaluationError> {
        self.monomials = self
            .monomials
            .checked_add(monomials)
            .filter(|total| *total <= MAXIMUM_MONOMIALS)
            .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
        Ok(())
    }

    #[inline]
    fn add_constant(
        &mut self,
        acc: &mut NormalForm<'_>,
        raw_coeff: BigInt,
        negate: bool,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        let coefficient = self.coefficient(if negate {
            raw_coeff.negate()
        } else {
            raw_coeff
        });
        if coefficient.is_zero() {
            return Ok(());
        }
        self.charge(1)?;
        acc.constant = self.coefficient(acc.constant.add(&coefficient));
        Ok(())
    }

    fn add_term<'a>(
        &mut self,
        acc: &mut NormalForm<'a>,
        monomial: Monomial<'a>,
        raw_coeff: BigInt,
        negate: bool,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        if monomial.is_constant() {
            return self.add_constant(acc, raw_coeff, negate);
        }
        let coefficient = self.coefficient(if negate {
            raw_coeff.negate()
        } else {
            raw_coeff
        });
        if coefficient.is_zero() {
            return Ok(());
        }
        self.charge(1)?;
        match &mut acc.terms {
            TermStorage::Inline { len, slots } => {
                let mut insert_pos = *len;
                for term_index in 0..*len {
                    let (existing, _) = slots[term_index].as_ref().expect("occupied inline slot");
                    match existing.cmp(&monomial) {
                        Ordering::Equal => {
                            let merged = self.coefficient(
                                slots[term_index]
                                    .as_ref()
                                    .expect("occupied inline slot")
                                    .1
                                    .add(&coefficient),
                            );
                            if merged.is_zero() {
                                for shift_index in term_index..(*len - 1) {
                                    slots[shift_index] = slots[shift_index + 1].take();
                                }
                                slots[*len - 1] = None;
                                *len -= 1;
                            } else {
                                slots[term_index].as_mut().expect("occupied inline slot").1 =
                                    merged;
                            }
                            return Ok(());
                        }
                        Ordering::Greater => {
                            insert_pos = term_index;
                            break;
                        }
                        Ordering::Less => {}
                    }
                }
                if *len < INLINE_MONOMIALS {
                    for shift_index in (insert_pos..*len).rev() {
                        slots[shift_index + 1] = slots[shift_index].take();
                    }
                    slots[insert_pos] = Some((monomial, coefficient));
                    *len += 1;
                } else {
                    let mut vec = Vec::with_capacity(INLINE_MONOMIALS * 2);
                    for slot in slots.iter_mut().take(insert_pos) {
                        vec.push(slot.take().expect("occupied inline slot"));
                    }
                    vec.push((monomial, coefficient));
                    for slot in slots.iter_mut().take(*len).skip(insert_pos) {
                        vec.push(slot.take().expect("occupied inline slot"));
                    }
                    acc.terms = TermStorage::Heap(vec);
                }
            }
            TermStorage::Heap(vec) => {
                match vec.binary_search_by(|(existing, _)| existing.cmp(&monomial)) {
                    Ok(index) => {
                        let merged = self.coefficient(vec[index].1.add(&coefficient));
                        if merged.is_zero() {
                            vec.remove(index);
                        } else {
                            vec[index].1 = merged;
                        }
                    }
                    Err(index) => {
                        vec.insert(index, (monomial, coefficient));
                    }
                }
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
        let added_len = added.nonzero_len();
        if added_len == 0 {
            return Ok(());
        }
        self.charge(added_len)?;
        if difference.is_empty() && !negate && self.modulus.is_none() {
            *difference = added;
            return Ok(());
        }
        if !added.constant.is_zero() {
            let rc = if negate {
                added.constant.negate()
            } else {
                added.constant
            };
            difference.constant = self.coefficient(difference.constant.add(&rc));
        }
        if added.terms.is_empty() {
            return Ok(());
        }
        if difference.terms.is_empty() && !negate && self.modulus.is_none() {
            difference.terms = added.terms;
            return Ok(());
        }
        let left_terms = std::mem::replace(&mut difference.terms, TermStorage::new());
        let mut out = TermStorage::with_capacity_hint(left_terms.len() + added.terms.len());
        let mut left_iter = left_terms.into_iter_terms().peekable();
        let mut right_iter = added.terms.into_iter_terms().peekable();
        loop {
            match (left_iter.peek(), right_iter.peek()) {
                (Some((lm, _)), Some((rm, _))) => match lm.cmp(rm) {
                    Ordering::Less => out.push_sorted(left_iter.next().unwrap()),
                    Ordering::Greater => {
                        let (rm, rc) = right_iter.next().unwrap();
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(rc);
                        if !merged.is_zero() {
                            out.push_sorted((rm, merged));
                        }
                    }
                    Ordering::Equal => {
                        let (lm, lc) = left_iter.next().unwrap();
                        let (_, rc) = right_iter.next().unwrap();
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(lc.add(&rc));
                        if !merged.is_zero() {
                            out.push_sorted((lm, merged));
                        }
                    }
                },
                (Some(_), None) => {
                    for item in left_iter {
                        out.push_sorted(item);
                    }
                    break;
                }
                (None, Some(_)) => {
                    for (rm, rc) in right_iter {
                        let rc = if negate { rc.negate() } else { rc };
                        let merged = self.coefficient(rc);
                        if !merged.is_zero() {
                            out.push_sorted((rm, merged));
                        }
                    }
                    break;
                }
                (None, None) => break,
            }
        }
        difference.terms = out;
        Ok(())
    }

    fn product<'a>(
        &mut self,
        left: &NormalForm<'a>,
        right: &NormalForm<'a>,
    ) -> Result<NormalForm<'a>, ClosedIntegerEvaluationError> {
        let left_len = left.nonzero_len();
        let right_len = right.nonzero_len();
        if left_len == 0 || right_len == 0 {
            return Ok(NormalForm::new());
        }
        let pairs = left_len
            .checked_mul(right_len)
            .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
        self.charge(pairs)?;
        if left.terms.is_empty() {
            return Ok(self.scale_form(right, &left.constant));
        }
        if right.terms.is_empty() {
            return Ok(self.scale_form(left, &right.constant));
        }
        let mut out_constant = if !left.constant.is_zero() && !right.constant.is_zero() {
            self.coefficient(left.constant.mul(&right.constant))
        } else {
            BigInt::zero()
        };
        let mut terms = Vec::with_capacity(pairs);
        if !left.constant.is_zero() {
            for ri in 0..right.terms.len() {
                let (rm, rc) = right.terms.get(ri).expect("right term");
                let coeff = self.coefficient(left.constant.mul(rc));
                if !coeff.is_zero() {
                    terms.push((rm.clone(), coeff));
                }
            }
        }
        if !right.constant.is_zero() {
            for li in 0..left.terms.len() {
                let (lm, lc) = left.terms.get(li).expect("left term");
                let coeff = self.coefficient(lc.mul(&right.constant));
                if !coeff.is_zero() {
                    terms.push((lm.clone(), coeff));
                }
            }
        }
        for li in 0..left.terms.len() {
            let (lm, lc) = left.terms.get(li).expect("left term");
            for ri in 0..right.terms.len() {
                let (rm, rc) = right.terms.get(ri).expect("right term");
                let coeff = self.coefficient(lc.mul(rc));
                if coeff.is_zero() {
                    continue;
                }
                let monomial = multiply_monomials(lm, rm)?;
                terms.push((monomial, coeff));
            }
        }
        if terms.is_empty() {
            return Ok(NormalForm {
                constant: out_constant,
                terms: TermStorage::new(),
            });
        }
        if terms.len() == 1 {
            let mut out = TermStorage::new();
            out.push_sorted(terms.pop().unwrap());
            return Ok(NormalForm {
                constant: out_constant,
                terms: out,
            });
        }
        terms.sort_by(|left_entry, right_entry| left_entry.0.cmp(&right_entry.0));
        let mut result = TermStorage::with_capacity_hint(terms.len());
        let mut iter = terms.into_iter();
        let (mut cur_m, mut cur_c) = iter.next().unwrap();
        for (monomial, coefficient) in iter {
            if monomial == cur_m {
                cur_c = self.coefficient(cur_c.add(&coefficient));
            } else {
                if !cur_c.is_zero() {
                    if cur_m.is_constant() {
                        out_constant = self.coefficient(out_constant.add(&cur_c));
                    } else {
                        result.push_sorted((cur_m, cur_c));
                    }
                }
                cur_m = monomial;
                cur_c = coefficient;
            }
        }
        if !cur_c.is_zero() {
            if cur_m.is_constant() {
                out_constant = self.coefficient(out_constant.add(&cur_c));
            } else {
                result.push_sorted((cur_m, cur_c));
            }
        }
        Ok(NormalForm {
            constant: out_constant,
            terms: result,
        })
    }

    fn scale_form<'a>(&self, form: &NormalForm<'a>, factor: &BigInt) -> NormalForm<'a> {
        let constant = if form.constant.is_zero() {
            BigInt::zero()
        } else {
            self.coefficient(factor.mul(&form.constant))
        };
        let mut terms = TermStorage::with_capacity_hint(form.terms.len());
        for term_index in 0..form.terms.len() {
            let (monomial, coefficient) = form.terms.get(term_index).expect("term");
            let scaled = self.coefficient(factor.mul(coefficient));
            if !scaled.is_zero() {
                terms.push_sorted((monomial.clone(), scaled));
            }
        }
        NormalForm { constant, terms }
    }

    fn accumulate<'a>(
        &mut self,
        term: &'a IntegerMathTerm,
        negate: bool,
        accumulator: &mut NormalForm<'a>,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                self.add_constant(accumulator, big_integer_literal(*literal), negate)
            }
            IntegerMathTerm::MathValue { .. } => self.add_term(
                accumulator,
                Monomial::Single(Cow::Borrowed(term)),
                BigInt::from_u128(1),
                negate,
            ),
            IntegerMathTerm::Add(left, right) => {
                self.accumulate(left, negate, accumulator)?;
                self.accumulate(right, negate, accumulator)
            }
            IntegerMathTerm::Subtract(left, right) => {
                self.accumulate(left, negate, accumulator)?;
                self.accumulate(right, !negate, accumulator)
            }
            IntegerMathTerm::Multiply(left, right) => {
                let left_form = self.normalize(left)?;
                let right_form = self.normalize(right)?;
                let prod = self.product(&left_form, &right_form)?;
                self.merge(accumulator, prod, negate)
            }
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {
                // Expand embedded exact arithmetic when it lifts cleanly so
                // `Embed(x + 1)` cancels against `x + 1`, while leaving
                // wrapping or saturating embeds opaque (or closed-evaluated).
                if let IntegerMathTerm::Embed(scalar) = term
                    && let Some(expanded) =
                        crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                            scalar,
                        )
                    && &expanded != term
                {
                    let expanded_form = self.normalize(&expanded)?;
                    return self.merge(accumulator, expanded_form.into_owned(), negate);
                }
                match ClosedIntegerEvaluator::default().evaluate_closed(term)? {
                    Some(value) => self.add_constant(accumulator, value, negate),
                    None => self.add_term(
                        accumulator,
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
        let mut form = NormalForm::new();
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
            (
                IntegerMathTerm::IntegerLiteral(..)
                | IntegerMathTerm::MathValue { .. }
                | IntegerMathTerm::Embed(..)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..),
                IntegerMathTerm::IntegerLiteral(..)
                | IntegerMathTerm::MathValue { .. }
                | IntegerMathTerm::Embed(..)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..),
            ) => {}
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
        IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => {}
    }
    check_integer_math_term_size(term, term).ok()?;
    let form = Normalizer::default().normalize(term).ok()?;
    if form.terms.len() != 1 {
        return None;
    }
    let (monomial, coefficient) = form.terms.get(0)?;
    if coefficient.to_u64() != Some(1) {
        return None;
    }
    let Monomial::Single(atom) = monomial else {
        return None;
    };
    let IntegerMathTerm::MathValue { value, source_type } = atom.as_ref() else {
        return None;
    };
    Some((*value, *source_type, form.constant))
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
    Normalizer::default()
        .normalize(term)
        .ok()
        .map(|form| IntegerMathNormalForm(form.into_owned()))
}

pub(crate) fn constant_difference(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<Option<BigInt>, ClosedIntegerEvaluationError> {
    check_integer_math_term_size(left, right)?;
    let mut normalizer = Normalizer::default();
    let mut difference = NormalForm::new();
    normalizer.accumulate(left, false, &mut difference)?;
    normalizer.accumulate(right, true, &mut difference)?;
    Ok(if difference.terms.is_empty() {
        Some(difference.constant)
    } else {
        None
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
