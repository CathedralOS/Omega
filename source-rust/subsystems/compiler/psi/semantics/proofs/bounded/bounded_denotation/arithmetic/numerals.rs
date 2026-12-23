// Declares and adopts signed binary numerals (`zero`, `double`, `odd`,
// `negate`), proves literal orderings and powers of two, and derives
// discreteness and cached numeral arithmetic equations.

use super::*;
use crate::bounded_denotation::vocabulary::fixed_magnitude;

// ============================================================================
// Binary numerals, literal ordering, discreteness, and numeral equations
// ============================================================================

#[derive(Clone, Copy)]
pub(super) struct NumeralPositions {
    pub(super) zero: u32,
    pub(super) double: u32,
    pub(super) odd: u32,
    pub(super) negate: u32,
}

impl Denotation {
    pub(super) fn numeral_zero(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(|s| &mut s.tables.numeral_zero, Self::integer_constant)
    }
    pub(super) fn numeral_ctor(&mut self, c: NumeralCtor) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |s| &mut s.tables.numeral_ctors[c.slot()],
            |s| {
                let int = s.integer_constant()?;
                Ok(s.pi(int, int))
            },
        )
    }
    pub(super) fn numeral_prefix(
        &mut self,
        constructor: NumeralCtor,
        prefix_declaration_index: u32,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(chains) = self.tables.integer_theory.common_numerals()
            && self.tables.numeral_zero == Some(chains.zero)
        {
            let shared = match constructor {
                NumeralCtor::Double => chains.lookup_double(prefix_declaration_index),
                NumeralCtor::Odd => chains.lookup_odd(prefix_declaration_index),
                NumeralCtor::Negate => chains.lookup_negate(prefix_declaration_index),
            };
            if let Some(declaration_index) = shared {
                return Ok(declaration_index);
            }
        }
        if let Some(&declaration_index) = self
            .tables
            .numeral_prefixes
            .get(&(constructor, prefix_declaration_index))
        {
            return Ok(declaration_index);
        }
        let constructor_declaration_index = self.numeral_ctor(constructor)?;
        let (constructor_term, prefix_term, int) = (
            self.constant(constructor_declaration_index),
            self.constant(prefix_declaration_index),
            self.integer_constant()?,
        );
        let body = self.app(constructor_term, prefix_term);
        let declaration_index = self.position()?;
        self.declarations
            .push(Declaration::definition(0, int, body));
        self.tables
            .numeral_prefixes
            .insert((constructor, prefix_declaration_index), declaration_index);
        Ok(declaration_index)
    }
    pub(super) fn binary_integer(
        &mut self,
        neg: bool,
        mag: u128,
    ) -> Result<u32, BoundedDenotationError> {
        self.binary_digits(
            neg,
            (0..(u128::BITS - mag.leading_zeros()))
                .rev()
                .map(|bit| mag & (1u128 << bit) != 0),
        )
    }
    pub(super) fn binary_digits(
        &mut self,
        negative: bool,
        bits: impl Iterator<Item = bool>,
    ) -> Result<u32, BoundedDenotationError> {
        let mut prefix_declaration_index = self.numeral_zero()?;
        let zero_declaration_index = prefix_declaration_index;
        for bit in bits {
            prefix_declaration_index = self.numeral_prefix(
                if bit {
                    NumeralCtor::Odd
                } else {
                    NumeralCtor::Double
                },
                prefix_declaration_index,
            )?;
        }
        if negative && prefix_declaration_index != zero_declaration_index {
            prefix_declaration_index =
                self.numeral_prefix(NumeralCtor::Negate, prefix_declaration_index)?;
        }
        Ok(prefix_declaration_index)
    }
    pub(super) fn binary_term(
        &mut self,
        is_negative: bool,
        magnitude: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let numeral_position = self.binary_integer(is_negative, magnitude)?;
        Ok(self.constant(numeral_position))
    }
    pub(super) fn integer_numeral(
        &mut self,
        integer_value: i128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.binary_term(integer_value < 0, integer_value.unsigned_abs())
    }
    pub(super) fn declare_numerals(&mut self) -> Result<NumeralPositions, BoundedDenotationError> {
        Ok(NumeralPositions {
            zero: self.numeral_zero()?,
            double: self.numeral_ctor(NumeralCtor::Double)?,
            odd: self.numeral_ctor(NumeralCtor::Odd)?,
            negate: self.numeral_ctor(NumeralCtor::Negate)?,
        })
    }

    pub(super) fn adopt_numerals(
        &mut self,
        numeral_positions: NumeralPositions,
    ) -> Result<(), BoundedDenotationError> {
        let constructors = [
            (NumeralCtor::Double, numeral_positions.double),
            (NumeralCtor::Odd, numeral_positions.odd),
            (NumeralCtor::Negate, numeral_positions.negate),
        ];
        self.tables.numeral_zero = Some(numeral_positions.zero);
        for (constructor, position) in constructors {
            self.tables.numeral_ctors[constructor.slot()] = Some(position);
        }
        let _ = self.math_literal(BigInt::zero())?;
        let (integer_type, zero_position) =
            (self.integer_constant()?, numeral_positions.zero as usize);
        let mut numeral_values: Vec<Option<BigInt>> =
            vec![None; self.declarations.len().saturating_sub(zero_position)];
        if let Some(first) = numeral_values.first_mut() {
            *first = Some(BigInt::zero());
        }
        let one = BigInt::from_u64(1);
        for declaration_index in numeral_positions.negate as usize + 1..self.declarations.len() {
            let Ok(declaration_position) = u32::try_from(declaration_index) else {
                break;
            };
            let declaration = &self.declarations[declaration_index];
            let Some(body) = declaration.body else {
                continue;
            };
            if declaration.level_arity != 0
                || !self.arena.structurally_equal(declaration.ty, integer_type)
            {
                continue;
            }
            let Term::Apply { function, argument } = self.arena.get(body) else {
                continue;
            };
            let (
                Term::Constant {
                    declaration: constructor_position,
                    levels: constructor_levels,
                },
                Term::Constant {
                    declaration: prefix_position,
                    levels: prefix_levels,
                },
            ) = (self.arena.get(function), self.arena.get(argument))
            else {
                continue;
            };
            if !constructor_levels.is_empty() || !prefix_levels.is_empty() {
                continue;
            }
            let Some(&(constructor, _)) = constructors
                .iter()
                .find(|&&(_, position)| position == constructor_position)
            else {
                continue;
            };
            let Some(prefix_value) = (prefix_position as usize)
                .checked_sub(zero_position)
                .and_then(|prefix_index| numeral_values.get(prefix_index))
                .and_then(Option::as_ref)
            else {
                continue;
            };
            let positive = !prefix_value.is_negative() && !prefix_value.is_zero();
            let decoded_numeral = match constructor {
                NumeralCtor::Double if positive => Some(prefix_value.add(prefix_value)),
                NumeralCtor::Odd if !prefix_value.is_negative() => {
                    Some(prefix_value.add(prefix_value).add(&one))
                }
                NumeralCtor::Negate if positive => Some(prefix_value.negate()),
                NumeralCtor::Double | NumeralCtor::Odd | NumeralCtor::Negate => None,
            };
            self.tables
                .numeral_prefixes
                .entry((constructor, prefix_position))
                .or_insert(declaration_position);
            if let Some(numeral_value) = decoded_numeral {
                numeral_values[declaration_index - zero_position] = Some(numeral_value.clone());
                self.record_closed_math_value(declaration_position, numeral_value.clone());
                self.tables
                    .math_terms
                    .entry(MathTermKey::Closed(numeral_value))
                    .or_insert(declaration_position);
            }
        }
        Ok(())
    }

    fn numeral_ctor_term(
        &mut self,
        constructor: NumeralCtor,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let constructor_position = self.numeral_ctor(constructor)?;
        Ok(self.constant(constructor_position))
    }

    /// From `0 < 1` derive `upper - 1 < upper - 0`. Check the numeral
    /// equation for the predecessor before substituting the two endpoints.
    fn literal_adjacent(
        &mut self,
        lower: TermHandle,
        upper: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (Some(lo), Some(hi)) = (self.closed_math_value(lower), self.closed_math_value(upper))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "discreteness needs fixed literals",
            ));
        };
        let (zero, one) = (self.integer_numeral(0)?, self.integer_numeral(1)?);
        let before = self.positive_order(0, 1)?;
        let shifted = self.law(CoreLaw::SubAntitone, &[upper, zero, one, before])?;
        let previous = self.binary_terms(BinaryOp::Sub, upper, one)?;
        let same = self.binary_terms(BinaryOp::Sub, upper, zero)?;
        let predecessor = self
            .numeral_binary_equation_big(
                BinaryOp::Sub,
                hi,
                BigInt::from_u64(1),
                lo,
                upper,
                one,
                lower,
            )?
            .ok_or(BoundedDenotationError::Unsupported(
                "discreteness requires adjacent endpoints",
            ))?;
        let order = self.ord_subst(true, true, previous, lower, same, predecessor, shifted)?;
        let identity = self.law(CoreLaw::SubZero, &[upper])?;
        self.ord_subst(true, false, same, upper, lower, identity, order)
    }

    /// Build `int_double`/`int_odd` applications directly for a nonnegative
    /// binary bit sequence so intermediate order steps match structurally in
    /// zero conversion steps.
    fn applied_binary_bits(
        &mut self,
        bits: impl Iterator<Item = bool>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let mut cur = self.binary_term(false, 0)?;
        let dbl_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        for bit in bits {
            cur = self.app(if bit { odd_fn } else { dbl_fn }, cur);
        }
        Ok(cur)
    }

    fn applied_binary_u128(&mut self, mag: u128) -> Result<TermHandle, BoundedDenotationError> {
        let bits = u128::BITS - mag.leading_zeros();
        self.applied_binary_bits((0..bits).rev().map(|bit| mag & (1u128 << bit) != 0))
    }

    fn zero_less_than_positive_bits(
        &mut self,
        bits: impl Iterator<Item = bool>,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let zero = self.binary_term(false, 0)?;
        let dbl_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        let one_app = self.app(odd_fn, zero);
        if self.tables.integer_theory.core().is_some() {
            let (_, order) = self.ensure_integer_order_laws()?;
            let pos_double = self.constant(order.int_pos_double);
            let pos_odd = self.constant(order.int_pos_odd);
            let mut cur = one_app;
            let mut positive = self.constant(order.int_zero_lt_one);
            for bit in bits.skip(1) {
                if bit {
                    positive = self.arena.apply_binary(pos_odd, cur, positive);
                    cur = self.app(odd_fn, cur);
                } else {
                    positive = self.arena.apply_binary(pos_double, cur, positive);
                    cur = self.app(dbl_fn, cur);
                }
            }
            return Ok((cur, positive));
        }
        let dbl_zero = self.app(dbl_fn, zero);
        let ev0 = self.law(CoreLaw::EvenBeforeOdd, &[zero])?;
        let dz = self.law(CoreLaw::DoubleZero, &[])?;
        let zero_lt_one = self.ord_subst(true, true, dbl_zero, zero, one_app, dz, ev0)?;
        let mut cur = one_app;
        let mut positive = zero_lt_one;
        for bit in bits.skip(1) {
            let doubled = self.app(dbl_fn, cur);
            let one_lt_even = self.law(CoreLaw::OddBeforeNextEven, &[zero, cur, positive])?;
            positive =
                self.ord_trans(true, true, zero, one_app, doubled, zero_lt_one, one_lt_even)?;
            if bit {
                let next = self.app(odd_fn, cur);
                let even_lt_odd = self.law(CoreLaw::EvenBeforeOdd, &[cur])?;
                positive =
                    self.ord_trans(true, true, zero, doubled, next, positive, even_lt_odd)?;
                cur = next;
            } else {
                cur = doubled;
            }
        }
        Ok((cur, positive))
    }

    /// Each binary prefix already denotes its exact integer. Starting with
    /// the leading one, use 0 < 1 < 2*p and 2*p < 2*p+1 to establish
    /// positivity of the longer prefix without converting it to a host word.
    pub(super) fn zero_less_than_positive_big(
        &mut self,
        value: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        debug_assert!(!value.is_negative() && !value.is_zero());
        let (_, positive) = self.zero_less_than_positive_bits(magnitude_bits(value))?;
        Ok(positive)
    }

    pub(super) fn positive_wide_lower_bound(
        &mut self,
        value: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let zero = self.binary_term(false, 0)?;
        let positive = self.zero_less_than_positive_big(value)?;
        let upper = self.math_literal(value.clone())?;
        self.le_of_lt(zero, upper, positive)
    }

    fn positive_order_big_applied(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(!lo.is_negative() && lo < hi);
        if let (Some((_, lo_u128)), Some((_, hi_u128))) = (fixed_magnitude(lo), fixed_magnitude(hi))
        {
            return self.positive_order_applied(lo_u128, hi_u128);
        }
        let two = BigInt::from_u64(2);
        self.positive_order_big_applied_with_two(lo, hi, &two)
    }

    fn positive_order_big_applied_with_two(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
        two: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(!lo.is_negative() && lo < hi);
        if let (Some((_, lo_u128)), Some((_, hi_u128))) = (fixed_magnitude(lo), fixed_magnitude(hi))
        {
            return self.positive_order_applied(lo_u128, hi_u128);
        }
        if lo.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let (hi_app, ev) = self.zero_less_than_positive_bits(magnitude_bits(hi))?;
            return Ok((zero, hi_app, ev));
        }
        let dbl_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        let (lo_half, lo_rem) = lo.div_rem(two).expect("divide by 2");
        let (hi_half, hi_rem) = hi.div_rem(two).expect("divide by 2");
        let lo_odd_bit = !lo_rem.is_zero();
        let hi_odd_bit = !hi_rem.is_zero();
        if lo_half == hi_half {
            let lh = self.applied_binary_bits(magnitude_bits(&lo_half))?;
            let dbl = self.app(dbl_fn, lh);
            let odd = self.app(odd_fn, lh);
            let ev = self.law(CoreLaw::EvenBeforeOdd, &[lh])?;
            return Ok((dbl, odd, ev));
        }
        let (lh, hh, pre) = self.positive_order_big_applied_with_two(&lo_half, &hi_half, two)?;
        if self.tables.integer_theory.core().is_some() {
            let (_, order) = self.ensure_integer_order_laws()?;
            let (lo_app, hi_app, step_decl) = match (lo_odd_bit, hi_odd_bit) {
                (false, false) => (
                    self.app(dbl_fn, lh),
                    self.app(dbl_fn, hh),
                    order.int_double_before_double,
                ),
                (false, true) => (
                    self.app(dbl_fn, lh),
                    self.app(odd_fn, hh),
                    order.int_double_before_odd,
                ),
                (true, false) => (
                    self.app(odd_fn, lh),
                    self.app(dbl_fn, hh),
                    order.int_odd_before_next_even,
                ),
                (true, true) => (
                    self.app(odd_fn, lh),
                    self.app(odd_fn, hh),
                    order.int_odd_before_odd,
                ),
            };
            let step = self.constant(step_decl);
            let ev = self.arena.apply_arguments(step, &[lh, hh, pre]);
            return Ok((lo_app, hi_app, ev));
        }
        let lo_odd = self.app(odd_fn, lh);
        let hi_even = self.app(dbl_fn, hh);
        let mut ev = self.law(CoreLaw::OddBeforeNextEven, &[lh, hh, pre])?;
        let lo_app = if !lo_odd_bit {
            let dbl = self.app(dbl_fn, lh);
            let first = self.law(CoreLaw::EvenBeforeOdd, &[lh])?;
            ev = self.ord_trans(true, true, dbl, lo_odd, hi_even, first, ev)?;
            dbl
        } else {
            lo_odd
        };
        let hi_app = if hi_odd_bit {
            let ht = self.app(odd_fn, hh);
            let last = self.law(CoreLaw::EvenBeforeOdd, &[hh])?;
            ev = self.ord_trans(true, true, lo_app, hi_even, ht, ev, last)?;
            ht
        } else {
            hi_even
        };
        Ok((lo_app, hi_app, ev))
    }

    /// Strict order `lo < hi` between two nonnegative binary numerals of any
    /// admitted bit length.
    pub(super) fn positive_order_big(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, ev) = self.positive_order_big_applied(lo, hi)?;
        Ok(ev)
    }

    /// Prove `Id Int (int_mul (2^k) y) (int_double^k y)` using checked
    /// `int_mul_one_left` and `int_double_mul_step` over applied `int_double`
    /// chains, with pointer-equal intermediate types and zero `IdElim` nodes.
    pub(in crate::bounded_denotation) fn double_pow_mul_eq_applied(
        &mut self,
        k: u64,
        y: TermHandle,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, mul) = self.ensure_integer_mul_laws()?;
        let mut cur_a = self.constant(core.int_one);
        let mut target = y;
        let one_left = self.constant(mul.int_mul_one_left);
        let mut eq = self.app(one_left, y);
        if k == 0 {
            return Ok((cur_a, target, eq));
        }
        let dbl_fn = self.constant(core.int_double);
        let step_fn = self.constant(mul.int_double_mul_step);
        for _ in 0..k {
            eq = self.arena.apply_arguments(step_fn, &[cur_a, y, target, eq]);
            cur_a = self.app(dbl_fn, cur_a);
            target = self.app(dbl_fn, target);
        }
        Ok((cur_a, target, eq))
    }

    fn pow2_binary_literal_eq_applied(
        &mut self,
        low: u64,
    ) -> Result<(TermHandle, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        if let Some(&entry) = self.tables.pow2_literal_eqs.get(&low) {
            return Ok(entry);
        }
        let (core, order, _, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let dbl_fn = self.constant(core.int_double);
        let odd_fn = self.constant(core.int_odd);
        let result = if low == 0 {
            let nonneg = self.le_refl(zero)?;
            (zero, nonneg, one, self.refl(int, one))
        } else if low == 1 {
            let one_app = self.app(odd_fn, zero);
            let lt = self.constant(order.int_zero_lt_one);
            let lt_to_le = self.constant(order.int_lt_to_le);
            let nonneg = self.arena.apply_arguments(lt_to_le, &[zero, one_app, lt]);
            let two_app = self.app(dbl_fn, one);
            (one_app, nonneg, two_app, self.refl(int, two_app))
        } else {
            let half = low / 2;
            let (half_app, half_nonneg, p_half_app, ih) =
                self.pow2_binary_literal_eq_applied(half)?;
            let (_, p_even_app, e_mul) = self.double_pow_mul_eq_applied(half, p_half_app)?;
            let (_, low_app, lt) = self.positive_order_applied(0, u128::from(low))?;
            let lt_to_le = self.constant(order.int_lt_to_le);
            let nonneg = self.arena.apply_arguments(lt_to_le, &[zero, low_app, lt]);
            if low & 1 == 0 {
                let step = self.constant(pow2.int_pow2_double_step);
                let eq = self.arena.apply_arguments(
                    step,
                    &[half_app, p_half_app, p_even_app, half_nonneg, ih, e_mul],
                );
                (low_app, nonneg, p_even_app, eq)
            } else {
                let step = self.constant(pow2.int_pow2_odd_step);
                let eq = self.arena.apply_arguments(
                    step,
                    &[half_app, p_half_app, p_even_app, half_nonneg, ih, e_mul],
                );
                let target_app = self.app(dbl_fn, p_even_app);
                (low_app, nonneg, target_app, eq)
            }
        };
        self.tables.pow2_literal_eqs.insert(low, result);
        Ok(result)
    }

    /// For a nonnegative binary numeral `low`, return `(low_t, 0 <= low_t, Id Int (pow2 low_t) (2^low))`
    /// with zero arithmetic assumptions.
    pub(super) fn pow2_binary_literal_eq(
        &mut self,
        low: u64,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (_, nonneg, _, eq) = self.pow2_binary_literal_eq_applied(low)?;
        let low_t = self.math_literal(BigInt::from_u64(low))?;
        Ok((low_t, nonneg, eq))
    }

    fn positive_order_applied(
        &mut self,
        lo: u128,
        hi: u128,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(lo < hi);
        if let Some(&entry) = self.tables.positive_orders.get(&(lo, hi)) {
            return Ok(entry);
        }
        let result = if lo == 0 {
            let zero = self.binary_term(false, 0)?;
            let bits = u128::BITS - hi.leading_zeros();
            let (hi_app, ev) = self.zero_less_than_positive_bits(
                (0..bits).rev().map(|bit| hi & (1u128 << bit) != 0),
            )?;
            (zero, hi_app, ev)
        } else {
            let dbl_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
            let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
            if lo / 2 == hi / 2 {
                let lh = self.applied_binary_u128(lo / 2)?;
                let dbl = self.app(dbl_fn, lh);
                let odd = self.app(odd_fn, lh);
                let ev = self.law(CoreLaw::EvenBeforeOdd, &[lh])?;
                (dbl, odd, ev)
            } else {
                let (lh, hh, pre) = self.positive_order_applied(lo / 2, hi / 2)?;
                if self.tables.integer_theory.core().is_some() {
                    let (_, order) = self.ensure_integer_order_laws()?;
                    let (lo_app, hi_app, step_decl) = match (lo & 1 != 0, hi & 1 != 0) {
                        (false, false) => (
                            self.app(dbl_fn, lh),
                            self.app(dbl_fn, hh),
                            order.int_double_before_double,
                        ),
                        (false, true) => (
                            self.app(dbl_fn, lh),
                            self.app(odd_fn, hh),
                            order.int_double_before_odd,
                        ),
                        (true, false) => (
                            self.app(odd_fn, lh),
                            self.app(dbl_fn, hh),
                            order.int_odd_before_next_even,
                        ),
                        (true, true) => (
                            self.app(odd_fn, lh),
                            self.app(odd_fn, hh),
                            order.int_odd_before_odd,
                        ),
                    };
                    let step = self.constant(step_decl);
                    let ev = self.arena.apply_arguments(step, &[lh, hh, pre]);
                    (lo_app, hi_app, ev)
                } else {
                    let lo_odd = self.app(odd_fn, lh);
                    let hi_even = self.app(dbl_fn, hh);
                    let mut ev = self.law(CoreLaw::OddBeforeNextEven, &[lh, hh, pre])?;
                    let lo_app = if lo & 1 == 0 {
                        let dbl = self.app(dbl_fn, lh);
                        let first = self.law(CoreLaw::EvenBeforeOdd, &[lh])?;
                        ev = self.ord_trans(true, true, dbl, lo_odd, hi_even, first, ev)?;
                        dbl
                    } else {
                        lo_odd
                    };
                    let hi_app = if hi & 1 != 0 {
                        let ht = self.app(odd_fn, hh);
                        let last = self.law(CoreLaw::EvenBeforeOdd, &[hh])?;
                        ev = self.ord_trans(true, true, lo_app, hi_even, ht, ev, last)?;
                        ht
                    } else {
                        hi_even
                    };
                    (lo_app, hi_app, ev)
                }
            }
        };
        self.tables.positive_orders.insert((lo, hi), result);
        Ok(result)
    }

    pub(super) fn positive_order(
        &mut self,
        lo: u128,
        hi: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, ev) = self.positive_order_applied(lo, hi)?;
        Ok(ev)
    }

    fn literal_order_applied(
        &mut self,
        lo: IntegerValue,
        hi: IntegerValue,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let ((nl, l), (nu, u)) = (integer_parts(lo), integer_parts(hi));
        if !nl {
            return self.positive_order_applied(l, u);
        }
        let neg_fn = self.numeral_ctor_term(NumeralCtor::Negate)?;
        if nu || u == 0 {
            let (pl, pr, ord) = self.positive_order_applied(u, l)?;
            let ord = self.law(CoreLaw::NegateOrder, &[pl, pr, ord])?;
            let neg_l = self.app(neg_fn, pr);
            let neg_u = self.app(neg_fn, pl);
            if u != 0 {
                return Ok((neg_l, neg_u, ord));
            }
            let nz = self.law(CoreLaw::NegateZero, &[])?;
            let res = self.ord_subst(true, false, neg_u, pl, neg_l, nz, ord)?;
            return Ok((neg_l, pl, res));
        }
        let lv = if l == 1_u128 << 127 {
            i128::MIN
        } else {
            -(l as i128)
        };
        let (lt, z, first) =
            self.literal_order_applied(IntegerValue::Signed(lv), IntegerValue::Signed(0))?;
        let (_, rt, second) = self.positive_order_applied(0, u)?;
        let res = self.ord_trans(true, true, lt, z, rt, first, second)?;
        Ok((lt, rt, res))
    }

    pub(super) fn literal_order(
        &mut self,
        lo: IntegerValue,
        hi: IntegerValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, ev) = self.literal_order_applied(lo, hi)?;
        Ok(ev)
    }

    pub(super) fn integer_le_numeral(
        &mut self,
        lo: IntegerValue,
        hi: IntegerValue,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ((nl, lm), (nu, um)) = (integer_parts(lo), integer_parts(hi));
        let lo_neg = nl && lm != 0;
        let hi_neg = nu && um != 0;
        let ord = match (lo_neg, hi_neg) {
            (true, false) => std::cmp::Ordering::Less,
            (false, true) => std::cmp::Ordering::Greater,
            (true, true) => um.cmp(&lm),
            (false, false) => lm.cmp(&um),
        };
        match ord {
            std::cmp::Ordering::Greater => Ok(None),
            std::cmp::Ordering::Equal => {
                let lt = self.binary_term(nl, lm)?;
                self.le_refl(lt).map(Some)
            }
            std::cmp::Ordering::Less => {
                let (lt, ut) = (self.binary_term(nl, lm)?, self.binary_term(nu, um)?);
                let s = self.literal_order(lo, hi)?;
                self.le_of_lt(lt, ut, s).map(Some)
            }
        }
    }

    pub(super) fn discreteness_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (Proposition::LessOrEqual(l, r), Proposition::LessThan(sl, sr)) = (prem, goal) else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness has integer order endpoints",
            ));
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessOrEqual { left: a, right: b }),
            Some(IntegerRelation::LessThan { left: c, right: d }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness denotes in Int",
            ));
        };
        if r == sr {
            let adj = self.literal_adjacent(c, a)?;
            self.ord_trans(true, false, c, a, b, adj, ev)
        } else {
            debug_assert_eq!(l, sl);
            let adj = self.literal_adjacent(b, d)?;
            self.ord_trans(false, true, a, b, d, ev, adj)
        }
    }

    /// Discreteness away from a literal (`n < 9 |- n <= 8` and `3 < n |- 4 <= n`)
    /// and open mathematical discreteness (`a < b |- a + 1 <= b`).
    pub(super) fn successor_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(left, _one), right) = goal {
            let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
            let (
                Some(IntegerRelation::LessThan { left: a, right: b }),
                Some(IntegerRelation::LessOrEqual {
                    left: sum_t,
                    right: b_goal,
                }),
            ) = (self.integer_relation(pt), self.integer_relation(gt))
            else {
                return Err(BoundedDenotationError::Unsupported(
                    "open discreteness requires integer order terms",
                ));
            };
            let (_, order) = self.ensure_integer_order_laws()?;
            let law = self.constant(order.int_lt_to_add_one_le);
            let derived = self.arena.apply_arguments(law, &[a, b, ev]);
            let one = self.binary_term(false, 1)?;
            let add_a_one = self.binary_terms(BinaryOp::Add, a, one)?;
            if self.arena.structurally_equal(add_a_one, sum_t)
                && self.arena.structurally_equal(b, b_goal)
            {
                return Ok(derived);
            }
            let (Some(a_val), Some(sum_val)) =
                (self.closed_math_value(a), self.closed_math_value(sum_t))
            else {
                let _ = (left, right);
                return Err(BoundedDenotationError::Unsupported(
                    "open discreteness endpoint mismatch",
                ));
            };
            let eq = self
                .numeral_binary_equation_big(
                    BinaryOp::Add,
                    a_val,
                    BigInt::from_u64(1),
                    sum_val,
                    a,
                    one,
                    sum_t,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "open discreteness literal sum mismatch",
                ))?;
            return self.ord_subst(false, true, add_a_one, sum_t, b, eq, derived);
        }
        let (Proposition::LessThan(l, r), Proposition::LessOrEqual(bl, br)) = (prem, goal) else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness requires strict premise and nonstrict conclusion",
            ));
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessThan { left: a, right: b }),
            Some(IntegerRelation::LessOrEqual { .. }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness denotes in Int",
            ));
        };
        let zero = self.integer_numeral(0)?;
        if r == br {
            // `k < x`: `k + 1 <= x` directly via checked `int_lt_to_add_one_le`.
            let (Some((_, k)), Some((_, next))) = (l.integer_big(), bl.integer_big()) else {
                return Err(BoundedDenotationError::Unsupported(
                    "inward discreteness requires literal endpoint",
                ));
            };
            let nt = self.fixed_scalar_term(bl)?;
            let one = self.integer_numeral(1)?;
            if self.tables.integer_theory.core().is_some() {
                let (_, order) = self.ensure_integer_order_laws()?;
                let law = self.constant(order.int_lt_to_add_one_le);
                let derived = self.arena.apply_arguments(law, &[a, b, ev]);
                let eq = self
                    .numeral_binary_equation_big(
                        BinaryOp::Add,
                        k,
                        BigInt::from_u64(1),
                        next,
                        a,
                        one,
                        nt,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "inward discreteness requires adjacent endpoints",
                    ))?;
                let sum = self.binary_terms(BinaryOp::Add, a, one)?;
                return self.ord_subst(false, true, sum, nt, b, eq, derived);
            }
            let eq = self
                .numeral_binary_equation_big(
                    BinaryOp::Add,
                    BigInt::from_u64(1),
                    k,
                    next,
                    one,
                    a,
                    nt,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "inward discreteness requires adjacent endpoints",
                ))?;
            let (d, same) = (
                self.binary_terms(BinaryOp::Sub, b, a)?,
                self.binary_terms(BinaryOp::Sub, b, b)?,
            );
            let order = self.law(CoreLaw::SubAntitone, &[b, a, b, ev])?;
            let to_zero = self.law(CoreLaw::SubSelfZero, &[b])?;
            let positive = self.ord_subst(true, true, same, zero, d, to_zero, order)?;
            let unit = self.unit_from_zero(d, positive, false)?.ok_or(
                BoundedDenotationError::Unsupported(
                    "inward discreteness requires closed case-split subject",
                ),
            )?;
            let moved = self.law(CoreLaw::AddMonotone, &[one, d, a, unit])?;
            let (back, sum) = (
                self.binary_terms(BinaryOp::Add, d, a)?,
                self.binary_terms(BinaryOp::Add, one, a)?,
            );
            let cancel = self.law(CoreLaw::AddCancelSub, &[b, a])?;
            let bound = self.ord_subst(false, false, back, b, sum, cancel, moved)?;
            return self.ord_subst(false, true, sum, nt, b, eq, bound);
        }
        if l != bl {
            return Err(BoundedDenotationError::Unsupported(
                "inward discreteness endpoint mismatch",
            ));
        }
        // `x < k`: `x + 1 <= k`, so `x <= k - 1`.
        let (Some((_, k)), Some((_, previous))) = (r.integer_big(), br.integer_big()) else {
            return Err(BoundedDenotationError::Unsupported(
                "inward discreteness requires literal endpoint",
            ));
        };
        let prev_t = self.fixed_scalar_term(br)?;
        if self.tables.integer_theory.core().is_some() {
            let one = self.integer_numeral(1)?;
            let (_, order) = self.ensure_integer_order_laws()?;
            let law = self.constant(order.int_lt_to_add_one_le);
            let derived = self.arena.apply_arguments(law, &[a, b, ev]);
            let sub_ord = self.law(CoreLaw::SubCancelAddLeft, &[a, b, one, derived])?;
            let eq = self
                .numeral_binary_equation_big(
                    BinaryOp::Sub,
                    k,
                    BigInt::from_u64(1),
                    previous,
                    b,
                    one,
                    prev_t,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "inward discreteness requires adjacent endpoints",
                ))?;
            let diff = self.binary_terms(BinaryOp::Sub, b, one)?;
            return self.ord_subst(false, false, diff, prev_t, a, eq, sub_ord);
        }
        let minus_one = self.integer_numeral(-1)?;
        let eq = self
            .numeral_binary_equation_big(
                BinaryOp::Add,
                BigInt::from_i128(-1),
                k,
                previous,
                minus_one,
                b,
                prev_t,
            )?
            .ok_or(BoundedDenotationError::Unsupported(
                "inward discreteness requires adjacent endpoints",
            ))?;
        let (d, same) = (
            self.binary_terms(BinaryOp::Sub, a, b)?,
            self.binary_terms(BinaryOp::Sub, a, a)?,
        );
        let order = self.law(CoreLaw::SubAntitone, &[a, a, b, ev])?;
        let to_zero = self.law(CoreLaw::SubSelfZero, &[a])?;
        let negative = self.ord_subst(true, false, same, zero, d, to_zero, order)?;
        let unit =
            self.unit_from_zero(d, negative, true)?
                .ok_or(BoundedDenotationError::Unsupported(
                    "inward discreteness requires closed case-split subject",
                ))?;
        let moved = self.law(CoreLaw::AddMonotone, &[d, minus_one, b, unit])?;
        let (back, sum) = (
            self.binary_terms(BinaryOp::Add, d, b)?,
            self.binary_terms(BinaryOp::Add, minus_one, b)?,
        );
        let cancel = self.law(CoreLaw::AddCancelSub, &[a, b])?;
        let bound = self.ord_subst(false, true, back, a, sum, cancel, moved)?;
        self.ord_subst(false, false, sum, prev_t, a, eq, bound)
    }

    /// From `d < 0` (`negative`) prove `d <= -1`, or from `0 < d` prove
    /// `1 <= d`, by `DivisorCaseSplit` on `d`. The two cases on the wrong
    /// side of zero, and zero itself, contradict the strict premise.
    pub(super) fn unit_from_zero(
        &mut self,
        d: TermHandle,
        strict: TermHandle,
        negative: bool,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        // The case types are read again under the branch binders, so `d`
        // must have no bound variable a binder would capture.
        let lifted = shift(&mut self.arena, d, 0, 1);
        if !self.arena.structurally_equal(lifted, d) {
            return Ok(None);
        }
        let int = self.integer_constant()?;
        let (z, one, m1, m2) = (
            self.integer_numeral(0)?,
            self.integer_numeral(1)?,
            self.integer_numeral(-1)?,
            self.integer_numeral(-2)?,
        );
        let goal = if negative {
            self.order_term(false, d, m1)?
        } else {
            self.order_term(false, one, d)?
        };
        let (cm2, cm1, c0, c1) = (
            self.order_term(false, d, m2)?,
            self.id(int, d, m1),
            self.id(int, d, z),
            self.order_term(false, one, d)?,
        );
        // Each branch binds its case's hypothesis as variable 0.
        let (hyp, held) = (self.var(0), shift(&mut self.arena, strict, 0, 1));
        // `held` is `d < 0` or `0 < d`; `at` replaces `d` by a literal in it.
        let at = |s: &mut Self, value: TermHandle| -> Result<TermHandle, BoundedDenotationError> {
            if negative {
                s.ord_subst(true, true, d, value, z, hyp, held)
            } else {
                s.ord_subst(true, false, d, value, z, hyp, held)
            }
        };
        let m2_body = if negative {
            let Some(m2_m1) =
                self.integer_le_numeral(IntegerValue::Signed(-2), IntegerValue::Signed(-1))?
            else {
                return Ok(None);
            };
            self.ord_trans(false, false, d, m2, m1, hyp, m2_m1)?
        } else {
            // `0 < d <= -2 < 0`.
            let m2_z = self.literal_order(IntegerValue::Signed(-2), IntegerValue::Signed(0))?;
            let below = self.ord_trans(true, false, z, d, m2, held, hyp)?;
            let loop_ = self.ord_trans(true, true, z, m2, z, below, m2_z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let m1_body = if negative {
            self.le_of_eq(d, m1, hyp)?
        } else {
            // `0 < -1 < 0`.
            let m1_z = self.literal_order(IntegerValue::Signed(-1), IntegerValue::Signed(0))?;
            let below = at(self, m1)?;
            let loop_ = self.ord_trans(true, true, z, m1, z, below, m1_z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let z_body = {
            let loop_ = at(self, z)?;
            let e = self.irreflexive(z, loop_)?;
            self.empty_elim(goal, e)
        };
        let one_body = if negative {
            // `1 <= d < 0 < 1`.
            let z_one = self.literal_order(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1))?;
            let below = self.ord_trans(false, true, one, d, z, hyp, held)?;
            let loop_ = self.ord_trans(true, true, one, z, one, below, z_one)?;
            let e = self.irreflexive(one, loop_)?;
            self.empty_elim(goal, e)
        } else {
            hyp
        };
        let (m2b, m1b, zb, ob) = (
            self.lam(cm2, m2_body),
            self.lam(cm1, m1_body),
            self.lam(c0, z_body),
            self.lam(c1, one_body),
        );
        let split = self.law(CoreLaw::DivisorCaseSplit, &[d])?;
        let inner = self.tagged_sum(c0, c1);
        let mid = self.tagged_sum(cm1, inner);
        let s0 = self.var(0);
        let (zb2, ob2) = (
            shift(&mut self.arena, zb, 0, 2),
            shift(&mut self.arena, ob, 0, 2),
        );
        let l3 = self.tagged_sum_elim(c0, c1, s0, zb2, ob2, goal);
        let m1_one = self.lam(inner, l3);
        let m1l = shift(&mut self.arena, m1b, 0, 1);
        let l2 = self.tagged_sum_elim(cm1, inner, s0, m1l, m1_one, goal);
        let top_one = self.lam(mid, l2);
        Ok(Some(
            self.tagged_sum_elim(cm2, mid, split, m2b, top_one, goal),
        ))
    }

    pub(super) fn numeral_binary_equation(
        &mut self,
        op: BinaryOp,
        l: IntegerValue,
        r: IntegerValue,
        res: IntegerValue,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        self.numeral_binary_equation_big(
            op,
            unbounded_integer(l),
            unbounded_integer(r),
            unbounded_integer(res),
            lt,
            rt,
            rest,
        )
    }

    pub(super) fn numeral_binary_equation_big(
        &mut self,
        operation: BinaryOp,
        left_value: BigInt,
        right_value: BigInt,
        result_value: BigInt,
        left_term: TermHandle,
        right_term: TermHandle,
        result_term: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if operation.eval_big(&left_value, &right_value) != result_value {
            return Ok(None);
        }
        let equation_position = self.interned_keyed(
            |s| &mut s.tables.numeral_equations,
            (operation, left_value, right_value, result_value),
            |s| {
                let (integer_carrier, application) = (
                    s.integer_constant()?,
                    s.binary_terms(operation, left_term, right_term)?,
                );
                Ok(s.id(integer_carrier, application, result_term))
            },
        )?;
        Ok(Some(self.constant(equation_position)))
    }

    pub(super) fn numeral_quotient(
        &mut self,
        ity: IntegerType,
        divd: IntegerValue,
        divr: IntegerValue,
        quot: IntegerValue,
        dt: TermHandle,
        rt: TermHandle,
        qt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ((dn, dm), (rn, rm), (qn, qm)) = (
            integer_parts(divd),
            integer_parts(divr),
            integer_parts(quot),
        );
        if rm == 0 {
            return Ok(None);
        }
        let exact_mag = dm / rm;
        let exact_neg = (dn ^ rn) && exact_mag != 0;
        let quot_neg = qn && qm != 0;
        if exact_neg != quot_neg || exact_mag != qm {
            return Ok(None);
        }
        let p = self.interned_keyed(
            |s| &mut s.tables.numeral_quotients,
            (ity, divd, divr, quot),
            |s| {
                let (int, app) = (s.integer_constant()?, s.int_quot_terms(dt, rt)?);
                Ok(s.id(int, app, qt))
            },
        )?;
        Ok(Some(self.constant(p)))
    }
}
