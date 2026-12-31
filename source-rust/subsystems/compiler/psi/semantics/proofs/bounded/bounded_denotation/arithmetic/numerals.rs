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

pub(in crate::bounded_denotation) fn cmp_integer_values(
    left_value: IntegerValue,
    right_value: IntegerValue,
) -> std::cmp::Ordering {
    let ((left_negative, left_magnitude), (right_negative, right_magnitude)) =
        (integer_parts(left_value), integer_parts(right_value));
    match (
        left_negative && left_magnitude != 0,
        right_negative && right_magnitude != 0,
    ) {
        (true, false) => std::cmp::Ordering::Less,
        (false, true) => std::cmp::Ordering::Greater,
        (true, true) => right_magnitude.cmp(&left_magnitude),
        (false, false) => left_magnitude.cmp(&right_magnitude),
    }
}

impl Denotation {
    pub(super) fn numeral_zero(&mut self) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |denotation| &mut denotation.tables.numeral_zero,
            Self::integer_constant,
        )
    }
    pub(super) fn numeral_ctor(
        &mut self,
        ctor: NumeralCtor,
    ) -> Result<u32, BoundedDenotationError> {
        self.interned_slot(
            |denotation| &mut denotation.tables.numeral_ctors[ctor.slot()],
            |denotation| {
                let int = denotation.integer_constant()?;
                Ok(denotation.pi(int, int))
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
            .numeral_prefixes_mut()
            .insert((constructor, prefix_declaration_index), declaration_index);
        Ok(declaration_index)
    }
    pub(super) fn binary_integer(
        &mut self,
        neg: bool,
        mag: u128,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(chains) = self.tables.integer_theory.common_numerals() {
            if neg && (1..=128).contains(&mag) {
                return Ok(chains.neg_byte_start + (mag as u32 - 1));
            }
            let positive = self.nonnegative_literal(chains, mag)?;
            return if neg && mag != 0 {
                self.numeral_prefix(NumeralCtor::Negate, positive)
            } else {
                Ok(positive)
            };
        }
        self.binary_digits(
            neg,
            (0..(u128::BITS - mag.leading_zeros()))
                .rev()
                .map(|bit| mag & (1u128 << bit) != 0),
        )
    }
    fn nonnegative_literal(
        &mut self,
        chains: mathematical_kernel::arithmetic::CommonNumeralChains,
        magnitude: u128,
    ) -> Result<u32, BoundedDenotationError> {
        if magnitude <= 255 {
            return Ok(chains.byte_start + magnitude as u32);
        }
        if magnitude.is_power_of_two() && magnitude.trailing_zeros() <= chains.pow2_count {
            return Ok(chains.pow2_start + magnitude.trailing_zeros() - 1);
        }
        if magnitude.count_ones() == magnitude.trailing_ones()
            && magnitude.trailing_ones() <= chains.all_ones_count + 1
        {
            return Ok(chains.all_ones_start + magnitude.trailing_ones() - 2);
        }
        if let Some(&position) = self.tables.byte_literals.get(&magnitude) {
            return Ok(position);
        }
        let bytes = magnitude.to_be_bytes();
        let first = (magnitude.leading_zeros() / 8) as usize;
        let mut term = self.constant(chains.byte_start + u32::from(bytes[first]));
        for &byte in &bytes[first + 1..] {
            term = self.app_const1(chains.append_byte_start + u32::from(byte), term);
        }
        let integer = self.integer_constant()?;
        let position = self.position()?;
        self.declarations
            .push(Declaration::definition(0, integer, term));
        self.tables.byte_literals_mut().insert(magnitude, position);
        Ok(position)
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
                .numeral_prefixes_mut()
                .entry((constructor, prefix_position))
                .or_insert(declaration_position);
            if let Some(numeral_value) = decoded_numeral {
                numeral_values[declaration_index - zero_position] = Some(numeral_value.clone());
                self.record_closed_math_value(declaration_position, numeral_value.clone());
                self.tables
                    .math_terms_mut()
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
        let (Some(low_val), Some(high_val)) =
            (self.closed_math_value(lower), self.closed_math_value(upper))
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
                high_val,
                BigInt::from_u64(1),
                low_val,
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
        let mut current = self.binary_term(false, 0)?;
        let dbl_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        for bit in bits {
            current = self.app(if bit { odd_fn } else { dbl_fn }, current);
        }
        Ok(current)
    }

    pub(in crate::bounded_denotation) fn applied_binary_u128(
        &mut self,
        magnitude: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let bits = u128::BITS - magnitude.leading_zeros();
        self.applied_binary_bits((0..bits).rev().map(|bit| magnitude & (1u128 << bit) != 0))
    }

    fn positive_order_step(
        &mut self,
        low_half_term: TermHandle,
        high_half_term: TermHandle,
        half_order: TermHandle,
        low_odd: bool,
        high_odd: bool,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let double_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        if self.tables.integer_theory.core().is_some() {
            let (_, order) = self.ensure_integer_order_laws()?;
            let low_app = self.app(if low_odd { odd_fn } else { double_fn }, low_half_term);
            let high_app = self.app(if high_odd { odd_fn } else { double_fn }, high_half_term);
            let step_declaration = match (low_odd, high_odd) {
                (false, false) => order.int_double_before_double,
                (false, true) => order.int_double_before_odd,
                (true, false) => order.int_odd_before_next_even,
                (true, true) => order.int_odd_before_odd,
            };
            let evidence = self.app_const(
                step_declaration,
                &[low_half_term, high_half_term, half_order],
            );
            return Ok((low_app, high_app, evidence));
        }
        let low_odd_term = self.app(odd_fn, low_half_term);
        let high_even_term = self.app(double_fn, high_half_term);
        let mut evidence = self.law(
            CoreLaw::OddBeforeNextEven,
            &[low_half_term, high_half_term, half_order],
        )?;
        let low_app = if !low_odd {
            let doubled = self.app(double_fn, low_half_term);
            let first = self.law(CoreLaw::EvenBeforeOdd, &[low_half_term])?;
            evidence = self.ord_trans(
                true,
                true,
                doubled,
                low_odd_term,
                high_even_term,
                first,
                evidence,
            )?;
            doubled
        } else {
            low_odd_term
        };
        let high_app = if high_odd {
            let high_odd_term = self.app(odd_fn, high_half_term);
            let last = self.law(CoreLaw::EvenBeforeOdd, &[high_half_term])?;
            evidence = self.ord_trans(
                true,
                true,
                low_app,
                high_even_term,
                high_odd_term,
                evidence,
                last,
            )?;
            high_odd_term
        } else {
            high_even_term
        };
        Ok((low_app, high_app, evidence))
    }

    fn zero_less_than_positive_bits(
        &mut self,
        bits: impl Iterator<Item = bool>,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let zero = self.binary_term(false, 0)?;
        let double_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
        let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
        let one_app = self.app(odd_fn, zero);
        if self.tables.integer_theory.core().is_some() {
            let (_, order) = self.ensure_integer_order_laws()?;
            let pos_double = self.constant(order.int_pos_double);
            let pos_odd = self.constant(order.int_pos_odd);
            let mut current = one_app;
            let mut positive = self.constant(order.int_zero_lt_one);
            for bit in bits.skip(1) {
                let (step_fn, ctor_fn) = if bit {
                    (pos_odd, odd_fn)
                } else {
                    (pos_double, double_fn)
                };
                positive = self.arena.apply_binary(step_fn, current, positive);
                current = self.app(ctor_fn, current);
            }
            return Ok((current, positive));
        }
        let double_zero = self.app(double_fn, zero);
        let even_before_odd = self.law(CoreLaw::EvenBeforeOdd, &[zero])?;
        let double_zero_eq = self.law(CoreLaw::DoubleZero, &[])?;
        let zero_lt_one = self.ord_subst(
            true,
            true,
            double_zero,
            zero,
            one_app,
            double_zero_eq,
            even_before_odd,
        )?;
        let mut current = one_app;
        let mut positive = zero_lt_one;
        for bit in bits.skip(1) {
            let doubled = self.app(double_fn, current);
            let one_lt_even = self.law(CoreLaw::OddBeforeNextEven, &[zero, current, positive])?;
            positive =
                self.ord_trans(true, true, zero, one_app, doubled, zero_lt_one, one_lt_even)?;
            if bit {
                let next = self.app(odd_fn, current);
                let even_lt_odd = self.law(CoreLaw::EvenBeforeOdd, &[current])?;
                positive =
                    self.ord_trans(true, true, zero, doubled, next, positive, even_lt_odd)?;
                current = next;
            } else {
                current = doubled;
            }
        }
        Ok((current, positive))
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
        lower: &BigInt,
        upper: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(!lower.is_negative() && lower < upper);
        if let (Some((_, low_u128)), Some((_, high_u128))) =
            (fixed_magnitude(lower), fixed_magnitude(upper))
        {
            return self.positive_order_applied(low_u128, high_u128);
        }
        let two = BigInt::from_u64(2);
        self.positive_order_big_applied_with_two(lower, upper, &two)
    }

    fn positive_order_big_applied_with_two(
        &mut self,
        lower: &BigInt,
        upper: &BigInt,
        two: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(!lower.is_negative() && lower < upper);
        if let (Some((_, low_u128)), Some((_, high_u128))) =
            (fixed_magnitude(lower), fixed_magnitude(upper))
        {
            return self.positive_order_applied(low_u128, high_u128);
        }
        if lower.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let (high_app, evidence) = self.zero_less_than_positive_bits(magnitude_bits(upper))?;
            return Ok((zero, high_app, evidence));
        }
        let (low_half, low_rem) = lower.div_rem(two).expect("divide by 2");
        let (high_half, high_rem) = upper.div_rem(two).expect("divide by 2");
        if low_half == high_half {
            let double_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
            let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
            let half_term = self.applied_binary_bits(magnitude_bits(&low_half))?;
            let evidence = self.law(CoreLaw::EvenBeforeOdd, &[half_term])?;
            return Ok((
                self.app(double_fn, half_term),
                self.app(odd_fn, half_term),
                evidence,
            ));
        }
        let (low_half_term, high_half_term, half_order) =
            self.positive_order_big_applied_with_two(&low_half, &high_half, two)?;
        self.positive_order_step(
            low_half_term,
            high_half_term,
            half_order,
            !low_rem.is_zero(),
            !high_rem.is_zero(),
        )
    }

    /// Strict order `lower < upper` between two nonnegative binary numerals of any
    /// admitted bit length.
    pub(super) fn positive_order_big(
        &mut self,
        lower: &BigInt,
        upper: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, evidence) = self.positive_order_big_applied(lower, upper)?;
        Ok(evidence)
    }

    /// Prove `Id Int (int_mul (2^exponent) factor) (int_double^exponent factor)` using checked
    /// `int_mul_one_left` and `int_double_mul_step` over applied `int_double`
    /// chains, with pointer-equal intermediate types and zero `IdEliminate` nodes.
    pub(in crate::bounded_denotation) fn double_pow_mul_eq_applied(
        &mut self,
        exponent: u64,
        factor: TermHandle,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, mul) = self.ensure_integer_mul_laws()?;
        let mut power_term = self.constant(core.int_one);
        let mut target_term = factor;
        let mut equation = self.app_const1(mul.int_mul_one_left, factor);
        if exponent == 0 {
            return Ok((power_term, target_term, equation));
        }
        let double_fn = self.constant(core.int_double);
        let step_fn = self.constant(mul.int_double_mul_step);
        for _ in 0..exponent {
            equation = self
                .arena
                .apply_arguments(step_fn, &[power_term, factor, target_term, equation]);
            power_term = self.app(double_fn, power_term);
            target_term = self.app(double_fn, target_term);
        }
        Ok((power_term, target_term, equation))
    }

    fn pow2_binary_literal_eq_applied(
        &mut self,
        exponent: u64,
    ) -> Result<(TermHandle, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        if let Some(&entry) = self.tables.pow2_literal_eqs.get(&exponent) {
            return Ok(entry);
        }
        let (core, order, _, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let double_fn = self.constant(core.int_double);
        let odd_fn = self.constant(core.int_odd);
        let result = if exponent == 0 {
            let nonneg = self.le_refl(zero)?;
            (zero, nonneg, one, self.refl(int, one))
        } else if exponent == 1 {
            let one_app = self.app(odd_fn, zero);
            let strict_lt = self.constant(order.int_zero_lt_one);
            let nonneg = self.app_const(order.int_lt_to_le, &[zero, one_app, strict_lt]);
            let two_app = self.app(double_fn, one);
            (one_app, nonneg, two_app, self.refl(int, two_app))
        } else {
            let half = exponent / 2;
            let (half_app, half_nonneg, pow_half_app, induction_eq) =
                self.pow2_binary_literal_eq_applied(half)?;
            let (_, pow_even_app, mul_eq) = self.double_pow_mul_eq_applied(half, pow_half_app)?;
            let (_, exponent_app, strict_lt) =
                self.positive_order_applied(0, u128::from(exponent))?;
            let nonneg = self.app_const(order.int_lt_to_le, &[zero, exponent_app, strict_lt]);
            let is_odd = (exponent & 1) != 0;
            let step_declaration = if is_odd {
                pow2.int_pow2_odd_step
            } else {
                pow2.int_pow2_double_step
            };
            let equation = self.app_const(
                step_declaration,
                &[
                    half_app,
                    pow_half_app,
                    pow_even_app,
                    half_nonneg,
                    induction_eq,
                    mul_eq,
                ],
            );
            let target_app = if is_odd {
                self.app(double_fn, pow_even_app)
            } else {
                pow_even_app
            };
            (exponent_app, nonneg, target_app, equation)
        };
        self.tables.pow2_literal_eqs_mut().insert(exponent, result);
        Ok(result)
    }

    /// For a nonnegative binary numeral `exponent`, return
    /// `(exponent_term, 0 <= exponent_term, Id Int (pow2 exponent_term) (2^exponent))`
    /// with zero arithmetic assumptions.
    pub(super) fn pow2_binary_literal_eq(
        &mut self,
        exponent: u64,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (_, nonneg, _, equation) = self.pow2_binary_literal_eq_applied(exponent)?;
        let exponent_term = self.math_literal(BigInt::from_u64(exponent))?;
        Ok((exponent_term, nonneg, equation))
    }

    fn positive_order_applied(
        &mut self,
        lower: u128,
        upper: u128,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        debug_assert!(lower < upper);
        if let Some(&entry) = self.tables.positive_orders.get(&(lower, upper)) {
            return Ok(entry);
        }
        let result = if lower == 0 {
            let zero = self.binary_term(false, 0)?;
            if let (Some(chains), Some(order)) = (
                self.tables.integer_theory.common_numerals(),
                self.tables.integer_theory.order(),
            ) {
                let bytes = upper.to_be_bytes();
                let first = (upper.leading_zeros() / 8) as usize;
                let top = u32::from(bytes[first]);
                let mut high = self.constant(chains.byte_start + top);
                let mut proof = self.constant(order.byte_pos_start + top - 1);
                for &byte in &bytes[first + 1..] {
                    proof = self.app_const2(
                        order.int_pos_append_byte_start + u32::from(byte),
                        high,
                        proof,
                    );
                    high = self.app_const1(chains.append_byte_start + u32::from(byte), high);
                }
                (zero, high, proof)
            } else {
                let bits = u128::BITS - upper.leading_zeros();
                let (high_app, evidence) = self.zero_less_than_positive_bits(
                    (0..bits).rev().map(|bit| upper & (1u128 << bit) != 0),
                )?;
                (zero, high_app, evidence)
            }
        } else if lower / 2 == upper / 2 {
            let double_fn = self.numeral_ctor_term(NumeralCtor::Double)?;
            let odd_fn = self.numeral_ctor_term(NumeralCtor::Odd)?;
            let half_term = self.applied_binary_u128(lower / 2)?;
            let evidence = self.law(CoreLaw::EvenBeforeOdd, &[half_term])?;
            (
                self.app(double_fn, half_term),
                self.app(odd_fn, half_term),
                evidence,
            )
        } else {
            let (low_half_term, high_half_term, half_order) =
                self.positive_order_applied(lower / 2, upper / 2)?;
            self.positive_order_step(
                low_half_term,
                high_half_term,
                half_order,
                lower & 1 != 0,
                upper & 1 != 0,
            )?
        };
        self.tables
            .positive_orders_mut()
            .insert((lower, upper), result);
        Ok(result)
    }

    pub(super) fn positive_order(
        &mut self,
        lower: u128,
        upper: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, evidence) = self.positive_order_applied(lower, upper)?;
        Ok(evidence)
    }

    fn literal_order_applied(
        &mut self,
        lower: IntegerValue,
        upper: IntegerValue,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let ((low_neg, low_mag), (high_neg, high_mag)) =
            (integer_parts(lower), integer_parts(upper));
        if !low_neg {
            return self.positive_order_applied(low_mag, high_mag);
        }
        let negate_fn = self.numeral_ctor_term(NumeralCtor::Negate)?;
        if high_neg || high_mag == 0 {
            let (pos_low, pos_high, order) = self.positive_order_applied(high_mag, low_mag)?;
            let order = self.law(CoreLaw::NegateOrder, &[pos_low, pos_high, order])?;
            let neg_low = self.app(negate_fn, pos_high);
            let neg_high = self.app(negate_fn, pos_low);
            if high_mag != 0 {
                return Ok((neg_low, neg_high, order));
            }
            let neg_zero = self.law(CoreLaw::NegateZero, &[])?;
            let proof = self.ord_subst(true, false, neg_high, pos_low, neg_low, neg_zero, order)?;
            return Ok((neg_low, pos_low, proof));
        }
        let low_signed = if low_mag == 1_u128 << 127 {
            i128::MIN
        } else {
            -(low_mag as i128)
        };
        let (low_term, zero_term, first) =
            self.literal_order_applied(IntegerValue::Signed(low_signed), IntegerValue::Signed(0))?;
        let (_, high_term, second) = self.positive_order_applied(0, high_mag)?;
        let proof = self.ord_trans(true, true, low_term, zero_term, high_term, first, second)?;
        Ok((low_term, high_term, proof))
    }

    pub(super) fn literal_order(
        &mut self,
        lower: IntegerValue,
        upper: IntegerValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, evidence) = self.literal_order_applied(lower, upper)?;
        Ok(evidence)
    }

    pub(super) fn integer_le_numeral(
        &mut self,
        lower: IntegerValue,
        upper: IntegerValue,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ((low_neg, low_mag), (high_neg, high_mag)) =
            (integer_parts(lower), integer_parts(upper));
        match cmp_integer_values(lower, upper) {
            std::cmp::Ordering::Greater => Ok(None),
            std::cmp::Ordering::Equal => {
                let low_term = self.binary_term(low_neg, low_mag)?;
                self.le_refl(low_term).map(Some)
            }
            std::cmp::Ordering::Less => {
                let (low_term, high_term) = (
                    self.binary_term(low_neg, low_mag)?,
                    self.binary_term(high_neg, high_mag)?,
                );
                let order_proof = self.literal_order(lower, upper)?;
                self.le_of_lt(low_term, high_term, order_proof).map(Some)
            }
        }
    }

    pub(super) fn discreteness_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (Proposition::LessOrEqual(prem_left, prem_right), Proposition::LessThan(sl, sr)) =
            (prem, goal)
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness has integer order endpoints",
            ));
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessOrEqual {
                left: rel_left,
                right: rel_right,
            }),
            Some(IntegerRelation::LessThan {
                left: goal_left,
                right: goal_right,
            }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness denotes in Int",
            ));
        };
        if prem_right == sr {
            let adj = self.literal_adjacent(goal_left, rel_left)?;
            self.ord_trans(true, false, goal_left, rel_left, rel_right, adj, ev)
        } else {
            debug_assert_eq!(prem_left, sl);
            let adj = self.literal_adjacent(rel_right, goal_right)?;
            self.ord_trans(false, true, rel_left, rel_right, goal_right, ev, adj)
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
                Some(IntegerRelation::LessThan {
                    left: rel_left,
                    right: rel_right,
                }),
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
            let derived = self.arena.apply_arguments(law, &[rel_left, rel_right, ev]);
            let one = self.binary_term(false, 1)?;
            let add_a_one = self.binary_terms(BinaryOp::Add, rel_left, one)?;
            if self.arena.structurally_equal(add_a_one, sum_t)
                && self.arena.structurally_equal(rel_right, b_goal)
            {
                return Ok(derived);
            }
            let (Some(a_val), Some(sum_val)) = (
                self.closed_math_value(rel_left),
                self.closed_math_value(sum_t),
            ) else {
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
                    rel_left,
                    one,
                    sum_t,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "open discreteness literal sum mismatch",
                ))?;
            return self.ord_subst(false, true, add_a_one, sum_t, rel_right, eq, derived);
        }
        let (Proposition::LessThan(prem_left, prem_right), Proposition::LessOrEqual(bl, br)) =
            (prem, goal)
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness requires strict premise and nonstrict conclusion",
            ));
        };
        let (pt, gt) = (self.denote(prem)?, self.denote(goal)?);
        let (
            Some(IntegerRelation::LessThan {
                left: rel_left,
                right: rel_right,
            }),
            Some(IntegerRelation::LessOrEqual { .. }),
        ) = (self.integer_relation(pt), self.integer_relation(gt))
        else {
            return Err(BoundedDenotationError::Unsupported(
                "checked discreteness denotes in Int",
            ));
        };
        let zero = self.integer_numeral(0)?;
        if prem_right == br {
            // `k < x`: `k + 1 <= x` directly via checked `int_lt_to_add_one_le`.
            let (Some((_, endpoint_value)), Some((_, next))) =
                (prem_left.integer_big(), bl.integer_big())
            else {
                return Err(BoundedDenotationError::Unsupported(
                    "inward discreteness requires literal endpoint",
                ));
            };
            let nt = self.fixed_scalar_term(bl)?;
            let one = self.integer_numeral(1)?;
            if self.tables.integer_theory.core().is_some() {
                let (_, order) = self.ensure_integer_order_laws()?;
                let law = self.constant(order.int_lt_to_add_one_le);
                let derived = self.arena.apply_arguments(law, &[rel_left, rel_right, ev]);
                let eq = self
                    .numeral_binary_equation_big(
                        BinaryOp::Add,
                        endpoint_value,
                        BigInt::from_u64(1),
                        next,
                        rel_left,
                        one,
                        nt,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "inward discreteness requires adjacent endpoints",
                    ))?;
                let sum = self.binary_terms(BinaryOp::Add, rel_left, one)?;
                return self.ord_subst(false, true, sum, nt, rel_right, eq, derived);
            }
            let eq = self
                .numeral_binary_equation_big(
                    BinaryOp::Add,
                    BigInt::from_u64(1),
                    endpoint_value,
                    next,
                    one,
                    rel_left,
                    nt,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "inward discreteness requires adjacent endpoints",
                ))?;
            let (difference, same) = (
                self.binary_terms(BinaryOp::Sub, rel_right, rel_left)?,
                self.binary_terms(BinaryOp::Sub, rel_right, rel_right)?,
            );
            let order = self.law(CoreLaw::SubAntitone, &[rel_right, rel_left, rel_right, ev])?;
            let to_zero = self.law(CoreLaw::SubSelfZero, &[rel_right])?;
            let positive = self.ord_subst(true, true, same, zero, difference, to_zero, order)?;
            let unit = self.unit_from_zero(difference, positive, false)?.ok_or(
                BoundedDenotationError::Unsupported(
                    "inward discreteness requires closed case-split subject",
                ),
            )?;
            let moved = self.law(CoreLaw::AddMonotone, &[one, difference, rel_left, unit])?;
            let (back, sum) = (
                self.binary_terms(BinaryOp::Add, difference, rel_left)?,
                self.binary_terms(BinaryOp::Add, one, rel_left)?,
            );
            let cancel = self.law(CoreLaw::AddCancelSub, &[rel_right, rel_left])?;
            let bound = self.ord_subst(false, false, back, rel_right, sum, cancel, moved)?;
            return self.ord_subst(false, true, sum, nt, rel_right, eq, bound);
        }
        if prem_left != bl {
            return Err(BoundedDenotationError::Unsupported(
                "inward discreteness endpoint mismatch",
            ));
        }
        // `x < k`: `x + 1 <= k`, so `x <= k - 1`.
        let (Some((_, endpoint_value)), Some((_, previous))) =
            (prem_right.integer_big(), br.integer_big())
        else {
            return Err(BoundedDenotationError::Unsupported(
                "inward discreteness requires literal endpoint",
            ));
        };
        let prev_t = self.fixed_scalar_term(br)?;
        if self.tables.integer_theory.core().is_some() {
            let one = self.integer_numeral(1)?;
            let (_, order) = self.ensure_integer_order_laws()?;
            let law = self.constant(order.int_lt_to_add_one_le);
            let derived = self.arena.apply_arguments(law, &[rel_left, rel_right, ev]);
            let sub_ord = self.law(
                CoreLaw::SubCancelAddLeft,
                &[rel_left, rel_right, one, derived],
            )?;
            let eq = self
                .numeral_binary_equation_big(
                    BinaryOp::Sub,
                    endpoint_value,
                    BigInt::from_u64(1),
                    previous,
                    rel_right,
                    one,
                    prev_t,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "inward discreteness requires adjacent endpoints",
                ))?;
            let diff = self.binary_terms(BinaryOp::Sub, rel_right, one)?;
            return self.ord_subst(false, false, diff, prev_t, rel_left, eq, sub_ord);
        }
        let minus_one = self.integer_numeral(-1)?;
        let eq = self
            .numeral_binary_equation_big(
                BinaryOp::Add,
                BigInt::from_i128(-1),
                endpoint_value,
                previous,
                minus_one,
                rel_right,
                prev_t,
            )?
            .ok_or(BoundedDenotationError::Unsupported(
                "inward discreteness requires adjacent endpoints",
            ))?;
        let (difference, same) = (
            self.binary_terms(BinaryOp::Sub, rel_left, rel_right)?,
            self.binary_terms(BinaryOp::Sub, rel_left, rel_left)?,
        );
        let order = self.law(CoreLaw::SubAntitone, &[rel_left, rel_left, rel_right, ev])?;
        let to_zero = self.law(CoreLaw::SubSelfZero, &[rel_left])?;
        let negative = self.ord_subst(true, false, same, zero, difference, to_zero, order)?;
        let unit = self.unit_from_zero(difference, negative, true)?.ok_or(
            BoundedDenotationError::Unsupported(
                "inward discreteness requires closed case-split subject",
            ),
        )?;
        let moved = self.law(
            CoreLaw::AddMonotone,
            &[difference, minus_one, rel_right, unit],
        )?;
        let (back, sum) = (
            self.binary_terms(BinaryOp::Add, difference, rel_right)?,
            self.binary_terms(BinaryOp::Add, minus_one, rel_right)?,
        );
        let cancel = self.law(CoreLaw::AddCancelSub, &[rel_left, rel_right])?;
        let bound = self.ord_subst(false, true, back, rel_left, sum, cancel, moved)?;
        self.ord_subst(false, false, sum, prev_t, rel_left, eq, bound)
    }

    /// From `d < 0` (`negative`) prove `d <= -1`, or from `0 < d` prove
    /// `1 <= d`, by `DivisorCaseSplit` on `d`. The two cases on the wrong
    /// side of zero, and zero itself, contradict the strict premise.
    pub(super) fn unit_from_zero(
        &mut self,
        difference: TermHandle,
        strict: TermHandle,
        negative: bool,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        // The case types are read again under the branch binders, so `d`
        // must have no bound variable a binder would capture.
        let lifted = shift(&mut self.arena, difference, 0, 1);
        if !self.arena.structurally_equal(lifted, difference) {
            return Ok(None);
        }
        let int = self.integer_constant()?;
        let (zero_term, one, m1, m2) = (
            self.integer_numeral(0)?,
            self.integer_numeral(1)?,
            self.integer_numeral(-1)?,
            self.integer_numeral(-2)?,
        );
        let goal = if negative {
            self.order_term(false, difference, m1)?
        } else {
            self.order_term(false, one, difference)?
        };
        let (cm2, cm1, c0, c1) = (
            self.order_term(false, difference, m2)?,
            self.id(int, difference, m1),
            self.id(int, difference, zero_term),
            self.order_term(false, one, difference)?,
        );
        // Each branch binds its case's hypothesis as variable 0.
        let (hyp, held) = (self.var(0), shift(&mut self.arena, strict, 0, 1));
        // `held` is `d < 0` or `0 < d`; `at` replaces `d` by a literal in it.
        let at = |denotation: &mut Self,
                  value: TermHandle|
         -> Result<TermHandle, BoundedDenotationError> {
            if negative {
                denotation.ord_subst(true, true, difference, value, zero_term, hyp, held)
            } else {
                denotation.ord_subst(true, false, difference, value, zero_term, hyp, held)
            }
        };
        let m2_body = if negative {
            let Some(m2_m1) =
                self.integer_le_numeral(IntegerValue::Signed(-2), IntegerValue::Signed(-1))?
            else {
                return Ok(None);
            };
            self.ord_trans(false, false, difference, m2, m1, hyp, m2_m1)?
        } else {
            // `0 < d <= -2 < 0`.
            let m2_z = self.literal_order(IntegerValue::Signed(-2), IntegerValue::Signed(0))?;
            let below = self.ord_trans(true, false, zero_term, difference, m2, held, hyp)?;
            let loop_ = self.ord_trans(true, true, zero_term, m2, zero_term, below, m2_z)?;
            let absurd = self.irreflexive(zero_term, loop_)?;
            self.empty_eliminate(goal, absurd)
        };
        let m1_body = if negative {
            self.le_of_eq(difference, m1, hyp)?
        } else {
            // `0 < -1 < 0`.
            let m1_z = self.literal_order(IntegerValue::Signed(-1), IntegerValue::Signed(0))?;
            let below = at(self, m1)?;
            let loop_ = self.ord_trans(true, true, zero_term, m1, zero_term, below, m1_z)?;
            let absurd = self.irreflexive(zero_term, loop_)?;
            self.empty_eliminate(goal, absurd)
        };
        let z_body = {
            let loop_ = at(self, zero_term)?;
            let absurd = self.irreflexive(zero_term, loop_)?;
            self.empty_eliminate(goal, absurd)
        };
        let one_body = if negative {
            // `1 <= d < 0 < 1`.
            let z_one = self.literal_order(IntegerValue::Unsigned(0), IntegerValue::Unsigned(1))?;
            let below = self.ord_trans(false, true, one, difference, zero_term, hyp, held)?;
            let loop_ = self.ord_trans(true, true, one, zero_term, one, below, z_one)?;
            let absurd = self.irreflexive(one, loop_)?;
            self.empty_eliminate(goal, absurd)
        } else {
            hyp
        };
        let (m2b, m1b, zb, ob) = (
            self.lam(cm2, m2_body),
            self.lam(cm1, m1_body),
            self.lam(c0, z_body),
            self.lam(c1, one_body),
        );
        let split = self.law(CoreLaw::DivisorCaseSplit, &[difference])?;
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
        operation: BinaryOp,
        l: IntegerValue,
        r: IntegerValue,
        res: IntegerValue,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        self.numeral_binary_equation_big(
            operation,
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
            |denotation| denotation.tables.numeral_equations_mut(),
            (operation, left_value, right_value, result_value),
            |denotation| {
                let (integer_carrier, application) = (
                    denotation.integer_constant()?,
                    denotation.binary_terms(operation, left_term, right_term)?,
                );
                Ok(denotation.id(integer_carrier, application, result_term))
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
        let position = self.interned_keyed(
            |denotation| denotation.tables.numeral_quotients_mut(),
            (ity, divd, divr, quot),
            |denotation| {
                let (int, app) = (
                    denotation.integer_constant()?,
                    denotation.int_quot_terms(dt, rt)?,
                );
                Ok(denotation.id(int, app, qt))
            },
        )?;
        Ok(Some(self.constant(position)))
    }
}
