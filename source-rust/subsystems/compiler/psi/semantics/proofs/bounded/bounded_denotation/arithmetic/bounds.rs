// Entry point for arithmetic bound proofs in the checked mathematical kernel:
// direct binary (`+`, `-`), saturating, non-wrapping additive, and exact
// definition bounds, together with closed clamp and wrap numeral helpers.
//
// `BINARY_BOUND_SPECS` parameterizes exact addition (monotone in both operands)
// and exact subtraction (antitone in the right operand) over one shared
// `binary_bound_chain` / `binary_bound_order` pipeline. Closed clamp and wrap
// equalities (`clamp_nonneg_numeral_eq`, `clamp_range_numeral_eq`,
// `wrap_range_numeral_eq`) evaluate endpoints via `BigInt` binary lemmas and
// bound-variable definitions so kernel WHNF never unfolds unary `Nat` recursion
// or closed `int_rem` on wide numerals.
//
// Scope boundary: this file owns direct binary/saturating/wrapping bounds and
// shared clamp/wrap helpers. Multi-step chains live in `bounds/chain.rs` and
// `bounds/chain_parse.rs`, correlated remainder/add/mul bounds in
// `bounds/correlated_rem.rs`, shifts/mul/quot in `bounds/shift_mul_quot.rs`, and
// cast/order translation in `bounds/order_cast.rs`.

use super::*;

// ============================================================================
// Parameterized arithmetic bounds, casts, order translation & forbidden roots
// ============================================================================

pub(super) struct BinaryBoundSpec {
    pub(super) op: BinaryOp,
    pub(super) target: TermMatcher,
    pub(super) is_target_math: fn(&IntegerMathTerm) -> bool,
    pub(super) right_antitone: bool, // True for subtraction, where a lower bound needs the right operand's upper bound.
    pub(super) monotone_law: CoreLaw,
}

pub(super) const BINARY_BOUND_SPECS: [BinaryBoundSpec; 2] = [
    BinaryBoundSpec {
        op: BinaryOp::Add,
        target: exact_integer_add,
        is_target_math: is_math_add,
        right_antitone: false,
        monotone_law: CoreLaw::AddMonotoneBoth,
    },
    BinaryBoundSpec {
        op: BinaryOp::Sub,
        target: exact_integer_subtract,
        is_target_math: is_math_subtract,
        right_antitone: true,
        monotone_law: CoreLaw::SubMonotoneAntitone,
    },
];

pub(super) struct BinaryBoundChain {
    pub(super) left_ep: ScalarTerm,
    pub(super) right_ep: ScalarTerm,
    pub(super) left_ep_t: TermHandle,
    pub(super) right_ep_t: TermHandle,
    pub(super) left_t: TermHandle,
    pub(super) right_t: TermHandle,
    pub(super) bound_op: TermHandle,
    pub(super) operand_op: TermHandle,
    pub(super) left_ord: TermHandle,
    pub(super) right_ord: TermHandle,
}

/// Count consecutive low `1` bits in the magnitude of a nonnegative `BigInt`.
fn big_trailing_ones(value: &BigInt) -> usize {
    let mut count = 0usize;
    for &word in value.magnitude_words() {
        let ones = word.trailing_ones() as usize;
        count += ones;
        if ones < u64::BITS as usize {
            break;
        }
    }
    count
}

/// Count nonzero digits in the Non-Adjacent Form (NAF) of `n`'s magnitude.
/// This estimates the addition count of `rem_eval_mul_applied_big_inner` when
/// runs of consecutive `1` bits are collapsed via `(n + 1) * b = r + b`.
fn big_naf_weight(integer: &BigInt) -> usize {
    let words = integer.magnitude_words();
    if words.is_empty() {
        return 0;
    }
    let total_bits = integer.bit_length();
    let bit_at = |bit_index: usize| -> u8 {
        let word_index = bit_index / 64;
        if word_index >= words.len() {
            0
        } else {
            ((words[word_index] >> (bit_index % 64)) & 1) as u8
        }
    };
    let mut weight = 0usize;
    let mut carry = 0u8;
    let mut bit_index = 0usize;
    while bit_index < total_bits || carry != 0 {
        let bit_with_carry = bit_at(bit_index) + carry;
        if bit_with_carry == 0 || bit_with_carry == 2 {
            carry = bit_with_carry >> 1;
        } else {
            weight += 1;
            carry = bit_at(bit_index + 1);
        }
        bit_index += 1;
    }
    weight
}

impl Denotation {
    pub(super) fn bound_endpoint(
        &mut self,
        op: &ScalarTerm,
        prop: &Proposition,
        ev: TermHandle,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<(ScalarTerm, TermHandle)>, BoundedDenotationError> {
        if op.integer_big().is_some() {
            if prop != &Proposition::Truth {
                return Ok(None);
            }
            let operand_term = self.fixed_scalar_term(op)?;
            return Ok(Some((op.clone(), self.le_refl(operand_term)?)));
        }
        if *prop == Proposition::Truth && op.scalar_type() == ScalarType::Integer(*ity) {
            return self.carrier_bound(op, lower, ity).map(Some);
        }
        if let Proposition::Equal(left_term, right_term) = prop {
            let literal = if left_term == op {
                right_term
            } else if right_term == op {
                left_term
            } else {
                return Ok(None);
            };
            if !matches!(literal.integer_big(), Some((literal_ty, _)) if literal_ty == *ity) {
                return Ok(None);
            }
            let (operand_term, literal_term) = (
                self.fixed_scalar_term(op)?,
                self.fixed_scalar_term(literal)?,
            );
            let (from_term, to_term) = if lower {
                (literal_term, operand_term)
            } else {
                (operand_term, literal_term)
            };
            let Some(eq_proof) = self.directed_prop_eq(prop, ev, from_term, to_term)? else {
                return Ok(None);
            };
            return self
                .le_of_eq(from_term, to_term, eq_proof)
                .map(|order_proof| Some((literal.clone(), order_proof)));
        }
        if let Proposition::LessOrEqual(left_term, right_term) = prop
            && left_term != right_term
        {
            let bound_term = if right_term == op && lower {
                left_term
            } else if left_term == op && !lower {
                right_term
            } else {
                return Ok(None);
            };
            if !matches!(bound_term.integer_big(), Some((bound_ty, _)) if bound_ty == *ity) {
                return Ok(None);
            }
            return Ok(Some((bound_term.clone(), ev)));
        }
        Ok(None)
    }

    fn target_literal_le_goal(
        &mut self,
        goal: &Proposition,
        target: &ScalarTerm,
        integer_type: IntegerType,
    ) -> Result<Option<(bool, BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Proposition::LessOrEqual(lhs, rhs) = goal else {
            return Ok(None);
        };
        let (lower, literal, target_side) = if rhs == target {
            (true, lhs, rhs)
        } else if lhs == target {
            (false, rhs, lhs)
        } else {
            return Ok(None);
        };
        let Some((actual_type, literal_value)) = literal.integer_big() else {
            return Ok(None);
        };
        if actual_type != integer_type {
            return Ok(None);
        }
        Ok(Some((
            lower,
            literal_value,
            self.fixed_scalar_term(literal)?,
            self.fixed_scalar_term(target_side)?,
        )))
    }

    pub(super) fn binary_bound_chain(
        &mut self,
        spec: &BinaryBoundSpec,
        left_input: (&ScalarTerm, &Proposition, TermHandle),
        right_input: (&ScalarTerm, &Proposition, TermHandle),
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<BinaryBoundChain>, BoundedDenotationError> {
        let right_lower = if spec.right_antitone { !lower } else { lower };
        let (Some((left_ep, left_ord)), Some((right_ep, right_ord))) = (
            self.bound_endpoint(left_input.0, left_input.1, left_input.2, lower, ity)?,
            self.bound_endpoint(
                right_input.0,
                right_input.1,
                right_input.2,
                right_lower,
                ity,
            )?,
        ) else {
            return Ok(None);
        };
        let (left_ep_t, right_ep_t, left_t, right_t) = (
            self.fixed_scalar_term(&left_ep)?,
            self.fixed_scalar_term(&right_ep)?,
            self.fixed_scalar_term(left_input.0)?,
            self.fixed_scalar_term(right_input.0)?,
        );
        let (bound_op, operand_op) = (
            self.binary_terms(spec.op, left_ep_t, right_ep_t)?,
            self.binary_terms(spec.op, left_t, right_t)?,
        );
        Ok(Some(BinaryBoundChain {
            left_ep,
            right_ep,
            left_ep_t,
            right_ep_t,
            left_t,
            right_t,
            bound_op,
            operand_op,
            left_ord,
            right_ord,
        }))
    }

    pub(super) fn binary_bound_order(
        &mut self,
        spec: &BinaryBoundSpec,
        lower: bool,
        chain: &BinaryBoundChain,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let arguments = if lower {
            [
                chain.left_ep_t,
                chain.left_t,
                chain.right_ep_t,
                chain.right_t,
                chain.left_ord,
                chain.right_ord,
            ]
        } else {
            [
                chain.left_t,
                chain.left_ep_t,
                chain.right_t,
                chain.right_ep_t,
                chain.left_ord,
                chain.right_ord,
            ]
        };
        self.law(spec.monotone_law, &arguments)
    }

    pub(super) fn direct_binary_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        premise: &Proposition,
        evidence: TermHandle,
        witness: &IntegerAffineWitness,
        conclusion: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(parts) = premise else {
            return Ok(None);
        };
        let [left_bound, right_bound] = parts.as_slice() else {
            return Ok(None);
        };
        let Some((integer_type, left_term, right_term)) = (spec.target)(&witness.target) else {
            return Ok(None);
        };
        if !integer_type.is_computational()
            || witness.root != *left_term
            || !witness.definition_axioms.is_empty()
            || !witness.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let Some((lower, bound_math, result_term)) =
            math_less_or_equal_sides(conclusion, spec.is_target_math)
        else {
            return Ok(None);
        };
        let Some(bound_value) = eval_closed_math(bound_math)? else {
            return Ok(None);
        };
        let (left_ev, right_ev) = (self.fst(evidence), self.snd(evidence));
        let Some(chain) = self.binary_bound_chain(
            spec,
            (left_term, left_bound, left_ev),
            (right_term, right_bound, right_ev),
            lower,
            integer_type,
        )?
        else {
            return Ok(None);
        };
        let result_handle = self.math_term(result_term)?;
        if !self
            .arena
            .structurally_equal(result_handle, chain.operand_op)
        {
            return Ok(None);
        }
        let order_proof = self.binary_bound_order(spec, lower, &chain)?;
        let (Some((_, left_val)), Some((_, right_val))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let bound_handle = self.math_term(bound_math)?;
        let Some(eq_proof) = self.numeral_binary_equation_big(
            spec.op,
            left_val,
            right_val,
            bound_value,
            chain.left_ep_t,
            chain.right_ep_t,
            bound_handle,
        )?
        else {
            return Ok(None);
        };
        self.ord_subst(
            false,
            lower,
            chain.bound_op,
            bound_handle,
            chain.operand_op,
            eq_proof,
            order_proof,
        )
        .map(Some)
    }

    /// Prove `Id Int (int_clamp_nonneg x_t) clamped_t` for an arbitrary `BigInt` numeral
    /// without unfolding unary `Nat` recursion.
    pub(super) fn clamp_nonneg_numeral_eq(
        &mut self,
        value: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let value_term = self.math_literal(value.clone())?;
        let zero = BigInt::zero();
        if !value.is_negative() {
            let Some(bound_proof) = self.big_le_numeral(&zero, value)? else {
                return Ok(None);
            };
            let eq = self.app_const(clamp.int_clamp_nonneg_of_nonneg, &[value_term, bound_proof]);
            Ok(Some((value.clone(), value_term, eq)))
        } else {
            let zero_term = self.binary_term(false, 0)?;
            let Some(bound_proof) = self.big_le_numeral(value, &zero)? else {
                return Ok(None);
            };
            let eq = self.app_const(
                clamp.int_clamp_nonneg_of_le_zero,
                &[value_term, bound_proof],
            );
            Ok(Some((zero, zero_term, eq)))
        }
    }

    /// Prove `Id Int (int_clamp_range lo_t hi_t x_t) clamped_t` for arbitrary `BigInt` numerals.
    pub(super) fn clamp_range_numeral_eq(
        &mut self,
        lower_bound: &BigInt,
        upper_bound: &BigInt,
        value: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (core, _, clamp) = self.integer_clamp_laws()?;
        let lower_term = self.math_literal(lower_bound.clone())?;
        let upper_term = self.math_literal(upper_bound.clone())?;
        let value_term = self.math_literal(value.clone())?;
        if value >= lower_bound && value <= upper_bound {
            let Some(lower_le_value) = self.big_le_numeral(lower_bound, value)? else {
                return Ok(None);
            };
            let Some(value_le_upper) = self.big_le_numeral(value, upper_bound)? else {
                return Ok(None);
            };
            let eq = self.app_const(
                clamp.int_clamp_range_id,
                &[
                    lower_term,
                    upper_term,
                    value_term,
                    lower_le_value,
                    value_le_upper,
                ],
            );
            return Ok(Some((value.clone(), value_term, eq)));
        }
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);
        let clamp_fn = self.constant(clamp.int_clamp_nonneg);

        // Step 1: value - lower_bound == diff_low
        let diff_low = value.sub(lower_bound);
        let diff_low_t = self.math_literal(diff_low.clone())?;
        let value_sub_low = self.binary_terms(BinaryOp::Sub, value_term, lower_term)?;
        let eq1 = self.rem_eval_sub_big(value, lower_bound)?;

        // Step 2: int_clamp_nonneg (value - lower_bound) == clamped_low
        let Some((clamped_low, clamped_low_t, eq2_raw)) =
            self.clamp_nonneg_numeral_eq(&diff_low)?
        else {
            return Ok(None);
        };
        let clamp_val_sub_low = self.app(clamp_fn, value_sub_low);
        let clamp_diff_low = self.app(clamp_fn, diff_low_t);
        let eq2_congr = self.source_congruence(clamp_fn, value_sub_low, diff_low_t, eq1)?;
        let eq2 = self.transitivity(
            int,
            clamp_val_sub_low,
            clamp_diff_low,
            clamped_low_t,
            eq2_congr,
            eq2_raw,
        );

        // Step 3: lower_bound + int_clamp_nonneg (value - lower_bound) == lowered_val
        let lowered_val = lower_bound.add(&clamped_low);
        let lowered_val_t = self.math_literal(lowered_val.clone())?;
        let add_low_fn = self.app(add_fn, lower_term);
        let lowered_expr = self.app(add_low_fn, clamp_val_sub_low);
        let lowered_mid = self.app(add_low_fn, clamped_low_t);
        let eq3_congr =
            self.source_congruence(add_low_fn, clamp_val_sub_low, clamped_low_t, eq2)?;
        let eq3_raw = self.rem_eval_add_big(lower_bound, &clamped_low)?;
        let eq3 = self.transitivity(
            int,
            lowered_expr,
            lowered_mid,
            lowered_val_t,
            eq3_congr,
            eq3_raw,
        );

        // Step 4: upper_bound - lowered_expr == diff_high
        let diff_high = upper_bound.sub(&lowered_val);
        let diff_high_t = self.math_literal(diff_high.clone())?;
        let sub_high_fn = self.app(sub_fn, upper_term);
        let sub_high_expr = self.app(sub_high_fn, lowered_expr);
        let sub_high_mid = self.app(sub_high_fn, lowered_val_t);
        let eq4_congr = self.source_congruence(sub_high_fn, lowered_expr, lowered_val_t, eq3)?;
        let eq4_raw = self.rem_eval_sub_big(upper_bound, &lowered_val)?;
        let eq4 = self.transitivity(
            int,
            sub_high_expr,
            sub_high_mid,
            diff_high_t,
            eq4_congr,
            eq4_raw,
        );

        // Step 5: int_clamp_nonneg (upper_bound - ...) == clamped_high
        let Some((clamped_high, clamped_high_t, eq5_raw)) =
            self.clamp_nonneg_numeral_eq(&diff_high)?
        else {
            return Ok(None);
        };
        let clamp_high_expr = self.app(clamp_fn, sub_high_expr);
        let clamp_diff_high = self.app(clamp_fn, diff_high_t);
        let eq5_congr = self.source_congruence(clamp_fn, sub_high_expr, diff_high_t, eq4)?;
        let eq5 = self.transitivity(
            int,
            clamp_high_expr,
            clamp_diff_high,
            clamped_high_t,
            eq5_congr,
            eq5_raw,
        );

        // Step 6: upper_bound - int_clamp_nonneg (...) == clamped_value, bridged from
        // int_clamp_range via int_clamp_range_def_eq so conversion never unfolds closed numerals.
        let clamped_value = upper_bound.sub(&clamped_high);
        let clamped_term = self.math_literal(clamped_value.clone())?;
        let expanded_clamp_term = self.app(sub_high_fn, clamp_high_expr);
        let sub_high_clamped = self.app(sub_high_fn, clamped_high_t);
        let eq6_congr =
            self.source_congruence(sub_high_fn, clamp_high_expr, clamped_high_t, eq5)?;
        let eq6_raw = self.rem_eval_sub_big(upper_bound, &clamped_high)?;
        let eq6 = self.transitivity(
            int,
            expanded_clamp_term,
            sub_high_clamped,
            clamped_term,
            eq6_congr,
            eq6_raw,
        );
        let clamped_x = self.clamp_range_term(lower_term, upper_term, value_term)?;
        let clamp_expansion_evidence = self.app_const(
            clamp.int_clamp_range_def_eq,
            &[lower_term, upper_term, value_term],
        );
        let clamp_result_evidence = self.transitivity(
            int,
            clamped_x,
            expanded_clamp_term,
            clamped_term,
            clamp_expansion_evidence,
            eq6,
        );
        Ok(Some((clamped_value, clamped_term, clamp_result_evidence)))
    }

    /// Derive `L <= sat_op(a, b)` or `sat_op(a, b) <= U` for `BoundRoute::DirectAdd` /
    /// `BoundRoute::DirectSubtract` on `SaturatingIntegerAdd` and `SaturatingIntegerSubtract`.
    pub(super) fn direct_saturating_binary_bound_evidence(
        &mut self,
        premise: &Proposition,
        evidence: TermHandle,
        witness: &IntegerAffineWitness,
        conclusion: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(parts) = premise else {
            return Ok(None);
        };
        let [left_bound, right_bound] = parts.as_slice() else {
            return Ok(None);
        };
        let (spec, integer_type, left_term, right_term, is_unsigned_sub) =
            if let ScalarTerm::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } = &witness.target
            {
                (
                    &BINARY_BOUND_SPECS[0],
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    false,
                )
            } else if let ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } = &witness.target
            {
                (
                    &BINARY_BOUND_SPECS[1],
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    scalar_type.sign() == IntegerSign::Unsigned,
                )
            } else {
                return Ok(None);
            };
        if !integer_type.is_computational()
            || integer_type.bits().is_none()
            || witness.root != *left_term
            || !witness.definition_axioms.is_empty()
            || !witness.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let Some((lower, goal_val, goal_term, _)) =
            self.target_literal_le_goal(conclusion, &witness.target, integer_type)?
        else {
            return Ok(None);
        };
        let (left_ev, right_ev) = (self.fst(evidence), self.snd(evidence));
        let Some(chain) = self.binary_bound_chain(
            spec,
            (left_term, left_bound, left_ev),
            (right_term, right_bound, right_ev),
            lower,
            &integer_type,
        )?
        else {
            return Ok(None);
        };
        let (Some((_, left_val)), Some((_, right_val))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let raw_val = match spec.op {
            BinaryOp::Add => left_val.add(&right_val),
            BinaryOp::Sub => left_val.sub(&right_val),
            BinaryOp::Mul => return Ok(None),
        };
        // Pre-check that the clamped numeral matches `goal_val` before building
        // arithmetic/clamp proof terms.
        let sat_range = if is_unsigned_sub {
            let expected = if raw_val.is_negative() {
                BigInt::zero()
            } else {
                raw_val.clone()
            };
            if expected != goal_val {
                return Ok(None);
            }
            None
        } else {
            let (Some(min_bound), Some(max_bound)) =
                (integer_type.minimum_big(), integer_type.maximum_big())
            else {
                return Ok(None);
            };
            let expected = if raw_val < min_bound {
                &min_bound
            } else if raw_val > max_bound {
                &max_bound
            } else {
                &raw_val
            };
            if expected != &goal_val {
                return Ok(None);
            }
            Some((min_bound, max_bound))
        };
        let order_proof = self.binary_bound_order(spec, lower, &chain)?;
        let eq_raw = match spec.op {
            BinaryOp::Add => self.rem_eval_add_big(&left_val, &right_val)?,
            BinaryOp::Sub => self.rem_eval_sub_big(&left_val, &right_val)?,
            BinaryOp::Mul => unreachable!(),
        };
        let raw_t = self.math_literal(raw_val.clone())?;
        let ord_raw = self.ord_subst(
            false,
            lower,
            chain.bound_op,
            raw_t,
            chain.operand_op,
            eq_raw,
            order_proof,
        )?;
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let (mono_left, mono_right) = if lower {
            (raw_t, chain.operand_op)
        } else {
            (chain.operand_op, raw_t)
        };
        let (clamped_raw, clamped_op, mono_ev, (clamped_val, clamped_t, eq_clamp)) =
            if let Some((min_bound, max_bound)) = sat_range {
                let lo_t = self.math_literal(min_bound.clone())?;
                let hi_t = self.math_literal(max_bound.clone())?;
                let clamped_raw = self.clamp_range_term(lo_t, hi_t, raw_t)?;
                let clamped_op = self.clamp_range_term(lo_t, hi_t, chain.operand_op)?;
                let mono_ev = self.app_const(
                    clamp.int_clamp_range_mono,
                    &[lo_t, hi_t, mono_left, mono_right, ord_raw],
                );
                let Some(clamped) =
                    self.clamp_range_numeral_eq(&min_bound, &max_bound, &raw_val)?
                else {
                    return Ok(None);
                };
                (clamped_raw, clamped_op, mono_ev, clamped)
            } else {
                let clamped_raw = self.clamp_nonneg_term(raw_t)?;
                let clamped_op = self.clamp_nonneg_term(chain.operand_op)?;
                let mono_ev = self.app_const(
                    clamp.int_clamp_nonneg_mono,
                    &[mono_left, mono_right, ord_raw],
                );
                let Some(clamped) = self.clamp_nonneg_numeral_eq(&raw_val)? else {
                    return Ok(None);
                };
                (clamped_raw, clamped_op, mono_ev, clamped)
            };
        if clamped_val != goal_val || !self.arena.structurally_equal(clamped_t, goal_term) {
            return Ok(None);
        }
        self.ord_subst(
            false,
            lower,
            clamped_raw,
            goal_term,
            clamped_op,
            eq_clamp,
            mono_ev,
        )
        .map(Some)
    }

    /// Prove `Id Int (int_wrap_range lo modulus raw) raw` when `min_le_raw : min_t <= raw`
    /// and `raw_le_max : raw <= max_t` keep `raw` strictly within `[lo, lo + modulus)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn wrap_range_identity(
        &mut self,
        integer_type: IntegerType,
        raw: TermHandle,
        minimum_value: &BigInt,
        min_t: TermHandle,
        min_le_raw: TermHandle,
        maximum_value: &BigInt,
        max_t: TermHandle,
        raw_le_max: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) =
            (integer_type.minimum_big(), integer_type.maximum_big())
        else {
            return Ok(None);
        };
        if minimum_value < &min_bound || maximum_value > &max_bound {
            return Ok(None);
        }
        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
        let hi_plus_1 = min_bound.add(&modulus);
        let lo_t = self.math_literal(min_bound.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let hi1_t = self.math_literal(hi_plus_1.clone())?;
        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let (core, order, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);

        let Some(lo_le_min) = self.big_le_numeral(&min_bound, minimum_value)? else {
            return Ok(None);
        };
        let lo_le_raw = self.ord_trans(false, false, lo_t, min_t, raw, lo_le_min, min_le_raw)?;

        let Some(max_lt_hi1) = self.big_lt_numeral(maximum_value, &hi_plus_1)? else {
            return Ok(None);
        };
        let lom_eq = self.rem_eval_add_big(&min_bound, &modulus)?;
        let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
        let max_lt_lom = self.ord_subst(true, false, hi1_t, lom_t, max_t, sym_lom, max_lt_hi1)?;
        let raw_lt_lom = self.app_const(
            order.int_le_lt_trans,
            &[raw, max_t, lom_t, raw_le_max, max_lt_lom],
        );

        let wrapped = self.wrap_range_term(lo_t, mod_t, raw)?;
        let wrap_eq = self.app_const(
            wrap_laws.int_wrap_range_id,
            &[lo_t, mod_t, raw, lo_le_raw, raw_lt_lom],
        );
        Ok(Some((wrapped, wrap_eq)))
    }

    /// Prove `Id Int (int_wrap_range lo modulus x) wrapped` for arbitrary `BigInt` numerals.
    pub(super) fn wrap_range_numeral_eq(
        &mut self,
        lower_bound: &BigInt,
        modulus: &BigInt,
        value: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if modulus.is_negative() || modulus.is_zero() {
            return Ok(None);
        }
        let hi_plus_1 = lower_bound.add(modulus);
        if value >= lower_bound && value < &hi_plus_1 {
            let lo_t = self.math_literal(lower_bound.clone())?;
            let mod_t = self.math_literal(modulus.clone())?;
            let value_t = self.math_literal(value.clone())?;
            let (core, _, wrap_laws) = self.integer_wrap_laws()?;
            let int = self.constant(core.int);
            let Some(lo_le_value) = self.big_le_numeral(lower_bound, value)? else {
                return Ok(None);
            };
            let Some(value_lt_hi1) = self.big_lt_numeral(value, &hi_plus_1)? else {
                return Ok(None);
            };
            let hi1_t = self.math_literal(hi_plus_1)?;
            let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
            let lom_eq = self.rem_eval_add_big(lower_bound, modulus)?;
            let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
            let value_lt_lom =
                self.ord_subst(true, false, hi1_t, lom_t, value_t, sym_lom, value_lt_hi1)?;
            let eq = self.app_const(
                wrap_laws.int_wrap_range_id,
                &[lo_t, mod_t, value_t, lo_le_value, value_lt_lom],
            );
            return Ok(Some((value.clone(), value_t, eq)));
        }
        let diff = value.sub(lower_bound);
        if !closed_predicates::PredicateBudget::admits_literal_bits(diff.bit_length()) {
            return Ok(None);
        }
        let lo_t = self.math_literal(lower_bound.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let value_t = self.math_literal(value.clone())?;
        let diff_t = self.math_literal(diff.clone())?;
        let Some(sub_eq) = self.derive_closed_binary_eq(
            BinaryOp::Sub,
            value,
            lower_bound,
            &diff,
            value_t,
            lo_t,
            diff_t,
        )?
        else {
            return Ok(None);
        };
        let Some((rem_trunc, rem_t, rem_eq)) =
            self.prove_closed_int_rem(&diff, modulus, diff_t, mod_t)?
        else {
            return Ok(None);
        };
        let (core, div_ops) = self.integer_div_ops()?;
        let (_, _, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);
        let rem_fn = self.constant(div_ops.int_rem);
        let adj_fn = self.constant(div_ops.int_euc_mod_adjust);
        let wrap_fn = self.constant(div_ops.int_wrap_range);
        let sub_t = self.binary_terms(BinaryOp::Sub, value_t, lo_t)?;
        let rem_sub_t = self.arena.apply_binary(rem_fn, sub_t, mod_t);
        let rem_diff_t = self.arena.apply_binary(rem_fn, diff_t, mod_t);
        // Unfold `int_wrap_range` under bound variables so WHNF stops at stuck
        // `lo` instead of reducing closed `int_rem` on large numerals.
        let wrap_def_eq = {
            let v_lo = self.var(2);
            let v_mv = self.var(1);
            let v_x = self.var(0);
            let w_v = self.arena.apply_arguments(wrap_fn, &[v_lo, v_mv, v_x]);
            let s_v = self.arena.apply_binary(sub_fn, v_x, v_lo);
            let r_v = self.arena.apply_binary(rem_fn, s_v, v_mv);
            let a_v = self.arena.apply_binary(adj_fn, r_v, v_mv);
            let rhs_v = self.arena.apply_binary(add_fn, v_lo, a_v);
            let eq_ty = self.id(int, w_v, rhs_v);
            let refl_v = self.refl(int, w_v);
            let inner = self.lam(int, refl_v);
            let mid = self.lam(int, inner);
            let outer = self.lam(int, mid);
            let pi_inner = self.pi(int, eq_ty);
            let pi_mid = self.pi(int, pi_inner);
            let pi_outer = self.pi(int, pi_mid);
            let declaration_position = self.position()?;
            self.declarations
                .push(Declaration::definition(0, pi_outer, outer));
            self.app_const(declaration_position, &[lo_t, mod_t, value_t])
        };
        let step_rem_sub =
            self.cong_binary_decl_side(int, div_ops.int_rem, false, mod_t, sub_t, diff_t, sub_eq);
        let full_rem_eq =
            self.transitivity(int, rem_sub_t, rem_diff_t, rem_t, step_rem_sub, rem_eq);
        // Transport `int_rem (int_sub x lo) mod_t = rem_t` into `int_add lo (int_euc_mod_adjust (_) mod_t)`.
        let wrap_t = self.wrap_range_term(lo_t, mod_t, value_t)?;
        let adj_rem_t = self.arena.apply_binary(adj_fn, rem_t, mod_t);
        let add_adj_t = self.arena.apply_binary(add_fn, lo_t, adj_rem_t);
        let step_wrap = {
            let shifted_wrap = shift(&mut self.arena, wrap_t, 0, 2);
            let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
            let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
            let v1 = self.var(1);
            let adj_v1 = self.arena.apply_binary(adj_fn, v1, shifted_mod);
            let right_operand = self.arena.apply_binary(add_fn, shifted_lo, adj_v1);
            let body = self.id(int, shifted_wrap, right_operand);
            self.id_eliminate(int, rem_sub_t, rem_t, full_rem_eq, wrap_def_eq, body)
        };
        let (adjusted_rem, adjusted_rem_t, adj_eq) = if !rem_trunc.is_negative() {
            let Some(zero_le_rem) = self.big_le_numeral(&BigInt::zero(), &rem_trunc)? else {
                return Ok(None);
            };
            let eq = self.app_const(
                wrap_laws.int_euc_mod_adjust_of_nonneg,
                &[rem_t, mod_t, zero_le_rem],
            );
            (rem_trunc, rem_t, eq)
        } else {
            let adjusted_rem = rem_trunc.add(modulus);
            if !closed_predicates::PredicateBudget::admits_literal_bits(adjusted_rem.bit_length()) {
                return Ok(None);
            }
            let adjusted_rem_t = self.math_literal(adjusted_rem.clone())?;
            // Prove `Π(r mv : Int). int_lt r 0 -> Id Int (int_euc_mod_adjust r mv) (int_add r mv)`
            // via `int_rec` so WHNF never unfolds `int_add` on closed numerals.
            let (_, order, _) = self.integer_wrap_laws()?;
            let Some(rem_lt_zero) = self.big_lt_numeral(&rem_trunc, &BigInt::zero())? else {
                return Ok(None);
            };
            let adj_def_eq = {
                let nat = self.constant(core.nat);
                let zero = self.constant(core.int_zero);
                let nonneg = self.constant(core.int_nonneg);
                let negsucc = self.constant(core.int_negsucc);
                let lt_fn = self.constant(core.int_lt);
                let irec0 = self.arena.insert(Term::Constant {
                    declaration: core.int_rec,
                    levels: vec![mathematical_kernel::Level::Constant(0)],
                });
                let motive = {
                    let index_var = self.var(0);
                    let mv = self.var(1);
                    let lt_x_0 = self.arena.apply_binary(lt_fn, index_var, zero);
                    let adj_x = self.arena.apply_binary(adj_fn, index_var, mv);
                    let add_x = self.arena.apply_binary(add_fn, index_var, mv);
                    let eq_x = self.id(int, adj_x, add_x);
                    let eq_x_shifted = shift(&mut self.arena, eq_x, 0, 1);
                    let arrow_type = self.pi(lt_x_0, eq_x_shifted);
                    self.lam(int, arrow_type)
                };
                let nonneg_branch = {
                    let nat_var = self.var(1);
                    let hyp_var = self.var(0);
                    let mv = self.var(2);
                    let nk = self.app(nonneg, nat_var);
                    let z_plus_nk_eq = self.app_const1(order.int_add_zero_left, nk);
                    let z_le_nk = self.pair(nat_var, z_plus_nk_eq);
                    let z_lt_z =
                        self.app_const(order.int_le_lt_trans, &[zero, nk, zero, z_le_nk, hyp_var]);
                    let absurd = self.app_const2(order.int_lt_irrefl, zero, z_lt_z);
                    let adj_nk = self.arena.apply_binary(adj_fn, nk, mv);
                    let add_nk = self.arena.apply_binary(add_fn, nk, mv);
                    let target = self.id(int, adj_nk, add_nk);
                    let body = self.empty_eliminate(target, absurd);
                    let k0 = self.var(0);
                    let nk0 = self.app(nonneg, k0);
                    let h_ty = self.arena.apply_binary(lt_fn, nk0, zero);
                    let lam_h = self.lam(h_ty, body);
                    self.lam(nat, lam_h)
                };
                let negsucc_branch = {
                    let nat_var = self.var(1);
                    let mv = self.var(2);
                    let nk = self.app(negsucc, nat_var);
                    let add_nk = self.arena.apply_binary(add_fn, nk, mv);
                    let body = self.refl(int, add_nk);
                    let k0 = self.var(0);
                    let nk0 = self.app(negsucc, k0);
                    let h_ty = self.arena.apply_binary(lt_fn, nk0, zero);
                    let lam_h = self.lam(h_ty, body);
                    self.lam(nat, lam_h)
                };
                let r_v = self.var(1);
                let applied_rec = self
                    .arena
                    .apply_arguments(irec0, &[motive, nonneg_branch, negsucc_branch, r_v]);
                let lam_mv = self.lam(int, applied_rec);
                let lam_r = self.lam(int, lam_mv);
                let ty = {
                    let r_v = self.var(1);
                    let mv_v = self.var(0);
                    let lt_r_0 = self.arena.apply_binary(lt_fn, r_v, zero);
                    let adj_r = self.arena.apply_binary(adj_fn, r_v, mv_v);
                    let add_r = self.arena.apply_binary(add_fn, r_v, mv_v);
                    let eq_r = self.id(int, adj_r, add_r);
                    let eq_r_shifted = shift(&mut self.arena, eq_r, 0, 1);
                    let arrow_type = self.pi(lt_r_0, eq_r_shifted);
                    let pi_mv = self.pi(int, arrow_type);
                    self.pi(int, pi_mv)
                };
                let declaration_position = self.position()?;
                self.declarations
                    .push(Declaration::definition(0, ty, lam_r));
                self.app_const(declaration_position, &[rem_t, mod_t, rem_lt_zero])
            };
            let add_rem_mod = self.arena.apply_binary(add_fn, rem_t, mod_t);
            let add_eq = self.rem_eval_add_big(&rem_trunc, modulus)?;
            let eq = self.transitivity(
                int,
                adj_rem_t,
                add_rem_mod,
                adjusted_rem_t,
                adj_def_eq,
                add_eq,
            );
            (adjusted_rem, adjusted_rem_t, eq)
        };
        let add_r_t = self.arena.apply_binary(add_fn, lo_t, adjusted_rem_t);
        let step_adj = self.cong_binary_decl_side(
            int,
            core.int_add,
            true,
            lo_t,
            adj_rem_t,
            adjusted_rem_t,
            adj_eq,
        );
        let step_to_add_r = self.transitivity(int, wrap_t, add_adj_t, add_r_t, step_wrap, step_adj);
        let wrapped_value = lower_bound.add(&adjusted_rem);
        if !closed_predicates::PredicateBudget::admits_literal_bits(wrapped_value.bit_length()) {
            return Ok(None);
        }
        let wrapped_term = self.math_literal(wrapped_value.clone())?;
        let Some(final_add_eq) = self.derive_closed_binary_eq(
            BinaryOp::Add,
            lower_bound,
            &adjusted_rem,
            &wrapped_value,
            lo_t,
            adjusted_rem_t,
            wrapped_term,
        )?
        else {
            return Ok(None);
        };
        let evidence = self.transitivity(
            int,
            wrap_t,
            add_r_t,
            wrapped_term,
            step_to_add_r,
            final_add_eq,
        );
        Ok(Some((wrapped_value, wrapped_term, evidence)))
    }

    /// Derive `L <= wrap_op(a, b)` or `wrap_op(a, b) <= U` for
    /// `BoundRoute::DirectWrappingAdditive` (`WrappingIntegerAdd` and `WrappingIntegerSubtract`)
    /// when all four corner bounds keep the exact result within the carrier without wrapping.
    pub(super) fn direct_wrapping_additive_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        let (integer_type, left, right, subtract) = if let ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } = &witness.target
            && scalar_type.is_computational()
            && scalar_type.bits().is_some()
        {
            (*scalar_type, left.as_ref(), right.as_ref(), false)
        } else if let ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } = &witness.target
            && scalar_type.is_computational()
            && scalar_type.bits().is_some()
        {
            (*scalar_type, left.as_ref(), right.as_ref(), true)
        } else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let Some((lower, goal_val, goal_term, goal_wrap_t)) =
            self.target_literal_le_goal(goal, &witness.target, integer_type)?
        else {
            return Ok(None);
        };
        let e0 = self.fst(root_ev);
        let tail_1 = self.snd(root_ev);
        let e1 = self.fst(tail_1);
        let tail_2 = self.snd(tail_1);
        let e2 = self.fst(tail_2);
        let e3 = self.snd(tail_2);
        let ((lp_lo, le_lo), (lp_hi, le_hi), (rp_lo, re_lo), (rp_hi, re_hi)) = if lower {
            ((p0, e0), (p1, e1), (p2, e2), (p3, e3))
        } else {
            ((p1, e1), (p0, e0), (p3, e3), (p2, e2))
        };
        let (
            Some((left_lo, left_lo_t, left_lo_ev)),
            Some((left_hi, left_hi_t, left_hi_ev)),
            Some((right_lo, right_lo_t, right_lo_ev)),
            Some((right_hi, right_hi_t, right_hi_ev)),
        ) = (
            self.four_corner_endpoint(left, lp_lo, le_lo, true, &integer_type)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, &integer_type)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, &integer_type)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, &integer_type)?,
        )
        else {
            return Ok(None);
        };
        let (minimum_value, maximum_value) = if subtract {
            (left_lo.sub(&right_hi), left_hi.sub(&right_lo))
        } else {
            (left_lo.add(&right_lo), left_hi.add(&right_hi))
        };
        let (Some(min_bound), Some(max_bound)) =
            (integer_type.minimum_big(), integer_type.maximum_big())
        else {
            return Ok(None);
        };
        if minimum_value < min_bound || maximum_value > max_bound {
            return Ok(None);
        }
        if (lower && minimum_value != goal_val) || (!lower && maximum_value != goal_val) {
            return Ok(None);
        }
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let left_term = self.fixed_scalar_term(left)?;
        let right_term = self.fixed_scalar_term(right)?;
        let (op_kind, mono_decl, (min_r_val, min_r_t, min_r_ev), (max_r_val, max_r_t, max_r_ev)) =
            if subtract {
                (
                    BinaryOp::Sub,
                    order.int_sub_monotone_antitone,
                    (&right_hi, right_hi_t, right_hi_ev),
                    (&right_lo, right_lo_t, right_lo_ev),
                )
            } else {
                (
                    BinaryOp::Add,
                    order.int_add_monotone_both,
                    (&right_lo, right_lo_t, right_lo_ev),
                    (&right_hi, right_hi_t, right_hi_ev),
                )
            };
        let raw = self.binary_terms(op_kind, left_term, right_term)?;
        let min_t = self.math_literal(minimum_value.clone())?;
        let min_op = self.binary_terms(op_kind, left_lo_t, min_r_t)?;
        let min_ord = self.app_const(
            mono_decl,
            &[
                left_lo_t, left_term, min_r_t, right_term, left_lo_ev, min_r_ev,
            ],
        );
        let min_eq = if subtract {
            self.rem_eval_sub_big(&left_lo, min_r_val)?
        } else {
            self.rem_eval_add_big(&left_lo, min_r_val)?
        };
        let min_le_raw = self.ord_subst(false, true, min_op, min_t, raw, min_eq, min_ord)?;

        let max_t = self.math_literal(maximum_value.clone())?;
        let max_op = self.binary_terms(op_kind, left_hi_t, max_r_t)?;
        let max_ord = self.app_const(
            mono_decl,
            &[
                left_term, left_hi_t, right_term, max_r_t, left_hi_ev, max_r_ev,
            ],
        );
        let max_eq = if subtract {
            self.rem_eval_sub_big(&left_hi, max_r_val)?
        } else {
            self.rem_eval_add_big(&left_hi, max_r_val)?
        };
        let raw_le_max = self.ord_subst(false, false, max_op, max_t, raw, max_eq, max_ord)?;

        let Some((wrapped, wrap_eq)) = self.wrap_range_identity(
            integer_type,
            raw,
            &minimum_value,
            min_t,
            min_le_raw,
            &maximum_value,
            max_t,
            raw_le_max,
        )?
        else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(goal_wrap_t, wrapped) {
            return Ok(None);
        }
        let sym_wrap = self.symmetry(int, wrapped, raw, wrap_eq);
        let (endpoint_t, raw_bound_ev) = if lower {
            (min_t, min_le_raw)
        } else {
            (max_t, raw_le_max)
        };
        if !self.arena.structurally_equal(endpoint_t, goal_term) {
            return Ok(None);
        }
        self.ord_subst(
            false,
            !lower,
            raw,
            wrapped,
            goal_term,
            sym_wrap,
            raw_bound_ev,
        )
        .map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn exact_binary_definition_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        left_bound: &Proposition,
        left_ev: TermHandle,
        right_bound: &Proposition,
        right_ev: TermHandle,
        definition: &Proposition,
        def_ev: TermHandle,
        conclusion: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessOrEqual(concl_left, concl_right) = conclusion else {
            return Ok(None);
        };
        let (literal, output, lower, bound_val) = if let Some((_, value)) = concl_left.integer_big()
        {
            (concl_left, concl_right, true, value)
        } else if let Some((_, value)) = concl_right.integer_big() {
            (concl_right, concl_left, false, value)
        } else {
            return Ok(None);
        };
        let Proposition::Equal(eq_left, eq_right) = definition else {
            return Ok(None);
        };
        let (def_out, expr, (integer_type, left_term, right_term)) =
            if matches!(eq_left, ScalarTerm::Value { .. })
                && let Some(parts) = (spec.target)(eq_right)
            {
                (eq_left, eq_right, parts)
            } else if matches!(eq_right, ScalarTerm::Value { .. })
                && let Some(parts) = (spec.target)(eq_left)
            {
                (eq_right, eq_left, parts)
            } else {
                return Ok(None);
            };
        if !integer_type.is_computational()
            || def_out != output
            || output.scalar_type() != ScalarType::Integer(*integer_type)
        {
            return Ok(None);
        }
        let Some(chain) = self.binary_bound_chain(
            spec,
            (left_term, left_bound, left_ev),
            (right_term, right_bound, right_ev),
            lower,
            integer_type,
        )?
        else {
            return Ok(None);
        };
        let order_proof = self.binary_bound_order(spec, lower, &chain)?;
        let (out_t, expr_t) = (
            self.fixed_scalar_term(output)?,
            self.fixed_scalar_term(expr)?,
        );
        let result_eq = if self.arena.structurally_equal(expr_t, chain.operand_op) {
            let Some(eq) = self.directed_prop_eq(definition, def_ev, chain.operand_op, out_t)?
            else {
                return Ok(None);
            };
            eq
        } else {
            let (Some((_, left_val)), Some((_, right_val)), Some((_, expr_val))) = (
                left_term.integer_big(),
                right_term.integer_big(),
                expr.integer_big(),
            ) else {
                return Ok(None);
            };
            let Some(binary_eq) = self.numeral_binary_equation_big(
                spec.op,
                left_val,
                right_val,
                expr_val,
                chain.left_t,
                chain.right_t,
                expr_t,
            )?
            else {
                return Ok(None);
            };
            let Some(forward_eq) = self.directed_prop_eq(definition, def_ev, expr_t, out_t)? else {
                return Ok(None);
            };
            let int = self.integer_constant()?;
            self.transitivity(int, chain.operand_op, expr_t, out_t, binary_eq, forward_eq)
        };
        let order_proof = self.ord_subst(
            false,
            !lower,
            chain.operand_op,
            out_t,
            chain.bound_op,
            result_eq,
            order_proof,
        )?;
        let (Some((_, left_val)), Some((_, right_val))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let literal_t = self.fixed_scalar_term(literal)?;
        let Some(eq_proof) = self.numeral_binary_equation_big(
            spec.op,
            left_val,
            right_val,
            bound_val,
            chain.left_ep_t,
            chain.right_ep_t,
            literal_t,
        )?
        else {
            return Ok(None);
        };
        self.ord_subst(
            false,
            lower,
            chain.bound_op,
            literal_t,
            out_t,
            eq_proof,
            order_proof,
        )
        .map(Some)
    }

    pub(super) fn substitute_endpoint_order(
        &mut self,
        left_side: bool,
        eq: Option<(TermHandle, &Proposition)>,
        old: TermHandle,
        new: TermHandle,
        other: TermHandle,
        ord: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ev, prop)) = eq else {
            return Ok(Some(ord));
        };
        let Some(dir) = self.directed_prop_eq(prop, ev, old, new)? else {
            return Ok(None);
        };
        self.ord_subst(false, left_side, old, new, other, dir, ord)
            .map(Some)
    }
}

#[path = "bounds/chain.rs"]
mod chain;
#[path = "bounds/chain_parse.rs"]
mod chain_parse;
#[path = "bounds/correlated_rem.rs"]
mod correlated_rem;
#[path = "bounds/order_cast.rs"]
mod order_cast;
#[path = "bounds/shift_mul_quot.rs"]
mod shift_mul_quot;
#[cfg(test)]
#[path = "bounds/tests.rs"]
mod tests;
