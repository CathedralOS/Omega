// Derives direct shift, four-corner multiply (exact, saturating, wrapping), and
// four-corner quotient bounds, plus signed `BigInt` add/sub evaluation and
// no-wrap range identities.

use super::*;

impl Denotation {
    /// Derive a `BoundRoute::DirectShift` bound (`ExactIntegerShiftLeft` or
    /// `ExactIntegerShiftRight`) directly in the checked mathematical kernel using
    /// `int_pow2_mono`, `int_mul_le_mono_*`, and `int_floor_div_{lower,upper}`.
    pub(in crate::bounded_denotation) fn direct_shift_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        let (value_type, count_type, value, count, left_shift) =
            if let ScalarTerm::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } = &witness.target
            {
                (
                    *value_type,
                    *count_type,
                    value.as_ref(),
                    count.as_ref(),
                    true,
                )
            } else if let ScalarTerm::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } = &witness.target
            {
                (
                    *value_type,
                    *count_type,
                    value.as_ref(),
                    count.as_ref(),
                    false,
                )
            } else {
                return Ok(None);
            };
        if value != &witness.root || !value_type.is_computational() {
            return Ok(None);
        }
        let Some(bits) = value_type.bits() else {
            return Ok(None);
        };

        // Pre-validate goal shape before unpacking conjunctions or elaborating terms.
        let right_goal = if left_shift {
            if !matches!(goal, Proposition::IntegerMathLessOrEqual(..)) {
                return Ok(None);
            }
            None
        } else {
            let Proposition::LessOrEqual(left_term, right_term) = goal else {
                return Ok(None);
            };
            let (goal_lower, goal_lit) = if right_term == &witness.target {
                (true, left_term)
            } else if left_term == &witness.target {
                (false, right_term)
            } else {
                return Ok(None);
            };
            let Some((g_ty, g_val)) = goal_lit.integer_big() else {
                return Ok(None);
            };
            if g_ty != value_type {
                return Ok(None);
            }
            Some((goal_lower, goal_lit, g_val))
        };

        // Walk `root_bound` conjunction parts in place without heap-allocating a `Vec`.
        let mut val_bound: Option<(bool, BigInt, TermHandle, TermHandle)> = None;
        let mut exact_count: Option<(BigInt, TermHandle, &Proposition, TermHandle)> = None;
        let mut count_lo: Option<(BigInt, TermHandle, TermHandle)> = None;
        let mut count_hi: Option<(BigInt, TermHandle, TermHandle)> = None;

        let part_slice: &[Proposition] = if let Proposition::Conjunction(ps) = root_bound
            && !ps.is_empty()
        {
            ps.as_slice()
        } else {
            std::slice::from_ref(root_bound)
        };
        let mut rest_ev = root_ev;
        for (idx, part) in part_slice.iter().enumerate() {
            let ev = if idx + 1 < part_slice.len() {
                let head = self.fst(rest_ev);
                rest_ev = self.snd(rest_ev);
                head
            } else {
                rest_ev
            };
            if let Proposition::LessOrEqual(left_term, right_term) = part {
                if right_term == &witness.root {
                    let Some((ty, raw_value)) = left_term.integer_big() else {
                        return Ok(None);
                    };
                    if ty != value_type || val_bound.is_some() {
                        return Ok(None);
                    }
                    let lt = self.fixed_scalar_term(left_term)?;
                    val_bound = Some((true, raw_value, lt, ev));
                } else if left_term == &witness.root {
                    let Some((ty, raw_value)) = right_term.integer_big() else {
                        return Ok(None);
                    };
                    if ty != value_type || val_bound.is_some() {
                        return Ok(None);
                    }
                    let rt = self.fixed_scalar_term(right_term)?;
                    val_bound = Some((false, raw_value, rt, ev));
                } else if right_term == count {
                    let Some((ty, raw_value)) = left_term.integer_big() else {
                        return Ok(None);
                    };
                    if ty != count_type || raw_value.is_negative() {
                        return Ok(None);
                    }
                    if !count_lo
                        .as_ref()
                        .is_some_and(|(prior, _, _)| *prior >= raw_value)
                    {
                        let lt = self.fixed_scalar_term(left_term)?;
                        count_lo = Some((raw_value, lt, ev));
                    }
                } else if left_term == count {
                    let Some((ty, raw_value)) = right_term.integer_big() else {
                        return Ok(None);
                    };
                    if ty != count_type || count_hi.is_some() {
                        return Ok(None);
                    }
                    let rt = self.fixed_scalar_term(right_term)?;
                    count_hi = Some((raw_value, rt, ev));
                } else {
                    return Ok(None);
                }
            } else if let Proposition::Equal(left_term, right_term) = part
                && (left_term == count || right_term == count)
            {
                let lit = if left_term == count {
                    right_term
                } else {
                    left_term
                };
                let Some((ty, raw_value)) = lit.integer_big() else {
                    return Ok(None);
                };
                if ty != count_type || exact_count.is_some() {
                    return Ok(None);
                }
                let lt = self.fixed_scalar_term(lit)?;
                exact_count = Some((raw_value, lt, part, ev));
            } else {
                return Ok(None);
            }
        }

        let Some((root_is_lower, bound_val, bound_t, val_ev)) = val_bound else {
            return Ok(None);
        };
        if let Some((goal_lower, _, _)) = &right_goal
            && *goal_lower != root_is_lower
        {
            return Ok(None);
        }
        let val_t = self.fixed_scalar_term(value)?;
        let count_t = self.fixed_scalar_term(count)?;
        let (core, order, mul_laws, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let zero_big = BigInt::zero();
        let neg_one_big = BigInt::from_i64(-1);

        // Resolve `(c_min, c_min_le_count)` and `(c_max, count_le_c_max)`.
        let (c_min_u32, c_min_le_count, c_max_u32, count_le_c_max) = if let Some((ty, emb)) =
            count.integer_big()
        {
            if ty != count_type || exact_count.is_some() || count_hi.is_some() {
                return Ok(None);
            }
            let Some(c_u32) = emb.to_u64().and_then(|raw| u32::try_from(raw).ok()) else {
                return Ok(None);
            };
            let refl = self.le_refl(count_t)?;
            (c_u32, refl, c_u32, refl)
        } else if let Some((count_value, lit_t, eq_prop, eq_ev)) = exact_count {
            if count_hi.is_some() {
                return Ok(None);
            }
            let Some(c_u32) = count_value.to_u64().and_then(|raw| u32::try_from(raw).ok()) else {
                return Ok(None);
            };
            let Some(eq_lc) = self.directed_prop_eq(eq_prop, eq_ev, lit_t, count_t)? else {
                return Ok(None);
            };
            let Some(eq_cl) = self.directed_prop_eq(eq_prop, eq_ev, count_t, lit_t)? else {
                return Ok(None);
            };
            let le1 = self.app_const(order.int_eq_to_le, &[lit_t, count_t, eq_lc]);
            let le2 = self.app_const(order.int_eq_to_le, &[count_t, lit_t, eq_cl]);
            (c_u32, le1, c_u32, le2)
        } else {
            let (lo_v, lo_ev) = if let Some((raw_value, _, ev)) = count_lo {
                (raw_value, ev)
            } else if count_type.sign() == IntegerSign::Unsigned {
                let (ep, ev) = self.carrier_bound(count, true, &count_type)?;
                let Some((_, raw_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                (raw_value, ev)
            } else {
                return Ok(None);
            };
            let (hi_v, hi_ev) = if let Some((raw_value, _, ev)) = count_hi {
                (raw_value, ev)
            } else {
                let (ep, ev) = self.carrier_bound(count, false, &count_type)?;
                let Some((_, raw_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                (raw_value, ev)
            };
            let (Some(lo_u32), Some(hi_u32)) = (
                lo_v.to_u64().and_then(|raw| u32::try_from(raw).ok()),
                hi_v.to_u64().and_then(|raw| u32::try_from(raw).ok()),
            ) else {
                return Ok(None);
            };
            (lo_u32, lo_ev, hi_u32, hi_ev)
        };

        if c_min_u32 > c_max_u32 || c_max_u32 >= u32::from(bits) {
            return Ok(None);
        }

        // Derive `d_min_t <= int_pow2 count_t <= d_max_t` and `0 < int_pow2 count_t`.
        let (c_min_t, z_le_cmin, pow_cmin_eq) =
            self.pow2_binary_literal_eq(u64::from(c_min_u32))?;
        let d_min_val = BigInt::from_u64(1).shl_bits(c_min_u32 as usize);
        let d_min_t = self.math_literal(d_min_val.clone())?;
        let d_t = self.pow2_term(count_t)?;
        let pow_cmin_t = self.pow2_term(c_min_t)?;
        let (c_max_t, pow_cmax_eq, d_max_val, d_max_t, pow_cmax_t) = if c_max_u32 == c_min_u32 {
            (c_min_t, pow_cmin_eq, d_min_val.clone(), d_min_t, pow_cmin_t)
        } else {
            let (c_max_t, _, pow_cmax_eq) = self.pow2_binary_literal_eq(u64::from(c_max_u32))?;
            let d_max_val = BigInt::from_u64(1).shl_bits(c_max_u32 as usize);
            let d_max_t = self.math_literal(d_max_val.clone())?;
            let pow_cmax_t = self.pow2_term(c_max_t)?;
            (c_max_t, pow_cmax_eq, d_max_val, d_max_t, pow_cmax_t)
        };
        let raw_lo_pow = self.app_const(
            pow2.int_pow2_mono,
            &[c_min_t, count_t, z_le_cmin, c_min_le_count],
        );
        let d_min_le_d = self.ord_subst(
            false,
            true,
            pow_cmin_t,
            d_min_t,
            d_t,
            pow_cmin_eq,
            raw_lo_pow,
        )?;
        let zero_t = self.constant(core.int_zero);
        let z_le_count = self.ord_trans(
            false,
            false,
            zero_t,
            c_min_t,
            count_t,
            z_le_cmin,
            c_min_le_count,
        )?;
        let raw_hi_pow = self.app_const(
            pow2.int_pow2_mono,
            &[count_t, c_max_t, z_le_count, count_le_c_max],
        );
        let d_le_d_max = self.ord_subst(
            false,
            false,
            pow_cmax_t,
            d_max_t,
            d_t,
            pow_cmax_eq,
            raw_hi_pow,
        )?;
        let Some(z_lt_dmin) = self.big_lt_numeral(&zero_big, &d_min_val)? else {
            return Ok(None);
        };
        let z_lt_d = self.ord_trans(true, false, zero_t, d_min_t, d_t, z_lt_dmin, d_min_le_d)?;
        let z_le_d = self.app_const(order.int_lt_to_le, &[zero_t, d_t, z_lt_d]);

        if left_shift {
            let Proposition::IntegerMathLessOrEqual(left_term, right_term) = goal else {
                return Ok(None);
            };
            let (goal_lower, goal_lit_t, goal_shift_t) = if root_is_lower {
                (
                    true,
                    self.math_term(left_term)?,
                    self.math_term(right_term)?,
                )
            } else {
                (
                    false,
                    self.math_term(right_term)?,
                    self.math_term(left_term)?,
                )
            };
            let use_max = root_is_lower == bound_val.is_negative();
            let chosen_c = if use_max { c_max_u32 } else { c_min_u32 };
            let (d_ch_val, d_ch_t) = if use_max {
                (&d_max_val, d_max_t)
            } else {
                (&d_min_val, d_min_t)
            };
            let shifted_val = bound_val.shl_bits(chosen_c as usize);
            let shifted_t = self.math_literal(shifted_val.clone())?;
            let val_mul_d = self.binary_terms(BinaryOp::Mul, val_t, d_t)?;
            let bound_mul_d = self.binary_terms(BinaryOp::Mul, bound_t, d_t)?;
            let bound_mul_dch = self.binary_terms(BinaryOp::Mul, bound_t, d_ch_t)?;

            let step1 = if goal_lower {
                self.app_const(
                    mul_laws.int_mul_le_mono_right,
                    &[bound_t, val_t, d_t, z_le_d, val_ev],
                )
            } else {
                self.app_const(
                    mul_laws.int_mul_le_mono_right,
                    &[val_t, bound_t, d_t, z_le_d, val_ev],
                )
            };
            let step2 = if !bound_val.is_negative() {
                let Some(z_le_b) = self.big_le_numeral(&zero_big, &bound_val)? else {
                    return Ok(None);
                };
                if goal_lower {
                    self.app_const(
                        mul_laws.int_mul_le_mono_left,
                        &[bound_t, d_min_t, d_t, z_le_b, d_min_le_d],
                    )
                } else {
                    self.app_const(
                        mul_laws.int_mul_le_mono_left,
                        &[bound_t, d_t, d_max_t, z_le_b, d_le_d_max],
                    )
                }
            } else {
                let Some(b_le_n1) = self.big_le_numeral(&bound_val, &neg_one_big)? else {
                    return Ok(None);
                };
                if goal_lower {
                    self.int_mul_le_anti_left(bound_t, d_t, d_max_t, d_le_d_max, b_le_n1)?
                } else {
                    self.int_mul_le_anti_left(bound_t, d_min_t, d_t, d_min_le_d, b_le_n1)?
                }
            };

            let raw_ord = if goal_lower {
                self.ord_trans(
                    false,
                    false,
                    bound_mul_dch,
                    bound_mul_d,
                    val_mul_d,
                    step2,
                    step1,
                )?
            } else {
                self.ord_trans(
                    false,
                    false,
                    val_mul_d,
                    bound_mul_d,
                    bound_mul_dch,
                    step1,
                    step2,
                )?
            };
            let mul_eq = self.rem_eval_mul_big(&bound_val, d_ch_val)?;
            let with_lit = self.ord_subst(
                false,
                goal_lower,
                bound_mul_dch,
                shifted_t,
                val_mul_d,
                mul_eq,
                raw_ord,
            )?;
            let with_target = if self.arena.structurally_equal(val_mul_d, goal_shift_t) {
                with_lit
            } else if self.arena.structurally_equal(d_t, goal_shift_t)
                && matches!(
                    value.integer_value(),
                    Some((_, IntegerValue::Signed(1) | IntegerValue::Unsigned(1)))
                )
            {
                let eq_1d = self.app_const1(mul_laws.int_mul_one_left, d_t);
                self.ord_subst(
                    false,
                    !goal_lower,
                    val_mul_d,
                    d_t,
                    shifted_t,
                    eq_1d,
                    with_lit,
                )?
            } else {
                return Ok(None);
            };
            return Ok(self
                .arena
                .structurally_equal(shifted_t, goal_lit_t)
                .then_some(with_target));
        }

        // Right shift: goal was pre-validated above.
        let Some((goal_lower, goal_lit, g_val)) = right_goal else {
            return Ok(None);
        };
        let use_max = root_is_lower != bound_val.is_negative();
        let chosen_c = if use_max { c_max_u32 } else { c_min_u32 };
        let (d_ch_val, d_ch_t) = if use_max {
            (&d_max_val, d_max_t)
        } else {
            (&d_min_val, d_min_t)
        };
        let k_val = bound_val.shr_bits(chosen_c as usize);
        let k_t = self.math_literal(k_val.clone())?;
        let (_, _, _, floor_div) = self.integer_floor_div_laws()?;

        let fd_ord = if goal_lower {
            let kd_t = self.binary_terms(BinaryOp::Mul, k_t, d_t)?;
            let kd_ch_t = self.binary_terms(BinaryOp::Mul, k_t, d_ch_t)?;
            let kd_le_kdch = if !k_val.is_negative() {
                let Some(z_le_k) = self.big_le_numeral(&zero_big, &k_val)? else {
                    return Ok(None);
                };
                self.app_const(
                    mul_laws.int_mul_le_mono_left,
                    &[k_t, d_t, d_max_t, z_le_k, d_le_d_max],
                )
            } else {
                let Some(k_le_n1) = self.big_le_numeral(&k_val, &neg_one_big)? else {
                    return Ok(None);
                };
                self.int_mul_le_anti_left(k_t, d_min_t, d_t, d_min_le_d, k_le_n1)?
            };
            let prod_val = k_val.mul(d_ch_val);
            let prod_t = self.math_literal(prod_val.clone())?;
            let mul_eq = self.rem_eval_mul_big(&k_val, d_ch_val)?;
            let kd_le_prod =
                self.ord_subst(false, false, kd_ch_t, prod_t, kd_t, mul_eq, kd_le_kdch)?;
            let Some(prod_le_b) = self.big_le_numeral(&prod_val, &bound_val)? else {
                return Ok(None);
            };
            let kd_le_b =
                self.ord_trans(false, false, kd_t, prod_t, bound_t, kd_le_prod, prod_le_b)?;
            let kd_le_val = self.ord_trans(false, false, kd_t, bound_t, val_t, kd_le_b, val_ev)?;
            self.app_const(
                floor_div.int_floor_div_lower,
                &[val_t, d_t, k_t, z_lt_d, kd_le_val],
            )
        } else {
            let one_big = BigInt::from_u64(1);
            let one_t = self.constant(core.int_one);
            let k1_val = k_val.add(&one_big);
            let k1_t = self.math_literal(k1_val.clone())?;
            let k_add_1 = self.binary_terms(BinaryOp::Add, k_t, one_t)?;
            let k1_d_t = self.binary_terms(BinaryOp::Mul, k1_t, d_t)?;
            let k1_dch_t = self.binary_terms(BinaryOp::Mul, k1_t, d_ch_t)?;
            let k1dch_le_k1d = if !k1_val.is_negative() {
                let Some(z_le_k1) = self.big_le_numeral(&zero_big, &k1_val)? else {
                    return Ok(None);
                };
                self.app_const(
                    mul_laws.int_mul_le_mono_left,
                    &[k1_t, d_min_t, d_t, z_le_k1, d_min_le_d],
                )
            } else {
                let Some(k1_le_n1) = self.big_le_numeral(&k1_val, &neg_one_big)? else {
                    return Ok(None);
                };
                self.int_mul_le_anti_left(k1_t, d_t, d_max_t, d_le_d_max, k1_le_n1)?
            };
            let prod_val = k1_val.mul(d_ch_val);
            let prod_t = self.math_literal(prod_val.clone())?;
            let mul_eq = self.rem_eval_mul_big(&k1_val, d_ch_val)?;
            let prod_le_k1d =
                self.ord_subst(false, true, k1_dch_t, prod_t, k1_d_t, mul_eq, k1dch_le_k1d)?;
            let Some(b_lt_prod) = self.big_lt_numeral(&bound_val, &prod_val)? else {
                return Ok(None);
            };
            let val_lt_prod =
                self.ord_trans(false, true, val_t, bound_t, prod_t, val_ev, b_lt_prod)?;
            let val_lt_k1d =
                self.ord_trans(true, false, val_t, prod_t, k1_d_t, val_lt_prod, prod_le_k1d)?;
            let add1_eq = self.rem_eval_add_big(&k_val, &one_big)?;
            let sym_add1 = self.symmetry(int, k_add_1, k1_t, add1_eq);
            let kadd1_d_t = self.binary_terms(BinaryOp::Mul, k_add_1, d_t)?;
            let eq_k1d =
                self.cong_binary_decl_side(int, core.int_mul, false, d_t, k1_t, k_add_1, sym_add1);
            let val_lt_kadd1_d =
                self.ord_subst(true, false, k1_d_t, kadd1_d_t, val_t, eq_k1d, val_lt_k1d)?;
            self.app_const(
                floor_div.int_floor_div_upper,
                &[val_t, d_t, k_t, z_lt_d, val_lt_kadd1_d],
            )
        };

        if k_val == g_val {
            return Ok(Some(fd_ord));
        }
        let target_t = self.fixed_scalar_term(&witness.target)?;
        let g_t = self.fixed_scalar_term(goal_lit)?;
        if goal_lower {
            let Some(g_le_k) = self.big_le_numeral(&g_val, &k_val)? else {
                return Ok(None);
            };
            Ok(Some(self.ord_trans(
                false, false, g_t, k_t, target_t, g_le_k, fd_ord,
            )?))
        } else {
            let Some(k_le_g) = self.big_le_numeral(&k_val, &g_val)? else {
                return Ok(None);
            };
            Ok(Some(self.ord_trans(
                false, false, target_t, k_t, g_t, fd_ord, k_le_g,
            )?))
        }
    }

    /// Derive `L <= a * b` or `a * b <= U` for `BoundRoute::DirectMultiply`
    /// (`ExactIntegerMultiply`) from four corner bounds using checked `IntegerDivLaws`.
    pub(in crate::bounded_denotation) fn direct_multiply_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !defs.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum MulPolicy {
            Exact,
            Saturating,
            Wrapping,
        }
        let (scalar_type, left, right, policy) = if let ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } = &witness.target
        {
            (scalar_type, left, right, MulPolicy::Exact)
        } else if let ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } = &witness.target
            && scalar_type.is_computational()
            && scalar_type.bits().is_some()
        {
            (scalar_type, left, right, MulPolicy::Saturating)
        } else if let ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } = &witness.target
            && scalar_type.is_computational()
            && scalar_type.bits().is_some()
        {
            (scalar_type, left, right, MulPolicy::Wrapping)
        } else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_val, g_t, goal_prod_t) = if let Proposition::IntegerMathLessOrEqual(lhs, rhs) =
            goal
            && policy == MulPolicy::Exact
        {
            if matches!(rhs, IntegerMathTerm::Multiply(..))
                && let Some(literal_value) = eval_closed_math(lhs)?
            {
                (
                    true,
                    literal_value,
                    self.math_term(lhs)?,
                    self.math_term(rhs)?,
                )
            } else if matches!(lhs, IntegerMathTerm::Multiply(..))
                && let Some(literal_value) = eval_closed_math(rhs)?
            {
                (
                    false,
                    literal_value,
                    self.math_term(rhs)?,
                    self.math_term(lhs)?,
                )
            } else {
                return Ok(None);
            }
        } else if let Proposition::LessOrEqual(lhs, rhs) = goal {
            if rhs == &witness.target
                && let Some((ty, literal_value)) = lhs.integer_big()
                && ty == *scalar_type
            {
                (
                    true,
                    literal_value,
                    self.fixed_scalar_term(lhs)?,
                    self.fixed_scalar_term(rhs)?,
                )
            } else if lhs == &witness.target
                && let Some((ty, literal_value)) = rhs.integer_big()
                && ty == *scalar_type
            {
                (
                    false,
                    literal_value,
                    self.fixed_scalar_term(rhs)?,
                    self.fixed_scalar_term(lhs)?,
                )
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        };
        let e0 = self.fst(root_ev);
        let t1 = self.snd(root_ev);
        let e1 = self.fst(t1);
        let t2 = self.snd(t1);
        let e2 = self.fst(t2);
        let e3 = self.snd(t2);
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
            self.four_corner_endpoint(left, lp_lo, le_lo, true, scalar_type)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, scalar_type)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, scalar_type)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, scalar_type)?,
        )
        else {
            return Ok(None);
        };
        let (core, _, mul_laws) = self.ensure_integer_mul_laws()?;
        let int = self.constant(core.int);
        let dividend_term = self.fixed_scalar_term(left)?;
        let divisor_term = self.fixed_scalar_term(right)?;
        let prod = self.binary_terms(BinaryOp::Mul, dividend_term, divisor_term)?;
        let corners = [
            (&left_lo, left_lo_t, &right_lo, right_lo_t),
            (&left_lo, left_lo_t, &right_hi, right_hi_t),
            (&left_hi, left_hi_t, &right_lo, right_lo_t),
            (&left_hi, left_hi_t, &right_hi, right_hi_t),
        ];
        let pvs = [
            left_lo.mul(&right_lo),
            left_lo.mul(&right_hi),
            left_hi.mul(&right_lo),
            left_hi.mul(&right_hi),
        ];
        if policy == MulPolicy::Wrapping {
            let min_val = pvs.iter().min().expect("four product corners").clone();
            let max_val = pvs.iter().max().expect("four product corners").clone();
            let (Some(min_bound), Some(max_bound)) =
                (scalar_type.minimum_big(), scalar_type.maximum_big())
            else {
                return Ok(None);
            };
            if min_val < min_bound || max_val > max_bound {
                return Ok(None);
            }
            if (lower && min_val != g_val) || (!lower && max_val != g_val) {
                return Ok(None);
            }
            let min_t = self.math_literal(min_val.clone())?;
            let max_t = self.math_literal(max_val.clone())?;
            if (lower && !self.arena.structurally_equal(min_t, g_t))
                || (!lower && !self.arena.structurally_equal(max_t, g_t))
            {
                return Ok(None);
            }
            let mut lower_evs = [min_t; 4];
            let mut upper_evs = [max_t; 4];
            let mut seen = [(min_t, min_t, min_t, max_t); 4];
            let mut seen_len = 0usize;
            for (idx, ((xv, xt, yv, yt), pv)) in corners.into_iter().zip(pvs.iter()).enumerate() {
                if let Some(&(_, _, lev, uev)) = seen[..seen_len]
                    .iter()
                    .find(|&&(cxt, cyt, _, _)| cxt == xt && cyt == yt)
                {
                    lower_evs[idx] = lev;
                    upper_evs[idx] = uev;
                    continue;
                }
                let pt = self.math_literal(pv.clone())?;
                let xyt = self.binary_terms(BinaryOp::Mul, xt, yt)?;
                let mul_eq = self.rem_eval_mul_big(xv, yv)?;
                let sym_eq = self.symmetry(int, xyt, pt, mul_eq);
                let Some(min_le_p) = self.big_le_numeral(&min_val, pv)? else {
                    return Ok(None);
                };
                let lev = self.ord_subst(false, false, pt, xyt, min_t, sym_eq, min_le_p)?;
                let Some(p_le_max) = self.big_le_numeral(pv, &max_val)? else {
                    return Ok(None);
                };
                let uev = self.ord_subst(false, true, pt, xyt, max_t, sym_eq, p_le_max)?;
                seen[seen_len] = (xt, yt, lev, uev);
                seen_len += 1;
                lower_evs[idx] = lev;
                upper_evs[idx] = uev;
            }
            let min_le_prod = self.app_const(
                mul_laws.int_mul_interval_lower,
                &[
                    dividend_term,
                    divisor_term,
                    left_lo_t,
                    left_hi_t,
                    right_lo_t,
                    right_hi_t,
                    min_t,
                    left_lo_ev,
                    left_hi_ev,
                    right_lo_ev,
                    right_hi_ev,
                    lower_evs[0],
                    lower_evs[1],
                    lower_evs[2],
                    lower_evs[3],
                ],
            );
            let prod_le_max = self.app_const(
                mul_laws.int_mul_interval_upper,
                &[
                    dividend_term,
                    divisor_term,
                    left_lo_t,
                    left_hi_t,
                    right_lo_t,
                    right_hi_t,
                    max_t,
                    left_lo_ev,
                    left_hi_ev,
                    right_lo_ev,
                    right_hi_ev,
                    upper_evs[0],
                    upper_evs[1],
                    upper_evs[2],
                    upper_evs[3],
                ],
            );
            let Some((wrapped, wrap_eq)) = self.wrap_range_identity(
                *scalar_type,
                prod,
                &min_val,
                min_t,
                min_le_prod,
                &max_val,
                max_t,
                prod_le_max,
            )?
            else {
                return Ok(None);
            };
            if !self.arena.structurally_equal(goal_prod_t, wrapped) {
                return Ok(None);
            }
            let sym_wrap = self.symmetry(int, wrapped, prod, wrap_eq);
            return self
                .ord_subst(
                    false,
                    !lower,
                    prod,
                    wrapped,
                    g_t,
                    sym_wrap,
                    if lower { min_le_prod } else { prod_le_max },
                )
                .map(Some);
        }
        let (raw_val, raw_t, sat_bounds) = if policy == MulPolicy::Saturating {
            let ep = if lower {
                pvs.iter().min()
            } else {
                pvs.iter().max()
            }
            .expect("four product corners")
            .clone();
            let (Some(min_bound), Some(max_bound)) =
                (scalar_type.minimum_big(), scalar_type.maximum_big())
            else {
                return Ok(None);
            };
            let clamped = if ep < min_bound {
                &min_bound
            } else if ep > max_bound {
                &max_bound
            } else {
                &ep
            };
            if clamped != &g_val {
                return Ok(None);
            }
            let lo_t = self.math_literal(min_bound.clone())?;
            let hi_t = self.math_literal(max_bound.clone())?;
            let clamped_prod = self.clamp_range_term(lo_t, hi_t, prod)?;
            if !self.arena.structurally_equal(goal_prod_t, clamped_prod) {
                return Ok(None);
            }
            let ep_t = self.math_literal(ep.clone())?;
            (
                ep,
                ep_t,
                Some((min_bound, max_bound, lo_t, hi_t, clamped_prod)),
            )
        } else {
            if !self.arena.structurally_equal(goal_prod_t, prod) {
                return Ok(None);
            }
            if (lower && pvs.iter().any(|pv| &g_val > pv))
                || (!lower && pvs.iter().any(|pv| pv > &g_val))
            {
                return Ok(None);
            }
            (g_val.clone(), g_t, None)
        };
        let mut corner_evs = [raw_t; 4];
        let mut seen = [(raw_t, raw_t, raw_t); 4];
        let mut seen_len = 0usize;
        for (idx, ((xv, xt, yv, yt), pv)) in corners.into_iter().zip(pvs.iter()).enumerate() {
            if let Some(&(_, _, ev)) = seen[..seen_len]
                .iter()
                .find(|&&(cxt, cyt, _)| cxt == xt && cyt == yt)
            {
                corner_evs[idx] = ev;
                continue;
            }
            let pt = self.math_literal(pv.clone())?;
            let xyt = self.binary_terms(BinaryOp::Mul, xt, yt)?;
            let mul_eq = self.rem_eval_mul_big(xv, yv)?;
            let sym_eq = self.symmetry(int, xyt, pt, mul_eq);
            let ev = if lower {
                let Some(g_le_p) = self.big_le_numeral(&raw_val, pv)? else {
                    return Ok(None);
                };
                self.ord_subst(false, false, pt, xyt, raw_t, sym_eq, g_le_p)?
            } else {
                let Some(p_le_g) = self.big_le_numeral(pv, &raw_val)? else {
                    return Ok(None);
                };
                self.ord_subst(false, true, pt, xyt, raw_t, sym_eq, p_le_g)?
            };
            seen[seen_len] = (xt, yt, ev);
            seen_len += 1;
            corner_evs[idx] = ev;
        }
        let interval_decl = if lower {
            mul_laws.int_mul_interval_lower
        } else {
            mul_laws.int_mul_interval_upper
        };
        let raw_ev = self.app_const(
            interval_decl,
            &[
                dividend_term,
                divisor_term,
                left_lo_t,
                left_hi_t,
                right_lo_t,
                right_hi_t,
                raw_t,
                left_lo_ev,
                left_hi_ev,
                right_lo_ev,
                right_hi_ev,
                corner_evs[0],
                corner_evs[1],
                corner_evs[2],
                corner_evs[3],
            ],
        );
        let Some((min_bound, max_bound, lo_t, hi_t, clamped_prod)) = sat_bounds else {
            return Ok(Some(raw_ev));
        };
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let clamped_raw = self.clamp_range_term(lo_t, hi_t, raw_t)?;
        let mono_ev = if lower {
            self.app_const(
                clamp.int_clamp_range_mono,
                &[lo_t, hi_t, raw_t, prod, raw_ev],
            )
        } else {
            self.app_const(
                clamp.int_clamp_range_mono,
                &[lo_t, hi_t, prod, raw_t, raw_ev],
            )
        };
        let Some((clamped_val, clamped_t, eq_clamp)) =
            self.clamp_range_numeral_eq(&min_bound, &max_bound, &raw_val)?
        else {
            return Ok(None);
        };
        if clamped_val != g_val || !self.arena.structurally_equal(clamped_t, g_t) {
            return Ok(None);
        }
        self.ord_subst(
            false,
            lower,
            clamped_raw,
            g_t,
            clamped_prod,
            eq_clamp,
            mono_ev,
        )
        .map(Some)
    }

    /// Derive `L <= a / b` or `a / b <= U` for `BoundRoute::DirectDivision`
    /// (`ExactIntegerDivide`, `WrappingIntegerDivide`, `SaturatingIntegerDivide`)
    /// from four corner bounds using checked `IntegerDivLaws`, plus `int_wrap_range_id`
    /// or `int_clamp_range_mono` when signed wrapping/saturating wraps the quotient.
    pub(in crate::bounded_denotation) fn direct_quotient_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !defs.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum QuotKind {
            Exact,
            SignedWrap,
            SignedSat,
        }
        let is_signed_comp = |scalar_type: &IntegerType| {
            scalar_type.sign() == IntegerSign::Signed
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
        };
        let (scalar_type, left, right, kind) = if let ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } = &witness.target
        {
            (scalar_type, left, right, QuotKind::Exact)
        } else if let ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } = &witness.target
        {
            (
                scalar_type,
                left,
                right,
                if is_signed_comp(scalar_type) {
                    QuotKind::SignedWrap
                } else {
                    QuotKind::Exact
                },
            )
        } else if let ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } = &witness.target
        {
            (
                scalar_type,
                left,
                right,
                if is_signed_comp(scalar_type) {
                    QuotKind::SignedSat
                } else {
                    QuotKind::Exact
                },
            )
        } else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let Proposition::LessOrEqual(goal_left, goal_right) = goal else {
            return Ok(None);
        };
        let (lower, g_lit) = if goal_right == &witness.target {
            (true, goal_left)
        } else if goal_left == &witness.target {
            (false, goal_right)
        } else {
            return Ok(None);
        };
        let Some((g_ty, c_val)) = g_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != *scalar_type {
            return Ok(None);
        }
        let e0 = self.fst(root_ev);
        let t1 = self.snd(root_ev);
        let e1 = self.fst(t1);
        let t2 = self.snd(t1);
        let e2 = self.fst(t2);
        let e3 = self.snd(t2);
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
            self.four_corner_endpoint(left, lp_lo, le_lo, true, scalar_type)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, scalar_type)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, scalar_type)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, scalar_type)?,
        )
        else {
            return Ok(None);
        };
        let left_term = self.fixed_scalar_term(left)?;
        let right_term = self.fixed_scalar_term(right)?;
        let c_t = self.fixed_scalar_term(g_lit)?;
        let Some(quot_ord) = self.direct_quotient_core_bound(
            lower,
            &c_val,
            c_t,
            left_term,
            right_term,
            (&left_lo, left_lo_t, left_lo_ev),
            (&left_hi, left_hi_t, left_hi_ev),
            (&right_lo, right_lo_t, right_lo_ev),
            (&right_hi, right_hi_t, right_hi_ev),
        )?
        else {
            return Ok(None);
        };
        match kind {
            QuotKind::Exact => Ok(Some(quot_ord)),
            QuotKind::SignedWrap => {
                let (Some(min_bound), Some(max_bound)) =
                    (scalar_type.minimum_big(), scalar_type.maximum_big())
                else {
                    return Ok(None);
                };
                let int = self.integer_constant()?;
                let lo_t = self.math_literal(min_bound.clone())?;
                let hi_t = self.math_literal(max_bound.clone())?;
                let Some(lo_le_q) = self.direct_quotient_core_bound(
                    true,
                    &min_bound,
                    lo_t,
                    left_term,
                    right_term,
                    (&left_lo, left_lo_t, left_lo_ev),
                    (&left_hi, left_hi_t, left_hi_ev),
                    (&right_lo, right_lo_t, right_lo_ev),
                    (&right_hi, right_hi_t, right_hi_ev),
                )?
                else {
                    return Ok(None);
                };
                let Some(q_le_hi) = self.direct_quotient_core_bound(
                    false,
                    &max_bound,
                    hi_t,
                    left_term,
                    right_term,
                    (&left_lo, left_lo_t, left_lo_ev),
                    (&left_hi, left_hi_t, left_hi_ev),
                    (&right_lo, right_lo_t, right_lo_ev),
                    (&right_hi, right_hi_t, right_hi_ev),
                )?
                else {
                    return Ok(None);
                };
                let quot_t = self.int_quot_terms(left_term, right_term)?;
                let Some((wrap_t, wrap_eq)) = self.wrap_range_identity(
                    *scalar_type,
                    quot_t,
                    &min_bound,
                    lo_t,
                    lo_le_q,
                    &max_bound,
                    hi_t,
                    q_le_hi,
                )?
                else {
                    return Ok(None);
                };
                let sym_wrap = self.symmetry(int, wrap_t, quot_t, wrap_eq);
                self.ord_subst(false, !lower, quot_t, wrap_t, c_t, sym_wrap, quot_ord)
                    .map(Some)
            }
            QuotKind::SignedSat => {
                let (Some(min_bound), Some(max_bound)) =
                    (scalar_type.minimum_big(), scalar_type.maximum_big())
                else {
                    return Ok(None);
                };
                let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                let lo_t = self.math_literal(min_bound.clone())?;
                let hi_t = self.math_literal(max_bound.clone())?;
                let quot_t = self.int_quot_terms(left_term, right_term)?;
                let clamped_ord = if lower {
                    self.app_const(
                        clamp_laws.int_clamp_range_mono,
                        &[lo_t, hi_t, c_t, quot_t, quot_ord],
                    )
                } else {
                    self.app_const(
                        clamp_laws.int_clamp_range_mono,
                        &[lo_t, hi_t, quot_t, c_t, quot_ord],
                    )
                };
                let Some((clamped_val, clamped_t, clamped_eq)) =
                    self.clamp_range_numeral_eq(&min_bound, &max_bound, &c_val)?
                else {
                    return Ok(None);
                };
                if clamped_val != c_val {
                    return Ok(None);
                }
                let clamp_c_t = self.clamp_range_term(lo_t, hi_t, c_t)?;
                let clamp_q_t = self.clamp_range_term(lo_t, hi_t, quot_t)?;
                self.ord_subst(
                    false,
                    lower,
                    clamp_c_t,
                    clamped_t,
                    clamp_q_t,
                    clamped_eq,
                    clamped_ord,
                )
                .map(Some)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn direct_quotient_core_bound(
        &mut self,
        lower: bool,
        c_val: &BigInt,
        c_t: TermHandle,
        a: TermHandle,
        b: TermHandle,
        left_lo_corner: (&BigInt, TermHandle, TermHandle),
        left_hi_corner: (&BigInt, TermHandle, TermHandle),
        right_lo_corner: (&BigInt, TermHandle, TermHandle),
        right_hi_corner: (&BigInt, TermHandle, TermHandle),
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (left_lo, left_lo_t, left_lo_ev) = left_lo_corner;
        let (left_hi, left_hi_t, left_hi_ev) = left_hi_corner;
        let (right_lo, right_lo_t, right_lo_ev) = right_lo_corner;
        let (right_hi, right_hi_t, right_hi_ev) = right_hi_corner;
        let zero_big = BigInt::zero();
        let one_big = BigInt::from_i64(1);
        let neg_one_big = BigInt::from_i64(-1);
        let right_pos = if *right_lo > zero_big {
            true
        } else if right_hi.is_negative() {
            false
        } else {
            return Ok(None);
        };

        let strict_case = if !lower {
            !c_val.is_negative()
        } else {
            c_val.is_negative() || c_val.is_zero()
        };
        let a_on_left = right_pos != lower;
        let k_val = if !strict_case {
            c_val.clone()
        } else if !lower {
            c_val.add(&one_big)
        } else {
            c_val.sub(&one_big)
        };
        let k_pos = !k_val.is_negative();
        let use_right_hi = k_pos != a_on_left;
        let (b_ep, b_ep_t, b_ep_ev) = if use_right_hi {
            (right_hi, right_hi_t, right_hi_ev)
        } else {
            (right_lo, right_lo_t, right_lo_ev)
        };
        let prod = k_val.mul(b_ep);
        let valid = match (a_on_left, strict_case) {
            (true, false) => left_hi <= &prod,
            (true, true) => left_hi < &prod,
            (false, false) => &prod <= left_lo,
            (false, true) => &prod < left_lo,
        };
        if !valid {
            return Ok(None);
        }

        let (core, _, mul_laws, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let div_sign_ev = if right_pos {
            let Some(one_le_rlo) = self.big_le_numeral(&one_big, right_lo)? else {
                return Ok(None);
            };
            self.ord_trans(false, false, one, right_lo_t, b, one_le_rlo, right_lo_ev)?
        } else {
            let neg_one = self.app_const1(core.int_neg, one);
            let Some(rhi_le_n1) = self.big_le_numeral(right_hi, &neg_one_big)? else {
                return Ok(None);
            };
            self.ord_trans(false, false, b, right_hi_t, neg_one, right_hi_ev, rhi_le_n1)?
        };
        let c_sign_ev = if strict_case {
            let ev = if !lower {
                self.big_le_numeral(&zero_big, c_val)?
            } else {
                self.big_le_numeral(c_val, &zero_big)?
            };
            let Some(ev) = ev else {
                return Ok(None);
            };
            Some(ev)
        } else {
            None
        };

        let k_t = if strict_case {
            self.math_literal(k_val.clone())?
        } else {
            c_t
        };
        let prod_t = self.math_literal(prod.clone())?;
        let mul_eq = self.rem_eval_mul_big(&k_val, b_ep)?;
        let k_bep = self.binary_terms(BinaryOp::Mul, k_t, b_ep_t)?;
        let k_b = self.binary_terms(BinaryOp::Mul, k_t, b)?;
        let sym_eq = self.symmetry(int, k_bep, prod_t, mul_eq);
        let mul_step = if k_pos {
            let Some(zero_le_k) = self.big_le_numeral(&zero_big, &k_val)? else {
                return Ok(None);
            };
            let (m_lo, m_hi) = if use_right_hi {
                (b, right_hi_t)
            } else {
                (right_lo_t, b)
            };
            self.app_const(
                mul_laws.int_mul_le_mono_left,
                &[k_t, m_lo, m_hi, zero_le_k, b_ep_ev],
            )
        } else {
            let Some(k_le_n1) = self.big_le_numeral(&k_val, &neg_one_big)? else {
                return Ok(None);
            };
            let (m_lo, m_hi) = if use_right_hi {
                (b, right_hi_t)
            } else {
                (right_lo_t, b)
            };
            self.int_mul_le_anti_left(k_t, m_lo, m_hi, b_ep_ev, k_le_n1)?
        };

        let rel_kb = if a_on_left {
            let Some(hi_rel_prod) = (if strict_case {
                self.big_lt_numeral(left_hi, &prod)?
            } else {
                self.big_le_numeral(left_hi, &prod)?
            }) else {
                return Ok(None);
            };
            let hi_rel_kbep = self.ord_subst(
                strict_case,
                false,
                prod_t,
                k_bep,
                left_hi_t,
                sym_eq,
                hi_rel_prod,
            )?;
            let a_rel_kbep = self.ord_trans(
                false,
                strict_case,
                a,
                left_hi_t,
                k_bep,
                left_hi_ev,
                hi_rel_kbep,
            )?;
            self.ord_trans(strict_case, false, a, k_bep, k_b, a_rel_kbep, mul_step)?
        } else {
            let Some(prod_rel_lo) = (if strict_case {
                self.big_lt_numeral(&prod, left_lo)?
            } else {
                self.big_le_numeral(&prod, left_lo)?
            }) else {
                return Ok(None);
            };
            let kbep_rel_lo = self.ord_subst(
                strict_case,
                true,
                prod_t,
                k_bep,
                left_lo_t,
                sym_eq,
                prod_rel_lo,
            )?;
            let kb_rel_lo = self.ord_trans(
                false,
                strict_case,
                k_b,
                k_bep,
                left_lo_t,
                mul_step,
                kbep_rel_lo,
            )?;
            self.ord_trans(strict_case, false, k_b, left_lo_t, a, kb_rel_lo, left_lo_ev)?
        };

        if let Some(c_sign_ev) = c_sign_ev {
            let (c_expr, adj_eq) = if !lower {
                (
                    self.binary_terms(BinaryOp::Add, c_t, one)?,
                    self.rem_succ_applied_big(c_val)?,
                )
            } else {
                (
                    self.binary_terms(BinaryOp::Sub, c_t, one)?,
                    self.rem_nonpos_sub_one_eq(c_val)?,
                )
            };
            let c_expr_b = self.binary_terms(BinaryOp::Mul, c_expr, b)?;
            let sym_adj = self.symmetry(int, c_expr, k_t, adj_eq);
            let mul_k_eq =
                self.cong_binary_decl_side(int, core.int_mul, false, b, k_t, c_expr, sym_adj);
            let rel_expr = self.ord_subst(true, !a_on_left, k_b, c_expr_b, a, mul_k_eq, rel_kb)?;
            let law_decl = match (right_pos, lower) {
                (true, false) => div_laws.int_quot_bound_pos_upper_strict,
                (true, true) => div_laws.int_quot_bound_pos_lower_strict,
                (false, false) => div_laws.int_quot_bound_neg_upper_strict,
                (false, true) => div_laws.int_quot_bound_neg_lower_strict,
            };
            Ok(Some(self.app_const(
                law_decl,
                &[b, a, c_t, c_sign_ev, div_sign_ev, rel_expr],
            )))
        } else {
            let law_decl = match (right_pos, lower) {
                (true, false) => div_laws.int_quot_bound_pos_upper,
                (true, true) => div_laws.int_quot_bound_pos_lower,
                (false, false) => div_laws.int_quot_bound_neg_upper,
                (false, true) => div_laws.int_quot_bound_neg_lower,
            };
            Ok(Some(
                self.app_const(law_decl, &[b, a, c_t, div_sign_ev, rel_kb]),
            ))
        }
    }

    /// Build `int_double`/`int_odd` (and outer `int_neg` if negative) directly for any `BigInt`.
    pub(super) fn rem_applied_signed_big(
        &mut self,
        value: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let abs_t = self.rem_applied_big(&value.abs())?;
        if value.is_negative() {
            let (core, _) = self.integer_bitwise_ops()?;
            Ok(self.app_const1(core.int_neg, abs_t))
        } else {
            Ok(abs_t)
        }
    }

    /// Prove `Id Int (int_add applied_signed(a) applied_signed(b)) applied_signed(a + b)`
    /// for arbitrary signed `BigInt`s with zero assumptions.
    pub(in crate::bounded_denotation) fn rem_eval_add_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        if a.is_zero() {
            let b_s = self.rem_applied_signed_big(b)?;
            return Ok(self.app_const1(order.int_add_zero_left, b_s));
        }
        if b.is_zero() {
            let a_s = self.rem_applied_signed_big(a)?;
            return Ok(self.app_const1(order.int_add_zero_right, a_s));
        }
        if !a.is_negative() && !b.is_negative() {
            return self.rem_eval_add_applied_big(a, b);
        }
        let int = self.constant(core.int);
        let neg_fn = self.constant(core.int_neg);
        match (a.is_negative(), b.is_negative()) {
            (false, false) => unreachable!(),
            (true, true) => {
                let a_abs = a.abs();
                let b_abs = b.abs();
                let (a_app, b_app, s_app, pos_eq) =
                    self.rem_eval_add_applied_big_inner(&a_abs, &b_abs)?;
                let a_s = self.app(neg_fn, a_app);
                let b_s = self.app(neg_fn, b_app);
                let ab_add = self.binary_terms(BinaryOp::Add, a_app, b_app)?;
                let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                let s1 = self.app(neg_fn, ab_add);
                let s2 = self.app(neg_fn, s_app);
                let neg_add_app = self.app_const2(order.int_neg_add, a_app, b_app);
                let e1 = self.symmetry(int, s1, s0, neg_add_app);
                let e2 = self.cong_unary(int, neg_fn, ab_add, s_app, pos_eq);
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (false, true) => {
                let b_abs = b.abs();
                if *a == b_abs {
                    let a_s = self.rem_applied_big(a)?;
                    return Ok(self.app_const1(order.int_add_neg_right, a_s));
                }
                let add_fn = self.constant(core.int_add);
                if *a > b_abs {
                    let difference = a.sub(&b_abs);
                    let (d_app, b_app, a_s, eq_db) =
                        self.rem_eval_add_applied_big_inner(&difference, &b_abs)?;
                    let b_s = self.app(neg_fn, b_app);
                    let db = self.binary_terms(BinaryOp::Add, d_app, b_app)?;
                    let sym_db = self.symmetry(int, db, a_s, eq_db);
                    let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                    let s1 = self.binary_terms(BinaryOp::Add, db, b_s)?;
                    let e1 = self.cong_binary_side(int, add_fn, false, b_s, a_s, db, sym_db);
                    let (_, _, clamp) = self.integer_clamp_laws()?;
                    let sub_db = self.binary_terms(BinaryOp::Sub, db, b_app)?;
                    let def_eq = self.app_const2(clamp.int_sub_def_eq, db, b_app);
                    let sym_def = self.symmetry(int, sub_db, s1, def_eq);
                    let e2 = self.app_const2(bw_laws.int_sub_add_cancel_right, d_app, b_app);
                    let s1_eq_d = self.transitivity(int, s1, sub_db, d_app, sym_def, e2);
                    Ok(self.transitivity(int, s0, s1, d_app, e1, s1_eq_d))
                } else {
                    let zero = self.constant(core.int_zero);
                    let difference = b_abs.sub(a);
                    let (a_s, d_app, b_app, eq_ad) =
                        self.rem_eval_add_applied_big_inner(a, &difference)?;
                    let b_s = self.app(neg_fn, b_app);
                    let ad = self.binary_terms(BinaryOp::Add, a_s, d_app)?;
                    let sym_ad = self.symmetry(int, ad, b_app, eq_ad);
                    let neg_a = self.app(neg_fn, a_s);
                    let neg_d = self.app(neg_fn, d_app);
                    let neg_ad = self.app(neg_fn, ad);
                    let na_nd = self.binary_terms(BinaryOp::Add, neg_a, neg_d)?;
                    let nb_eq_nad = self.cong_unary(int, neg_fn, b_app, ad, sym_ad);
                    let nad_eq_nand = self.app_const2(order.int_neg_add, a_s, d_app);
                    let nb_eq = self.transitivity(int, b_s, neg_ad, na_nd, nb_eq_nad, nad_eq_nand);
                    let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                    let s1 = self.binary_terms(BinaryOp::Add, a_s, na_nd)?;
                    let a_na = self.binary_terms(BinaryOp::Add, a_s, neg_a)?;
                    let s2 = self.binary_terms(BinaryOp::Add, a_na, neg_d)?;
                    let s3 = self.binary_terms(BinaryOp::Add, zero, neg_d)?;
                    let e01 = self.cong_binary_side(int, add_fn, true, a_s, b_s, na_nd, nb_eq);
                    let assoc_app = self.app_const(order.int_add_assoc, &[a_s, neg_a, neg_d]);
                    let e12 = self.symmetry(int, s2, s1, assoc_app);
                    let ana_eq_0 = self.app_const1(order.int_add_neg_right, a_s);
                    let e23 =
                        self.cong_binary_side(int, add_fn, false, neg_d, a_na, zero, ana_eq_0);
                    let e34 = self.app_const1(order.int_add_zero_left, neg_d);
                    let t1 = self.transitivity(int, s0, s1, s2, e01, e12);
                    let t2 = self.transitivity(int, s0, s2, s3, t1, e23);
                    Ok(self.transitivity(int, s0, s3, neg_d, t2, e34))
                }
            }
            (true, false) => {
                let a_s = self.rem_applied_signed_big(a)?;
                let b_s = self.rem_applied_big(b)?;
                let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                let s1 = self.binary_terms(BinaryOp::Add, b_s, a_s)?;
                let sum = a.add(b);
                let s2 = self.rem_applied_signed_big(&sum)?;
                let e1 = self.app_const2(order.int_add_comm, a_s, b_s);
                let e2 = self.rem_eval_add_big(b, a)?;
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
        }
    }

    /// Prove `Id Int (int_sub applied_signed(a) applied_signed(b)) applied_signed(a - b)`
    /// for arbitrary signed `BigInt`s with zero assumptions.
    pub(in crate::bounded_denotation) fn rem_eval_sub_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, clamp) = self.integer_clamp_laws()?;
        let int = self.constant(core.int);
        let a_s = self.rem_applied_signed_big(a)?;
        let b_s = self.rem_applied_signed_big(b)?;
        let sub_ab = self.binary_terms(BinaryOp::Sub, a_s, b_s)?;
        let neg_b_s = self.app_const1(core.int_neg, b_s);
        let add_a_neg_b = self.binary_terms(BinaryOp::Add, a_s, neg_b_s)?;
        let def_eq = self.app_const2(clamp.int_sub_def_eq, a_s, b_s);
        let (diff_s, add_eq) = if b.is_zero() {
            let zero = self.constant(core.int_zero);
            let s1 = self.binary_terms(BinaryOp::Add, a_s, zero)?;
            let nz_eq = self.constant(order.int_negate_zero);
            let e1 = self.cong_binary_decl_side(int, core.int_add, true, a_s, neg_b_s, zero, nz_eq);
            let e2 = self.app_const1(order.int_add_zero_right, a_s);
            (a_s, self.transitivity(int, add_a_neg_b, s1, a_s, e1, e2))
        } else if !b.is_negative() {
            let diff = a.sub(b);
            let diff_s = self.rem_applied_signed_big(&diff)?;
            (diff_s, self.rem_eval_add_big(a, &b.negate())?)
        } else {
            let diff = a.sub(b);
            let diff_s = self.rem_applied_signed_big(&diff)?;
            let b_abs = b.abs();
            let b_app = self.rem_applied_big(&b_abs)?;
            let s1 = self.binary_terms(BinaryOp::Add, a_s, b_app)?;
            let nn_eq = self.app_const1(order.int_neg_neg, b_app);
            let e1 =
                self.cong_binary_decl_side(int, core.int_add, true, a_s, neg_b_s, b_app, nn_eq);
            let e2 = self.rem_eval_add_big(a, &b_abs)?;
            (
                diff_s,
                self.transitivity(int, add_a_neg_b, s1, diff_s, e1, e2),
            )
        };
        Ok(self.transitivity(int, sub_ab, add_a_neg_b, diff_s, def_eq, add_eq))
    }

    /// Derive `a + c < b + c` from `a < b` using checked `IntegerOrderLaws`.
    pub(super) fn int_add_lt_mono_right(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        c: TermHandle,
        a_lt_b: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let a1_le_b = self.app_const(order.int_lt_to_add_one_le, &[a, b, a_lt_b]);
        let a1 = self.binary_terms(BinaryOp::Add, a, one)?;
        let c_le_c = self.le_refl(c)?;
        let a1c_le_bc =
            self.app_const(order.int_add_monotone_both, &[a1, b, c, c, a1_le_b, c_le_c]);
        let a1c = self.binary_terms(BinaryOp::Add, a1, c)?;
        let one_c = self.binary_terms(BinaryOp::Add, one, c)?;
        let c_one = self.binary_terms(BinaryOp::Add, c, one)?;
        let a_1c = self.binary_terms(BinaryOp::Add, a, one_c)?;
        let a_c1 = self.binary_terms(BinaryOp::Add, a, c_one)?;
        let ac = self.binary_terms(BinaryOp::Add, a, c)?;
        let ac1 = self.binary_terms(BinaryOp::Add, ac, one)?;
        let bc = self.binary_terms(BinaryOp::Add, b, c)?;
        let e1 = self.app_const(order.int_add_assoc, &[a, one, c]);
        let comm_1c = self.app_const2(order.int_add_comm, one, c);
        let e2 = self.cong_binary_decl_side(int, core.int_add, true, a, one_c, c_one, comm_1c);
        let assoc_ac1 = self.app_const(order.int_add_assoc, &[a, c, one]);
        let e3 = self.symmetry(int, ac1, a_c1, assoc_ac1);
        let t12 = self.transitivity(int, a1c, a_1c, a_c1, e1, e2);
        let eq = self.transitivity(int, a1c, a_c1, ac1, t12, e3);
        let ac1_le_bc = self.ord_subst(false, true, a1c, ac1, bc, eq, a1c_le_bc)?;
        Ok(self.app_const(order.int_add_one_le_to_lt, &[ac, bc, ac1_le_bc]))
    }

    /// Prove `Id Int (nat_pow2 k_nat) applied(2^k)` in `O(k)` zero-conversion steps.
    pub(super) fn rem_pow2_eq_big(
        &mut self,
        k: usize,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let succ = self.constant(core.nat_succ);
        let zero_bin = self.binary_term(false, 0)?;
        let one_lit = self.app_const1(core.int_odd, zero_bin);
        let mut cur_nat = self.constant(core.nat_zero);
        let mut cur_lit = one_lit;
        let mut cur_eq = self.refl(int, one_lit);
        let step_fn = self.constant(bw_laws.int_pow2_step);
        for _ in 0..k {
            let next_lit = self.app(dbl, cur_lit);
            let eq_next = self.refl(int, next_lit);
            cur_eq = self
                .arena
                .apply_arguments(step_fn, &[cur_nat, cur_lit, next_lit, cur_eq, eq_next]);
            cur_nat = self.app(succ, cur_nat);
            cur_lit = next_lit;
        }
        Ok((cur_nat, cur_lit, cur_eq))
    }

    /// Prove `Id Int (int_wrap_range lo modulus exact_t) exact_t` for `exact_t = operand ± raw_val`
    /// using carrier bounds, optional headroom conjunction premises, and an optional current bound
    /// on `operand`.
    pub(super) fn prove_wrap_no_wrap_eq(
        &mut self,
        ity: IntegerType,
        operand: &ScalarTerm,
        raw_val: &BigInt,
        is_sub: bool,
        extra_evidences: &[(&Proposition, TermHandle)],
        current_bound: Option<(bool, bool, &BigInt, TermHandle)>,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big()) else {
            return Ok(None);
        };
        let delta = if is_sub {
            raw_val.negate()
        } else {
            raw_val.clone()
        };
        let (_, order) = self.ensure_integer_order_laws()?;

        // Find lower bound `op_lo_val <= op_t` with `op_lo_val + delta >= lo`.
        let op_lo = if !delta.is_negative() {
            let (_, ev) = self.carrier_bound(operand, true, &ity)?;
            Some((min_bound.clone(), ev))
        } else if let Some((bound_value, ev)) = extra_evidences.iter().find_map(|(prop, ev)| {
            let Proposition::LessOrEqual(left_term, right_term) = prop else {
                return None;
            };
            if right_term != operand {
                return None;
            }
            let (value_type, literal_value) = left_term.integer_big()?;
            (value_type == ity && literal_value.add(&delta) >= min_bound)
                .then_some((literal_value, *ev))
        }) {
            Some((bound_value, ev))
        } else if let Some((true, strict, cur_val, cur_ev)) = current_bound
            && cur_val.add(&delta) >= min_bound
        {
            let le_ev = if strict {
                let op_t = self.fixed_scalar_term(operand)?;
                let cv_t = self.math_literal(cur_val.clone())?;
                self.app_const(order.int_lt_to_le, &[cv_t, op_t, cur_ev])
            } else {
                cur_ev
            };
            Some((cur_val.clone(), le_ev))
        } else {
            None
        };
        let Some((op_lo_val, op_lo_ev)) = op_lo else {
            return Ok(None);
        };

        // Find upper bound `op_t <= op_hi_val` with `op_hi_val + delta <= hi`.
        let op_hi = if delta.is_negative() || delta.is_zero() {
            let (_, ev) = self.carrier_bound(operand, false, &ity)?;
            Some((max_bound.clone(), ev))
        } else if let Some((bound_value, ev)) = extra_evidences.iter().find_map(|(prop, ev)| {
            let Proposition::LessOrEqual(left_term, right_term) = prop else {
                return None;
            };
            if left_term != operand {
                return None;
            }
            let (value_type, literal_value) = right_term.integer_big()?;
            (value_type == ity && literal_value.add(&delta) <= max_bound)
                .then_some((literal_value, *ev))
        }) {
            Some((bound_value, ev))
        } else if let Some((false, strict, cur_val, cur_ev)) = current_bound
            && cur_val.add(&delta) <= max_bound
        {
            let le_ev = if strict {
                let op_t = self.fixed_scalar_term(operand)?;
                let cv_t = self.math_literal(cur_val.clone())?;
                self.app_const(order.int_lt_to_le, &[op_t, cv_t, cur_ev])
            } else {
                cur_ev
            };
            Some((cur_val.clone(), le_ev))
        } else {
            None
        };
        let Some((op_hi_val, op_hi_ev)) = op_hi else {
            return Ok(None);
        };

        let op_t = self.fixed_scalar_term(operand)?;
        let raw_t = self.math_literal(raw_val.clone())?;
        let op_kind = if is_sub { BinaryOp::Sub } else { BinaryOp::Add };
        let exact_t = self.binary_terms(op_kind, op_t, raw_t)?;
        let raw_le_raw = self.le_refl(raw_t)?;

        let minimum_value = op_lo_val.add(&delta);
        let maximum_value = op_hi_val.add(&delta);
        let min_t = self.math_literal(minimum_value.clone())?;
        let max_t = self.math_literal(maximum_value.clone())?;
        let op_lo_t = self.math_literal(op_lo_val.clone())?;
        let op_hi_t = self.math_literal(op_hi_val.clone())?;
        let mono_decl = if is_sub {
            order.int_sub_monotone_antitone
        } else {
            order.int_add_monotone_both
        };
        let lo_op_raw = self.binary_terms(op_kind, op_lo_t, raw_t)?;
        let hi_op_raw = self.binary_terms(op_kind, op_hi_t, raw_t)?;
        let raw_min_le = self.app_const(
            mono_decl,
            &[op_lo_t, op_t, raw_t, raw_t, op_lo_ev, raw_le_raw],
        );
        let raw_le_max = self.app_const(
            mono_decl,
            &[op_t, op_hi_t, raw_t, raw_t, op_hi_ev, raw_le_raw],
        );
        let (eq_min, eq_max) = if is_sub {
            (
                self.rem_eval_sub_big(&op_lo_val, raw_val)?,
                self.rem_eval_sub_big(&op_hi_val, raw_val)?,
            )
        } else {
            (
                self.rem_eval_add_big(&op_lo_val, raw_val)?,
                self.rem_eval_add_big(&op_hi_val, raw_val)?,
            )
        };
        let min_le_exact =
            self.ord_subst(false, true, lo_op_raw, min_t, exact_t, eq_min, raw_min_le)?;
        let exact_le_max =
            self.ord_subst(false, false, hi_op_raw, max_t, exact_t, eq_max, raw_le_max)?;
        let Some((_, wrap_eq)) = self.wrap_range_identity(
            ity,
            exact_t,
            &minimum_value,
            min_t,
            min_le_exact,
            &maximum_value,
            max_t,
            exact_le_max,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(wrap_eq))
    }
}
