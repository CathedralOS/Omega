// Derives `IntegerBitwiseLiteralWithinPrefix` bounds for bitwise AND/OR over a
// shared binary prefix directly in the checked mathematical kernel in
// `O(bit_length)` zero-conversion steps without rule assumptions.

use super::*;

impl Denotation {
    fn bw_nat_literal(
        &mut self,
        successor_count: usize,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _) = self.integer_bitwise_ops()?;
        let mut natural_term = self.constant(core.nat_zero);
        let successor_constructor = self.constant(core.nat_succ);
        for _ in 0..successor_count {
            natural_term = self.app(successor_constructor, natural_term);
        }
        Ok(natural_term)
    }

    fn bw_eval_add_u128(&mut self, a: u128, b: u128) -> Result<TermHandle, BoundedDenotationError> {
        let _ = a.checked_add(b).ok_or(BoundedDenotationError::Unsupported(
            "u128 addition overflow",
        ))?;
        Ok(self.rem_eval_add_applied_u128_inner(a, b)?.3)
    }

    /// Prove `0 <= applied_u128(a)` in `O(bit_length)` zero-conversion steps.
    fn bw_nonneg_u128(&mut self, a: u128) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let zero = self.binary_term(false, 0)?;
        if a == 0 {
            return Ok(self.app_const1(order.int_le_refl, zero));
        }
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        let bits = u128::BITS - a.leading_zeros();
        let mut cur_t = zero;
        let mut cur_ev = self.app_const1(order.int_le_refl, zero);
        for shift in (0..bits).rev() {
            let is_odd = ((a >> shift) & 1) != 0;
            let next_t = self.app(if is_odd { odd } else { dbl }, cur_t);
            let step_declaration = if is_odd {
                bw_laws.int_odd_nonneg
            } else {
                bw_laws.int_double_nonneg
            };
            let eq = self.refl(int, next_t);
            cur_ev = self.app_const(step_declaration, &[cur_t, next_t, eq, cur_ev]);
            cur_t = next_t;
        }
        Ok(cur_ev)
    }

    /// Prove `Id Int (nat_pow2 k_nat) (applied_u128 (1 << k))` in `O(k)` zero-conversion steps.
    fn bw_pow2_eq_lit(&mut self, k: usize) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let one_lit = self.applied_binary_u128(1)?;
        let mut cur_nat = self.constant(core.nat_zero);
        let mut cur_lit = one_lit;
        let mut cur_eq = self.refl(int, one_lit);
        let succ = self.constant(core.nat_succ);
        for _ in 0..k {
            let next_lit = self.app(dbl, cur_lit);
            let eq_next = self.refl(int, next_lit);
            cur_eq = self.app_const(
                bw_laws.int_pow2_step,
                &[cur_nat, cur_lit, next_lit, cur_eq, eq_next],
            );
            cur_nat = self.app(succ, cur_nat);
            cur_lit = next_lit;
        }
        Ok(cur_eq)
    }

    /// Prove `Id Int (int_mul (applied_u128 a) (nat_pow2 k_nat)) (applied_u128 (a << k))`
    /// in `O(k)` zero-conversion steps.
    fn bw_eval_mul_pow2(
        &mut self,
        a: u128,
        k: usize,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _, mul, pow2, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let at = self.applied_binary_u128(a)?;
        let k_nat = self.bw_nat_literal(k)?;
        let pk = self.app_const1(pow2.nat_pow2, k_nat);
        if a == 0 {
            return Ok(self.app_const1(mul.int_mul_zero_left, pk));
        }
        let mut cur_lit = at;
        let mut cur_nat = self.constant(core.nat_zero);
        let mut cur_eq = self.app_const1(bw_laws.int_mul_pow2_zero, at);
        let succ = self.constant(core.nat_succ);
        for _ in 0..k {
            let next_lit = self.app(dbl, cur_lit);
            let eq_next = self.refl(int, next_lit);
            cur_eq = self.app_const(
                bw_laws.int_mul_pow2_step,
                &[at, cur_nat, cur_lit, next_lit, cur_eq, eq_next],
            );
            cur_lit = next_lit;
            cur_nat = self.app(succ, cur_nat);
        }
        Ok(cur_eq)
    }

    /// Prove `Id Int (int_{and,or} (applied_u128 a) (applied_u128 b)) (applied_u128 (a op b))`
    /// in `O(bit_length)` zero-conversion steps.
    fn bw_eval_nonneg_op(
        &mut self,
        is_and: bool,
        a: u128,
        b: u128,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let at = self.applied_binary_u128(a)?;
        let bt = self.applied_binary_u128(b)?;
        let zero_left = if is_and {
            bw_laws.int_and_zero_left
        } else {
            bw_laws.int_or_zero_left
        };
        let zero_right = if is_and {
            bw_laws.int_and_zero_right
        } else {
            bw_laws.int_or_zero_right
        };
        if a == 0 {
            return Ok(self.app_const1(zero_left, bt));
        }
        if b == 0 {
            return Ok(self.app_const1(zero_right, at));
        }

        let common_bits = (u128::BITS - a.leading_zeros()).min(u128::BITS - b.leading_zeros());
        let (ta, tb) = if common_bits == u128::BITS {
            (0, 0)
        } else {
            (a >> common_bits, b >> common_bits)
        };
        let zero = self.binary_term(false, 0)?;
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        let mut cur_res = if is_and { ta & tb } else { ta | tb };
        let mut a_hi_t = self.applied_binary_u128(ta)?;
        let mut b_hi_t = self.applied_binary_u128(tb)?;
        let mut res_hi_t = self.applied_binary_u128(cur_res)?;
        let mut cur_ha = self.bw_nonneg_u128(ta)?;
        let mut cur_hb = self.bw_nonneg_u128(tb)?;
        let mut cur_eq = if ta == 0 {
            self.app_const1(zero_left, b_hi_t)
        } else {
            self.app_const1(zero_right, a_hi_t)
        };

        for shift in (0..common_bits).rev() {
            let a_odd = ((a >> shift) & 1) != 0;
            let b_odd = ((b >> shift) & 1) != 0;
            let res_odd = if is_and {
                a_odd && b_odd
            } else {
                a_odd || b_odd
            };
            let next_res = (cur_res << 1) | u128::from(res_odd);
            let next_a_t = self.app(if a_odd { odd } else { dbl }, a_hi_t);
            let next_b_t = self.app(if b_odd { odd } else { dbl }, b_hi_t);
            let next_res_t = if next_res == 0 {
                zero
            } else {
                self.app(if res_odd { odd } else { dbl }, res_hi_t)
            };

            let eq_a = self.refl(int, next_a_t);
            let eq_b = self.refl(int, next_b_t);
            let eq_r = if next_res == 0 {
                self.constant(order.int_double_zero)
            } else {
                self.refl(int, next_res_t)
            };
            let step_declaration = match (is_and, a_odd, b_odd) {
                (true, false, false) => bw_laws.int_and_double_double,
                (true, false, true) => bw_laws.int_and_double_odd,
                (true, true, false) => bw_laws.int_and_odd_double,
                (true, true, true) => bw_laws.int_and_odd_odd,
                (false, false, false) => bw_laws.int_or_double_double,
                (false, false, true) => bw_laws.int_or_double_odd,
                (false, true, false) => bw_laws.int_or_odd_double,
                (false, true, true) => bw_laws.int_or_odd_odd,
            };
            cur_eq = self.app_const(
                step_declaration,
                &[
                    next_a_t, next_b_t, next_res_t, a_hi_t, b_hi_t, res_hi_t, eq_a, eq_b, eq_r,
                    cur_ha, cur_hb, cur_eq,
                ],
            );

            let na_decl = if a_odd {
                bw_laws.int_odd_nonneg
            } else {
                bw_laws.int_double_nonneg
            };
            let nb_decl = if b_odd {
                bw_laws.int_odd_nonneg
            } else {
                bw_laws.int_double_nonneg
            };
            cur_ha = self.app_const(na_decl, &[a_hi_t, next_a_t, eq_a, cur_ha]);
            cur_hb = self.app_const(nb_decl, &[b_hi_t, next_b_t, eq_b, cur_hb]);
            a_hi_t = next_a_t;
            b_hi_t = next_b_t;
            res_hi_t = next_res_t;
            cur_res = next_res;
        }
        Ok(cur_eq)
    }

    /// Derive `L_img <= target` or `target <= U_img` for
    /// `AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix` in the checked kernel.
    pub(super) fn bitwise_prefix_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let scalar_i128 = |term: &ScalarTerm, expected: IntegerType| -> Option<i128> {
            if let Some((ty, int_value)) = term.integer_value() {
                if ty != expected {
                    return None;
                }
                return match int_value {
                    IntegerValue::Signed(raw_value) => Some(raw_value),
                    IntegerValue::Unsigned(raw_value) => i128::try_from(raw_value).ok(),
                };
            }
            let (ty, big) = term.integer_big()?;
            (ty == expected).then(|| big.to_i128()).flatten()
        };
        fn bitwise_parts<'a>(
            term: &'a ScalarTerm,
            root: &ScalarTerm,
        ) -> Option<(IntegerType, bool, bool, &'a ScalarTerm)> {
            let (scalar_type, left, right, is_and) = if let ScalarTerm::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            } = term
            {
                (*scalar_type, left.as_ref(), right.as_ref(), true)
            } else if let ScalarTerm::IntegerBitwiseOr {
                scalar_type,
                left,
                right,
            } = term
            {
                (*scalar_type, left.as_ref(), right.as_ref(), false)
            } else {
                return None;
            };
            let (commuted, sibling) = if left == root {
                (false, right)
            } else if right == root {
                (true, left)
            } else {
                return None;
            };
            Some((scalar_type, is_and, commuted, sibling))
        }

        // 1. Extract operation (`&` or `|`), sibling literal/value, commutation, and definition equalities.
        let Some((integer_type, is_and, commuted, sibling, def_eq_info, lit_defs)) = (match defs {
            [] => bitwise_parts(&witness.target, &witness.root)
                .map(|(ty, is_and, comm, sib)| (ty, is_and, comm, sib, None, &[][..])),
            [rest @ .., (def_prop, def_ev)] => {
                let Proposition::Equal(result_term, expr) = def_prop else {
                    return Ok(None);
                };
                if result_term != &witness.target {
                    return Ok(None);
                }
                bitwise_parts(expr, &witness.root).map(|(ty, is_and, comm, sib)| {
                    (ty, is_and, comm, sib, Some((def_prop, *def_ev, expr)), rest)
                })
            }
        }) else {
            return Ok(None);
        };

        let (m_val, lit_info) = if let Some(mask_value) = scalar_i128(sibling, integer_type) {
            (mask_value, None)
        } else if let Some((lit_prop, lit_ev, lit_term)) = lit_defs.iter().find_map(|(prop, ev)| {
            let Proposition::Equal(left_term, right_term) = prop else {
                return None;
            };
            if left_term == sibling {
                Some((prop, *ev, right_term))
            } else if right_term == sibling {
                Some((prop, *ev, left_term))
            } else {
                None
            }
        }) {
            let Some(mask_value) = scalar_i128(lit_term, integer_type) else {
                return Ok(None);
            };
            (mask_value, Some((lit_prop, lit_ev, lit_term)))
        } else {
            return Ok(None);
        };
        if m_val < 0 {
            return Ok(None);
        }

        // 2. Parse `root_bound = Conjunction([mapped, other])`.
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [mapped, other] = parts.as_slice() else {
            return Ok(None);
        };
        let parse_bound = |prop: &Proposition| -> Option<(bool, i128)> {
            let Proposition::LessOrEqual(left_term, right_term) = prop else {
                return None;
            };
            let (ep, is_lower) = if right_term == &witness.root {
                (left_term, true)
            } else if left_term == &witness.root {
                (right_term, false)
            } else {
                return None;
            };
            Some((is_lower, scalar_i128(ep, integer_type)?))
        };
        let (Some((mapped_is_lower, mapped_ep)), Some((other_is_lower, other_ep))) =
            (parse_bound(mapped), parse_bound(other))
        else {
            return Ok(None);
        };
        if mapped_is_lower == other_is_lower {
            return Ok(None);
        }
        let Proposition::LessOrEqual(goal_left, goal_right) = goal else {
            return Ok(None);
        };
        let goal_is_lower = if goal_right == &witness.target {
            true
        } else if goal_left == &witness.target {
            false
        } else {
            return Ok(None);
        };
        if goal_is_lower != mapped_is_lower {
            return Ok(None);
        }
        let (lower, upper) = if mapped_is_lower {
            (mapped_ep, other_ep)
        } else {
            (other_ep, mapped_ep)
        };
        if lower < 0 || upper < lower {
            return Ok(None);
        }

        let (core, order, _, pow2, bw_ops, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let zero = self.binary_term(false, 0)?;
        let one = self.constant(core.int_one);

        let sibling_eq = if let Some((lit_prop, lit_ev, lit_term)) = lit_info {
            let sib_t = self.fixed_scalar_term(sibling)?;
            let lit_t = self.fixed_scalar_term(lit_term)?;
            let eq_ty = self.denote(lit_prop)?;
            let oriented = self.orient_eq_type(
                eq_ty,
                sib_t,
                lit_t,
                lit_ev,
                "unexpected equality orientation in bitwise prefix",
            )?;
            Some((sib_t, oriented))
        } else {
            None
        };
        let mapped_ev = self.fst(root_ev);
        let other_ev = self.snd(root_ev);
        let (lower_ev, upper_ev) = if mapped_is_lower {
            (mapped_ev, other_ev)
        } else {
            (other_ev, mapped_ev)
        };

        // 3. Compute shared prefix parameters.
        let prefix_bit_count = (128 - (lower ^ upper).leading_zeros()) as usize;
        let low_u128: u128 = if prefix_bit_count >= 127 {
            i128::MAX as u128
        } else {
            (1u128 << prefix_bit_count) - 1
        };
        let pow_u128: u128 = 1u128 << prefix_bit_count;
        let lower_u128 = lower as u128;
        let upper_u128 = upper as u128;
        let m_u128 = m_val as u128;
        let prefix_u128 = lower_u128 & !low_u128;
        let p_hi_u128 = lower_u128 >> prefix_bit_count;
        let m_hi_u128 = m_u128 >> prefix_bit_count;
        let m_lo_u128 = m_u128 & low_u128;

        let x_t = self.fixed_scalar_term(&witness.root)?;
        let m_lit = self.applied_binary_u128(m_u128)?;
        let m_bin = self.binary_term(false, m_u128)?;
        let lower_lit = self.applied_binary_u128(lower_u128)?;
        let upper_lit = self.applied_binary_u128(upper_u128)?;
        let int_op = if is_and {
            bw_ops.int_and
        } else {
            bw_ops.int_or
        };
        let op_x_m = self.app_const2(int_op, x_t, m_lit);

        // 4. Derive bound on `op_x_m` (`img_lower <= op_x_m` or `op_x_m <= img_upper`).
        let (img_lit, bound_on_op) = if !is_and
            && mapped_is_lower
            && lower_u128 >= (prefix_u128 | m_u128)
        {
            let z_le_l = self.bw_nonneg_u128(lower_u128)?;
            let z_le_x = self.app_const(
                order.int_le_trans,
                &[zero, lower_lit, x_t, z_le_l, lower_ev],
            );
            let z_le_m = self.bw_nonneg_u128(m_u128)?;
            let x_le_or = self.app_const(bw_laws.int_or_ge_left, &[x_t, m_lit, z_le_x, z_le_m]);
            let l_le_or = self.app_const(
                order.int_le_trans,
                &[lower_lit, x_t, op_x_m, lower_ev, x_le_or],
            );
            (lower_lit, l_le_or)
        } else {
            let k_nat = self.bw_nat_literal(prefix_bit_count)?;
            let pow_t = self.app_const1(pow2.nat_pow2, k_nat);
            let pow_lit = self.applied_binary_u128(pow_u128)?;
            let prefix_lit = self.applied_binary_u128(prefix_u128)?;
            let p_hi_lit = self.applied_binary_u128(p_hi_u128)?;
            let m_hi_lit = self.applied_binary_u128(m_hi_u128)?;
            let m_lo_lit = self.applied_binary_u128(m_lo_u128)?;
            let ppow_u128 = prefix_u128 + pow_u128;
            let ppow_lit = self.applied_binary_u128(ppow_u128)?;

            // x_lo = x - prefix
            let x_lo = self.app_const2(core.int_sub, x_t, prefix_lit);
            let p_le_l = if prefix_u128 == lower_u128 {
                self.app_const1(order.int_le_refl, prefix_lit)
            } else {
                let p_lt_l = self.literal_order(
                    IntegerValue::Unsigned(prefix_u128),
                    IntegerValue::Unsigned(lower_u128),
                )?;
                self.le_of_lt(prefix_lit, lower_lit, p_lt_l)?
            };
            let p_le_x = self.app_const(
                order.int_le_trans,
                &[prefix_lit, lower_lit, x_t, p_le_l, lower_ev],
            );
            let p_le_p = self.app_const1(order.int_le_refl, prefix_lit);
            let sub_self_le = self.app_const(
                order.int_sub_monotone_antitone,
                &[prefix_lit, x_t, prefix_lit, prefix_lit, p_le_x, p_le_p],
            );
            let p_sub_p = self.app_const2(core.int_sub, prefix_lit, prefix_lit);
            let p_sub_p_eq_0 = self.app_const1(order.int_sub_self_zero, prefix_lit);
            let zero_le_xlo = self.app_const(
                order.int_le_subst_left,
                &[p_sub_p, zero, x_lo, p_sub_p_eq_0, sub_self_le],
            );

            // Prove `x_lo < pow_t`
            let u_lt_ppow = self.literal_order(
                IntegerValue::Unsigned(upper_u128),
                IntegerValue::Unsigned(ppow_u128),
            )?;
            let x_lt_ppow = self.app_const(
                order.int_le_lt_trans,
                &[x_t, upper_lit, ppow_lit, upper_ev, u_lt_ppow],
            );
            let x1_le_ppow =
                self.app_const(order.int_lt_to_add_one_le, &[x_t, ppow_lit, x_lt_ppow]);
            let p_plus_pow = self.app_const2(core.int_add, prefix_lit, pow_lit);
            let pow_plus_p = self.app_const2(core.int_add, pow_lit, prefix_lit);
            let eq_ppow_pow_p = {
                let p_pow_eq = self.bw_eval_add_u128(prefix_u128, pow_u128)?;
                let e1 = self.symmetry(int, p_plus_pow, ppow_lit, p_pow_eq);
                let e2 = self.app_const2(order.int_add_comm, prefix_lit, pow_lit);
                self.transitivity(int, ppow_lit, p_plus_pow, pow_plus_p, e1, e2)
            };
            let x1 = self.app_const2(core.int_add, x_t, one);
            let x1_le_pow_p = self.app_const(
                order.int_le_subst_right,
                &[x1, ppow_lit, pow_plus_p, eq_ppow_pow_p, x1_le_ppow],
            );
            let x1_sub_p_le_pow = self.app_const(
                order.int_sub_cancel_add_right,
                &[pow_lit, x1, prefix_lit, x1_le_pow_p],
            );
            let x1_sub_p = self.app_const2(core.int_sub, x1, prefix_lit);
            let xlo_plus_1 = self.app_const2(core.int_add, x_lo, one);
            let eq_x1subp = self.app_const2(bw_laws.int_sub_add_one, x_t, prefix_lit);
            let xlo1_le_pow = self.app_const(
                order.int_le_subst_left,
                &[x1_sub_p, xlo_plus_1, pow_lit, eq_x1subp, x1_sub_p_le_pow],
            );
            let xlo_lt_pow_lit =
                self.app_const(order.int_add_one_le_to_lt, &[x_lo, pow_lit, xlo1_le_pow]);
            let pow_eq_lit = self.bw_pow2_eq_lit(prefix_bit_count)?;
            let lit_eq_pow = self.symmetry(int, pow_t, pow_lit, pow_eq_lit);
            let xlo_lt_pow = self.app_const(
                order.int_lt_subst_right,
                &[x_lo, pow_lit, pow_t, lit_eq_pow, xlo_lt_pow_lit],
            );

            // Prove `x_full = P_hi * nat_pow2 k + x_lo = x`
            let p_hi_pow = self.app_const2(core.int_mul, p_hi_lit, pow_t);
            let x_full = self.app_const2(core.int_add, p_hi_pow, x_lo);
            let eq_x_full = {
                let p_hi_mul_eq = self.bw_eval_mul_pow2(p_hi_u128, prefix_bit_count)?;
                let e1 = self.cong_binary_decl_side(
                    int,
                    core.int_add,
                    false,
                    x_lo,
                    p_hi_pow,
                    prefix_lit,
                    p_hi_mul_eq,
                );
                let e2 = self.app_const2(order.int_add_comm, prefix_lit, x_lo);
                let e3 = self.app_const2(order.int_add_cancel_sub, x_t, prefix_lit);
                let s1 = self.app_const2(core.int_add, prefix_lit, x_lo);
                let s2 = self.app_const2(core.int_add, x_lo, prefix_lit);
                let e12 = self.transitivity(int, x_full, s1, s2, e1, e2);
                self.transitivity(int, x_full, s2, x_t, e12, e3)
            };

            // Prove `m_full = m_hi * nat_pow2 k + m_lo = m_lit`
            let m_hi_pow = self.app_const2(core.int_mul, m_hi_lit, pow_t);
            let m_shifted_u128 = m_hi_u128 << prefix_bit_count;
            let m_shifted_lit = self.applied_binary_u128(m_shifted_u128)?;
            let m_full = self.app_const2(core.int_add, m_hi_pow, m_lo_lit);
            let eq_m_full = {
                let m_hi_mul_eq = self.bw_eval_mul_pow2(m_hi_u128, prefix_bit_count)?;
                let e1 = self.cong_binary_decl_side(
                    int,
                    core.int_add,
                    false,
                    m_lo_lit,
                    m_hi_pow,
                    m_shifted_lit,
                    m_hi_mul_eq,
                );
                let e2 = self.bw_eval_add_u128(m_shifted_u128, m_lo_u128)?;
                let m_mid = self.app_const2(core.int_add, m_shifted_lit, m_lo_lit);
                self.transitivity(int, m_full, m_mid, m_lit, e1, e2)
            };

            let z_le_phi = self.bw_nonneg_u128(p_hi_u128)?;
            let z_le_mhi = self.bw_nonneg_u128(m_hi_u128)?;
            let z_le_mlo = self.bw_nonneg_u128(m_lo_u128)?;
            let mlo_lt_pow_lit = self.literal_order(
                IntegerValue::Unsigned(m_lo_u128),
                IntegerValue::Unsigned(pow_u128),
            )?;
            let mlo_lt_pow = self.app_const(
                order.int_lt_subst_right,
                &[m_lo_lit, pow_lit, pow_t, lit_eq_pow, mlo_lt_pow_lit],
            );

            // Apply `int_{and,or}_split_pow2`
            let split_declaration = if is_and {
                bw_laws.int_and_split_pow2
            } else {
                bw_laws.int_or_split_pow2
            };
            let split_eq = self.app_const(
                split_declaration,
                &[
                    k_nat,
                    p_hi_lit,
                    x_lo,
                    m_hi_lit,
                    m_lo_lit,
                    z_le_phi,
                    zero_le_xlo,
                    xlo_lt_pow,
                    z_le_mhi,
                    z_le_mlo,
                    mlo_lt_pow,
                ],
            );

            // Rewrite left side `op x_full m_full` to `op x m` and right hi-part to `hi_shifted_lit`
            let op_hi = self.app_const2(int_op, p_hi_lit, m_hi_lit);
            let op_lo = self.app_const2(int_op, x_lo, m_lo_lit);
            let hi_res_u128 = if is_and {
                p_hi_u128 & m_hi_u128
            } else {
                p_hi_u128 | m_hi_u128
            };
            let hi_res_lit = self.applied_binary_u128(hi_res_u128)?;
            let hi_shifted_u128 = hi_res_u128 << prefix_bit_count;
            let hi_shifted_lit = self.applied_binary_u128(hi_shifted_u128)?;

            let op_hi_pow = self.app_const2(core.int_mul, op_hi, pow_t);
            let hi_res_pow = self.app_const2(core.int_mul, hi_res_lit, pow_t);
            let right_raw = self.app_const2(core.int_add, op_hi_pow, op_lo);
            let right_mid = self.app_const2(core.int_add, hi_res_pow, op_lo);
            let right_fin = self.app_const2(core.int_add, hi_shifted_lit, op_lo);

            let eq_op_xm_split = {
                let op_xf_mf = self.app_const2(int_op, x_full, m_full);
                let op_x_mf = self.app_const2(int_op, x_t, m_full);
                let sym_x = self.symmetry(int, x_full, x_t, eq_x_full);
                let l1 = self.cong_binary_decl_side(int, int_op, false, m_full, x_t, x_full, sym_x);
                let sym_m = self.symmetry(int, m_full, m_lit, eq_m_full);
                let l2 = self.cong_binary_decl_side(int, int_op, true, x_t, m_lit, m_full, sym_m);
                let l_all = self.transitivity(int, op_x_m, op_x_mf, op_xf_mf, l2, l1);

                let eval_hi = self.bw_eval_nonneg_op(is_and, p_hi_u128, m_hi_u128)?;
                let r1_mul = self.cong_binary_decl_side(
                    int,
                    core.int_mul,
                    false,
                    pow_t,
                    op_hi,
                    hi_res_lit,
                    eval_hi,
                );
                let r1 = self.cong_binary_decl_side(
                    int,
                    core.int_add,
                    false,
                    op_lo,
                    op_hi_pow,
                    hi_res_pow,
                    r1_mul,
                );
                let eval_shift = self.bw_eval_mul_pow2(hi_res_u128, prefix_bit_count)?;
                let r2 = self.cong_binary_decl_side(
                    int,
                    core.int_add,
                    false,
                    op_lo,
                    hi_res_pow,
                    hi_shifted_lit,
                    eval_shift,
                );
                let e1 = self.transitivity(int, op_x_m, op_xf_mf, right_raw, l_all, split_eq);
                let e2 = self.transitivity(int, op_x_m, right_raw, right_mid, e1, r1);
                self.transitivity(int, op_x_m, right_mid, right_fin, e2, r2)
            };

            let sym_split = self.symmetry(int, op_x_m, right_fin, eq_op_xm_split);
            let hi_le_hi = self.app_const1(order.int_le_refl, hi_shifted_lit);

            let (lo_bound_u128, lo_bound_lit, lo_bound_ev) = match (is_and, mapped_is_lower) {
                (true, true) => (
                    0u128,
                    zero,
                    self.app_const(
                        bw_laws.int_and_nonneg,
                        &[x_lo, m_lo_lit, zero_le_xlo, z_le_mlo],
                    ),
                ),
                (true, false) => (
                    m_lo_u128,
                    m_lo_lit,
                    self.app_const(
                        bw_laws.int_and_le_right,
                        &[x_lo, m_lo_lit, zero_le_xlo, z_le_mlo],
                    ),
                ),
                (false, true) => (
                    m_lo_u128,
                    m_lo_lit,
                    self.app_const(
                        bw_laws.int_or_ge_right,
                        &[x_lo, m_lo_lit, zero_le_xlo, z_le_mlo],
                    ),
                ),
                (false, false) => {
                    let lo_lt_pow = self.app_const(
                        bw_laws.int_or_lt_pow2,
                        &[
                            k_nat,
                            x_lo,
                            m_lo_lit,
                            zero_le_xlo,
                            xlo_lt_pow,
                            z_le_mlo,
                            mlo_lt_pow,
                        ],
                    );
                    let lo1_le_pow_t =
                        self.app_const(order.int_lt_to_add_one_le, &[op_lo, pow_t, lo_lt_pow]);
                    let lo1 = self.app_const2(core.int_add, op_lo, one);
                    let lo1_le_pow = self.app_const(
                        order.int_le_subst_right,
                        &[lo1, pow_t, pow_lit, pow_eq_lit, lo1_le_pow_t],
                    );
                    let low_lit = self.applied_binary_u128(low_u128)?;
                    let low_plus_1 = self.app_const2(core.int_add, low_lit, one);
                    let _ = low_u128
                        .checked_add(1)
                        .ok_or(BoundedDenotationError::Unsupported(
                            "u128 successor overflow",
                        ))?;
                    let low1_eq_pow = self.rem_succ_applied_u128_inner(low_u128)?.2;
                    let pow_eq_low1 = self.symmetry(int, low_plus_1, pow_lit, low1_eq_pow);
                    let lo1_le_low1 = self.app_const(
                        order.int_le_subst_right,
                        &[lo1, pow_lit, low_plus_1, pow_eq_low1, lo1_le_pow],
                    );
                    let lo1_sub1_le_low = self.app_const(
                        order.int_sub_cancel_add_right,
                        &[low_lit, lo1, one, lo1_le_low1],
                    );
                    let lo1_sub1 = self.app_const2(core.int_sub, lo1, one);
                    let eq_lo1_sub1 = self.app_const2(bw_laws.int_sub_add_cancel_right, op_lo, one);
                    let lo_le_low = self.app_const(
                        order.int_le_subst_left,
                        &[lo1_sub1, op_lo, low_lit, eq_lo1_sub1, lo1_sub1_le_low],
                    );
                    (low_u128, low_lit, lo_le_low)
                }
            };
            let img_u128 = hi_shifted_u128 + lo_bound_u128;
            let img_lit = self.applied_binary_u128(img_u128)?;
            let hi_plus_lo = self.app_const2(core.int_add, hi_shifted_lit, lo_bound_lit);
            let add_eq = if lo_bound_u128 == 0 {
                self.app_const1(order.int_add_zero_right, hi_shifted_lit)
            } else {
                self.bw_eval_add_u128(hi_shifted_u128, lo_bound_u128)?
            };
            let bound = if mapped_is_lower {
                let sum_le = self.app_const(
                    order.int_add_monotone_both,
                    &[
                        hi_shifted_lit,
                        hi_shifted_lit,
                        lo_bound_lit,
                        op_lo,
                        hi_le_hi,
                        lo_bound_ev,
                    ],
                );
                let s1 = self.app_const(
                    order.int_le_subst_left,
                    &[hi_plus_lo, img_lit, right_fin, add_eq, sum_le],
                );
                self.app_const(
                    order.int_le_subst_right,
                    &[img_lit, right_fin, op_x_m, sym_split, s1],
                )
            } else {
                let sum_le = self.app_const(
                    order.int_add_monotone_both,
                    &[
                        hi_shifted_lit,
                        hi_shifted_lit,
                        op_lo,
                        lo_bound_lit,
                        hi_le_hi,
                        lo_bound_ev,
                    ],
                );
                let s1 = self.app_const(
                    order.int_le_subst_left,
                    &[right_fin, op_x_m, hi_plus_lo, sym_split, sum_le],
                );
                self.app_const(
                    order.int_le_subst_right,
                    &[op_x_m, hi_plus_lo, img_lit, add_eq, s1],
                )
            };
            (img_lit, bound)
        };

        // 5. Transport `op_x_m` through commutation, landed sibling equality, and target definition equality.
        let mut cur_term = op_x_m;
        let mut cur_ev = bound_on_op;
        let subst_target =
            |den: &mut Self, from: TermHandle, to: TermHandle, eq: TermHandle, ev: TermHandle| {
                if mapped_is_lower {
                    den.app_const(order.int_le_subst_right, &[img_lit, from, to, eq, ev])
                } else {
                    den.app_const(order.int_le_subst_left, &[from, to, img_lit, eq, ev])
                }
            };

        if let Some((sib_t, sib_eq_lit)) = sibling_eq {
            let next_term = self.app_const2(int_op, x_t, sib_t);
            let lit_eq_sib = self.symmetry(int, sib_t, m_bin, sib_eq_lit);
            let eq = self.cong_binary_decl_side(int, int_op, true, x_t, m_lit, sib_t, lit_eq_sib);
            cur_ev = subst_target(self, cur_term, next_term, eq, cur_ev);
            cur_term = next_term;
        }
        if commuted {
            let sib_actual = match sibling_eq {
                Some((sib_t, _)) => sib_t,
                None => m_lit,
            };
            let next_term = self.app_const2(int_op, sib_actual, x_t);
            let comm_decl = if is_and {
                bw_laws.int_and_comm
            } else {
                bw_laws.int_or_comm
            };
            let eq = self.app_const2(comm_decl, x_t, sib_actual);
            cur_ev = subst_target(self, cur_term, next_term, eq, cur_ev);
            cur_term = next_term;
        }
        if let Some((def_prop, def_ev, expr)) = def_eq_info {
            let target_t = self.fixed_scalar_term(&witness.target)?;
            let expr_t = self.fixed_scalar_term(expr)?;
            let eq_ty = self.denote(def_prop)?;
            let expr_eq_target = self.orient_eq_type(
                eq_ty,
                expr_t,
                target_t,
                def_ev,
                "unexpected equality orientation in bitwise prefix",
            )?;
            cur_ev = subst_target(self, cur_term, target_t, expr_eq_target, cur_ev);
        }

        Ok(Some(cur_ev))
    }
}

#[cfg(test)]
mod tests {
    use crate::AcceptedProofRule;
    use crate::bounded_denotation::verify_bounded_proof_evidence;
    use mathematical_kernel::{Budget, proof_evidence_assumption_closure};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use terminal_psi::{IntegerAffineWitness, ProofNode, ProofRule};

    #[test]
    fn bitwise_prefix_derives_and_or_including_127bit_without_rule_axioms() {
        let u128_ty = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
        let x_id = ValueId::new(1).unwrap();
        let r_id = ValueId::new(2).unwrap();
        let input_term = ScalarTerm::value(x_id, ScalarType::Integer(u128_ty));
        let result_term = ScalarTerm::value(r_id, ScalarType::Integer(u128_ty));
        let lit = |raw_value: u128| {
            ScalarTerm::integer(u128_ty, IntegerValue::Unsigned(raw_value)).unwrap()
        };
        let context = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(u128_ty)),
            (r_id, ScalarType::Integer(u128_ty)),
        ])
        .unwrap();

        // 1. 127-bit AND lower with shared prefix across high bits (commuted operands):
        //    L = (1 << 120) + 112, U = (1 << 120) + 127, mask = (1 << 120) + 63
        //    -> lower = (1 << 120) + 48, upper = (1 << 120) + 63
        let high_base: u128 = 1u128 << 120;
        let l_val = high_base + 112;
        let u_val = high_base + 127;
        let m_val = high_base + 63;
        let def_and = Proposition::Equal(
            result_term.clone(),
            ScalarTerm::integer_bitwise_and(u128_ty, lit(m_val), input_term.clone()).unwrap(),
        );
        let p_lo = Proposition::LessOrEqual(lit(l_val), input_term.clone());
        let p_hi = Proposition::LessOrEqual(input_term.clone(), lit(u_val));
        let goal_lo = Proposition::LessOrEqual(lit(high_base + 48), result_term.clone());
        let proof_lo = ProofNode {
            conclusion: goal_lo.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: Proposition::Conjunction(vec![p_lo.clone(), p_hi.clone()]),
                    rule: ProofRule::ConjunctionIntroduction(vec![
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_lo.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_hi.clone(),
                            rule: ProofRule::Assumption { index: 1 },
                        }),
                    ]),
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: input_term.clone(),
                    target: result_term.clone(),
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        let decision = verify_bounded_proof_evidence(
            &context,
            &goal_lo,
            &[p_lo.clone(), p_hi.clone()],
            std::slice::from_ref(&def_and),
            &proof_lo,
            &mut Budget::default(),
        )
        .expect("127-bit commuted bitwise AND lower bound verifies cleanly");
        assert!(
            decision
                .rules
                .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
        );
        assert_eq!(
            proof_evidence_assumption_closure(&decision.arena, &decision.proof_evidence).len(),
            2,
            "only x and r appear as signature assumptions"
        );

        // 2. 127-bit AND upper bound (checks non-trivial binary addition of hi_shifted + m_lo):
        let goal_hi = Proposition::LessOrEqual(result_term.clone(), lit(high_base + 63));
        let proof_hi = ProofNode {
            conclusion: goal_hi.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: Proposition::Conjunction(vec![p_hi.clone(), p_lo.clone()]),
                    rule: ProofRule::ConjunctionIntroduction(vec![
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_hi.clone(),
                            rule: ProofRule::Assumption { index: 1 },
                        }),
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_lo.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                    ]),
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: input_term.clone(),
                    target: result_term.clone(),
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        let d_hi = verify_bounded_proof_evidence(
            &context,
            &goal_hi,
            &[p_lo.clone(), p_hi.clone()],
            std::slice::from_ref(&def_and),
            &proof_hi,
            &mut Budget::default(),
        )
        .expect("127-bit commuted bitwise AND upper bound verifies cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d_hi.arena, &d_hi.proof_evidence).len(),
            2,
            "only x and r appear as signature assumptions"
        );

        // 3. Negative twin: near-miss lower bound `(1 << 120) + 49 <= r` is refused.
        let bad_goal = Proposition::LessOrEqual(lit(high_base + 49), result_term.clone());
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: proof_lo.rule,
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &[p_lo, p_hi],
                std::slice::from_ref(&def_and),
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );

        // 4. OR upper bound on direct target `(x | 32)` with k = 127 (0..=i128::MAX).
        let target_or =
            ScalarTerm::integer_bitwise_or(u128_ty, input_term.clone(), lit(32)).unwrap();
        let p_lo2 = Proposition::LessOrEqual(lit(0), input_term.clone());
        let p_hi2 = Proposition::LessOrEqual(input_term.clone(), lit(i128::MAX as u128));
        let goal_or = Proposition::LessOrEqual(target_or.clone(), lit(i128::MAX as u128));
        let proof_or = ProofNode {
            conclusion: goal_or.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: Proposition::Conjunction(vec![p_hi2.clone(), p_lo2.clone()]),
                    rule: ProofRule::ConjunctionIntroduction(vec![
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_hi2.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        std::sync::Arc::new(ProofNode {
                            conclusion: p_lo2.clone(),
                            rule: ProofRule::Assumption { index: 1 },
                        }),
                    ]),
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: input_term,
                    target: target_or,
                    definition_axioms: vec![],
                    literal_axioms: vec![],
                }),
            },
        };
        let d2 = verify_bounded_proof_evidence(
            &context,
            &goal_or,
            &[p_hi2, p_lo2],
            &[],
            &proof_or,
            &mut Budget::default(),
        )
        .expect("k=127 direct bitwise OR upper bound verifies cleanly");
        assert_eq!(
            proof_evidence_assumption_closure(&d2.arena, &d2.proof_evidence).len(),
            1,
            "only x appears as a signature assumption"
        );
    }
}
