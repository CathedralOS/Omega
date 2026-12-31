// Derives constant-divisor quotient bounds, exact and saturating subtraction
// order/antitonicity, multiply/power-of-two/translated order rules, cast-chain
// bounds, and integer-to-float exactness witnesses.

use super::super::numerals::cmp_integer_values;
use super::*;

impl Denotation {
    /// Derive `q_val <= int_quot(cur_t, c)` or `int_quot(cur_t, c) <= q_val` from
    /// `cur_val <= cur_t` (or `cur_t <= cur_val`) for any nonzero literal divisor `c`.
    pub(super) fn quot_const_bound_evidence(
        &mut self,
        cur_t: TermHandle,
        cur_val: &BigInt,
        cur_lower: bool,
        cur_ev: TermHandle,
        big_int: &BigInt,
    ) -> Result<Option<(BigInt, bool, TermHandle)>, BoundedDenotationError> {
        let Some((q_val, _)) = cur_val.div_rem(big_int) else {
            return Ok(None);
        };
        let (core, _, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let mul_fn = self.constant(core.int_mul);
        let c_neg = big_int.is_negative();
        let next_lower = cur_lower ^ c_neg;
        let c_t = self.math_literal(big_int.clone())?;
        let q_t = self.math_literal(q_val.clone())?;
        let cur_val_t = self.math_literal(cur_val.clone())?;
        let one_big = BigInt::from_i64(1);
        let Some(div_sign_ev) = (if !c_neg {
            self.big_le_numeral(&one_big, big_int)?
        } else {
            self.big_le_numeral(big_int, &BigInt::from_i64(-1))?
        }) else {
            return Ok(None);
        };
        let strict_case = if !next_lower {
            !q_val.is_negative()
        } else {
            q_val.is_negative() || q_val.is_zero()
        };
        let raw = if !strict_case {
            let prod = q_val.mul(big_int);
            let prod_t = self.math_literal(prod.clone())?;
            let Some(rel_prod) = (if !cur_lower {
                self.big_le_numeral(cur_val, &prod)?
            } else {
                self.big_le_numeral(&prod, cur_val)?
            }) else {
                return Ok(None);
            };
            let mul_eq = self.rem_eval_mul_big(&q_val, big_int)?;
            let qc = self.binary_terms(BinaryOp::Mul, q_t, c_t)?;
            let sym_eq = self.symmetry(int, qc, prod_t, mul_eq);
            let rel_qc =
                self.ord_subst(false, cur_lower, prod_t, qc, cur_val_t, sym_eq, rel_prod)?;
            let rel_cur = if !cur_lower {
                self.ord_trans(false, false, cur_t, cur_val_t, qc, cur_ev, rel_qc)?
            } else {
                self.ord_trans(false, false, qc, cur_val_t, cur_t, rel_qc, cur_ev)?
            };
            let law_decl = match (c_neg, next_lower) {
                (false, false) => div_laws.int_quot_bound_pos_upper,
                (false, true) => div_laws.int_quot_bound_pos_lower,
                (true, false) => div_laws.int_quot_bound_neg_upper,
                (true, true) => div_laws.int_quot_bound_neg_lower,
            };
            self.app_const(law_decl, &[c_t, cur_t, q_t, div_sign_ev, rel_cur])
        } else {
            let zero_big = BigInt::zero();
            let Some(q_sign_ev) = (if !next_lower {
                self.big_le_numeral(&zero_big, &q_val)?
            } else {
                self.big_le_numeral(&q_val, &zero_big)?
            }) else {
                return Ok(None);
            };
            let q_adj = if !next_lower {
                q_val.add(&one_big)
            } else {
                q_val.sub(&one_big)
            };
            let q_adj_t = self.math_literal(q_adj.clone())?;
            let prod = q_adj.mul(big_int);
            let prod_t = self.math_literal(prod.clone())?;
            let Some(rel_prod) = (if !cur_lower {
                self.big_lt_numeral(cur_val, &prod)?
            } else {
                self.big_lt_numeral(&prod, cur_val)?
            }) else {
                return Ok(None);
            };
            let mul_eq = self.rem_eval_mul_big(&q_adj, big_int)?;
            let q_adj_c = self.binary_terms(BinaryOp::Mul, q_adj_t, c_t)?;
            let sym_eq = self.symmetry(int, q_adj_c, prod_t, mul_eq);
            let rel_q_adj_c = self.ord_subst(
                true, cur_lower, prod_t, q_adj_c, cur_val_t, sym_eq, rel_prod,
            )?;
            let rel_cur = if !cur_lower {
                self.ord_trans(false, true, cur_t, cur_val_t, q_adj_c, cur_ev, rel_q_adj_c)?
            } else {
                self.ord_trans(true, false, q_adj_c, cur_val_t, cur_t, rel_q_adj_c, cur_ev)?
            };
            let (q_expr, adj_eq) = if !next_lower {
                (
                    self.binary_terms(BinaryOp::Add, q_t, one)?,
                    self.rem_succ_applied_big(&q_val)?,
                )
            } else {
                (
                    self.binary_terms(BinaryOp::Sub, q_t, one)?,
                    self.rem_nonpos_sub_one_eq(&q_val)?,
                )
            };
            let q_expr_c = self.binary_terms(BinaryOp::Mul, q_expr, c_t)?;
            let sym_adj = self.symmetry(int, q_expr, q_adj_t, adj_eq);
            let mul_adj_eq =
                self.cong_binary_side(int, mul_fn, false, c_t, q_adj_t, q_expr, sym_adj);
            let rel_expr = self.ord_subst(
                true, cur_lower, q_adj_c, q_expr_c, cur_t, mul_adj_eq, rel_cur,
            )?;
            let law_decl = match (c_neg, next_lower) {
                (false, false) => div_laws.int_quot_bound_pos_upper_strict,
                (false, true) => div_laws.int_quot_bound_pos_lower_strict,
                (true, false) => div_laws.int_quot_bound_neg_upper_strict,
                (true, true) => div_laws.int_quot_bound_neg_lower_strict,
            };
            self.app_const(
                law_decl,
                &[c_t, cur_t, q_t, q_sign_ev, div_sign_ev, rel_expr],
            )
        };
        Ok(Some((q_val, next_lower, raw)))
    }

    pub(in crate::bounded_denotation) fn unsigned_subtract_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        integer_affine_witness: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::ExactIntegerSubtract {
            scalar_type: ty,
            left: left_operand,
            right: right_operand,
        } = &integer_affine_witness.target
        else {
            return Ok(None);
        };
        let direct = |term: &ScalarTerm| {
            matches!(term, ScalarTerm::Value { .. } | ScalarTerm::Integer { .. })
        };
        if !ty.is_computational()
            || ty.sign() != IntegerSign::Unsigned
            || !integer_affine_witness.definition_axioms.is_empty()
            || !integer_affine_witness.literal_axioms.is_empty()
            || &integer_affine_witness.root != right_operand.as_ref()
            || left_operand == right_operand
            || !direct(left_operand)
            || !direct(right_operand)
            || !matches!(prem, Proposition::LessOrEqual(pl, pr) if pl == right_operand.as_ref() && pr == left_operand.as_ref())
        {
            return Ok(None);
        }
        let (lt, rt, zero_term, gty) = (
            self.fixed_scalar_term(left_operand)?,
            self.fixed_scalar_term(right_operand)?,
            self.binary_term(false, 0)?,
            self.denote(goal)?,
        );
        let Some(IntegerRelation::LessOrEqual { right: diff, .. }) = self.integer_relation(gty)
        else {
            unreachable!()
        };
        if let (Some((_, IntegerValue::Unsigned(lv))), Some((_, IntegerValue::Unsigned(rv)))) =
            (left_operand.integer_value(), right_operand.integer_value())
        {
            if lv < rv {
                let ord =
                    self.literal_order(IntegerValue::Unsigned(lv), IntegerValue::Unsigned(rv))?;
                let cycle_proof = self.ord_trans(true, false, lt, rt, lt, ord, ev)?;
                let absurd = self.irreflexive(lt, cycle_proof)?;
                return Ok(Some(self.empty_eliminate(gty, absurd)));
            }
            let step_order =
                self.literal_order(IntegerValue::Unsigned(0), IntegerValue::Unsigned(lv - rv))?;
            return self.le_of_lt(zero_term, diff, step_order).map(Some);
        }
        let sdiff = self.binary_terms(BinaryOp::Sub, lt, lt)?;
        let (ord, eq) = (
            self.law(CoreLaw::SubLeAntitone, &[lt, rt, lt, ev])?,
            self.law(CoreLaw::SubSelfZero, &[lt])?,
        );
        self.ord_subst(false, true, sdiff, zero_term, diff, eq, ord)
            .map(Some)
    }

    pub(in crate::bounded_denotation) fn sub_below_self(
        &mut self,
        minuend: TermHandle,
        subtrahend: TermHandle,
        diff: TermHandle,
        pos_ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let zero_term = self.binary_term(false, 0)?;
        let sub_zero = self.binary_terms(BinaryOp::Sub, minuend, zero_term)?;
        let (dec, eq) = (
            self.law(
                CoreLaw::SubAntitone,
                &[minuend, zero_term, subtrahend, pos_ev],
            )?,
            self.law(CoreLaw::SubZero, &[minuend])?,
        );
        self.ord_subst(true, false, sub_zero, minuend, diff, eq, dec)
    }

    fn refute_nonpositive_delta(
        &mut self,
        delta_value: IntegerValue,
        delta_term: TermHandle,
        zero_term: TermHandle,
        positive_evidence: TermHandle,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !(matches!(delta_value, IntegerValue::Signed(signed_delta) if signed_delta <= 0)
            || delta_value == IntegerValue::Unsigned(0))
        {
            return Ok(None);
        }
        let absurd =
            if delta_value == IntegerValue::Signed(0) || delta_value == IntegerValue::Unsigned(0) {
                self.irreflexive(zero_term, positive_evidence)?
            } else {
                self.order_contradiction(
                    true,
                    zero_term,
                    delta_term,
                    IntegerValue::Signed(0),
                    delta_value,
                    positive_evidence,
                )?
            };
        let goal_type = self.denote(goal)?;
        Ok(Some(self.empty_eliminate(goal_type, absurd)))
    }

    pub(in crate::bounded_denotation) fn subtraction_evidence(
        &mut self,
        diff: &Proposition,
        dev: TermHandle,
        pev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::Equal(
            result_term,
            sub @ ScalarTerm::ExactIntegerSubtract { left, right, .. },
        ) = diff
        else {
            unreachable!()
        };
        let (rest, lt, rt, subt, zero_term) = (
            self.fixed_scalar_term(result_term)?,
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
            self.fixed_scalar_term(sub)?,
            self.binary_term(false, 0)?,
        );
        let dec = if let Some((_, eval_value)) = sub.integer_value() {
            let (_, delta_value) = right.integer_value().expect("evaluated operands");
            if let Some(refuted) =
                self.refute_nonpositive_delta(delta_value, rt, zero_term, pev, goal)?
            {
                return Ok(refuted);
            }
            self.literal_order(eval_value, left.integer_value().expect("evaluated").1)?
        } else {
            if let Some(order) = self.tables.integer_theory.order() {
                return Ok(self.app_const(order.int_sub_order, &[lt, rt, rest, dev, pev]));
            }
            self.sub_below_self(lt, rt, subt, pev)?
        };
        let int = self.integer_constant()?;
        let eq = self.symmetry(int, rest, subt, dev);
        self.ord_subst(true, true, subt, rest, lt, eq, dec)
    }

    pub(in crate::bounded_denotation) fn addition_order_evidence(
        &mut self,
        sum: &Proposition,
        sev: TermHandle,
        pev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::Equal(result_term, add @ ScalarTerm::ExactIntegerAdd { left, right, .. }) =
            sum
        else {
            unreachable!()
        };
        let (int, rest, orig, inc, addt, zero_term) = (
            self.integer_constant()?,
            self.fixed_scalar_term(result_term)?,
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
            self.fixed_scalar_term(add)?,
            self.binary_term(false, 0)?,
        );
        if let Some((_, eval_value)) = add.integer_value() {
            let (_, delta_value) = right.integer_value().expect("evaluated operands");
            if let Some(refuted) =
                self.refute_nonpositive_delta(delta_value, inc, zero_term, pev, goal)?
            {
                return Ok(refuted);
            }
            let lt_ev =
                self.literal_order(left.integer_value().expect("evaluated").1, eval_value)?;
            let eq = self.symmetry(int, rest, addt, sev);
            return self.ord_subst(true, false, addt, rest, orig, eq, lt_ev);
        }
        if let Some(order) = self.tables.integer_theory.order() {
            return Ok(self.app_const(order.int_add_order, &[orig, inc, rest, sev, pev]));
        }
        let fwd = self.symmetry(int, rest, addt, sev);
        let inv = self.law(CoreLaw::AddRightInv, &[orig, inc, rest, fwd])?;
        let diff = self.binary_terms(BinaryOp::Sub, rest, inc)?;
        let below = self.sub_below_self(rest, inc, diff, pev)?;
        let back = self.symmetry(int, orig, diff, inv);
        self.ord_subst(true, true, diff, orig, rest, back, below)
    }

    pub(in crate::bounded_denotation) fn subtraction_antitone_evidence(
        &mut self,
        sm: &Proposition,
        sev: TermHandle,
        lg: &Proposition,
        lev: TermHandle,
        order: &Proposition,
        oev: TermHandle,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let (Some(after), Some(before)) = (
            crate::unsigned_difference(sm),
            crate::unsigned_difference(lg),
        ) && (after.saturated || before.saturated)
        {
            return self.unsigned_saturating_subtraction_antitone_evidence(
                sm, &after, sev, lg, &before, lev, order, oev,
            );
        }
        let (
            Proposition::Equal(
                sres,
                low @ ScalarTerm::ExactIntegerSubtract {
                    left: minuend_term,
                    right: big,
                    ..
                },
            ),
            Proposition::Equal(lres, high @ ScalarTerm::ExactIntegerSubtract { right: sml, .. }),
        ) = (sm, lg)
        else {
            return Ok(None);
        };
        let (int, st, lt, mt, bgt, smt, lot, hit) = (
            self.integer_constant()?,
            self.fixed_scalar_term(sres)?,
            self.fixed_scalar_term(lres)?,
            self.fixed_scalar_term(minuend_term)?,
            self.fixed_scalar_term(big)?,
            self.fixed_scalar_term(sml)?,
            self.fixed_scalar_term(low)?,
            self.fixed_scalar_term(high)?,
        );
        if let (Some((_, lv)), Some((_, hv))) = (low.integer_value(), high.integer_value()) {
            let (_, sv) = sml.integer_value().expect("evaluated small");
            let (_, bv) = big.integer_value().expect("evaluated big");
            if cmp_integer_values(sv, bv).is_ge() {
                let absurd = self.order_contradiction(true, smt, bgt, sv, bv, oev)?;
                let value_type = self.denote(goal)?;
                return Ok(Some(self.empty_eliminate(value_type, absurd)));
            }
            let dec = self.literal_order(lv, hv)?;
            let lb = self.symmetry(int, st, lot, sev);
            let left = self.ord_subst(true, true, lot, st, hit, lb, dec)?;
            let hb = self.symmetry(int, lt, hit, lev);
            return self.ord_subst(true, false, hit, lt, st, hb, left).map(Some);
        }
        if let Some(order) = self.tables.integer_theory.order()
            && low.integer_value().is_none()
            && high.integer_value().is_none()
        {
            return Ok(Some(self.app_const(
                order.int_sub_antitone_eq,
                &[mt, smt, bgt, st, lt, sev, lev, oev],
            )));
        }
        let dec = self.law(CoreLaw::SubAntitone, &[mt, smt, bgt, oev])?;
        let app_low = self.binary_terms(BinaryOp::Sub, mt, bgt)?;
        let app_high = self.binary_terms(BinaryOp::Sub, mt, smt)?;
        let mut bridge_sub = |app_term: TermHandle,
                              res_term: TermHandle,
                              expr_term: TermHandle,
                              sub_scalar: &ScalarTerm,
                              expr_scalar: &ScalarTerm,
                              sub_term: TermHandle,
                              eq_ev: TermHandle|
         -> Result<Option<TermHandle>, BoundedDenotationError> {
            let back = self.symmetry(int, res_term, expr_term, eq_ev);
            if self.arena.structurally_equal(app_term, expr_term) {
                return Ok(Some(back));
            }
            let (Some((_, mv)), Some((_, sv)), Some((_, ev_v))) = (
                minuend_term.integer_value(),
                sub_scalar.integer_value(),
                expr_scalar.integer_value(),
            ) else {
                return Ok(None);
            };
            let Some(br) =
                self.numeral_binary_equation(BinaryOp::Sub, mv, sv, ev_v, mt, sub_term, expr_term)?
            else {
                return Ok(None);
            };
            Ok(Some(self.transitivity(
                int, app_term, expr_term, res_term, br, back,
            )))
        };
        let Some(eq_low) = bridge_sub(app_low, st, lot, big, low, bgt, sev)? else {
            return Ok(None);
        };
        let Some(eq_high) = bridge_sub(app_high, lt, hit, sml, high, smt, lev)? else {
            return Ok(None);
        };
        let left = self.ord_subst(true, true, app_low, st, app_high, eq_low, dec)?;
        self.ord_subst(true, false, app_high, lt, st, eq_high, left)
            .map(Some)
    }

    pub(super) fn unsigned_diff_target_eq(
        &mut self,
        premise: &Proposition,
        side: &crate::UnsignedDifference<'_>,
        res_t: TermHandle,
        eq_ev: TermHandle,
        m_t: TermHandle,
        b_t: TermHandle,
        diff_t: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let Proposition::Equal(_, rhs) = premise else {
            return Ok(None);
        };
        let (core, ord_laws, clamp) = self.integer_clamp_laws()?;
        let int = self.integer_constant()?;
        let zero = self.constant(core.int_zero);
        if !side.saturated && rhs == side.result {
            return Ok(Some((
                diff_t,
                self.app_const1(ord_laws.int_sub_zero, res_t),
            )));
        }
        let rhs_t = self.fixed_scalar_term(rhs)?;
        let target = if side.saturated {
            self.clamp_nonneg_term(diff_t)?
        } else {
            diff_t
        };
        if self.arena.structurally_equal(target, rhs_t) {
            return Ok(Some((target, self.symmetry(int, res_t, rhs_t, eq_ev))));
        }
        let (Some((_, mv)), Some((_, bv))) = (
            side.minuend.integer_value(),
            side.subtrahend.integer_value(),
        ) else {
            return Ok(None);
        };
        let raw_diff_big = unbounded_integer(mv).sub(&unbounded_integer(bv));
        let raw_diff_t = self.math_literal(raw_diff_big.clone())?;
        let Some(raw_diff_iv) = integer_value_of(&raw_diff_big) else {
            return Ok(None);
        };
        let Some(sub_eq) =
            self.numeral_binary_equation(BinaryOp::Sub, mv, bv, raw_diff_iv, m_t, b_t, raw_diff_t)?
        else {
            return Ok(None);
        };
        let back = self.symmetry(int, res_t, rhs_t, eq_ev);
        if !side.saturated {
            if !self.arena.structurally_equal(raw_diff_t, rhs_t) {
                return Ok(None);
            }
            return Ok(Some((
                diff_t,
                self.transitivity(int, diff_t, rhs_t, res_t, sub_eq, back),
            )));
        }
        let clamp_raw = self.clamp_nonneg_term(raw_diff_t)?;
        let clamp_fn = self.constant(clamp.int_clamp_nonneg);
        let target_eq_clamp_raw = self.cong_unary(int, clamp_fn, diff_t, raw_diff_t, sub_eq);
        let clamp_raw_eq_rhs = if raw_diff_big.is_negative() {
            if !self.arena.structurally_equal(zero, rhs_t) {
                return Ok(None);
            }
            let lt_zero = self.literal_order(raw_diff_iv, IntegerValue::Unsigned(0))?;
            let le_zero = self.le_of_lt(raw_diff_t, zero, lt_zero)?;
            let zero_refl = self.le_refl(zero)?;
            let upper_proof = self.app_const(
                clamp.int_clamp_nonneg_le_of_le,
                &[raw_diff_t, zero, le_zero, zero_refl],
            );
            let lower_proof = self.app_const1(clamp.int_clamp_nonneg_nonneg, raw_diff_t);
            self.app_const(
                ord_laws.int_le_antisym,
                &[clamp_raw, zero, upper_proof, lower_proof],
            )
        } else {
            if !self.arena.structurally_equal(raw_diff_t, rhs_t) {
                return Ok(None);
            }
            let nonneg = if raw_diff_big.is_zero() {
                self.le_refl(raw_diff_t)?
            } else {
                let lt = self.literal_order(IntegerValue::Unsigned(0), raw_diff_iv)?;
                self.le_of_lt(zero, raw_diff_t, lt)?
            };
            self.app_const2(clamp.int_clamp_nonneg_of_nonneg, raw_diff_t, nonneg)
        };
        let target_eq_rhs = self.transitivity(
            int,
            target,
            clamp_raw,
            rhs_t,
            target_eq_clamp_raw,
            clamp_raw_eq_rhs,
        );
        Ok(Some((
            target,
            self.transitivity(int, target, rhs_t, res_t, target_eq_rhs, back),
        )))
    }

    pub(super) fn unsigned_saturating_subtraction_antitone_evidence(
        &mut self,
        sm: &Proposition,
        after: &crate::UnsignedDifference<'_>,
        sev: TermHandle,
        lg: &Proposition,
        before: &crate::UnsignedDifference<'_>,
        lev: TermHandle,
        order: &Proposition,
        oev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarType::Integer(integer) = after.result.scalar_type() else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = order else {
            return Ok(None);
        };
        if !matches!(parts.len(), 2 | 3) {
            return Ok(None);
        }
        let (core, ord_laws, clamp) = self.integer_clamp_laws()?;
        let int = self.integer_constant()?;
        let zero = self.constant(core.int_zero);
        let (after_result, m1, b1) = (
            self.fixed_scalar_term(after.result)?,
            self.fixed_scalar_term(after.minuend)?,
            self.fixed_scalar_term(&after.subtrahend)?,
        );
        let (before_result, m2, b2) = (
            self.fixed_scalar_term(before.result)?,
            self.fixed_scalar_term(before.minuend)?,
            self.fixed_scalar_term(&before.subtrahend)?,
        );
        let diff1 = self.binary_terms(BinaryOp::Sub, m1, b1)?;
        let diff2 = self.binary_terms(BinaryOp::Sub, m2, b2)?;
        let Some((target1, eq1)) =
            self.unsigned_diff_target_eq(sm, after, after_result, sev, m1, b1, diff1)?
        else {
            return Ok(None);
        };
        let Some((target2, eq2)) =
            self.unsigned_diff_target_eq(lg, before, before_result, lev, m2, b2, diff2)?
        else {
            return Ok(None);
        };
        let (strict, ord) = if let [minuends, subtrahends] = parts.as_slice() {
            let mut h_m = self.fst(oev);
            if matches!(minuends, Proposition::LessThan(..)) {
                h_m = self.le_of_lt(m1, m2, h_m)?;
            }
            let mut h_b = self.snd(oev);
            if matches!(subtrahends, Proposition::LessThan(..)) {
                h_b = self.le_of_lt(b2, b1, h_b)?;
            }
            let d_le = self.app_const(
                ord_laws.int_sub_monotone_antitone,
                &[m1, m2, b1, b2, h_m, h_b],
            );
            let ord = match (after.saturated, before.saturated) {
                (true, true) => {
                    let d2_le_c2 = self.app_const1(clamp.int_le_clamp_nonneg, diff2);
                    let d1_le_c2 =
                        self.ord_trans(false, false, diff1, diff2, target2, d_le, d2_le_c2)?;
                    let c2_nonneg = self.app_const1(clamp.int_clamp_nonneg_nonneg, diff2);
                    self.app_const(
                        clamp.int_clamp_nonneg_le_of_le,
                        &[diff1, target2, d1_le_c2, c2_nonneg],
                    )
                }
                (true, false) => {
                    let l_nonneg = if let ScalarTerm::Integer { value, .. } = before.result {
                        let value_big = match value {
                            IntegerValue::Signed(signed) => BigInt::from_i128(*signed),
                            IntegerValue::Unsigned(unsigned) => BigInt::from_u128(*unsigned),
                        };
                        self.big_le_numeral(&BigInt::zero(), &value_big)?.ok_or(
                            BoundedDenotationError::Unsupported(
                                "unsigned saturating subtraction order requires a non-negative literal",
                            ),
                        )?
                    } else {
                        self.carrier_bound(before.result, true, &integer)?.1
                    };
                    let l_eq_d2 = self.symmetry(int, target2, before_result, eq2);
                    let d2_nonneg = self.ord_subst(
                        false,
                        false,
                        before_result,
                        target2,
                        zero,
                        l_eq_d2,
                        l_nonneg,
                    )?;
                    self.app_const(
                        clamp.int_clamp_nonneg_le_of_le,
                        &[diff1, target2, d_le, d2_nonneg],
                    )
                }
                (false, true) => {
                    let d2_le_c2 = self.app_const1(clamp.int_le_clamp_nonneg, diff2);
                    self.ord_trans(false, false, diff1, diff2, target2, d_le, d2_le_c2)?
                }
                (false, false) => unreachable!(),
            };
            (false, ord)
        } else if let [minuends, subtrahends, _positive] = parts.as_slice() {
            let h_m = self.fst(oev);
            let tail = self.snd(oev);
            let h_b = self.fst(tail);
            let h_pos = self.snd(tail);
            let d_lt = if matches!(minuends, Proposition::LessThan(..)) {
                let h_b_le = if matches!(subtrahends, Proposition::LessThan(..)) {
                    self.le_of_lt(b2, b1, h_b)?
                } else {
                    h_b
                };
                self.app_const(
                    clamp.int_sub_lt_monotone_antitone_left,
                    &[m1, m2, b1, b2, h_m, h_b_le],
                )
            } else {
                self.app_const(
                    clamp.int_sub_lt_monotone_antitone_right,
                    &[m1, m2, b1, b2, h_m, h_b],
                )
            };
            let pos2 = self.app_const(clamp.int_lt_to_sub_pos, &[b2, m2, h_pos]);
            let lt_diff2 = if after.saturated {
                self.app_const(clamp.int_clamp_nonneg_lt_of_lt, &[diff1, diff2, d_lt, pos2])
            } else {
                d_lt
            };
            let ord = if before.saturated {
                let nonneg2 = self.le_of_lt(zero, diff2, pos2)?;
                let c2_eq_d2 = self.app_const2(clamp.int_clamp_nonneg_of_nonneg, diff2, nonneg2);
                let d2_eq_c2 = self.symmetry(int, target2, diff2, c2_eq_d2);
                self.ord_subst(true, false, diff2, target2, target1, d2_eq_c2, lt_diff2)?
            } else {
                lt_diff2
            };
            (true, ord)
        } else {
            return Ok(None);
        };
        let left = self.ord_subst(strict, true, target1, after_result, target2, eq1, ord)?;
        Ok(Some(self.ord_subst(
            strict,
            false,
            target2,
            before_result,
            after_result,
            eq2,
            left,
        )?))
    }

    /// Elaborates `IntegerMultiplyOrder` using checked `int_mul_le_mono_left`
    /// or `int_mul_le_mono_right` from `mathematical_kernel::arithmetic`.
    pub(in crate::bounded_denotation) fn multiply_order_evidence(
        &mut self,
        nonnegative: &Proposition,
        nonnegative_ev: TermHandle,
        relation: &Proposition,
        relation_ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (
            Proposition::IntegerMathLessOrEqual(_, factor),
            Proposition::IntegerMathLessOrEqual(left, right),
            Proposition::IntegerMathLessOrEqual(
                concl_l @ IntegerMathTerm::Multiply(cl_left, _),
                concl_r @ IntegerMathTerm::Multiply(..),
            ),
        ) = (nonnegative, relation, goal)
        else {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::RulePremiseMismatch("mathematical integer multiply order"),
            ));
        };
        let left_multiplied = cl_left.as_ref() == factor;
        let (ft, lt, rt) = (
            self.math_term(factor)?,
            self.math_term(left)?,
            self.math_term(right)?,
        );
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let (mut result_proof, prod_l, prod_r, l_operands, r_operands) = if left_multiplied {
            (
                self.app_const(
                    mul.int_mul_le_mono_left,
                    &[ft, lt, rt, nonnegative_ev, relation_ev],
                ),
                self.binary_terms(BinaryOp::Mul, ft, lt)?,
                self.binary_terms(BinaryOp::Mul, ft, rt)?,
                (ft, lt),
                (ft, rt),
            )
        } else {
            (
                self.app_const(
                    mul.int_mul_le_mono_right,
                    &[lt, rt, ft, nonnegative_ev, relation_ev],
                ),
                self.binary_terms(BinaryOp::Mul, lt, ft)?,
                self.binary_terms(BinaryOp::Mul, rt, ft)?,
                (lt, ft),
                (rt, ft),
            )
        };
        let (target_l, target_r) = (self.math_term(concl_l)?, self.math_term(concl_r)?);
        for (left_side, prod, target, (a, b), other) in [
            (true, prod_l, target_l, l_operands, prod_r),
            (false, prod_r, target_r, r_operands, target_l),
        ] {
            if !self.arena.structurally_equal(prod, target) {
                let (Some(av), Some(bv), Some(cv)) = (
                    self.closed_math_value(a),
                    self.closed_math_value(b),
                    self.closed_math_value(target),
                ) else {
                    return Err(BoundedDenotationError::Unsupported(
                        "multiplied numeral exceeds existing numeral evidence",
                    ));
                };
                let eq = self
                    .numeral_binary_equation_big(BinaryOp::Mul, av, bv, cv, a, b, target)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "multiplied numeral lacks exact multiplication evidence",
                    ))?;
                result_proof =
                    self.ord_subst(false, left_side, prod, target, other, eq, result_proof)?;
            }
        }
        Ok(result_proof)
    }

    /// Elaborates `IntegerPowerOfTwoOrder` using checked `int_pow2_mono` and
    /// checked binary power-of-two evaluation from `mathematical_kernel::arithmetic`.
    pub(in crate::bounded_denotation) fn power_of_two_order_evidence(
        &mut self,
        order: &Proposition,
        order_ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let lifted = lift_fixed_integer_relation(order);
        let order_prop = if matches!(order, Proposition::IntegerMathLessOrEqual(..)) {
            Some(order)
        } else {
            lifted.as_ref()
        };
        let Some(Proposition::IntegerMathLessOrEqual(low, high)) = order_prop else {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::RulePremiseMismatch("power-of-two order"),
            ));
        };
        let IntegerMathTerm::IntegerLiteral(lit) = low else {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::RulePremiseMismatch("power-of-two order from a literal exponent"),
            ));
        };
        let low_val = BigInt::from_u128(lit.magnitude());
        if let Some(high_val) = eval_closed_math(high)? {
            if low_val > high_val {
                let pt = self.denote(order)?;
                let gt = self.denote(goal)?;
                return self.closed_relation_refutation(pt, order_ev, gt)?.ok_or(
                    BoundedDenotationError::Unsupported(
                        "power-of-two closed premise refutation exceeds literal range",
                    ),
                );
            }
            let parse_shift = |value: &BigInt| {
                value
                    .to_u64()
                    .and_then(|bit_count| usize::try_from(bit_count).ok())
                    .ok_or(BoundedDenotationError::Unsupported(
                        "power-of-two exponent exceeds literal bit budget",
                    ))
            };
            let (low_shift, high_shift) = (parse_shift(&low_val)?, parse_shift(&high_val)?);
            let p_lo = BigInt::from_u64(1).shl_bits(low_shift);
            let p_hi = BigInt::from_u64(1).shl_bits(high_shift);
            let lt = self.math_literal(p_lo.clone())?;
            let ht = self.math_literal(p_hi.clone())?;
            if low_val == high_val {
                return self.le_refl(lt);
            }
            if !closed_predicates::PredicateBudget::admits_literal_bits(p_hi.bit_length()) {
                return Err(BoundedDenotationError::Unsupported(
                    "power-of-two literal exceeds numeral bit budget",
                ));
            }
            let strict = self.positive_order_big(&p_lo, &p_hi)?;
            return self.le_of_lt(lt, ht, strict);
        }
        let Some(low_u64) = low_val.to_u64() else {
            return Err(BoundedDenotationError::Unsupported(
                "power-of-two exponent exceeds numeral bit budget",
            ));
        };
        let low_bits = usize::try_from(low_u64)
            .ok()
            .and_then(|bit_count| bit_count.checked_add(1))
            .ok_or(BoundedDenotationError::Unsupported(
                "power-of-two exponent exceeds numeral bit budget",
            ))?;
        if !closed_predicates::PredicateBudget::admits_literal_bits(low_bits) {
            return Err(BoundedDenotationError::Unsupported(
                "power-of-two literal exceeds numeral bit budget",
            ));
        }
        let (_, _, _, pow2) = self.ensure_integer_pow2_laws()?;
        let (low_t, zero_le_low, pow2_eq) = self.pow2_binary_literal_eq(low_u64)?;
        let high_t = self.math_term(high)?;
        let mono = self.app_const(pow2.int_pow2_mono, &[low_t, high_t, zero_le_low, order_ev]);
        let pow2_low = self.pow2_term(low_t)?;
        let pow2_high = self.pow2_term(high_t)?;
        let lit_pow2 = self.math_literal(BigInt::from_u64(1).shl_bits(low_u64 as usize))?;
        self.ord_subst(false, true, pow2_low, lit_pow2, pow2_high, pow2_eq, mono)
    }

    pub(in crate::bounded_denotation) fn mathematical_order_translation(
        &mut self,
        relation: &Proposition,
        addend: &IntegerMathTerm,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::IntegerMathLessOrEqual(left, right) = relation else {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::RulePremiseMismatch("mathematical integer order translation"),
            ));
        };
        let (left_term, right_term, addend_term) = (
            self.math_term(left)?,
            self.math_term(right)?,
            self.math_term(addend)?,
        );
        let mut translated_evidence = self.law(
            CoreLaw::AddMonotone,
            &[left_term, right_term, addend_term, ev],
        )?;
        let (left_sum, right_sum) = (
            self.binary_terms(BinaryOp::Add, left_term, addend_term)?,
            self.binary_terms(BinaryOp::Add, right_term, addend_term)?,
        );
        let (left_result, right_result) = (
            self.math_term(&IntegerMathTerm::Add(
                Box::new(left.clone()),
                Box::new(addend.clone()),
            ))?,
            self.math_term(&IntegerMathTerm::Add(
                Box::new(right.clone()),
                Box::new(addend.clone()),
            ))?,
        );
        for (left_side, sum, target, orig, other) in [
            (true, left_sum, left_result, left_term, right_sum),
            (false, right_sum, right_result, right_term, left_result),
        ] {
            if !self.arena.structurally_equal(sum, target) {
                let (Some(original_value), Some(addend_value), Some(target_value)) = (
                    self.closed_math_value(orig),
                    self.closed_math_value(addend_term),
                    self.closed_math_value(target),
                ) else {
                    return Err(BoundedDenotationError::Unsupported(
                        "translated numeral exceeds existing numeral evidence",
                    ));
                };
                let eq = self
                    .numeral_binary_equation_big(
                        BinaryOp::Add,
                        original_value,
                        addend_value,
                        target_value,
                        orig,
                        addend_term,
                        target,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "translated numeral lacks exact addition evidence",
                    ))?;
                translated_evidence = self.ord_subst(
                    false,
                    left_side,
                    sum,
                    target,
                    other,
                    eq,
                    translated_evidence,
                )?;
            }
        }
        Ok(translated_evidence)
    }

    pub(in crate::bounded_denotation) fn order_antisymmetry_evidence(
        &mut self,
        order: &Proposition,
        fwd: TermHandle,
        bwd: TermHandle,
        concl: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (lt, rt) = if let Proposition::LessOrEqual(left, right) = order {
            (
                self.fixed_scalar_term(left)?,
                self.fixed_scalar_term(right)?,
            )
        } else if let Proposition::IntegerMathLessOrEqual(left, right) = order {
            (self.math_term(left)?, self.math_term(right)?)
        } else {
            return Err(BoundedDenotationError::Unsupported("antisymmetry order"));
        };
        let ev = self.law(CoreLaw::LeAntisym, &[lt, rt, fwd, bwd])?;
        let Some((carrier, al, ar)) = self.identity_parts(concl) else {
            return Err(BoundedDenotationError::Unsupported(
                "antisymmetry conclusion is not an identity",
            ));
        };
        if self.arena.structurally_equal(al, lt) && self.arena.structurally_equal(ar, rt) {
            Ok(ev)
        } else if self.arena.structurally_equal(al, rt) && self.arena.structurally_equal(ar, lt) {
            Ok(self.symmetry(carrier, lt, rt, ev))
        } else {
            Err(BoundedDenotationError::Unsupported(
                "antisymmetry denotation changed endpoints",
            ))
        }
    }

    pub(in crate::bounded_denotation) fn cast_bound_evidence(
        &mut self,
        root_bd: &Proposition,
        root_ev: TermHandle,
        chain: &CheckedIntegerCastChain,
        ax_ev: &[TermHandle],
        axioms: &[Proposition],
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let goal = self.denote(concl)?;
        let Some((strict, gl, gr)) = (match self.integer_relation(goal) {
            Some(IntegerRelation::LessThan { left, right }) => Some((true, left, right)),
            Some(IntegerRelation::LessOrEqual { left, right }) => Some((false, left, right)),
            _ => None,
        }) else {
            return Ok(None);
        };
        let is_truth_root = *root_bd == Proposition::Truth;
        let (mut edges, mut vals, mut prev) = (
            Vec::with_capacity(chain.definition_axioms().len()),
            if is_truth_root {
                let mut vals = Vec::with_capacity(chain.definition_axioms().len() + 1);
                vals.push(chain.root());
                vals
            } else {
                Vec::new()
            },
            self.fixed_scalar_term(chain.root())?,
        );
        let cast_op = |term: &ScalarTerm| {
            if let ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                ..
            } = term
            {
                Some(IntegerOperation::Unary(
                    UnaryOp::Widen(*target_type),
                    *source_type,
                ))
            } else if let ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                ..
            } = term
            {
                Some(IntegerOperation::Unary(
                    UnaryOp::ExactCast(*target_type),
                    *source_type,
                ))
            } else {
                None
            }
        };
        for (&idx, &ax) in chain.definition_axioms().iter().zip(ax_ev) {
            let Some((lhs, rhs)) = axioms.get(idx).and_then(Proposition::as_equal) else {
                return Ok(None);
            };
            let (next, def, cast_operation, ax) = if let Some(cast_operation) = cast_op(rhs) {
                (lhs, rhs, cast_operation, ax)
            } else if let Some(cast_operation) = cast_op(lhs) {
                let int = self.integer_constant()?;
                let (lt, rt) = (self.fixed_scalar_term(lhs)?, self.fixed_scalar_term(rhs)?);
                (rhs, lhs, cast_operation, self.symmetry(int, lt, rt, ax))
            } else {
                return Ok(None);
            };
            let (app, nt) = (self.fixed_scalar_term(def)?, self.fixed_scalar_term(next)?);
            edges.push((cast_operation, prev, nt, app, ax));
            prev = nt;
            if is_truth_root {
                vals.push(next);
            }
        }
        let target = self.fixed_scalar_term(chain.target())?;
        let (mut bd, mut bty, ep, moving, start) = if is_truth_root {
            if strict || vals.len() != chain.carriers().len() {
                return Ok(None);
            }
            let (lower, upper) = (
                self.arena.structurally_equal(gr, target),
                self.arena.structurally_equal(gl, target),
            );
            if lower == upper {
                return Ok(None);
            }
            let root_carried = matches!(
                chain.root(),
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
            );
            let mut sel: Option<(usize, IntegerValue)> = None;
            for (carrier_index, carrier) in chain.carriers().iter().enumerate() {
                if carrier_index == 0 && !root_carried {
                    continue;
                }
                let endpoint = if lower {
                    carrier.minimum_value()
                } else {
                    carrier.maximum_value()
                };
                let Some(cand) = endpoint else {
                    continue;
                };
                if !sel.is_some_and(|(_, current_val)| {
                    if lower {
                        !cmp_integer_values(cand, current_val).is_gt()
                    } else {
                        !cmp_integer_values(cand, current_val).is_lt()
                    }
                }) {
                    sel = Some((carrier_index, cand));
                }
            }
            let Some((origin, _)) = sel else {
                return Ok(None);
            };
            let (eps, ev) = self.carrier_bound(vals[origin], lower, &chain.carriers()[origin])?;
            let (ep, vt) = (
                self.fixed_scalar_term(&eps)?,
                self.fixed_scalar_term(vals[origin])?,
            );
            let bt = if lower {
                self.order_term(false, ep, vt)?
            } else {
                self.order_term(false, vt, ep)?
            };
            (ev, bt, ep, usize::from(lower), origin)
        } else {
            let rty = self.denote(root_bd)?;
            let Some((left_term, right_term)) = (match self.integer_relation(rty) {
                Some(IntegerRelation::LessThan { left, right }) if strict => Some((left, right)),
                Some(IntegerRelation::LessOrEqual { left, right }) if !strict => {
                    Some((left, right))
                }
                _ => None,
            }) else {
                return Ok(None);
            };
            let root = self.fixed_scalar_term(chain.root())?;
            let (ep, mv) = if self.arena.structurally_equal(right_term, root) {
                (left_term, 1)
            } else if self.arena.structurally_equal(left_term, root) {
                (right_term, 0)
            } else {
                return Ok(None);
            };
            (root_ev, rty, ep, mv, 0)
        };
        let int = self.integer_constant()?;
        for &(cast_operation, prev, next, app, def) in &edges[start..] {
            let id_ev = self.law(CoreLaw::CastId(cast_operation), &[prev])?;
            let fwd = self.transitivity(int, next, app, prev, def, id_ev);
            let eq_ty = self.id(int, next, prev);
            let sg = if moving == 1 {
                self.order_term(strict, ep, next)?
            } else {
                self.order_term(strict, next, ep)?
            };
            let Some(nb) = self.order_substitution_evidence(bty, bd, eq_ty, fwd, moving, sg)?
            else {
                return Ok(None);
            };
            bd = nb;
            bty = sg;
        }
        Ok(self.arena.structurally_equal(bty, goal).then_some(bd))
    }

    /// Derives `Proposition::IntegerIeeeFloatExact { source, target }` inside the
    /// mathematical kernel by exhibiting a signed significand `s` and nonnegative
    /// shift exponent `e` with `s * 2^e = source`, `-2^p <= s <= 2^p`, and
    /// `-2^(e_max + 1) < source < 2^(e_max + 1)`.
    pub(in crate::bounded_denotation) fn integer_float_exact_evidence(
        &mut self,
        source: &ScalarTerm,
        target: semantic_vocabulary::IeeeFloatFormat,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Some(int_ty) = source.scalar_type().as_integer() else {
            return Err(BoundedDenotationError::Unsupported(
                "integer-to-float exactness requires an integer source",
            ));
        };
        let carrier = semantic_vocabulary::fixed_integer_type(int_ty).map_err(|_| {
            BoundedDenotationError::Unsupported(
                "integer-to-float exactness requires a fixed-width integer source",
            )
        })?;
        let (precision, maximum_exponent) = match target {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => (24u64, 127u64),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => (53u64, 1023u64),
        };
        let all_values = carrier.width() - u64::from(carrier.is_signed()) <= precision
            && carrier.width() - 1 <= maximum_exponent;
        let carried_source = matches!(
            source,
            ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
        );
        if !(all_values && carried_source) && !matches!(source, ScalarTerm::Integer { .. }) {
            return Err(BoundedDenotationError::Unsupported(
                "integer-to-float exactness requires a representable carrier value or literal",
            ));
        }
        let exact_pred_pos = self.integer_float_exact_predicate(target)?;
        let exact_pred = self.constant(exact_pred_pos);
        let (core, _, mul, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let int_mul = self.constant(core.int_mul);
        let int_neg = self.constant(core.int_neg);
        let int_pow2 = self.constant(pow2.int_pow2);

        let zero = self.binary_term(false, 0)?;
        let n_t = self.fixed_scalar_term(source)?;
        let p_big = BigInt::from_u64(1).shl_bits(precision as usize);
        let neg_p_big = p_big.negate();
        let p_bound = self.math_literal(p_big.clone())?;
        let neg_p_bound = self.math_literal(neg_p_big.clone())?;
        let exp_limit_big = BigInt::from_u64(maximum_exponent + 1);
        let exp_limit = self.math_literal(exp_limit_big.clone())?;
        let exp_bound = self.app(int_pow2, exp_limit);
        let neg_exp_bound = self.app(int_neg, exp_bound);

        let (s_t, e_t, ev_c1, ev_c2, ev_c3, ev_c4, bit_bound, n_lt_two_k, neg_two_k_lt_n) =
            if let ScalarTerm::Integer { value, .. } = source {
                let (val_big, magnitude) = match value {
                    IntegerValue::Signed(raw_value) => {
                        (BigInt::from_i128(*raw_value), raw_value.unsigned_abs())
                    }
                    IntegerValue::Unsigned(raw_value) => {
                        (BigInt::from_u128(*raw_value), *raw_value)
                    }
                };
                let (s_big, tz, bit_bound) = if magnitude == 0 {
                    (BigInt::zero(), 0u64, 1u64)
                } else {
                    let tz = u64::from(magnitude.trailing_zeros());
                    let odd = magnitude >> tz;
                    let s_big = if val_big.is_negative() {
                        BigInt::from_u128(odd).negate()
                    } else {
                        BigInt::from_u128(odd)
                    };
                    let bit_bound = u64::from(u128::BITS - magnitude.leading_zeros());
                    (s_big, tz, bit_bound)
                };
                let s_t = self.math_literal(s_big.clone())?;
                let (e_t, ev_c1, pow2_e_eq) = self.pow2_binary_literal_eq(tz)?;
                let pow2_e_val = BigInt::from_u64(1).shl_bits(tz as usize);
                let pow2_e_lit = self.math_literal(pow2_e_val.clone())?;
                let pow2_e = self.app(int_pow2, e_t);
                let mul_s_pow2 = self.binary_terms(BinaryOp::Mul, s_t, pow2_e)?;
                let mul_s_lit = self.binary_terms(BinaryOp::Mul, s_t, pow2_e_lit)?;
                let mul_s = self.app(int_mul, s_t);
                let cong_mul = self.source_congruence(mul_s, pow2_e, pow2_e_lit, pow2_e_eq)?;
                let eval_mul = self.rem_eval_mul_big(&s_big, &pow2_e_val)?;
                let ev_c2 = self.transitivity(int, mul_s_pow2, mul_s_lit, n_t, cong_mul, eval_mul);
                let ev_c3 = self.big_le_numeral(&neg_p_big, &s_big)?.ok_or(
                    BoundedDenotationError::Unsupported("significand below -2^p"),
                )?;
                let ev_c4 = self
                    .big_le_numeral(&s_big, &p_big)?
                    .ok_or(BoundedDenotationError::Unsupported("significand above 2^p"))?;
                let two_k_big = BigInt::from_u64(1).shl_bits(bit_bound as usize);
                let neg_two_k_big = two_k_big.negate();
                let n_lt_two_k = self
                    .big_lt_numeral(&val_big, &two_k_big)?
                    .ok_or(BoundedDenotationError::Unsupported("literal not below 2^k"))?;
                let neg_two_k_lt_n = self.big_lt_numeral(&neg_two_k_big, &val_big)?.ok_or(
                    BoundedDenotationError::Unsupported("literal not above -2^k"),
                )?;
                (
                    s_t,
                    e_t,
                    ev_c1,
                    ev_c2,
                    ev_c3,
                    ev_c4,
                    bit_bound,
                    n_lt_two_k,
                    neg_two_k_lt_n,
                )
            } else if all_values && carried_source {
                let ev_c1 = self.le_refl(zero)?;
                let ev_c2 = self.app_const1(mul.int_mul_one_right, n_t);
                let (min_ep, min_le_n) = self.carrier_bound(source, true, &int_ty)?;
                let (max_ep, n_le_max) = self.carrier_bound(source, false, &int_ty)?;
                let min_big = int_ty
                    .minimum_big()
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer-to-float exactness requires a known minimum endpoint",
                    ))?;
                let max_big = int_ty
                    .maximum_big()
                    .ok_or(BoundedDenotationError::Unsupported(
                        "integer-to-float exactness requires a known maximum endpoint",
                    ))?;
                let min_t = self.fixed_scalar_term(&min_ep)?;
                let max_t = self.fixed_scalar_term(&max_ep)?;
                let neg_p_le_min = self.big_le_numeral(&neg_p_big, &min_big)?.ok_or(
                    BoundedDenotationError::Unsupported("carrier minimum below -2^p"),
                )?;
                let ev_c3 = self.ord_trans(
                    false,
                    false,
                    neg_p_bound,
                    min_t,
                    n_t,
                    neg_p_le_min,
                    min_le_n,
                )?;
                let max_le_p = self.big_le_numeral(&max_big, &p_big)?.ok_or(
                    BoundedDenotationError::Unsupported("carrier maximum above 2^p"),
                )?;
                let ev_c4 =
                    self.ord_trans(false, false, n_t, max_t, p_bound, n_le_max, max_le_p)?;

                let bit_bound = precision + 1;
                let two_k_big = BigInt::from_u64(1).shl_bits(bit_bound as usize);
                let neg_two_k_big = two_k_big.negate();
                let two_k_t = self.math_literal(two_k_big.clone())?;
                let neg_two_k_t = self.math_literal(neg_two_k_big.clone())?;
                let p_lt_two_k = self
                    .big_lt_numeral(&p_big, &two_k_big)?
                    .ok_or(BoundedDenotationError::Unsupported("2^p < 2^(p+1) failed"))?;
                let n_lt_two_k =
                    self.ord_trans(false, true, n_t, p_bound, two_k_t, ev_c4, p_lt_two_k)?;
                let neg_two_k_lt_neg_p = self.big_lt_numeral(&neg_two_k_big, &neg_p_big)?.ok_or(
                    BoundedDenotationError::Unsupported("-2^(p+1) < -2^p failed"),
                )?;
                let neg_two_k_lt_n = self.ord_trans(
                    true,
                    false,
                    neg_two_k_t,
                    neg_p_bound,
                    n_t,
                    neg_two_k_lt_neg_p,
                    ev_c3,
                )?;
                (
                    n_t,
                    zero,
                    ev_c1,
                    ev_c2,
                    ev_c3,
                    ev_c4,
                    bit_bound,
                    n_lt_two_k,
                    neg_two_k_lt_n,
                )
            } else {
                return Err(BoundedDenotationError::Unsupported(
                    "integer-to-float exactness requires a representable carrier or literal",
                ));
            };

        let (k_t, k_nonneg, pow2_k_eq) = self.pow2_binary_literal_eq(bit_bound)?;
        let pow2_k = self.app(int_pow2, k_t);
        let two_k_big = BigInt::from_u64(1).shl_bits(bit_bound as usize);
        let two_k_t = self.math_literal(two_k_big)?;
        let k_le_lim = self
            .big_le_numeral(&BigInt::from_u64(bit_bound), &exp_limit_big)?
            .ok_or(BoundedDenotationError::Unsupported(
                "exponent exceeds IEEE maximum exponent",
            ))?;
        let pow2_k_le_exp =
            self.app_const(pow2.int_pow2_mono, &[k_t, exp_limit, k_nonneg, k_le_lim]);

        let two_k_eq_pow2_k = self.symmetry(int, pow2_k, two_k_t, pow2_k_eq);
        let n_lt_pow2_k = self.ord_subst(
            true,
            false,
            two_k_t,
            pow2_k,
            n_t,
            two_k_eq_pow2_k,
            n_lt_two_k,
        )?;
        let ev_c6 = self.ord_trans(
            true,
            false,
            n_t,
            pow2_k,
            exp_bound,
            n_lt_pow2_k,
            pow2_k_le_exp,
        )?;

        let neg_pow2_k = self.app(int_neg, pow2_k);
        let neg_two_k_app = self.app(int_neg, two_k_t);
        let neg_two_k_eq_neg_pow2_k =
            self.source_congruence(int_neg, two_k_t, pow2_k, two_k_eq_pow2_k)?;
        let neg_pow2_k_lt_n = self.ord_subst(
            true,
            true,
            neg_two_k_app,
            neg_pow2_k,
            n_t,
            neg_two_k_eq_neg_pow2_k,
            neg_two_k_lt_n,
        )?;
        let neg_exp_le_neg_pow2_k = self.int_neg_le_antitone(pow2_k, exp_bound, pow2_k_le_exp)?;
        let ev_c5 = self.ord_trans(
            false,
            true,
            neg_exp_bound,
            neg_pow2_k,
            n_t,
            neg_exp_le_neg_pow2_k,
            neg_pow2_k_lt_n,
        )?;

        let p5 = self.pair(ev_c5, ev_c6);
        let p4 = self.pair(ev_c4, p5);
        let p3 = self.pair(ev_c3, p4);
        let p2 = self.pair(ev_c2, p3);
        let p1 = self.pair(ev_c1, p2);
        let pe = self.pair(e_t, p1);
        let ps = self.pair(s_t, pe);
        let goal_type = self.app(exact_pred, n_t);
        Ok(self.ascribe(goal_type, ps))
    }
}
