// Derives `IntegerMultipleRemainder` by normalizing the dividend as a
// polynomial over `Int`, eliminating disjunctive divisibility premises, and
// factoring every monomial as a multiple of the literal divisor.

use super::*;

type VarKey = (IntegerType, ValueId);
type Monomial = Vec<VarKey>;
type Poly = Vec<(Monomial, BigInt)>;

/// Flat key/value table for variables known divisible by the current divisor.
/// Replaces `BTreeMap<VarKey, (TermHandle, TermHandle)>` with contiguous
/// zero-node-allocation storage over the small active variable set.
struct KnownDivisible {
    entries: Vec<(VarKey, TermHandle, TermHandle)>,
}

impl KnownDivisible {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
        }
    }

    fn insert_if_absent(&mut self, key: VarKey, ty: TermHandle, ev: TermHandle) {
        if !self
            .entries
            .iter()
            .any(|(entry_key, _, _)| *entry_key == key)
        {
            self.entries.push((key, ty, ev));
        }
    }

    fn insert_or_replace(&mut self, key: VarKey, ty: TermHandle, ev: TermHandle) {
        if let Some(slot) = self
            .entries
            .iter_mut()
            .find(|(entry_key, _, _)| *entry_key == key)
        {
            slot.1 = ty;
            slot.2 = ev;
        } else {
            self.entries.push((key, ty, ev));
        }
    }

    fn get_entry(&self, key: VarKey) -> Option<(VarKey, (TermHandle, TermHandle))> {
        self.entries
            .iter()
            .find(|(entry_key, _, _)| *entry_key == key)
            .map(|&(entry_key, ty, ev)| (entry_key, (ty, ev)))
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn iter(&self) -> std::slice::Iter<'_, (VarKey, TermHandle, TermHandle)> {
        self.entries.iter()
    }
}

struct MultipleContext<'a> {
    defs: &'a [(Proposition, TermHandle)],
    math_eqs: &'a [(&'a Proposition, TermHandle)],
    divisor_big: BigInt,
    divisor_lit: TermHandle,
    divisor_sign_ev: TermHandle,
    divisor_positive: bool,
    int: TermHandle,
    zero: TermHandle,
    one: TermHandle,
}

#[derive(Clone, Copy)]
enum PolyExpandSource<'a> {
    Defs { upper_slot: usize },
    Premises(&'a [(&'a Proposition, TermHandle)]),
}

impl Denotation {
    /// Derive `result <= 0` or `0 <= result` for `AcceptedProofRule::IntegerMultipleRemainder`
    /// by normalizing the dividend polynomial in the checked integer ring and applying
    /// `int_rem_mul_zero_pos` / `int_rem_mul_zero_neg`.
    pub(super) fn multiple_remainder_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessOrEqual(goal_left, goal_right) = goal else {
            return Ok(None);
        };
        let goal_is_upper = if goal_left == &witness.target {
            true
        } else if goal_right == &witness.target {
            false
        } else {
            return Ok(None);
        };
        let (scalar_type, dividend, divisor, result_def_eq, upper_slot) =
            if let ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            } = &witness.target
            {
                (
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    None,
                    defs.len(),
                )
            } else if matches!(&witness.target, ScalarTerm::Value { .. }) {
                let Some((
                    def_prop @ Proposition::Equal(
                        result,
                        ScalarTerm::ExactIntegerRemainder {
                            scalar_type,
                            left,
                            right,
                        },
                    ),
                    def_eq,
                )) = defs.last()
                else {
                    return Ok(None);
                };
                if result != &witness.target {
                    return Ok(None);
                }
                (
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    Some((def_prop, *def_eq)),
                    defs.len() - 1,
                )
            } else {
                return Ok(None);
            };

        let (divisor_val, divisor_eq, divisor_lit) = if let ScalarTerm::Integer {
            scalar_type: actual,
            value,
        } = divisor
        {
            if *actual != scalar_type {
                return Ok(None);
            }
            (*value, None, self.fixed_scalar_term(divisor)?)
        } else if matches!(divisor, ScalarTerm::Value { .. }) {
            let Some((
                def_prop @ Proposition::Equal(
                    _,
                    lit_term @ ScalarTerm::Integer {
                        scalar_type: actual,
                        value,
                    },
                ),
                eq,
            )) = defs[..upper_slot].iter().find(
                |(premise, _)| matches!(premise, Proposition::Equal(lhs, _) if lhs == divisor),
            )
            else {
                return Ok(None);
            };
            if *actual != scalar_type {
                return Ok(None);
            }
            let lit_h = self.fixed_scalar_term(lit_term)?;
            let div_h = self.fixed_scalar_term(divisor)?;
            let eq_ty = self.denote(def_prop)?;
            let oriented =
                self.orient_eq_type(eq_ty, div_h, lit_h, *eq, "unexpected equality orientation")?;
            (*value, Some(oriented), lit_h)
        } else {
            return Ok(None);
        };

        if matches!(
            divisor_val,
            IntegerValue::Signed(0) | IntegerValue::Unsigned(0)
        ) {
            return Ok(None);
        }
        let divisor_big = unbounded_integer(divisor_val);
        let divisor_positive = !divisor_big.is_negative();
        let Some(divisor_sign_ev) = (if divisor_positive {
            self.integer_le_numeral(IntegerValue::Unsigned(1), divisor_val)?
        } else {
            self.integer_le_numeral(divisor_val, IntegerValue::Signed(-1))?
        }) else {
            return Ok(None);
        };

        let _ = self.integer_div_laws()?;
        let int = self.integer_constant()?;
        let zero = self.binary_term(false, 0)?;
        let one = self.binary_term(false, 1)?;

        let mut known_divisible = KnownDivisible::new();
        let mut disjs: Vec<(Vec<VarKey>, Vec<TermHandle>, TermHandle)> = Vec::new();
        let mut math_eqs: Vec<(&Proposition, TermHandle)> = Vec::new();
        self.collect_multiple_premises(
            root_bound,
            root_ev,
            scalar_type,
            divisor_val,
            &mut known_divisible,
            &mut disjs,
            &mut math_eqs,
        )?;

        let context = MultipleContext {
            defs,
            math_eqs: &math_eqs,
            divisor_big,
            divisor_lit,
            divisor_sign_ev,
            divisor_positive,
            int,
            zero,
            one,
        };

        let mut active_math = vec![false; math_eqs.len()];
        let Some((poly, eq_poly)) = self.expand_scalar_poly(
            dividend,
            PolyExpandSource::Defs { upper_slot },
            &mut active_math,
            &context,
        )?
        else {
            return Ok(None);
        };

        let dividend_term = self.fixed_scalar_term(dividend)?;
        let divisor_term = self.fixed_scalar_term(divisor)?;
        let target_term = self.fixed_scalar_term(&witness.target)?;
        let result_def_eq = match result_def_eq {
            Some((def_prop, def_eq)) => {
                let (_, _, _, div_ops, _) = self.integer_div_laws()?;
                let rem_actual = self.app_const2(div_ops.int_rem, dividend_term, divisor_term);
                let eq_ty = self.denote(def_prop)?;
                Some(self.orient_eq_type(
                    eq_ty,
                    target_term,
                    rem_actual,
                    def_eq,
                    "unexpected equality orientation",
                )?)
            }
            None => None,
        };
        let goal_ty = self.denote(goal)?;
        let disj_refs: Vec<(&[VarKey], &[TermHandle], TermHandle)> = disjs
            .iter()
            .map(|(ks, ts, step_ev)| (ks.as_slice(), ts.as_slice(), *step_ev))
            .collect();

        self.discharge_multiple_disjs(
            &context,
            &poly,
            dividend_term,
            divisor_term,
            target_term,
            goal_ty,
            goal_is_upper,
            eq_poly,
            divisor_eq,
            result_def_eq,
            &known_divisible,
            &disj_refs,
        )
    }

    fn collect_multiple_premises<'a>(
        &mut self,
        root_bound: &'a Proposition,
        root_ev: TermHandle,
        scalar_type: IntegerType,
        divisor_val: IntegerValue,
        known: &mut KnownDivisible,
        disjs: &mut Vec<(Vec<VarKey>, Vec<TermHandle>, TermHandle)>,
        math_eqs: &mut Vec<(&'a Proposition, TermHandle)>,
    ) -> Result<(), BoundedDenotationError> {
        if matches!(root_bound, Proposition::Truth) {
            return Ok(());
        }
        let parts: &[Proposition] = if let Proposition::Conjunction(parts) = root_bound
            && !parts.is_empty()
        {
            parts.as_slice()
        } else {
            std::slice::from_ref(root_bound)
        };
        let mut current_ev = root_ev;
        for (idx, prop) in parts.iter().enumerate() {
            let ev = if idx + 1 < parts.len() {
                let head = self.fst(current_ev);
                current_ev = self.snd(current_ev);
                head
            } else {
                current_ev
            };
            if matches!(prop, Proposition::IntegerMathEqual(..)) {
                math_eqs.push((prop, ev));
            } else if let Some(key) = match_factor_divisible_prop(prop, scalar_type, divisor_val) {
                let ty = self.denote(prop)?;
                known.insert_if_absent(key, ty, ev);
            } else if let Proposition::Disjunction(alts) = prop
                && alts.len() >= 2
            {
                let mut keys = Vec::with_capacity(alts.len());
                let mut tys = Vec::with_capacity(alts.len());
                let mut all_match = true;
                for alt in alts {
                    if let Some(key) = match_factor_divisible_prop(alt, scalar_type, divisor_val) {
                        keys.push(key);
                        tys.push(self.denote(alt)?);
                    } else {
                        all_match = false;
                        break;
                    }
                }
                if all_match {
                    disjs.push((keys, tys, ev));
                }
            }
        }
        Ok(())
    }

    /// Derive `Id Int (int_rem dividend_term divisor_term) zero` from
    /// `divd_eq_kd : Id Int dividend_term (factor_k * ctx.divisor_lit)` and optional `divisor_eq`.
    fn prove_rem_eq_zero_from_factor(
        &mut self,
        ctx: &MultipleContext<'_>,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        factor_k: TermHandle,
        kd: TermHandle,
        divd_eq_kd: TermHandle,
        divisor_eq: Option<TermHandle>,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let (_, _, _, div_ops, div_laws) = self.integer_div_laws()?;
        let rem_head = self.constant(div_ops.int_rem);
        let rem_divd_lit = self
            .arena
            .apply_binary(rem_head, dividend_term, ctx.divisor_lit);
        let rem_kd_lit = self.arena.apply_binary(rem_head, kd, ctx.divisor_lit);
        let rem_cong = self.cong_binary_side(
            ctx.int,
            rem_head,
            false,
            ctx.divisor_lit,
            dividend_term,
            kd,
            divd_eq_kd,
        );
        let rem_zero_decl = if ctx.divisor_positive {
            div_laws.int_rem_mul_zero_pos
        } else {
            div_laws.int_rem_mul_zero_neg
        };
        let rem_kd_zero = self.app_const(
            rem_zero_decl,
            &[factor_k, ctx.divisor_lit, ctx.divisor_sign_ev],
        );
        let mut rem_eq_zero = self.transitivity(
            ctx.int,
            rem_divd_lit,
            rem_kd_lit,
            ctx.zero,
            rem_cong,
            rem_kd_zero,
        );
        let rem_actual = self
            .arena
            .apply_binary(rem_head, dividend_term, divisor_term);
        if let Some(d_eq) = divisor_eq {
            let cong_d = self.cong_binary_side(
                ctx.int,
                rem_head,
                true,
                dividend_term,
                divisor_term,
                ctx.divisor_lit,
                d_eq,
            );
            rem_eq_zero = self.transitivity(
                ctx.int,
                rem_actual,
                rem_divd_lit,
                ctx.zero,
                cong_d,
                rem_eq_zero,
            );
        }
        Ok((rem_actual, rem_eq_zero))
    }

    /// Derive `Id Int vt (int_mul (int_quot vt d_term) d_term)` from
    /// `rem_ev : rem_ty` where `rem_ty` is `Id Int (int_rem vt d_term) zero` (either orientation).
    fn prove_var_eq_quot_mul_divisor(
        &mut self,
        int: TermHandle,
        zero: TermHandle,
        vt: TermHandle,
        d_term: TermHandle,
        rem_ty: TermHandle,
        rem_ev: TermHandle,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (_, order, _, div_ops, div_laws) = self.integer_div_laws()?;
        let qv = self.app_const2(div_ops.int_quot, vt, d_term);
        let rv = self.app_const2(div_ops.int_rem, vt, d_term);
        let qv_d = self.binary_terms(BinaryOp::Mul, qv, d_term)?;
        let qvd_plus_0 = self.binary_terms(BinaryOp::Add, qv_d, zero)?;
        let qvd_plus_rv = self.binary_terms(BinaryOp::Add, qv_d, rv)?;
        let add_z = self.app_const1(order.int_add_zero_right, qv_d);
        let e1 = self.symmetry(int, qvd_plus_0, qv_d, add_z);
        let refl_qvd = self.refl(int, qv_d);
        let zero_eq_rv =
            self.orient_eq_type(rem_ty, zero, rv, rem_ev, "unexpected equality orientation")?;
        let e2 = self.int_bin_cong(
            BinaryOp::Add,
            int,
            qv_d,
            qv_d,
            zero,
            rv,
            refl_qvd,
            zero_eq_rv,
        )?;
        let e3 = self.app_const2(div_laws.int_quot_rem_eq, vt, d_term);
        let e12 = self.transitivity(int, qv_d, qvd_plus_0, qvd_plus_rv, e1, e2);
        let qvd_eq_v = self.transitivity(int, qv_d, qvd_plus_rv, vt, e12, e3);
        Ok((qv, qv_d, self.symmetry(int, qv_d, vt, qvd_eq_v)))
    }

    #[allow(clippy::too_many_arguments)]
    fn discharge_multiple_disjs(
        &mut self,
        ctx: &MultipleContext<'_>,
        poly: &Poly,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        target_term: TermHandle,
        goal_ty: TermHandle,
        goal_is_upper: bool,
        eq_poly: TermHandle,
        divisor_eq: Option<TermHandle>,
        result_def_eq: Option<TermHandle>,
        known: &KnownDivisible,
        disjs: &[(&[VarKey], &[TermHandle], TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((&(keys, tys, scrutinee), rest_disjs)) = disjs.split_first() {
            return self.eliminate_factor_disjunction(
                ctx,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_ty,
                goal_is_upper,
                eq_poly,
                divisor_eq,
                result_def_eq,
                known,
                keys,
                tys,
                scrutinee,
                rest_disjs,
            );
        }

        let Some((factor_k, poly_eq_kd)) = self.factor_poly_multiple(poly, known, ctx)? else {
            return Ok(None);
        };
        let eval_poly_t = self.eval_poly(poly, ctx)?;
        let kd = self.binary_terms(BinaryOp::Mul, factor_k, ctx.divisor_lit)?;
        let divd_eq_kd =
            self.transitivity(ctx.int, dividend_term, eval_poly_t, kd, eq_poly, poly_eq_kd);
        let (rem_actual, rem_eq_zero) = self.prove_rem_eq_zero_from_factor(
            ctx,
            dividend_term,
            divisor_term,
            factor_k,
            kd,
            divd_eq_kd,
            divisor_eq,
        )?;
        let target_eq_zero = if let Some(def_eq) = result_def_eq {
            self.transitivity(
                ctx.int,
                target_term,
                rem_actual,
                ctx.zero,
                def_eq,
                rem_eq_zero,
            )
        } else {
            rem_eq_zero
        };
        let (_, order, _, _, _) = self.integer_div_laws()?;
        let result_ev = if goal_is_upper {
            self.app_const(order.int_eq_to_le, &[target_term, ctx.zero, target_eq_zero])
        } else {
            let sym_eq = self.symmetry(ctx.int, target_term, ctx.zero, target_eq_zero);
            self.app_const(order.int_eq_to_le, &[ctx.zero, target_term, sym_eq])
        };
        Ok(Some(result_ev))
    }

    #[allow(clippy::too_many_arguments)]
    fn eliminate_factor_disjunction(
        &mut self,
        ctx: &MultipleContext<'_>,
        poly: &Poly,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        target_term: TermHandle,
        goal_ty: TermHandle,
        goal_is_upper: bool,
        eq_poly: TermHandle,
        divisor_eq: Option<TermHandle>,
        result_def_eq: Option<TermHandle>,
        known: &KnownDivisible,
        keys: &[VarKey],
        tys: &[TermHandle],
        scrutinee: TermHandle,
        rest_disjs: &[(&[VarKey], &[TermHandle], TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let shift1 =
            |den: &mut Self, h: TermHandle| mathematical_kernel::shift(&mut den.arena, h, 0, 1);

        let first_ty = tys[0];
        let rest_ty = if tys.len() == 2 {
            tys[1]
        } else {
            self.disjunction_terms(tys[1..].to_vec())
        };

        let mut known_shifted = KnownDivisible::with_capacity(known.len() + 1);
        for &(k, ty, v) in known.iter() {
            known_shifted.insert_or_replace(k, ty, shift1(self, v));
        }
        let rest_disjs_shifted: Vec<(&[VarKey], &[TermHandle], TermHandle)> = rest_disjs
            .iter()
            .map(|&(ks, ts, step_ev)| (ks, ts, shift1(self, step_ev)))
            .collect();
        let eq_poly_s = shift1(self, eq_poly);
        let divisor_eq_s = divisor_eq.map(|eq_ev| shift1(self, eq_ev));
        let result_def_eq_s = result_def_eq.map(|eq_ev| shift1(self, eq_ev));

        let mut known_0 = KnownDivisible::with_capacity(known_shifted.len() + 1);
        for &(k, ty, v) in known_shifted.iter() {
            known_0.insert_or_replace(k, ty, v);
        }
        known_0.insert_or_replace(keys[0], tys[0], self.var(0));
        let Some(body_0) = self.discharge_multiple_disjs(
            ctx,
            poly,
            dividend_term,
            divisor_term,
            target_term,
            goal_ty,
            goal_is_upper,
            eq_poly_s,
            divisor_eq_s,
            result_def_eq_s,
            &known_0,
            &rest_disjs_shifted,
        )?
        else {
            return Ok(None);
        };
        let zero_branch = self.lam(first_ty, body_0);

        let body_1 = if keys.len() == 2 {
            known_shifted.insert_or_replace(keys[1], tys[1], self.var(0));
            let Some(branch_body) = self.discharge_multiple_disjs(
                ctx,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_ty,
                goal_is_upper,
                eq_poly_s,
                divisor_eq_s,
                result_def_eq_s,
                &known_shifted,
                &rest_disjs_shifted,
            )?
            else {
                return Ok(None);
            };
            branch_body
        } else {
            let tail_scrutinee = self.var(0);
            let Some(branch_body) = self.eliminate_factor_disjunction(
                ctx,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_ty,
                goal_is_upper,
                eq_poly_s,
                divisor_eq_s,
                result_def_eq_s,
                &known_shifted,
                &keys[1..],
                &tys[1..],
                tail_scrutinee,
                &rest_disjs_shifted,
            )?
            else {
                return Ok(None);
            };
            branch_body
        };
        let one_branch = self.lam(rest_ty, body_1);
        Ok(Some(self.tagged_sum_elim(
            first_ty,
            rest_ty,
            scrutinee,
            zero_branch,
            one_branch,
            goal_ty,
        )))
    }

    // ========================================================================
    // Checked polynomial ring normalizer over Int
    // ========================================================================

    fn var_term(&mut self, key: VarKey) -> Result<TermHandle, BoundedDenotationError> {
        self.math_term(&IntegerMathTerm::MathValue {
            source_type: key.0,
            value: key.1,
        })
    }

    fn eval_monomial(&mut self, m: &[VarKey]) -> Result<TermHandle, BoundedDenotationError> {
        let mut iter = m.iter().rev();
        let &last = iter.next().expect("non-empty monomial");
        let mut accumulator = self.var_term(last)?;
        for &var_key in iter {
            let vt = self.var_term(var_key)?;
            accumulator = self.binary_terms(BinaryOp::Mul, vt, accumulator)?;
        }
        Ok(accumulator)
    }

    fn eval_term(
        &mut self,
        m: &[VarKey],
        c: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let ct = self.math_literal(c.clone())?;
        if m.is_empty() {
            Ok(ct)
        } else {
            let mt = self.eval_monomial(m)?;
            self.binary_terms(BinaryOp::Mul, ct, mt)
        }
    }

    fn eval_poly(
        &mut self,
        poly: &[(Monomial, BigInt)],
        ctx: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if poly.is_empty() {
            return Ok(ctx.zero);
        }
        let mut iter = poly.iter().rev();
        let (last_m, last_c) = iter.next().expect("non-empty poly");
        let mut accumulator = self.eval_term(last_m, last_c)?;
        for (m, c) in iter {
            let tt = self.eval_term(m, c)?;
            accumulator = self.binary_terms(BinaryOp::Add, tt, accumulator)?;
        }
        Ok(accumulator)
    }

    #[allow(clippy::too_many_arguments)]
    fn int_bin_cong(
        &mut self,
        op: BinaryOp,
        int: TermHandle,
        a1: TermHandle,
        a2: TermHandle,
        b1: TermHandle,
        b2: TermHandle,
        ea: TermHandle,
        eb: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let op_pos = self.binary_op_position(op)?;
        let op_h = self.constant(op_pos);
        let start = self.arena.apply_binary(op_h, a1, b1);
        let (_, eq) = self.source_binary_congruence(int, op_h, start, a1, b1, a2, ea, b2, eb)?;
        Ok(eq)
    }

    fn constant_poly(
        &mut self,
        constant: BigInt,
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        if constant.is_zero() {
            Ok((Vec::new(), self.refl(ctx.int, ctx.zero)))
        } else {
            let ct = self.math_literal(constant.clone())?;
            Ok((vec![(Vec::new(), constant)], self.refl(ctx.int, ct)))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn combine_binary_poly(
        &mut self,
        op: BinaryOp,
        lt: TermHandle,
        lp: &Poly,
        le: TermHandle,
        rt: TermHandle,
        rp: &Poly,
        re: TermHandle,
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (lpt, rpt) = (self.eval_poly(lp, ctx)?, self.eval_poly(rp, ctx)?);
        match op {
            BinaryOp::Add | BinaryOp::Mul => {
                let cong = self.int_bin_cong(op, ctx.int, lt, lpt, rt, rpt, le, re)?;
                let (res, res_eq) = if op == BinaryOp::Add {
                    self.poly_add(lp, rp, ctx)?
                } else {
                    self.poly_mul(lp, rp, ctx)?
                };
                let res_t = self.eval_poly(&res, ctx)?;
                let lhs = self.binary_terms(op, lt, rt)?;
                let mid = self.binary_terms(op, lpt, rpt)?;
                Ok((
                    res,
                    self.transitivity(ctx.int, lhs, mid, res_t, cong, res_eq),
                ))
            }
            BinaryOp::Sub => {
                let (core, _, _) = self.ensure_integer_mul_laws()?;
                let neg_fn = self.constant(core.int_neg);
                let neg_rt = self.app(neg_fn, rt);
                let neg_rpt = self.app(neg_fn, rpt);
                let neg_re = self.cong_unary(ctx.int, neg_fn, rt, rpt, re);
                let (neg_rp, neg_rp_eq) = self.poly_neg(rp, ctx)?;
                let neg_rp_t = self.eval_poly(&neg_rp, ctx)?;
                let neg_r_full =
                    self.transitivity(ctx.int, neg_rt, neg_rpt, neg_rp_t, neg_re, neg_rp_eq);
                let cong = self.int_bin_cong(
                    BinaryOp::Add,
                    ctx.int,
                    lt,
                    lpt,
                    neg_rt,
                    neg_rp_t,
                    le,
                    neg_r_full,
                )?;
                let (diff, diff_eq) = self.poly_add(lp, &neg_rp, ctx)?;
                let dt = self.eval_poly(&diff, ctx)?;
                let lhs = self.binary_terms(BinaryOp::Sub, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, neg_rp_t)?;
                Ok((
                    diff,
                    self.transitivity(ctx.int, lhs, mid, dt, cong, diff_eq),
                ))
            }
        }
    }

    fn numeral_neg_eq(
        &mut self,
        c: &BigInt,
        ctx: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if c.is_zero() {
            return Ok(self.constant(order.int_negate_zero));
        }
        let neg_c = c.negate();
        let res_t = self.math_literal(neg_c.clone())?;
        if closed_predicates::PredicateBudget::admits_literal_bits(c.bit_length()) {
            if !c.is_negative() {
                return Ok(self.refl(ctx.int, res_t));
            }
            return Ok(self.app_const1(order.int_neg_neg, res_t));
        }
        let ct = self.math_literal(c.clone())?;
        let neg_ct = self.app_const1(core.int_neg, ct);
        let sub_0_c = self.binary_terms(BinaryOp::Sub, ctx.zero, ct)?;
        let e1 = self.app_const1(order.int_add_zero_left, neg_ct);
        let e1_sym = self.symmetry(ctx.int, sub_0_c, neg_ct, e1);
        let Some(e2) = self.numeral_binary_equation_big(
            BinaryOp::Sub,
            BigInt::zero(),
            c.clone(),
            neg_c,
            ctx.zero,
            ct,
            res_t,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported("numeral negation"));
        };
        Ok(self.transitivity(ctx.int, neg_ct, sub_0_c, res_t, e1_sym, e2))
    }

    fn numeral_add_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        ctx: &MultipleContext<'_>,
    ) -> Result<(BigInt, TermHandle), BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if a.is_zero() {
            let bt = self.math_literal(b.clone())?;
            return Ok((b.clone(), self.app_const1(order.int_add_zero_left, bt)));
        }
        if b.is_zero() {
            let at = self.math_literal(a.clone())?;
            return Ok((a.clone(), self.app_const1(order.int_add_zero_right, at)));
        }
        let sum = a.add(b);
        let (at, bt) = (self.math_literal(a.clone())?, self.math_literal(b.clone())?);
        if sum.is_zero() {
            let neg_a_eq_b = self.numeral_neg_eq(a, ctx)?;
            let neg_at = self.app_const1(core.int_neg, at);
            let b_eq_neg_a = self.symmetry(ctx.int, neg_at, bt, neg_a_eq_b);
            let refl_a = self.refl(ctx.int, at);
            let e1 = self.int_bin_cong(
                BinaryOp::Add,
                ctx.int,
                at,
                at,
                bt,
                neg_at,
                refl_a,
                b_eq_neg_a,
            )?;
            let e2 = self.app_const1(order.int_add_neg_right, at);
            let lhs = self.binary_terms(BinaryOp::Add, at, bt)?;
            let mid = self.binary_terms(BinaryOp::Add, at, neg_at)?;
            return Ok((sum, self.transitivity(ctx.int, lhs, mid, ctx.zero, e1, e2)));
        }
        let st = self.math_literal(sum.clone())?;
        let Some(eq) = self.numeral_binary_equation_big(
            BinaryOp::Add,
            a.clone(),
            b.clone(),
            sum.clone(),
            at,
            bt,
            st,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported("numeral addition"));
        };
        Ok((sum, eq))
    }

    fn numeral_mul_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<(BigInt, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        if a.is_zero() {
            let bt = self.math_literal(b.clone())?;
            return Ok((BigInt::zero(), self.app_const1(mul.int_mul_zero_left, bt)));
        }
        if b.is_zero() {
            let at = self.math_literal(a.clone())?;
            return Ok((BigInt::zero(), self.app_const1(mul.int_mul_zero_right, at)));
        }
        if !a.is_negative() && a.bit_length() == 1 {
            let bt = self.math_literal(b.clone())?;
            return Ok((b.clone(), self.app_const1(mul.int_mul_one_left, bt)));
        }
        if !b.is_negative() && b.bit_length() == 1 {
            let at = self.math_literal(a.clone())?;
            return Ok((a.clone(), self.app_const1(mul.int_mul_one_right, at)));
        }
        let prod = a.mul(b);
        let (at, bt, pt) = (
            self.math_literal(a.clone())?,
            self.math_literal(b.clone())?,
            self.math_literal(prod.clone())?,
        );
        let Some(eq) = self.numeral_binary_equation_big(
            BinaryOp::Mul,
            a.clone(),
            b.clone(),
            prod.clone(),
            at,
            bt,
            pt,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "numeral multiplication",
            ));
        };
        Ok((prod, eq))
    }

    fn expand_var_poly(
        &mut self,
        ty: IntegerType,
        id: ValueId,
        source: PolyExpandSource<'_>,
        active: &mut [bool],
        ctx: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let scalar = ScalarTerm::value(id, ScalarType::Integer(ty));
        let math_var = IntegerMathTerm::MathValue {
            source_type: ty,
            value: id,
        };
        match source {
            PolyExpandSource::Defs { upper_slot } => {
                if let Some((slot, (def_prop @ Proposition::Equal(_, rhs), def_eq))) =
                    ctx.defs[..upper_slot].iter().enumerate().find(|(_, (premise, _))| {
                        matches!(premise, Proposition::Equal(lhs, _) if lhs == &scalar)
                    })
                {
                    let Some((poly, rhs_eq)) = self.expand_scalar_poly(
                        rhs,
                        PolyExpandSource::Defs { upper_slot: slot },
                        active,
                        ctx,
                    )?
                    else {
                        return Ok(None);
                    };
                    let vt = self.fixed_scalar_term(&scalar)?;
                    let rt = self.fixed_scalar_term(rhs)?;
                    let eq_ty = self.denote(def_prop)?;
                    let oriented = self.orient_eq_type(
                        eq_ty,
                        vt,
                        rt,
                        *def_eq,
                        "unexpected equality orientation",
                    )?;
                    let pt = self.eval_poly(&poly, ctx)?;
                    return Ok(Some((
                        poly,
                        self.transitivity(ctx.int, vt, rt, pt, oriented, rhs_eq),
                    )));
                }
                for (slot, &(eq_prop, eq_ev)) in ctx.math_eqs.iter().enumerate() {
                    if active[slot] {
                        continue;
                    }
                    let Proposition::IntegerMathEqual(left, right) = eq_prop else {
                        continue;
                    };
                    let other = if left == &math_var && right != &math_var {
                        right
                    } else if right == &math_var && left != &math_var {
                        left
                    } else {
                        continue;
                    };
                    active[slot] = true;
                    let expanded = self.expand_math_poly(other, source, active, ctx)?;
                    active[slot] = false;
                    let Some((poly, rhs_eq)) = expanded else {
                        return Ok(None);
                    };
                    let vt = self.var_term((ty, id))?;
                    let rt = self.math_term(other)?;
                    let eq_ty = self.denote(eq_prop)?;
                    let oriented = self.orient_eq_type(
                        eq_ty,
                        vt,
                        rt,
                        eq_ev,
                        "unexpected equality orientation",
                    )?;
                    let pt = self.eval_poly(&poly, ctx)?;
                    return Ok(Some((
                        poly,
                        self.transitivity(ctx.int, vt, rt, pt, oriented, rhs_eq),
                    )));
                }
            }
            PolyExpandSource::Premises(premises) => {
                for (slot, &(prop, ev)) in premises.iter().enumerate() {
                    if active[slot] {
                        continue;
                    }
                    if let Proposition::IntegerMathEqual(left, right) = prop {
                        let other = if left == &math_var && right != &math_var {
                            right
                        } else if right == &math_var && left != &math_var {
                            left
                        } else {
                            continue;
                        };
                        active[slot] = true;
                        let expanded = self.expand_math_poly(other, source, active, ctx)?;
                        active[slot] = false;
                        if let Some((poly, rhs_eq)) = expanded {
                            let vt = self.var_term((ty, id))?;
                            let rt = self.math_term(other)?;
                            let eq_ty = self.denote(prop)?;
                            let oriented = self.orient_eq_type(
                                eq_ty,
                                vt,
                                rt,
                                ev,
                                "unexpected equality orientation",
                            )?;
                            let pt = self.eval_poly(&poly, ctx)?;
                            return Ok(Some((
                                poly,
                                self.transitivity(ctx.int, vt, rt, pt, oriented, rhs_eq),
                            )));
                        }
                    } else if let Proposition::Equal(left, right) = prop {
                        let other = if left == &scalar && right != &scalar {
                            right
                        } else if right == &scalar && left != &scalar {
                            left
                        } else {
                            continue;
                        };
                        active[slot] = true;
                        let expanded = self.expand_scalar_poly(other, source, active, ctx)?;
                        active[slot] = false;
                        if let Some((poly, rhs_eq)) = expanded {
                            let vt = self.var_term((ty, id))?;
                            let rt = self.fixed_scalar_term(other)?;
                            let eq_ty = self.denote(prop)?;
                            let oriented = self.orient_eq_type(
                                eq_ty,
                                vt,
                                rt,
                                ev,
                                "unexpected equality orientation",
                            )?;
                            let pt = self.eval_poly(&poly, ctx)?;
                            return Ok(Some((
                                poly,
                                self.transitivity(ctx.int, vt, rt, pt, oriented, rhs_eq),
                            )));
                        }
                    }
                }
            }
        }
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let key = (ty, id);
        let vt = self.var_term(key)?;
        let poly = vec![(vec![key], BigInt::from_u64(1))];
        let one_v = self.binary_terms(BinaryOp::Mul, ctx.one, vt)?;
        let one_eq = self.app_const1(mul.int_mul_one_left, vt);
        Ok(Some((poly, self.symmetry(ctx.int, one_v, vt, one_eq))))
    }

    fn expand_math_poly(
        &mut self,
        term: &IntegerMathTerm,
        source: PolyExpandSource<'_>,
        active: &mut [bool],
        ctx: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let _ = self.ensure_integer_mul_laws()?;
        let is_defs = matches!(source, PolyExpandSource::Defs { .. });
        if is_defs
            && !matches!(term, IntegerMathTerm::Embed(_))
            && let Some(constant) = eval_closed_math(term)?
        {
            return self.constant_poly(constant, ctx).map(Some);
        }
        match term {
            IntegerMathTerm::MathValue { source_type, value } => {
                self.expand_var_poly(*source_type, *value, source, active, ctx)
            }
            IntegerMathTerm::IntegerLiteral(literal) => {
                let constant = crate::integer_rules::closed_integer::big_integer_literal(*literal);
                self.constant_poly(constant, ctx).map(Some)
            }
            IntegerMathTerm::Embed(scalar) => self.expand_scalar_poly(scalar, source, active, ctx),
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right) => {
                if is_defs
                    && (ClosedIntegerEvaluator::default()
                        .evaluate_closed(left)
                        .is_err()
                        || ClosedIntegerEvaluator::default()
                            .evaluate_closed(right)
                            .is_err())
                {
                    return Ok(None);
                }
                let op = match term {
                    IntegerMathTerm::Add(..) => BinaryOp::Add,
                    IntegerMathTerm::Subtract(..) => BinaryOp::Sub,
                    IntegerMathTerm::Multiply(..) => BinaryOp::Mul,
                    IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::IntegerLiteral(_)
                    | IntegerMathTerm::Embed(_)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..) => unreachable!(),
                };
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly(left, source, active, ctx)?,
                    self.expand_math_poly(right, source, active, ctx)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                self.combine_binary_poly(op, lt, &lp, le, rt, &rp, re, ctx)
                    .map(Some)
            }
            IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => Ok(None),
        }
    }

    fn expand_scalar_poly(
        &mut self,
        term: &ScalarTerm,
        source: PolyExpandSource<'_>,
        active: &mut [bool],
        ctx: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let _ = self.ensure_integer_mul_laws()?;
        if let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(ty),
        } = term
        {
            return self.expand_var_poly(*ty, *id, source, active, ctx);
        }
        if let ScalarTerm::Integer { value, .. } = term {
            return self.constant_poly(unbounded_integer(*value), ctx).map(Some);
        }
        if matches!(source, PolyExpandSource::Premises(_))
            && matches!(term, ScalarTerm::WideInteger { .. })
        {
            let Some((_, constant)) = term.integer_big() else {
                return Ok(None);
            };
            return self.constant_poly(constant, ctx).map(Some);
        }
        if let ScalarTerm::IntegerWiden { operand, .. }
        | ScalarTerm::IntegerExactCast { operand, .. } = term
        {
            let Some((operation, _, None)) = IntegerOperation::from_scalar_term(term) else {
                return Ok(None);
            };
            let Some((poly, op_eq)) = self.expand_scalar_poly(operand, source, active, ctx)? else {
                return Ok(None);
            };
            let cast_t = self.fixed_scalar_term(term)?;
            let inner_t = self.fixed_scalar_term(operand)?;
            let cast_id = self.law(CoreLaw::CastId(operation), &[inner_t])?;
            let pt = self.eval_poly(&poly, ctx)?;
            return Ok(Some((
                poly,
                self.transitivity(ctx.int, cast_t, inner_t, pt, cast_id, op_eq),
            )));
        }
        let (op, left, right) = if let ScalarTerm::ExactIntegerAdd { left, right, .. } = term {
            (BinaryOp::Add, left, right)
        } else if let ScalarTerm::ExactIntegerSubtract { left, right, .. } = term {
            (BinaryOp::Sub, left, right)
        } else if let ScalarTerm::ExactIntegerMultiply { left, right, .. } = term {
            (BinaryOp::Mul, left, right)
        } else {
            return Ok(None);
        };
        let (Some((lp, le)), Some((rp, re))) = (
            self.expand_scalar_poly(left, source, active, ctx)?,
            self.expand_scalar_poly(right, source, active, ctx)?,
        ) else {
            return Ok(None);
        };
        let (lt, rt) = (
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
        );
        self.combine_binary_poly(op, lt, &lp, le, rt, &rp, re, ctx)
            .map(Some)
    }

    fn term_neg_eq(
        &mut self,
        m: &[VarKey],
        c: &BigInt,
        ctx: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _, mul) = self.ensure_integer_mul_laws()?;
        let neg_c = c.negate();
        let neg_c_eq = self.numeral_neg_eq(c, ctx)?;
        if m.is_empty() {
            return Ok(neg_c_eq);
        }
        let ct = self.math_literal(c.clone())?;
        let nct = self.math_literal(neg_c)?;
        let mt = self.eval_monomial(m)?;
        let neg_ct = self.app_const1(core.int_neg, ct);
        let ct_mt = self.binary_terms(BinaryOp::Mul, ct, mt)?;
        let lhs = self.app_const1(core.int_neg, ct_mt);
        let mid = self.binary_terms(BinaryOp::Mul, neg_ct, mt)?;
        let rhs = self.binary_terms(BinaryOp::Mul, nct, mt)?;
        let neg_left = self.app_const2(mul.int_mul_neg_left, ct, mt);
        let e1 = self.symmetry(ctx.int, mid, lhs, neg_left);
        let refl_m = self.refl(ctx.int, mt);
        let e2 = self.int_bin_cong(
            BinaryOp::Mul,
            ctx.int,
            neg_ct,
            nct,
            mt,
            mt,
            neg_c_eq,
            refl_m,
        )?;
        Ok(self.transitivity(ctx.int, lhs, mid, rhs, e1, e2))
    }

    fn poly_neg(
        &mut self,
        poly: &[(Monomial, BigInt)],
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if poly.is_empty() {
            return Ok((Vec::new(), self.constant(order.int_negate_zero)));
        }
        let (m0, c0) = &poly[0];
        let e0 = self.term_neg_eq(m0, c0, ctx)?;
        let c0_neg = c0.negate();
        if poly.len() == 1 {
            return Ok((vec![(m0.clone(), c0_neg)], e0));
        }
        let (mut tail_neg, e_tail) = self.poly_neg(&poly[1..], ctx)?;
        let t0 = self.eval_term(m0, c0)?;
        let t0_neg = self.eval_term(m0, &c0_neg)?;
        let rest_t = self.eval_poly(&poly[1..], ctx)?;
        let rest_neg_t = self.eval_poly(&tail_neg, ctx)?;
        let sum_t = self.binary_terms(BinaryOp::Add, t0, rest_t)?;
        let lhs = self.app_const1(core.int_neg, sum_t);
        let neg_t0 = self.app_const1(core.int_neg, t0);
        let neg_rest = self.app_const1(core.int_neg, rest_t);
        let mid = self.binary_terms(BinaryOp::Add, neg_t0, neg_rest)?;
        let rhs = self.binary_terms(BinaryOp::Add, t0_neg, rest_neg_t)?;
        let e1 = self.app_const2(order.int_neg_add, t0, rest_t);
        let e2 = self.int_bin_cong(
            BinaryOp::Add,
            ctx.int,
            neg_t0,
            t0_neg,
            neg_rest,
            rest_neg_t,
            e0,
            e_tail,
        )?;
        let eq = self.transitivity(ctx.int, lhs, mid, rhs, e1, e2);
        let mut result_terms = Vec::with_capacity(1 + tail_neg.len());
        result_terms.push((m0.clone(), c0_neg));
        result_terms.append(&mut tail_neg);
        Ok((result_terms, eq))
    }

    fn poly_add(
        &mut self,
        p: &[(Monomial, BigInt)],
        q: &[(Monomial, BigInt)],
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, order, mul) = self.ensure_integer_mul_laws()?;
        if p.is_empty() {
            let qt = self.eval_poly(q, ctx)?;
            return Ok((q.to_vec(), self.app_const1(order.int_add_zero_left, qt)));
        }
        if q.is_empty() {
            let pt = self.eval_poly(p, ctx)?;
            return Ok((p.to_vec(), self.app_const1(order.int_add_zero_right, pt)));
        }
        let (pm, pc) = &p[0];
        let (qm, qc) = &q[0];
        let p0_t = self.eval_term(pm, pc)?;
        let q0_t = self.eval_term(qm, qc)?;
        let pt = self.eval_poly(p, ctx)?;
        let qt = self.eval_poly(q, ctx)?;
        let lhs = self.binary_terms(BinaryOp::Add, pt, qt)?;

        match pm.cmp(qm) {
            std::cmp::Ordering::Less => {
                if p.len() == 1 {
                    let mut result_terms = Vec::with_capacity(1 + q.len());
                    result_terms.push((pm.clone(), pc.clone()));
                    result_terms.extend_from_slice(q);
                    return Ok((result_terms, self.refl(ctx.int, lhs)));
                }
                let p_tail_t = self.eval_poly(&p[1..], ctx)?;
                let assoc = self.app_const(order.int_add_assoc, &[p0_t, p_tail_t, qt]);
                let (tail_sum, tail_eq) = self.poly_add(&p[1..], q, ctx)?;
                let tail_sum_t = self.eval_poly(&tail_sum, ctx)?;
                let p_tail_q = self.binary_terms(BinaryOp::Add, p_tail_t, qt)?;
                let mid = self.binary_terms(BinaryOp::Add, p0_t, p_tail_q)?;
                let refl_p0 = self.refl(ctx.int, p0_t);
                let cong = self.int_bin_cong(
                    BinaryOp::Add,
                    ctx.int,
                    p0_t,
                    p0_t,
                    p_tail_q,
                    tail_sum_t,
                    refl_p0,
                    tail_eq,
                )?;
                let after = self.binary_terms(BinaryOp::Add, p0_t, tail_sum_t)?;
                let mut eq = self.transitivity(ctx.int, lhs, mid, after, assoc, cong);
                let mut result_terms = Vec::with_capacity(1 + tail_sum.len());
                result_terms.push((pm.clone(), pc.clone()));
                if tail_sum.is_empty() {
                    let drop_z = self.app_const1(order.int_add_zero_right, p0_t);
                    eq = self.transitivity(ctx.int, lhs, after, p0_t, eq, drop_z);
                } else {
                    result_terms.extend(tail_sum);
                }
                Ok((result_terms, eq))
            }
            std::cmp::Ordering::Greater => {
                let comm = self.app_const2(order.int_add_comm, pt, qt);
                let (sum, eq_qp) = self.poly_add(q, p, ctx)?;
                let st = self.eval_poly(&sum, ctx)?;
                let swapped = self.binary_terms(BinaryOp::Add, qt, pt)?;
                Ok((
                    sum,
                    self.transitivity(ctx.int, lhs, swapped, st, comm, eq_qp),
                ))
            }
            std::cmp::Ordering::Equal => {
                let (p0_q0_sum_c, c_eq) = self.numeral_add_eq(pc, qc, ctx)?;
                let term_eq = if pm.is_empty() {
                    c_eq
                } else {
                    let mt = self.eval_monomial(pm)?;
                    let pct = self.math_literal(pc.clone())?;
                    let qct = self.math_literal(qc.clone())?;
                    let sct = self.math_literal(p0_q0_sum_c.clone())?;
                    let p0_plus_q0 = self.binary_terms(BinaryOp::Add, p0_t, q0_t)?;
                    let pc_plus_qc = self.binary_terms(BinaryOp::Add, pct, qct)?;
                    let factor_sum = self.binary_terms(BinaryOp::Mul, pc_plus_qc, mt)?;
                    let dist_r = self.app_const(mul.int_mul_distrib_add_right, &[pct, qct, mt]);
                    let e1 = self.symmetry(ctx.int, factor_sum, p0_plus_q0, dist_r);
                    let refl_m = self.refl(ctx.int, mt);
                    let e2 = self.int_bin_cong(
                        BinaryOp::Mul,
                        ctx.int,
                        pc_plus_qc,
                        sct,
                        mt,
                        mt,
                        c_eq,
                        refl_m,
                    )?;
                    let combined = self.binary_terms(BinaryOp::Mul, sct, mt)?;
                    let eq = self.transitivity(ctx.int, p0_plus_q0, factor_sum, combined, e1, e2);
                    if p0_q0_sum_c.is_zero() {
                        let z_eq = self.app_const1(mul.int_mul_zero_left, mt);
                        self.transitivity(ctx.int, p0_plus_q0, combined, ctx.zero, eq, z_eq)
                    } else {
                        eq
                    }
                };

                if p.len() == 1 && q.len() == 1 {
                    if p0_q0_sum_c.is_zero() {
                        return Ok((Vec::new(), term_eq));
                    }
                    return Ok((vec![(pm.clone(), p0_q0_sum_c)], term_eq));
                }

                let p0_plus_q0 = self.binary_terms(BinaryOp::Add, p0_t, q0_t)?;
                let (tail_poly, tail_t, regroup_eq) = if p.len() == 1 {
                    let q_tail_t = self.eval_poly(&q[1..], ctx)?;
                    let grouped = self.binary_terms(BinaryOp::Add, p0_plus_q0, q_tail_t)?;
                    let assoc = self.app_const(order.int_add_assoc, &[p0_t, q0_t, q_tail_t]);
                    let eq = self.symmetry(ctx.int, grouped, lhs, assoc);
                    (q[1..].to_vec(), q_tail_t, eq)
                } else if q.len() == 1 {
                    let p_tail_t = self.eval_poly(&p[1..], ctx)?;
                    let pt_q0 = self.binary_terms(BinaryOp::Add, p_tail_t, q0_t)?;
                    let q0_pt = self.binary_terms(BinaryOp::Add, q0_t, p_tail_t)?;
                    let s1 = self.binary_terms(BinaryOp::Add, p0_t, pt_q0)?;
                    let s2 = self.binary_terms(BinaryOp::Add, p0_t, q0_pt)?;
                    let grouped = self.binary_terms(BinaryOp::Add, p0_plus_q0, p_tail_t)?;
                    let e1 = self.app_const(order.int_add_assoc, &[p0_t, p_tail_t, q0_t]);
                    let refl_p0 = self.refl(ctx.int, p0_t);
                    let comm = self.app_const2(order.int_add_comm, p_tail_t, q0_t);
                    let e2 = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_t,
                        p0_t,
                        pt_q0,
                        q0_pt,
                        refl_p0,
                        comm,
                    )?;
                    let assoc3 = self.app_const(order.int_add_assoc, &[p0_t, q0_t, p_tail_t]);
                    let e3 = self.symmetry(ctx.int, grouped, s2, assoc3);
                    let e12 = self.transitivity(ctx.int, lhs, s1, s2, e1, e2);
                    let eq = self.transitivity(ctx.int, lhs, s2, grouped, e12, e3);
                    (p[1..].to_vec(), p_tail_t, eq)
                } else {
                    let p_tail_t = self.eval_poly(&p[1..], ctx)?;
                    let q_tail_t = self.eval_poly(&q[1..], ctx)?;
                    let pt_qt = self.binary_terms(BinaryOp::Add, p_tail_t, q_tail_t)?;
                    let s1_r = self.binary_terms(BinaryOp::Add, p_tail_t, qt)?;
                    let s1 = self.binary_terms(BinaryOp::Add, p0_t, s1_r)?;
                    let pt_q0 = self.binary_terms(BinaryOp::Add, p_tail_t, q0_t)?;
                    let q0_pt = self.binary_terms(BinaryOp::Add, q0_t, p_tail_t)?;
                    let s2_r = self.binary_terms(BinaryOp::Add, pt_q0, q_tail_t)?;
                    let s2 = self.binary_terms(BinaryOp::Add, p0_t, s2_r)?;
                    let s3_r = self.binary_terms(BinaryOp::Add, q0_pt, q_tail_t)?;
                    let s3 = self.binary_terms(BinaryOp::Add, p0_t, s3_r)?;
                    let s4_r = self.binary_terms(BinaryOp::Add, q0_t, pt_qt)?;
                    let s4 = self.binary_terms(BinaryOp::Add, p0_t, s4_r)?;
                    let s5 = self.binary_terms(BinaryOp::Add, p0_plus_q0, pt_qt)?;

                    let e1 = self.app_const(order.int_add_assoc, &[p0_t, p_tail_t, qt]);
                    let a2 = self.app_const(order.int_add_assoc, &[p_tail_t, q0_t, q_tail_t]);
                    let e2_r = self.symmetry(ctx.int, s2_r, s1_r, a2);
                    let refl_p0 = self.refl(ctx.int, p0_t);
                    let e2 = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_t,
                        p0_t,
                        s1_r,
                        s2_r,
                        refl_p0,
                        e2_r,
                    )?;
                    let comm3 = self.app_const2(order.int_add_comm, p_tail_t, q0_t);
                    let refl_qt = self.refl(ctx.int, q_tail_t);
                    let e3_r = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        pt_q0,
                        q0_pt,
                        q_tail_t,
                        q_tail_t,
                        comm3,
                        refl_qt,
                    )?;
                    let e3 = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_t,
                        p0_t,
                        s2_r,
                        s3_r,
                        refl_p0,
                        e3_r,
                    )?;
                    let e4_r = self.app_const(order.int_add_assoc, &[q0_t, p_tail_t, q_tail_t]);
                    let e4 = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_t,
                        p0_t,
                        s3_r,
                        s4_r,
                        refl_p0,
                        e4_r,
                    )?;
                    let a5 = self.app_const(order.int_add_assoc, &[p0_t, q0_t, pt_qt]);
                    let e5 = self.symmetry(ctx.int, s5, s4, a5);
                    let e12 = self.transitivity(ctx.int, lhs, s1, s2, e1, e2);
                    let e123 = self.transitivity(ctx.int, lhs, s2, s3, e12, e3);
                    let e1234 = self.transitivity(ctx.int, lhs, s3, s4, e123, e4);
                    let e12345 = self.transitivity(ctx.int, lhs, s4, s5, e1234, e5);

                    let (tail_sum, tail_eq) = self.poly_add(&p[1..], &q[1..], ctx)?;
                    let tail_sum_t = self.eval_poly(&tail_sum, ctx)?;
                    let s6 = self.binary_terms(BinaryOp::Add, p0_plus_q0, tail_sum_t)?;
                    let refl_pq = self.refl(ctx.int, p0_plus_q0);
                    let e6 = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_plus_q0,
                        p0_plus_q0,
                        pt_qt,
                        tail_sum_t,
                        refl_pq,
                        tail_eq,
                    )?;
                    let eq = self.transitivity(ctx.int, lhs, s5, s6, e12345, e6);
                    (tail_sum, tail_sum_t, eq)
                };

                let grouped_t = self.binary_terms(BinaryOp::Add, p0_plus_q0, tail_t)?;
                let refl_tail = self.refl(ctx.int, tail_t);
                if p0_q0_sum_c.is_zero() {
                    let z_plus_tail = self.binary_terms(BinaryOp::Add, ctx.zero, tail_t)?;
                    let e_sub = self.int_bin_cong(
                        BinaryOp::Add,
                        ctx.int,
                        p0_plus_q0,
                        ctx.zero,
                        tail_t,
                        tail_t,
                        term_eq,
                        refl_tail,
                    )?;
                    let e_drop = self.app_const1(order.int_add_zero_left, tail_t);
                    let e_mid =
                        self.transitivity(ctx.int, lhs, grouped_t, z_plus_tail, regroup_eq, e_sub);
                    let eq = self.transitivity(ctx.int, lhs, z_plus_tail, tail_t, e_mid, e_drop);
                    return Ok((tail_poly, eq));
                }

                let head_t = self.eval_term(pm, &p0_q0_sum_c)?;
                let head_plus_tail = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
                let e_sub = self.int_bin_cong(
                    BinaryOp::Add,
                    ctx.int,
                    p0_plus_q0,
                    head_t,
                    tail_t,
                    tail_t,
                    term_eq,
                    refl_tail,
                )?;
                let mut eq =
                    self.transitivity(ctx.int, lhs, grouped_t, head_plus_tail, regroup_eq, e_sub);
                let mut result_terms = Vec::with_capacity(1 + tail_poly.len());
                result_terms.push((pm.clone(), p0_q0_sum_c));
                if tail_poly.is_empty() {
                    let drop_z = self.app_const1(order.int_add_zero_right, head_t);
                    eq = self.transitivity(ctx.int, lhs, head_plus_tail, head_t, eq, drop_z);
                } else {
                    result_terms.extend(tail_poly);
                }
                Ok((result_terms, eq))
            }
        }
    }

    fn monomial_mul(
        &mut self,
        m1: &[VarKey],
        m2: &[VarKey],
        ctx: &MultipleContext<'_>,
    ) -> Result<(Monomial, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let t1 = self.eval_monomial(m1)?;
        let t2 = self.eval_monomial(m2)?;
        let lhs = self.binary_terms(BinaryOp::Mul, t1, t2)?;
        let v1 = m1[0];
        let v2 = m2[0];
        if v1 <= v2 {
            if m1.len() == 1 {
                let mut result_terms = Vec::with_capacity(1 + m2.len());
                result_terms.push(v1);
                result_terms.extend_from_slice(m2);
                return Ok((result_terms, self.refl(ctx.int, lhs)));
            }
            let v1_t = self.var_term(v1)?;
            let r1_t = self.eval_monomial(&m1[1..])?;
            let assoc = self.app_const(mul.int_mul_assoc, &[v1_t, r1_t, t2]);
            let (tail, tail_eq) = self.monomial_mul(&m1[1..], m2, ctx)?;
            let tail_t = self.eval_monomial(&tail)?;
            let r1_t2 = self.binary_terms(BinaryOp::Mul, r1_t, t2)?;
            let mid = self.binary_terms(BinaryOp::Mul, v1_t, r1_t2)?;
            let rhs = self.binary_terms(BinaryOp::Mul, v1_t, tail_t)?;
            let refl_v1 = self.refl(ctx.int, v1_t);
            let cong = self.int_bin_cong(
                BinaryOp::Mul,
                ctx.int,
                v1_t,
                v1_t,
                r1_t2,
                tail_t,
                refl_v1,
                tail_eq,
            )?;
            let mut result_terms = Vec::with_capacity(1 + tail.len());
            result_terms.push(v1);
            result_terms.extend(tail);
            Ok((
                result_terms,
                self.transitivity(ctx.int, lhs, mid, rhs, assoc, cong),
            ))
        } else {
            let comm = self.app_const2(mul.int_mul_comm, t1, t2);
            let (merged, eq_swapped) = self.monomial_mul(m2, m1, ctx)?;
            let swapped = self.binary_terms(BinaryOp::Mul, t2, t1)?;
            let rhs = self.eval_monomial(&merged)?;
            Ok((
                merged,
                self.transitivity(ctx.int, lhs, swapped, rhs, comm, eq_swapped),
            ))
        }
    }

    fn term_mul(
        &mut self,
        m1: &[VarKey],
        c1: &BigInt,
        m2: &[VarKey],
        c2: &BigInt,
        ctx: &MultipleContext<'_>,
    ) -> Result<(Monomial, BigInt, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let t1 = self.eval_term(m1, c1)?;
        let t2 = self.eval_term(m2, c2)?;
        let lhs = self.binary_terms(BinaryOp::Mul, t1, t2)?;
        let (c_prod, c_eq) = self.numeral_mul_eq(c1, c2)?;
        let (c1t, c2t, cpt) = (
            self.math_literal(c1.clone())?,
            self.math_literal(c2.clone())?,
            self.math_literal(c_prod.clone())?,
        );
        match (m1.is_empty(), m2.is_empty()) {
            (true, true) => Ok((Vec::new(), c_prod, c_eq)),
            (true, false) => {
                let m2t = self.eval_monomial(m2)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c1c2, m2t)?;
                let rhs = self.binary_terms(BinaryOp::Mul, cpt, m2t)?;
                let assoc = self.app_const(mul.int_mul_assoc, &[c1t, c2t, m2t]);
                let e1 = self.symmetry(ctx.int, s1, lhs, assoc);
                let refl_m2 = self.refl(ctx.int, m2t);
                let e2 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, c1c2, cpt, m2t, m2t, c_eq, refl_m2)?;
                Ok((
                    m2.to_vec(),
                    c_prod,
                    self.transitivity(ctx.int, lhs, s1, rhs, e1, e2),
                ))
            }
            (false, true) => {
                let m1t = self.eval_monomial(m1)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c2t, t1)?;
                let c2c1 = self.binary_terms(BinaryOp::Mul, c2t, c1t)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, c2c1, m1t)?;
                let s3 = self.binary_terms(BinaryOp::Mul, c1c2, m1t)?;
                let rhs = self.binary_terms(BinaryOp::Mul, cpt, m1t)?;
                let e1 = self.app_const2(mul.int_mul_comm, t1, c2t);
                let a2 = self.app_const(mul.int_mul_assoc, &[c2t, c1t, m1t]);
                let e2 = self.symmetry(ctx.int, s2, s1, a2);
                let comm3 = self.app_const2(mul.int_mul_comm, c2t, c1t);
                let refl_m1 = self.refl(ctx.int, m1t);
                let e3 = self.int_bin_cong(
                    BinaryOp::Mul,
                    ctx.int,
                    c2c1,
                    c1c2,
                    m1t,
                    m1t,
                    comm3,
                    refl_m1,
                )?;
                let e4 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, c1c2, cpt, m1t, m1t, c_eq, refl_m1)?;
                let e12 = self.transitivity(ctx.int, lhs, s1, s2, e1, e2);
                let e123 = self.transitivity(ctx.int, lhs, s2, s3, e12, e3);
                Ok((
                    m1.to_vec(),
                    c_prod,
                    self.transitivity(ctx.int, lhs, s3, rhs, e123, e4),
                ))
            }
            (false, false) => {
                let m1t = self.eval_monomial(m1)?;
                let m2t = self.eval_monomial(m2)?;
                let m1_m2 = self.binary_terms(BinaryOp::Mul, m1t, m2t)?;
                let m1_c2 = self.binary_terms(BinaryOp::Mul, m1t, c2t)?;
                let c2_m1 = self.binary_terms(BinaryOp::Mul, c2t, m1t)?;
                let s1_r = self.binary_terms(BinaryOp::Mul, m1t, t2)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c1t, s1_r)?;
                let s2_r = self.binary_terms(BinaryOp::Mul, m1_c2, m2t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, c1t, s2_r)?;
                let s3_r = self.binary_terms(BinaryOp::Mul, c2_m1, m2t)?;
                let s3 = self.binary_terms(BinaryOp::Mul, c1t, s3_r)?;
                let s4_r = self.binary_terms(BinaryOp::Mul, c2t, m1_m2)?;
                let s4 = self.binary_terms(BinaryOp::Mul, c1t, s4_r)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s5 = self.binary_terms(BinaryOp::Mul, c1c2, m1_m2)?;

                let refl_c1 = self.refl(ctx.int, c1t);
                let refl_m2 = self.refl(ctx.int, m2t);
                let e1 = self.app_const(mul.int_mul_assoc, &[c1t, m1t, t2]);
                let a2 = self.app_const(mul.int_mul_assoc, &[m1t, c2t, m2t]);
                let e2_r = self.symmetry(ctx.int, s2_r, s1_r, a2);
                let e2 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, c1t, c1t, s1_r, s2_r, refl_c1, e2_r)?;
                let comm3 = self.app_const2(mul.int_mul_comm, m1t, c2t);
                let e3_r = self.int_bin_cong(
                    BinaryOp::Mul,
                    ctx.int,
                    m1_c2,
                    c2_m1,
                    m2t,
                    m2t,
                    comm3,
                    refl_m2,
                )?;
                let e3 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, c1t, c1t, s2_r, s3_r, refl_c1, e3_r)?;
                let e4_r = self.app_const(mul.int_mul_assoc, &[c2t, m1t, m2t]);
                let e4 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, c1t, c1t, s3_r, s4_r, refl_c1, e4_r)?;
                let a5 = self.app_const(mul.int_mul_assoc, &[c1t, c2t, m1_m2]);
                let e5 = self.symmetry(ctx.int, s5, s4, a5);

                let (merged, m_eq) = self.monomial_mul(m1, m2, ctx)?;
                let merged_t = self.eval_monomial(&merged)?;
                let rhs = self.binary_terms(BinaryOp::Mul, cpt, merged_t)?;
                let e6 = self.int_bin_cong(
                    BinaryOp::Mul,
                    ctx.int,
                    c1c2,
                    cpt,
                    m1_m2,
                    merged_t,
                    c_eq,
                    m_eq,
                )?;

                let e12 = self.transitivity(ctx.int, lhs, s1, s2, e1, e2);
                let e123 = self.transitivity(ctx.int, lhs, s2, s3, e12, e3);
                let e1234 = self.transitivity(ctx.int, lhs, s3, s4, e123, e4);
                let e12345 = self.transitivity(ctx.int, lhs, s4, s5, e1234, e5);
                Ok((
                    merged,
                    c_prod,
                    self.transitivity(ctx.int, lhs, s5, rhs, e12345, e6),
                ))
            }
        }
    }

    fn poly_mul_term(
        &mut self,
        m: &[VarKey],
        c: &BigInt,
        q: &[(Monomial, BigInt)],
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let term_val = self.eval_term(m, c)?;
        if q.is_empty() {
            return Ok((
                Vec::new(),
                self.app_const1(mul.int_mul_zero_right, term_val),
            ));
        }
        let (qm0, qc0) = &q[0];
        let (pm, pc, e0) = self.term_mul(m, c, qm0, qc0, ctx)?;
        let head_poly = vec![(pm, pc)];
        if q.len() == 1 {
            return Ok((head_poly, e0));
        }
        let q0_t = self.eval_term(qm0, qc0)?;
        let q_tail_t = self.eval_poly(&q[1..], ctx)?;
        let qt = self.eval_poly(q, ctx)?;
        let lhs = self.binary_terms(BinaryOp::Mul, term_val, qt)?;
        let dist = self.app_const(mul.int_mul_distrib_add, &[term_val, q0_t, q_tail_t]);
        let (tail_prod, e_tail) = self.poly_mul_term(m, c, &q[1..], ctx)?;
        let head_t = self.eval_poly(&head_poly, ctx)?;
        let tail_t = self.eval_poly(&tail_prod, ctx)?;
        let t_q0 = self.binary_terms(BinaryOp::Mul, term_val, q0_t)?;
        let t_qt = self.binary_terms(BinaryOp::Mul, term_val, q_tail_t)?;
        let mid = self.binary_terms(BinaryOp::Add, t_q0, t_qt)?;
        let mid2 = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
        let cong = self.int_bin_cong(
            BinaryOp::Add,
            ctx.int,
            t_q0,
            head_t,
            t_qt,
            tail_t,
            e0,
            e_tail,
        )?;
        let (sum, sum_eq) = self.poly_add(&head_poly, &tail_prod, ctx)?;
        let st = self.eval_poly(&sum, ctx)?;
        let e12 = self.transitivity(ctx.int, lhs, mid, mid2, dist, cong);
        Ok((sum, self.transitivity(ctx.int, lhs, mid2, st, e12, sum_eq)))
    }

    fn poly_mul(
        &mut self,
        p: &[(Monomial, BigInt)],
        q: &[(Monomial, BigInt)],
        ctx: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        if p.is_empty() {
            let qt = self.eval_poly(q, ctx)?;
            return Ok((Vec::new(), self.app_const1(mul.int_mul_zero_left, qt)));
        }
        let (pm0, pc0) = &p[0];
        let (head_prod, e0) = self.poly_mul_term(pm0, pc0, q, ctx)?;
        if p.len() == 1 {
            return Ok((head_prod, e0));
        }
        let p0_t = self.eval_term(pm0, pc0)?;
        let p_tail_t = self.eval_poly(&p[1..], ctx)?;
        let pt = self.eval_poly(p, ctx)?;
        let qt = self.eval_poly(q, ctx)?;
        let lhs = self.binary_terms(BinaryOp::Mul, pt, qt)?;
        let dist = self.app_const(mul.int_mul_distrib_add_right, &[p0_t, p_tail_t, qt]);
        let (tail_prod, e_tail) = self.poly_mul(&p[1..], q, ctx)?;
        let head_t = self.eval_poly(&head_prod, ctx)?;
        let tail_t = self.eval_poly(&tail_prod, ctx)?;
        let p0_q = self.binary_terms(BinaryOp::Mul, p0_t, qt)?;
        let pt_q = self.binary_terms(BinaryOp::Mul, p_tail_t, qt)?;
        let mid = self.binary_terms(BinaryOp::Add, p0_q, pt_q)?;
        let mid2 = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
        let cong = self.int_bin_cong(
            BinaryOp::Add,
            ctx.int,
            p0_q,
            head_t,
            pt_q,
            tail_t,
            e0,
            e_tail,
        )?;
        let (sum, sum_eq) = self.poly_add(&head_prod, &tail_prod, ctx)?;
        let st = self.eval_poly(&sum, ctx)?;
        let e12 = self.transitivity(ctx.int, lhs, mid, mid2, dist, cong);
        Ok((sum, self.transitivity(ctx.int, lhs, mid2, st, e12, sum_eq)))
    }

    // ========================================================================
    // Factoring each divisible term of `poly` as `k_i * d`, then summing
    // ========================================================================

    fn pull_var_right(
        &mut self,
        m: &[VarKey],
        idx: usize,
        ctx: &MultipleContext<'_>,
    ) -> Result<(Option<TermHandle>, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let vt = self.var_term(m[idx])?;
        if m.len() == 1 {
            return Ok((None, self.refl(ctx.int, vt)));
        }
        let mt = self.eval_monomial(m)?;
        if idx == 0 {
            let tail_t = self.eval_monomial(&m[1..])?;
            return Ok((Some(tail_t), self.app_const2(mul.int_mul_comm, vt, tail_t)));
        }
        let head_t = self.var_term(m[0])?;
        let tail_t = self.eval_monomial(&m[1..])?;
        let (sub_rest, sub_eq) = self.pull_var_right(&m[1..], idx - 1, ctx)?;
        let Some(rt) = sub_rest else {
            return Ok((Some(head_t), self.refl(ctx.int, mt)));
        };
        let rt_vt = self.binary_terms(BinaryOp::Mul, rt, vt)?;
        let mid = self.binary_terms(BinaryOp::Mul, head_t, rt_vt)?;
        let new_rest = self.binary_terms(BinaryOp::Mul, head_t, rt)?;
        let rhs = self.binary_terms(BinaryOp::Mul, new_rest, vt)?;
        let refl_h = self.refl(ctx.int, head_t);
        let e1 = self.int_bin_cong(
            BinaryOp::Mul,
            ctx.int,
            head_t,
            head_t,
            tail_t,
            rt_vt,
            refl_h,
            sub_eq,
        )?;
        let assoc = self.app_const(mul.int_mul_assoc, &[head_t, rt, vt]);
        let e2 = self.symmetry(ctx.int, rhs, mid, assoc);
        Ok((
            Some(new_rest),
            self.transitivity(ctx.int, mt, mid, rhs, e1, e2),
        ))
    }

    fn factor_term_multiple(
        &mut self,
        m: &[VarKey],
        c: &BigInt,
        known: &KnownDivisible,
        ctx: &MultipleContext<'_>,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, mul, _, _) = self.integer_div_laws()?;
        let divisor_term = ctx.divisor_lit;

        if let Some((quotient, remainder)) = c.div_rem(&ctx.divisor_big)
            && remainder.is_zero()
        {
            let (_, qd_eq_c) = self.numeral_mul_eq(&quotient, &ctx.divisor_big)?;
            let qt = self.math_literal(quotient)?;
            let ct = self.math_literal(c.clone())?;
            let qd = self.binary_terms(BinaryOp::Mul, qt, divisor_term)?;
            let c_eq_qd = self.symmetry(ctx.int, qd, ct, qd_eq_c);
            if m.is_empty() {
                return Ok(Some((qt, c_eq_qd)));
            }
            let term_t = self.eval_term(m, c)?;
            let mt = self.eval_monomial(m)?;
            let qm = self.binary_terms(BinaryOp::Mul, qt, mt)?;
            let s1 = self.binary_terms(BinaryOp::Mul, qd, mt)?;
            let dm = self.binary_terms(BinaryOp::Mul, divisor_term, mt)?;
            let md = self.binary_terms(BinaryOp::Mul, mt, divisor_term)?;
            let s2 = self.binary_terms(BinaryOp::Mul, qt, dm)?;
            let s3 = self.binary_terms(BinaryOp::Mul, qt, md)?;
            let rhs = self.binary_terms(BinaryOp::Mul, qm, divisor_term)?;
            let refl_m = self.refl(ctx.int, mt);
            let refl_q = self.refl(ctx.int, qt);
            let e1 = self.int_bin_cong(BinaryOp::Mul, ctx.int, ct, qd, mt, mt, c_eq_qd, refl_m)?;
            let e2 = self.app_const(mul.int_mul_assoc, &[qt, divisor_term, mt]);
            let comm3 = self.app_const2(mul.int_mul_comm, divisor_term, mt);
            let e3 = self.int_bin_cong(BinaryOp::Mul, ctx.int, qt, qt, dm, md, refl_q, comm3)?;
            let a4 = self.app_const(mul.int_mul_assoc, &[qt, mt, divisor_term]);
            let e4 = self.symmetry(ctx.int, rhs, s3, a4);
            let e12 = self.transitivity(ctx.int, term_t, s1, s2, e1, e2);
            let e123 = self.transitivity(ctx.int, term_t, s2, s3, e12, e3);
            return Ok(Some((
                qm,
                self.transitivity(ctx.int, term_t, s3, rhs, e123, e4),
            )));
        }

        let Some((found_index, (v_key, (rem_ty, rem_ev)))) =
            m.iter().enumerate().find_map(|(entry_index, &entry_key)| {
                known.get_entry(entry_key).map(|kv| (entry_index, kv))
            })
        else {
            return Ok(None);
        };
        let term_t = self.eval_term(m, c)?;
        let vt = self.var_term(v_key)?;
        let (qv, qv_d, eq_v_qvd) = self.prove_var_eq_quot_mul_divisor(
            ctx.int,
            ctx.zero,
            vt,
            divisor_term,
            rem_ty,
            rem_ev,
        )?;

        let ct = self.math_literal(c.clone())?;
        let mt = self.eval_monomial(m)?;
        let (rest_opt, pull_eq) = self.pull_var_right(m, found_index, ctx)?;
        let (m_prefix, mt_eq) = match rest_opt {
            None => (qv, eq_v_qvd),
            Some(rt) => {
                let s1 = self.binary_terms(BinaryOp::Mul, rt, vt)?;
                let s2 = self.binary_terms(BinaryOp::Mul, rt, qv_d)?;
                let pref = self.binary_terms(BinaryOp::Mul, rt, qv)?;
                let rhs = self.binary_terms(BinaryOp::Mul, pref, divisor_term)?;
                let refl_rt = self.refl(ctx.int, rt);
                let e2 =
                    self.int_bin_cong(BinaryOp::Mul, ctx.int, rt, rt, vt, qv_d, refl_rt, eq_v_qvd)?;
                let a3 = self.app_const(mul.int_mul_assoc, &[rt, qv, divisor_term]);
                let e3 = self.symmetry(ctx.int, rhs, s2, a3);
                let e12 = self.transitivity(ctx.int, mt, s1, s2, pull_eq, e2);
                (pref, self.transitivity(ctx.int, mt, s2, rhs, e12, e3))
            }
        };
        let pref_d = self.binary_terms(BinaryOp::Mul, m_prefix, divisor_term)?;
        let s1 = self.binary_terms(BinaryOp::Mul, ct, pref_d)?;
        let entry_key = self.binary_terms(BinaryOp::Mul, ct, m_prefix)?;
        let rhs = self.binary_terms(BinaryOp::Mul, entry_key, divisor_term)?;
        let refl_ct = self.refl(ctx.int, ct);
        let e1 = self.int_bin_cong(BinaryOp::Mul, ctx.int, ct, ct, mt, pref_d, refl_ct, mt_eq)?;
        let a2 = self.app_const(mul.int_mul_assoc, &[ct, m_prefix, divisor_term]);
        let e2 = self.symmetry(ctx.int, rhs, s1, a2);
        Ok(Some((
            entry_key,
            self.transitivity(ctx.int, term_t, s1, rhs, e1, e2),
        )))
    }

    fn factor_poly_multiple(
        &mut self,
        poly: &[(Monomial, BigInt)],
        known: &KnownDivisible,
        ctx: &MultipleContext<'_>,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let divisor_term = ctx.divisor_lit;
        if poly.is_empty() {
            let zd = self.binary_terms(BinaryOp::Mul, ctx.zero, divisor_term)?;
            let mz = self.app_const1(mul.int_mul_zero_left, divisor_term);
            return Ok(Some((ctx.zero, self.symmetry(ctx.int, zd, ctx.zero, mz))));
        }
        let (m0, c0) = &poly[0];
        let Some((k0, e0)) = self.factor_term_multiple(m0, c0, known, ctx)? else {
            return Ok(None);
        };
        if poly.len() == 1 {
            return Ok(Some((k0, e0)));
        }
        let Some((k_tail, e_tail)) = self.factor_poly_multiple(&poly[1..], known, ctx)? else {
            return Ok(None);
        };
        let t0 = self.eval_term(m0, c0)?;
        let rest_t = self.eval_poly(&poly[1..], ctx)?;
        let k0_d = self.binary_terms(BinaryOp::Mul, k0, divisor_term)?;
        let kt_d = self.binary_terms(BinaryOp::Mul, k_tail, divisor_term)?;
        let k_sum = self.binary_terms(BinaryOp::Add, k0, k_tail)?;
        let lhs = self.binary_terms(BinaryOp::Add, t0, rest_t)?;
        let mid = self.binary_terms(BinaryOp::Add, k0_d, kt_d)?;
        let rhs = self.binary_terms(BinaryOp::Mul, k_sum, divisor_term)?;
        let e1 = self.int_bin_cong(BinaryOp::Add, ctx.int, t0, k0_d, rest_t, kt_d, e0, e_tail)?;
        let dist = self.app_const(mul.int_mul_distrib_add_right, &[k0, k_tail, divisor_term]);
        let e2 = self.symmetry(ctx.int, rhs, mid, dist);
        Ok(Some((
            k_sum,
            self.transitivity(ctx.int, lhs, mid, rhs, e1, e2),
        )))
    }

    /// Elaborate `ProofRule::IntegerMathRemainderZero` directly into the checked
    /// mathematical core using polynomial normalization and `int_rem_mul_zero_pos` /
    /// `int_rem_mul_zero_neg`. Supports `address` and computational integer carriers
    /// as well as divisor refinement (`d_prem % d == 0`).
    pub(super) fn math_remainder_zero_evidence(
        &mut self,
        goal: &Proposition,
        premises: &[(&Proposition, TermHandle)],
    ) -> Result<TermHandle, BoundedDenotationError> {
        use crate::proof::math_remainder_zero::{
            extract_remainder_zero_goal, match_divisibility_premise, resolve_divisor_from_premises,
        };

        let Some((dividend, divisor, zero_on_left)) = extract_remainder_zero_goal(goal) else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero goal shape",
            ));
        };
        let premise_props: Vec<&Proposition> = premises.iter().map(|(prop, _)| *prop).collect();
        let Some((divisor_big, divisor_eq_slot)) =
            resolve_divisor_from_premises(divisor, &premise_props)
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero divisor",
            ));
        };
        let divisor_val = match crate::bounded_denotation::vocabulary::fixed_magnitude(&divisor_big)
        {
            Some((false, mag)) => IntegerValue::Unsigned(mag),
            Some((true, mag)) => i128::try_from(mag)
                .ok()
                .and_then(i128::checked_neg)
                .map(IntegerValue::Signed)
                .ok_or(BoundedDenotationError::Unsupported(
                    "math remainder zero divisor range",
                ))?,
            None => {
                return Err(BoundedDenotationError::Unsupported(
                    "math remainder zero wide divisor",
                ));
            }
        };
        let divisor_positive = !divisor_big.is_negative();
        let Some(divisor_sign_ev) = (if divisor_positive {
            self.integer_le_numeral(IntegerValue::Unsigned(1), divisor_val)?
        } else {
            self.integer_le_numeral(divisor_val, IntegerValue::Signed(-1))?
        }) else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero divisor sign",
            ));
        };

        let (_, _, mul, div_ops, div_laws) = self.integer_div_laws()?;
        let int = self.integer_constant()?;
        let zero = self.binary_term(false, 0)?;
        let one = self.binary_term(false, 1)?;
        let divisor_lit = self.math_literal(divisor_big.clone())?;
        let rem_head = self.constant(div_ops.int_rem);

        let mut known_divisible = KnownDivisible::new();
        for &(prop, ev) in premises {
            let Some((var_key, prem_d)) = match_divisibility_premise(prop) else {
                continue;
            };
            let Some((q_d, rem_d)) = prem_d.div_rem(&divisor_big) else {
                continue;
            };
            if !rem_d.is_zero() {
                continue;
            }
            let prem_ty = self.denote(prop)?;
            if prem_d == divisor_big {
                known_divisible.insert_if_absent(var_key, prem_ty, ev);
            } else {
                // Refine `rem(v, d_prem) == 0` into `rem(v, d) == 0` where `d_prem = q_d * d`.
                let vt = self.var_term(var_key)?;
                let prem_d_lit = self.math_literal(prem_d.clone())?;
                let (qv, qv_dp, v_eq_qv_dp) =
                    self.prove_var_eq_quot_mul_divisor(int, zero, vt, prem_d_lit, prem_ty, ev)?;
                let (_, qd_d_eq_dp) = self.numeral_mul_eq(&q_d, &divisor_big)?;
                let qd_t = self.math_literal(q_d)?;
                let qd_d = self.binary_terms(BinaryOp::Mul, qd_t, divisor_lit)?;
                let dp_eq_qd_d = self.symmetry(int, qd_d, prem_d_lit, qd_d_eq_dp);
                let refl_qv = self.refl(int, qv);
                let s1 = self.binary_terms(BinaryOp::Mul, qv, qd_d)?;
                let qv_qd = self.binary_terms(BinaryOp::Mul, qv, qd_t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, qv_qd, divisor_lit)?;
                let mul_cong = self.int_bin_cong(
                    BinaryOp::Mul,
                    int,
                    qv,
                    qv,
                    prem_d_lit,
                    qd_d,
                    refl_qv,
                    dp_eq_qd_d,
                )?;
                let assoc = self.app_const(mul.int_mul_assoc, &[qv, qd_t, divisor_lit]);
                let s1_eq_s2 = self.symmetry(int, s2, s1, assoc);
                let v_eq_s1 = self.transitivity(int, vt, qv_dp, s1, v_eq_qv_dp, mul_cong);
                let v_eq_s2 = self.transitivity(int, vt, s1, s2, v_eq_s1, s1_eq_s2);

                let rem_v_d = self.arena.apply_binary(rem_head, vt, divisor_lit);
                let rem_s2_d = self.arena.apply_binary(rem_head, s2, divisor_lit);
                let r_cong =
                    self.cong_binary_side(int, rem_head, false, divisor_lit, vt, s2, v_eq_s2);
                let rem_zero_decl = if divisor_positive {
                    div_laws.int_rem_mul_zero_pos
                } else {
                    div_laws.int_rem_mul_zero_neg
                };
                let rem_s2_zero =
                    self.app_const(rem_zero_decl, &[qv_qd, divisor_lit, divisor_sign_ev]);
                let rem_v_d_zero =
                    self.transitivity(int, rem_v_d, rem_s2_d, zero, r_cong, rem_s2_zero);
                let rem_v_d_ty = self.id(int, rem_v_d, zero);
                known_divisible.insert_if_absent(var_key, rem_v_d_ty, rem_v_d_zero);
            }
        }

        let context = MultipleContext {
            defs: &[],
            math_eqs: &[],
            divisor_big,
            divisor_lit,
            divisor_sign_ev,
            divisor_positive,
            int,
            zero,
            one,
        };
        let mut active = vec![false; premises.len()];
        let Some((poly, eq_poly)) = self.expand_math_poly(
            dividend,
            PolyExpandSource::Premises(premises),
            &mut active,
            &context,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero polynomial expansion",
            ));
        };
        let Some((factor_k, poly_eq_kd)) =
            self.factor_poly_multiple(&poly, &known_divisible, &context)?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero factorization",
            ));
        };
        let dividend_term = self.math_term(dividend)?;
        let divisor_term = self.math_term(divisor)?;
        let eval_poly_t = self.eval_poly(&poly, &context)?;
        let kd = self.binary_terms(BinaryOp::Mul, factor_k, divisor_lit)?;
        let divd_eq_kd =
            self.transitivity(int, dividend_term, eval_poly_t, kd, eq_poly, poly_eq_kd);
        let divisor_eq = match divisor_eq_slot {
            Some(slot) => {
                let (def_prop, def_ev) = premises[slot];
                let eq_ty = self.denote(def_prop)?;
                Some(self.orient_eq_type(
                    eq_ty,
                    divisor_term,
                    divisor_lit,
                    def_ev,
                    "unexpected equality orientation",
                )?)
            }
            None => None,
        };
        let (rem_actual, rem_eq_zero) = self.prove_rem_eq_zero_from_factor(
            &context,
            dividend_term,
            divisor_term,
            factor_k,
            kd,
            divd_eq_kd,
            divisor_eq,
        )?;
        if zero_on_left {
            Ok(self.symmetry(int, rem_actual, zero, rem_eq_zero))
        } else {
            Ok(rem_eq_zero)
        }
    }
}

fn match_factor_divisible_prop(
    prop: &Proposition,
    scalar_type: IntegerType,
    divisor_val: IntegerValue,
) -> Option<VarKey> {
    let Proposition::Equal(lhs, rhs) = prop else {
        return None;
    };
    let (
        ScalarTerm::ExactIntegerRemainder {
            scalar_type: rem_ty,
            left,
            right,
        },
        ScalarTerm::Integer {
            scalar_type: zero_ty,
            value: zero_val,
        },
    ) = (lhs, rhs)
    else {
        return None;
    };
    if *rem_ty != scalar_type
        || *zero_ty != scalar_type
        || !matches!(
            *zero_val,
            IntegerValue::Signed(0) | IntegerValue::Unsigned(0)
        )
    {
        return None;
    }
    let ScalarTerm::Integer {
        scalar_type: div_ty,
        value: div_val,
    } = right.as_ref()
    else {
        return None;
    };
    if *div_ty != scalar_type || *div_val != divisor_val {
        return None;
    }
    let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(v_ty),
    } = left.as_ref()
    else {
        return None;
    };
    if *v_ty != scalar_type {
        return None;
    }
    Some((*v_ty, *id))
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
    fn multiple_remainder_derives_polynomial_and_disjunctive_factors_without_rule_axioms() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let x_id = ValueId::new(1).unwrap();
        let y_id = ValueId::new(2).unwrap();
        let p_id = ValueId::new(3).unwrap();
        let first_term = ScalarTerm::value(x_id, ScalarType::Integer(u32_ty));
        let second_term = ScalarTerm::value(y_id, ScalarType::Integer(u32_ty));
        let prod_term = ScalarTerm::value(p_id, ScalarType::Integer(u32_ty));
        let lit = |raw_value: u128| {
            ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(raw_value)).unwrap()
        };
        let context = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(u32_ty)),
            (y_id, ScalarType::Integer(u32_ty)),
            (p_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // 1. Disjunctive factor divisibility: p = x * y, (x % 8 == 0 \/ y % 8 == 0) |- p % 8 <= 0.
        let prod_def = Proposition::Equal(
            prod_term.clone(),
            ScalarTerm::exact_integer_multiply(u32_ty, first_term.clone(), second_term.clone())
                .unwrap(),
        );
        let rem_x =
            ScalarTerm::exact_integer_remainder(u32_ty, first_term.clone(), lit(8)).unwrap();
        let rem_y =
            ScalarTerm::exact_integer_remainder(u32_ty, second_term.clone(), lit(8)).unwrap();
        let rem_p = ScalarTerm::exact_integer_remainder(u32_ty, prod_term.clone(), lit(8)).unwrap();
        let disj = Proposition::Disjunction(vec![
            Proposition::Equal(rem_x, lit(0)),
            Proposition::Equal(rem_y, lit(0)),
        ]);
        let goal = Proposition::LessOrEqual(rem_p.clone(), lit(0));
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: disj.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: rem_p.clone(),
                    target: rem_p.clone(),
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        let decision = verify_bounded_proof_evidence(
            &context,
            &goal,
            std::slice::from_ref(&disj),
            std::slice::from_ref(&prod_def),
            &proof,
            &mut Budget::default(),
        )
        .expect("disjunctive multiple remainder derives and verifies cleanly");
        assert!(
            decision
                .rules
                .contains(&AcceptedProofRule::IntegerMultipleRemainder)
        );
        assert_eq!(
            proof_evidence_assumption_closure(&decision.arena, &decision.proof_evidence).len(),
            3,
            "only x, y, and p appear as signature assumptions"
        );

        // 2. Negative twin: non-multiple `p = x * 2 + 1` modulo 2 must reject.
        let odd_def = Proposition::Equal(
            prod_term.clone(),
            ScalarTerm::exact_integer_add(
                u32_ty,
                ScalarTerm::exact_integer_multiply(u32_ty, first_term, lit(2)).unwrap(),
                lit(1),
            )
            .unwrap(),
        );
        let rem_p_2 = ScalarTerm::exact_integer_remainder(u32_ty, prod_term, lit(2)).unwrap();
        let bad_goal = Proposition::LessOrEqual(rem_p_2.clone(), lit(0));
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::Primitive(crate::PrimitiveJudgment::Truth),
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: rem_p_2.clone(),
                    target: rem_p_2,
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &[],
                std::slice::from_ref(&odd_def),
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn known_divisible_preserves_first_or_replaces_on_branch() {
        use super::{KnownDivisible, Term, TermArena};
        let mut arena = TermArena::new();
        let h0 = arena.insert(Term::Two);
        let h1 = arena.insert(Term::TwoZero);
        let h2 = arena.insert(Term::TwoOne);
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let k1 = (u32_ty, ValueId::new(1).unwrap());
        let k2 = (u32_ty, ValueId::new(2).unwrap());

        let mut known = KnownDivisible::new();
        assert_eq!(known.len(), 0);
        assert!(known.get_entry(k1).is_none());

        known.insert_if_absent(k1, h0, h1);
        known.insert_if_absent(k1, h2, h2);
        assert_eq!(known.len(), 1);
        assert_eq!(known.get_entry(k1), Some((k1, (h0, h1))));

        known.insert_or_replace(k1, h1, h2);
        assert_eq!(known.len(), 1);
        assert_eq!(known.get_entry(k1), Some((k1, (h1, h2))));

        known.insert_or_replace(k2, h0, h2);
        assert_eq!(known.len(), 2);
        assert_eq!(known.get_entry(k2), Some((k2, (h0, h2))));
    }

    #[test]
    fn math_remainder_zero_derives_address_alignment_and_rejects_unaligned() {
        use semantic_vocabulary::IntegerMathTerm;
        let addr_ty = IntegerType::address(64).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let base_id = ValueId::new(1).unwrap();
        let idx_id = ValueId::new(2).unwrap();
        let offset_id = ValueId::new(3).unwrap();
        let slot_id = ValueId::new(4).unwrap();

        let context = PropositionContext::from_value_types([
            (base_id, ScalarType::Integer(addr_ty)),
            (idx_id, ScalarType::Integer(u64_ty)),
            (offset_id, ScalarType::Integer(u64_ty)),
            (slot_id, ScalarType::Integer(addr_ty)),
        ])
        .unwrap();

        let m_base = IntegerMathTerm::MathValue {
            source_type: addr_ty,
            value: base_id,
        };
        let m_offset = IntegerMathTerm::MathValue {
            source_type: u64_ty,
            value: offset_id,
        };
        let m_slot = IntegerMathTerm::MathValue {
            source_type: addr_ty,
            value: slot_id,
        };
        let m_lit = |raw_value: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(raw_value));
        let math_eq = |left_term: IntegerMathTerm, right_term: IntegerMathTerm| {
            if left_term <= right_term {
                Proposition::IntegerMathEqual(left_term, right_term)
            } else {
                Proposition::IntegerMathEqual(right_term, left_term)
            }
        };

        // Premises:
        // [0] embed(base) % 8 == 0
        // [1] offset == idx * 16u64
        // [2] embed(slot) == embed(base) + embed(offset)
        let p0 = math_eq(
            IntegerMathTerm::Remainder(Box::new(m_base.clone()), Box::new(m_lit(8))),
            m_lit(0),
        );
        let p1 = Proposition::Equal(
            ScalarTerm::value(offset_id, ScalarType::Integer(u64_ty)),
            ScalarTerm::exact_integer_multiply(
                u64_ty,
                ScalarTerm::value(idx_id, ScalarType::Integer(u64_ty)),
                ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(16)).unwrap(),
            )
            .unwrap(),
        );
        let p2 = math_eq(
            m_slot.clone(),
            IntegerMathTerm::Add(Box::new(m_base.clone()), Box::new(m_offset)),
        );
        let assumptions = vec![p0.clone(), p1.clone(), p2.clone()];
        let premise_nodes = vec![
            std::sync::Arc::new(ProofNode {
                conclusion: p0.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: p1.clone(),
                rule: ProofRule::Assumption { index: 1 },
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: p2.clone(),
                rule: ProofRule::Assumption { index: 2 },
            }),
        ];

        // 1. Positive: `0 == embed(slot) % 8` (canonical orientation).
        let goal_8 = math_eq(
            m_lit(0),
            IntegerMathTerm::Remainder(Box::new(m_slot.clone()), Box::new(m_lit(8))),
        );
        let proof_8 = ProofNode {
            conclusion: goal_8.clone(),
            rule: ProofRule::IntegerMathRemainderZero(premise_nodes.clone()),
        };
        let d8 = verify_bounded_proof_evidence(
            &context,
            &goal_8,
            &assumptions,
            &[],
            &proof_8,
            &mut Budget::default(),
        )
        .expect("address + idx * 16 % 8 == 0 derives and verifies in kernel");
        assert!(
            d8.rules
                .contains(&AcceptedProofRule::IntegerMathRemainderZero)
        );

        // 2. Positive: divisor refinement `embed(slot) % 4 == 0` from `embed(base) % 8 == 0`.
        let goal_4 = math_eq(
            IntegerMathTerm::Remainder(Box::new(m_slot), Box::new(m_lit(4))),
            m_lit(0),
        );
        let proof_4 = ProofNode {
            conclusion: goal_4.clone(),
            rule: ProofRule::IntegerMathRemainderZero(premise_nodes),
        };
        let d4 = verify_bounded_proof_evidence(
            &context,
            &goal_4,
            &assumptions,
            &[],
            &proof_4,
            &mut Budget::default(),
        )
        .expect("divisor refinement 8 -> 4 derives and verifies in kernel");
        assert!(
            d4.rules
                .contains(&AcceptedProofRule::IntegerMathRemainderZero)
        );

        // 3. Negative twin: `(embed(base) + 3) % 8 == 0` must reject.
        let bad_goal = math_eq(
            IntegerMathTerm::Remainder(
                Box::new(IntegerMathTerm::Add(Box::new(m_base), Box::new(m_lit(3)))),
                Box::new(m_lit(8)),
            ),
            m_lit(0),
        );
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::IntegerMathRemainderZero(vec![std::sync::Arc::new(ProofNode {
                conclusion: p0,
                rule: ProofRule::Assumption { index: 0 },
            })]),
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &assumptions,
                &[],
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );
    }
}
