// Derives multi-step `BoundRoute::Chain`, `Truth`-rooted, and relative-translation
// bounds across exact, saturating, wrapping, division, remainder, shift, and
// bitwise steps directly in the checked mathematical kernel.

use super::chain_parse::{ChainOp, DivPolicy};
use super::*;

impl Denotation {
    fn unpack_conjunction_root<'a>(
        &mut self,
        root_bound: &'a Proposition,
        root_ev: TermHandle,
    ) -> (
        &'a Proposition,
        TermHandle,
        Vec<(&'a Proposition, TermHandle)>,
    ) {
        let Proposition::Conjunction(parts) = root_bound else {
            return (root_bound, root_ev, Vec::new());
        };
        if parts.is_empty() {
            return (root_bound, root_ev, Vec::new());
        }
        if parts.len() == 1 {
            return (&parts[0], root_ev, Vec::new());
        }
        let main_ev = self.fst(root_ev);
        let mut rest = self.snd(root_ev);
        let mut extras = Vec::with_capacity(parts.len() - 1);
        for (idx, part) in parts.iter().enumerate().skip(1) {
            if idx + 1 < parts.len() {
                extras.push((part, self.fst(rest)));
                rest = self.snd(rest);
            } else {
                extras.push((part, rest));
            }
        }
        (&parts[0], main_ev, extras)
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_additive_chain_order(
        &mut self,
        is_sub: bool,
        strict: bool,
        cur_lower: bool,
        cur_val: &BigInt,
        cur_val_t: TermHandle,
        subject_t: TermHandle,
        delta: &BigInt,
        delta_t: TermHandle,
        cur_ev: TermHandle,
    ) -> Result<(BigInt, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let op_kind = if is_sub { BinaryOp::Sub } else { BinaryOp::Add };
        let next_val = if is_sub {
            cur_val.sub(delta)
        } else {
            cur_val.add(delta)
        };
        let next_val_t = self.math_literal(next_val.clone())?;
        let subject_op = self.binary_terms(op_kind, subject_t, delta_t)?;
        let val_op = self.binary_terms(op_kind, cur_val_t, delta_t)?;
        let (ord_left, ord_right) = if cur_lower {
            (cur_val_t, subject_t)
        } else {
            (subject_t, cur_val_t)
        };
        let ord_raw = if strict {
            let shift_t = if is_sub {
                self.app_const1(core.int_neg, delta_t)
            } else {
                delta_t
            };
            self.int_add_lt_mono_right(ord_left, ord_right, shift_t, cur_ev)?
        } else {
            let mono_decl = if is_sub {
                order.int_sub_monotone_antitone
            } else {
                order.int_add_monotone_both
            };
            let delta_le_delta = self.le_refl(delta_t)?;
            self.app_const(
                mono_decl,
                &[
                    ord_left,
                    ord_right,
                    delta_t,
                    delta_t,
                    cur_ev,
                    delta_le_delta,
                ],
            )
        };
        let val_eq = if is_sub {
            self.rem_eval_sub_big(cur_val, delta)?
        } else {
            self.rem_eval_add_big(cur_val, delta)?
        };
        let ord_subst = self.ord_subst(
            strict, cur_lower, val_op, next_val_t, subject_op, val_eq, ord_raw,
        )?;
        Ok((next_val, next_val_t, subject_op, ord_subst))
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_clamp_range_chain_step(
        &mut self,
        integer_type: IntegerType,
        cur_lower: bool,
        raw_val: &BigInt,
        raw_val_t: TermHandle,
        raw_op_t: TermHandle,
        raw_ord: TermHandle,
        next_t: TermHandle,
        eq_expr_next: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle)>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) =
            (integer_type.minimum_big(), integer_type.maximum_big())
        else {
            return Ok(None);
        };
        let (_, _, clamp_laws) = self.integer_clamp_laws()?;
        let lo_t = self.math_literal(min_bound.clone())?;
        let hi_t = self.math_literal(max_bound.clone())?;
        let (mono_left, mono_right) = if cur_lower {
            (raw_val_t, raw_op_t)
        } else {
            (raw_op_t, raw_val_t)
        };
        let clamped_ord = self.app_const(
            clamp_laws.int_clamp_range_mono,
            &[lo_t, hi_t, mono_left, mono_right, raw_ord],
        );
        let Some((clamped_val, clamped_t, clamped_eq)) =
            self.clamp_range_numeral_eq(&min_bound, &max_bound, raw_val)?
        else {
            return Ok(None);
        };
        let clamp_val_t = self.clamp_range_term(lo_t, hi_t, raw_val_t)?;
        let clamp_cur_t = self.clamp_range_term(lo_t, hi_t, raw_op_t)?;
        let step_1 = self.ord_subst(
            false,
            cur_lower,
            clamp_val_t,
            clamped_t,
            clamp_cur_t,
            clamped_eq,
            clamped_ord,
        )?;
        let next_ev = self.ord_subst(
            false,
            !cur_lower,
            clamp_cur_t,
            next_t,
            clamped_t,
            eq_expr_next,
            step_1,
        )?;
        Ok(Some((clamped_val, next_ev)))
    }

    /// Derive `lhs_t <= pred_t` from `lhs_t < upper_t` where `upper_t = pred_val + 1`.
    fn strict_upper_to_le_pred(
        &mut self,
        int: TermHandle,
        lhs_t: TermHandle,
        pred_val: &BigInt,
        upper_t: TermHandle,
        lhs_lt_upper: TermHandle,
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let one = self.constant(core.int_one);
        let lhs_plus_1_le =
            self.app_const(order.int_lt_to_add_one_le, &[lhs_t, upper_t, lhs_lt_upper]);
        let lhs_plus_1 = self.binary_terms(BinaryOp::Add, lhs_t, one)?;
        let (pred_app, upper_app, succ_eq) = self.rem_succ_applied_big_inner(pred_val)?;
        let pred_plus_1 = self.binary_terms(BinaryOp::Add, pred_app, one)?;
        let upper_eq_pred_p1 = self.symmetry(int, pred_plus_1, upper_app, succ_eq);
        let lhs_p1_le_pred_p1 = self.ord_subst(
            false,
            false,
            upper_t,
            pred_plus_1,
            lhs_plus_1,
            upper_eq_pred_p1,
            lhs_plus_1_le,
        )?;
        let sub1_le = self.app_const(
            order.int_sub_cancel_add_right,
            &[pred_app, lhs_plus_1, one, lhs_p1_le_pred_p1],
        );
        let lhs_p1_sub1 = self.binary_terms(BinaryOp::Sub, lhs_plus_1, one)?;
        let eq_lhs = self.app_const2(bw_laws.int_sub_add_cancel_right, lhs_t, one);
        let pred_t = self.math_literal(pred_val.clone())?;
        let le_ev = self.ord_subst(false, true, lhs_p1_sub1, lhs_t, pred_t, eq_lhs, sub1_le)?;
        Ok((pred_t, le_ev))
    }

    fn prove_relative_translation_chain(
        &mut self,
        integer_type: IntegerType,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        parsed: &[chain_parse::ParsedStep],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessThan(goal_left, goal_right) = goal else {
            return Ok(None);
        };
        let goal_root_lt_target = if goal_left == &witness.root && goal_right == &witness.target {
            true
        } else if goal_left == &witness.target && goal_right == &witness.root {
            false
        } else {
            return Ok(None);
        };
        if parsed.iter().any(|step| {
            !matches!(
                step.op,
                ChainOp::Add(_)
                    | ChainOp::Sub(_)
                    | ChainOp::WrappingAdd { .. }
                    | ChainOp::WrappingAddBackward { .. }
            )
        }) {
            return Ok(None);
        }
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let (_, _, extra_evidences) = self.unpack_conjunction_root(root_bound, root_ev);
        let root_t = self.fixed_scalar_term(&witness.root)?;
        let mut disp = BigInt::zero();
        let mut d_t = self.constant(core.int_zero);
        let mut cur_t = root_t;
        let mut eq_disp = self.app_const1(order.int_add_zero_right, root_t);
        for step in parsed {
            let next_t = self.fixed_scalar_term(&step.next)?;
            let (delta, is_sub, step_eq): (&BigInt, bool, TermHandle) = match &step.op {
                ChainOp::Add(delta_value) => (delta_value, false, step.eq_expr_next),
                ChainOp::Sub(delta_value) => (delta_value, true, step.eq_expr_next),
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub,
                    operand,
                } => {
                    let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        integer_type,
                        operand,
                        raw_val,
                        *is_sub,
                        &extra_evidences,
                        None,
                    )?
                    else {
                        return Ok(None);
                    };
                    let (Some(min_bound), Some(max_bound)) =
                        (integer_type.minimum_big(), integer_type.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let lo_t = self.math_literal(min_bound)?;
                    let mod_t = self.math_literal(modulus)?;
                    let raw_t = self.math_literal(raw_val.clone())?;
                    let op_kind = if *is_sub {
                        BinaryOp::Sub
                    } else {
                        BinaryOp::Add
                    };
                    let exact_t = self.binary_terms(op_kind, cur_t, raw_t)?;
                    let wrap_t = self.wrap_range_term(lo_t, mod_t, exact_t)?;
                    let sym_wrap = self.symmetry(int, wrap_t, exact_t, wrap_eq);
                    let exact_eq_next = self.transitivity(
                        int,
                        exact_t,
                        wrap_t,
                        next_t,
                        sym_wrap,
                        step.eq_expr_next,
                    );
                    (raw_val, *is_sub, exact_eq_next)
                }
                ChainOp::WrappingAddBackward {
                    val: value_term,
                    operand,
                } => {
                    let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        integer_type,
                        operand,
                        value_term,
                        false,
                        &extra_evidences,
                        None,
                    )?
                    else {
                        return Ok(None);
                    };
                    let (Some(min_bound), Some(max_bound)) =
                        (integer_type.minimum_big(), integer_type.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let lo_t = self.math_literal(min_bound)?;
                    let mod_t = self.math_literal(modulus)?;
                    let c_t = self.math_literal(value_term.clone())?;
                    let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                    let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                    let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                    let cur_eq_npc =
                        self.transitivity(int, cur_t, wrap_t, next_plus_c, cur_eq_wrap, wrap_eq);
                    let cur_sub_c = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let npc_sub_c = self.binary_terms(BinaryOp::Sub, next_plus_c, c_t)?;
                    let e1 = self.cong_binary_decl_side(
                        int,
                        core.int_sub,
                        false,
                        c_t,
                        cur_t,
                        next_plus_c,
                        cur_eq_npc,
                    );
                    let e2 = self.app_const2(bw_laws.int_sub_add_cancel_right, next_t, c_t);
                    let eq_sub = self.transitivity(int, cur_sub_c, npc_sub_c, next_t, e1, e2);
                    (value_term, true, eq_sub)
                }
                ChainOp::Mul(_)
                | ChainOp::Div { .. }
                | ChainOp::Rem(_)
                | ChainOp::BitAnd(_)
                | ChainOp::BitOr(_)
                | ChainOp::SaturatingAdd(_)
                | ChainOp::SaturatingSubUnsigned(_)
                | ChainOp::SaturatingSubSigned(_)
                | ChainOp::ShiftLeft(_)
                | ChainOp::ShiftRight(_) => return Ok(None),
            };
            let c_t = self.math_literal(delta.clone())?;
            let new_disp = if is_sub {
                disp.sub(delta)
            } else {
                disp.add(delta)
            };
            let new_d_t = self.math_literal(new_disp.clone())?;
            let r_plus_d = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
            let rhs_add = if is_sub {
                self.app_const1(core.int_neg, c_t)
            } else {
                c_t
            };
            let s0 = self.binary_terms(BinaryOp::Add, root_t, new_d_t)?;
            let d_op_c = self.binary_terms(BinaryOp::Add, d_t, rhs_add)?;
            let s1 = self.binary_terms(BinaryOp::Add, root_t, d_op_c)?;
            let s2 = self.binary_terms(BinaryOp::Add, r_plus_d, rhs_add)?;
            let s3 = self.binary_terms(BinaryOp::Add, cur_t, rhs_add)?;
            let lit_eq = if is_sub {
                self.rem_eval_sub_big(&disp, delta)?
            } else {
                self.rem_eval_add_big(&disp, delta)?
            };
            let sym_lit = self.symmetry(int, d_op_c, new_d_t, lit_eq);
            let e01 = self.cong_binary_decl_side(
                int,
                core.int_add,
                true,
                root_t,
                new_d_t,
                d_op_c,
                sym_lit,
            );
            let assoc_app = self.app_const(order.int_add_assoc, &[root_t, d_t, rhs_add]);
            let e12 = self.symmetry(int, s2, s1, assoc_app);
            let e23 = self.cong_binary_decl_side(
                int,
                core.int_add,
                false,
                rhs_add,
                r_plus_d,
                cur_t,
                eq_disp,
            );
            let t1 = self.transitivity(int, s0, s1, s2, e01, e12);
            let t2 = self.transitivity(int, s0, s2, s3, t1, e23);
            eq_disp = self.transitivity(int, s0, s3, next_t, t2, step_eq);
            disp = new_disp;
            d_t = new_d_t;
            cur_t = next_t;
        }
        let zero_big = BigInt::zero();
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let r_plus_disp = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
        if goal_root_lt_target && disp > zero_big {
            let Some(z_lt_d) = self.big_lt_numeral(&zero_big, &disp)? else {
                return Ok(None);
            };
            let z1_le_d = self.app_const(order.int_lt_to_add_one_le, &[zero, d_t, z_lt_d]);
            let z1 = self.binary_terms(BinaryOp::Add, zero, one)?;
            let z1_eq_1 = self.app_const1(order.int_add_zero_left, one);
            let one_le_d = self.ord_subst(false, true, z1, one, d_t, z1_eq_1, z1_le_d)?;
            let r_le_r = self.le_refl(root_t)?;
            let r1_le_rd = self.app_const(
                order.int_add_monotone_both,
                &[root_t, root_t, one, d_t, r_le_r, one_le_d],
            );
            let r_lt_rd =
                self.app_const(order.int_add_one_le_to_lt, &[root_t, r_plus_disp, r1_le_rd]);
            return Ok(Some(self.ord_subst(
                true,
                false,
                r_plus_disp,
                cur_t,
                root_t,
                eq_disp,
                r_lt_rd,
            )?));
        }
        if !goal_root_lt_target && disp.is_negative() {
            let Some(d_lt_z) = self.big_lt_numeral(&disp, &zero_big)? else {
                return Ok(None);
            };
            let d1_le_z = self.app_const(order.int_lt_to_add_one_le, &[d_t, zero, d_lt_z]);
            let d1 = self.binary_terms(BinaryOp::Add, d_t, one)?;
            let r_le_r = self.le_refl(root_t)?;
            let rd1_le_rz = self.app_const(
                order.int_add_monotone_both,
                &[root_t, root_t, d1, zero, r_le_r, d1_le_z],
            );
            let r_d1 = self.binary_terms(BinaryOp::Add, root_t, d1)?;
            let rd_1 = self.binary_terms(BinaryOp::Add, r_plus_disp, one)?;
            let rz = self.binary_terms(BinaryOp::Add, root_t, zero)?;
            let assoc_app = self.app_const(order.int_add_assoc, &[root_t, d_t, one]);
            let sym_assoc = self.symmetry(int, rd_1, r_d1, assoc_app);
            let s1 = self.ord_subst(false, true, r_d1, rd_1, rz, sym_assoc, rd1_le_rz)?;
            let rz_eq_r = self.app_const1(order.int_add_zero_right, root_t);
            let rd1_le_r = self.ord_subst(false, false, rz, root_t, rd_1, rz_eq_r, s1)?;
            let rd_lt_r =
                self.app_const(order.int_add_one_le_to_lt, &[r_plus_disp, root_t, rd1_le_r]);
            return Ok(Some(self.ord_subst(
                true,
                true,
                r_plus_disp,
                cur_t,
                root_t,
                eq_disp,
                rd_lt_r,
            )?));
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_wrapping_backward_case_split(
        &mut self,
        integer_type: IntegerType,
        operand: &ScalarTerm,
        endpoint_value: &BigInt,
        cur_lower: bool,
        strict: bool,
        cur_val: &BigInt,
        cur_val_t: TermHandle,
        cur_t: TermHandle,
        cur_ev: TermHandle,
        next_t: TermHandle,
        c_t: TermHandle,
        next_plus_c: TermHandle,
        wrap_t: TermHandle,
        cur_eq_wrap: TermHandle,
        min_bound: &BigInt,
        max_bound: &BigInt,
        modulus: &BigInt,
        lo_t: TermHandle,
        hi_t: TermHandle,
        mod_t: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (core, order, cmp_ops, cmp_laws) = self.integer_compare_laws()?;
        let (_, _, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);
        let hi_plus_1 = min_bound.add(modulus);
        let hi1_t = self.math_literal(hi_plus_1.clone())?;
        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let Some(hi_lt_hi1) = self.big_lt_numeral(max_bound, &hi_plus_1)? else {
            return Ok(None);
        };
        let lom_eq = self.rem_eval_add_big(min_bound, modulus)?;
        let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
        let hi_lt_lom = self.ord_subst(true, false, hi1_t, lom_t, hi_t, sym_lom, hi_lt_hi1)?;

        let rel_decl = if strict { core.int_lt } else { core.int_le };
        let goal_ty = if cur_lower {
            self.app_const2(rel_decl, cur_val_t, next_plus_c)
        } else {
            self.app_const2(rel_decl, next_plus_c, cur_val_t)
        };

        // Derive the one-sided carrier bound on `next_plus_c` and the cutoff bound on `cur_val`.
        let (_, next_carrier_ev) = self.carrier_bound(operand, cur_lower, &integer_type)?;
        let (carrier_bound, carrier_t) = if cur_lower {
            (min_bound, lo_t)
        } else {
            (max_bound, hi_t)
        };
        let shifted_bound_val = carrier_bound.add(endpoint_value);
        let shifted_bound_t = self.math_literal(shifted_bound_val.clone())?;
        let bound_op_c = self.binary_terms(BinaryOp::Add, carrier_t, c_t)?;
        let c_le_c = self.le_refl(c_t)?;
        let (mono_l, mono_r) = if cur_lower {
            (carrier_t, next_t)
        } else {
            (next_t, carrier_t)
        };
        let raw_bound = self.app_const(
            order.int_add_monotone_both,
            &[mono_l, mono_r, c_t, c_t, next_carrier_ev, c_le_c],
        );
        let eq_shifted = self.rem_eval_add_big(carrier_bound, endpoint_value)?;
        let shifted_ord = self.ord_subst(
            false,
            cur_lower,
            bound_op_c,
            shifted_bound_t,
            next_plus_c,
            eq_shifted,
            raw_bound,
        )?;
        let known_side_ev = if cur_lower {
            let Some(lo_le_lpc) = self.big_le_numeral(min_bound, &shifted_bound_val)? else {
                return Ok(None);
            };
            self.ord_trans(
                false,
                false,
                lo_t,
                shifted_bound_t,
                next_plus_c,
                lo_le_lpc,
                shifted_ord,
            )?
        } else {
            let Some(hpc_le_hi) = self.big_le_numeral(&shifted_bound_val, max_bound)? else {
                return Ok(None);
            };
            let sum_le_hi = self.ord_trans(
                false,
                false,
                next_plus_c,
                shifted_bound_t,
                hi_t,
                shifted_ord,
                hpc_le_hi,
            )?;
            self.app_const(
                order.int_le_lt_trans,
                &[next_plus_c, hi_t, lom_t, sum_le_hi, hi_lt_lom],
            )
        };
        let Some(cv_cutoff_ev) = (if cur_lower {
            self.big_le_numeral(cur_val, max_bound)?
        } else {
            self.big_le_numeral(min_bound, cur_val)?
        }) else {
            return Ok(None);
        };

        let (scrut_left, scrut_right) = if cur_lower {
            (next_plus_c, hi_t)
        } else {
            (lo_t, next_plus_c)
        };
        let scrut = self.app_const2(cmp_ops.int_le_bool, scrut_left, scrut_right);

        // Shift terms once under the branch lambda binder.
        let s_sum = shift(&mut self.arena, next_plus_c, 0, 1);
        let s_lo = shift(&mut self.arena, lo_t, 0, 1);
        let s_hi = shift(&mut self.arena, hi_t, 0, 1);
        let s_mod = shift(&mut self.arena, mod_t, 0, 1);
        let s_lom = shift(&mut self.arena, lom_t, 0, 1);
        let s_hi_lt_lom = shift(&mut self.arena, hi_lt_lom, 0, 1);
        let s_known_side = shift(&mut self.arena, known_side_ev, 0, 1);
        let s_cur = shift(&mut self.arena, cur_t, 0, 1);
        let s_wrap = shift(&mut self.arena, wrap_t, 0, 1);
        let s_cur_eq_wrap = shift(&mut self.arena, cur_eq_wrap, 0, 1);
        let s_cv = shift(&mut self.arena, cur_val_t, 0, 1);
        let s_cur_ev = shift(&mut self.arena, cur_ev, 0, 1);
        let s_cv_cutoff = shift(&mut self.arena, cv_cutoff_ev, 0, 1);
        let v0 = self.var(0);

        // one_branch (in-range): `wrap_range_id` rewrites `cur = next_plus_c`.
        let one_dom = self.id(self.two, scrut, self.two_one);
        let (lo_le_sum, sum_lt_lom) = if cur_lower {
            let sum_le_hi = self.app_const(cmp_laws.int_le_bool_true_to_le, &[s_sum, s_hi, v0]);
            let sum_lt_lom = self.app_const(
                order.int_le_lt_trans,
                &[s_sum, s_hi, s_lom, sum_le_hi, s_hi_lt_lom],
            );
            (s_known_side, sum_lt_lom)
        } else {
            let lo_le_sum = self.app_const(cmp_laws.int_le_bool_true_to_le, &[s_lo, s_sum, v0]);
            (lo_le_sum, s_known_side)
        };
        let wrap_eq_sum = self.app_const(
            wrap_laws.int_wrap_range_id,
            &[s_lo, s_mod, s_sum, lo_le_sum, sum_lt_lom],
        );
        let cur_eq_sum = self.transitivity(int, s_cur, s_wrap, s_sum, s_cur_eq_wrap, wrap_eq_sum);
        let one_body =
            self.ord_subst(strict, !cur_lower, s_cur, s_sum, s_cv, cur_eq_sum, s_cur_ev)?;
        let one_branch = self.lam(one_dom, one_body);

        // zero_branch (wrapped): direct comparison via the carrier cutoff.
        let zero_dom = self.id(self.two, scrut, self.two_zero);
        let (lt_lhs, lt_rhs, strict_ev) = if cur_lower {
            let hi_lt_sum = self.app_const(cmp_laws.int_le_bool_false_to_lt, &[s_sum, s_hi, v0]);
            let cv_lt_sum = self.app_const(
                order.int_le_lt_trans,
                &[s_cv, s_hi, s_sum, s_cv_cutoff, hi_lt_sum],
            );
            (s_cv, s_sum, cv_lt_sum)
        } else {
            let sum_lt_lo = self.app_const(cmp_laws.int_le_bool_false_to_lt, &[s_lo, s_sum, v0]);
            let sum_lt_cv = self.app_const(
                order.int_lt_le_trans,
                &[s_sum, s_lo, s_cv, sum_lt_lo, s_cv_cutoff],
            );
            (s_sum, s_cv, sum_lt_cv)
        };
        let zero_body = if strict {
            strict_ev
        } else {
            self.app_const(order.int_lt_to_le, &[lt_lhs, lt_rhs, strict_ev])
        };
        let zero_branch = self.lam(zero_dom, zero_body);

        let scrut_s1 = shift(&mut self.arena, scrut, 0, 1);
        let goal_s2 = shift(&mut self.arena, goal_ty, 0, 2);
        let eq_scrut_v0 = self.id(self.two, scrut_s1, v0);
        let motive_body = self.pi(eq_scrut_v0, goal_s2);
        let motive = self.lam(self.two, motive_body);
        let split_fn = self.case_two(motive, zero_branch, one_branch, scrut);
        let scrut_refl = self.refl(self.two, scrut);
        Ok(Some(self.app(split_fn, scrut_refl)))
    }

    /// Derive a `BoundRoute::Chain` (or `Truth`-rooted or relative-translation) bound
    /// composed of exact, saturating, wrapping, and bitwise steps directly in the checked
    /// mathematical kernel without rule assumptions.
    pub(in crate::bounded_denotation) fn chain_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((integer_type, parsed)) = self.parse_chain_steps(witness, defs)? else {
            return Ok(None);
        };
        let main_root_bound = if let Proposition::Conjunction(parts) = root_bound
            && !parts.is_empty()
        {
            &parts[0]
        } else {
            root_bound
        };

        // Branch R: Relative translation (`root <= root` => `root < target` or `target < root`).
        if let Proposition::LessOrEqual(rl, rr) = main_root_bound
            && rl == &witness.root
            && rr == &witness.root
            && matches!(goal, Proposition::LessThan(..))
        {
            return self.prove_relative_translation_chain(
                integer_type,
                root_bound,
                root_ev,
                witness,
                &parsed,
                goal,
            );
        }

        // Branch C: Endpoint chain (`LessOrEqual` or `LessThan` against a typed literal).
        let (goal_strict, goal_lower, goal_lit) =
            if let Proposition::LessOrEqual(left_term, right_term) = goal {
                if right_term == &witness.target {
                    (false, true, left_term)
                } else if left_term == &witness.target {
                    (false, false, right_term)
                } else {
                    return Ok(None);
                }
            } else if let Proposition::LessThan(left_term, right_term) = goal {
                if right_term == &witness.target {
                    (true, true, left_term)
                } else if left_term == &witness.target {
                    (true, false, right_term)
                } else {
                    return Ok(None);
                }
            } else {
                return Ok(None);
            };
        let Some((g_ty, g_val)) = goal_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != integer_type
            || parsed.last().map_or(&witness.root, |step| &step.next) != &witness.target
        {
            return Ok(None);
        }

        let is_truth_root = *main_root_bound == Proposition::Truth;
        let reversals = parsed
            .iter()
            .filter(|step| {
                matches!(
                    &step.op,
                    ChainOp::Mul(value) | ChainOp::Div { divisor: value, .. }
                        if value.is_negative()
                )
            })
            .count();
        // Each negative multiplier or divisor flips lower <-> upper bounds, so the
        // starting direction at `witness.root` must differ from `goal_lower` iff
        // the chain contains an odd number of sign-reversing steps.
        let flips_parity = reversals % 2 == 1;
        let parsed_root = if is_truth_root {
            None
        } else {
            let (rb_strict, rl, rr) =
                if let Proposition::LessOrEqual(left_term, right_term) = main_root_bound {
                    (false, left_term, right_term)
                } else if let Proposition::LessThan(left_term, right_term) = main_root_bound {
                    (true, left_term, right_term)
                } else {
                    return Ok(None);
                };
            let (bound_lit, lower) = if rr == &witness.root {
                (rl, true)
            } else if rl == &witness.root {
                (rr, false)
            } else {
                return Ok(None);
            };
            if (lower ^ flips_parity) != goal_lower {
                return Ok(None);
            }
            if rb_strict
                && parsed.iter().any(|step| {
                    !matches!(
                        step.op,
                        ChainOp::Add(_)
                            | ChainOp::Sub(_)
                            | ChainOp::WrappingAdd { .. }
                            | ChainOp::WrappingAddBackward { .. }
                    )
                })
            {
                return Ok(None);
            }
            let Some((b_ty, b_val)) = bound_lit.integer_big() else {
                return Ok(None);
            };
            if b_ty != integer_type {
                return Ok(None);
            }
            Some((b_val, lower, rb_strict))
        };

        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let (_, main_root_ev, extra_evidences) = self.unpack_conjunction_root(root_bound, root_ev);

        let (mut cur_val, mut cur_lower, strict, mut cur_ev) =
            if let Some((b_val, lower, rb_strict)) = parsed_root {
                (b_val, lower, rb_strict, main_root_ev)
            } else {
                let start_lower = goal_lower ^ flips_parity;
                let (ep, ord) = self.carrier_bound(&witness.root, start_lower, &integer_type)?;
                let Some((_, endpoint_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                (endpoint_value, start_lower, false, ord)
            };

        let zero_big = BigInt::zero();
        let one_big = BigInt::from_i64(1);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let mut cur_term = witness.root.clone();
        let mut cur_t = self.fixed_scalar_term(&cur_term)?;

        for step in parsed {
            if is_truth_root
                && matches!(step.op, ChainOp::Div { .. })
                && matches!(cur_term, ScalarTerm::Value { .. })
            {
                let (ep, ord) = self.carrier_bound(&cur_term, cur_lower, &integer_type)?;
                let Some((_, endpoint_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                cur_val = endpoint_value;
                cur_ev = ord;
            }
            let next_t = self.fixed_scalar_term(&step.next)?;
            let cur_val_t = self.math_literal(cur_val.clone())?;
            match step.op {
                ChainOp::Add(ref constant_value) | ChainOp::Sub(ref constant_value) => {
                    let is_sub = matches!(step.op, ChainOp::Sub(_));
                    let c_t = self.math_literal(constant_value.clone())?;
                    let (next_val, next_val_t, cur_op, step_1) = self.apply_additive_chain_order(
                        is_sub,
                        strict,
                        cur_lower,
                        &cur_val,
                        cur_val_t,
                        cur_t,
                        constant_value,
                        c_t,
                        cur_ev,
                    )?;
                    cur_ev = self.ord_subst(
                        strict,
                        !cur_lower,
                        cur_op,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        step_1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::Mul(constant_value) => {
                    let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(constant_value.clone())?;
                    let next_val = cur_val.mul(&constant_value);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Mul, cur_t, c_t)?;
                    if constant_value.is_zero() {
                        let cur_eq_z = self.app_const1(mul_laws.int_mul_zero_right, cur_t);
                        let sym_z = self.symmetry(int, cur_op, zero, cur_eq_z);
                        let z_eq_next =
                            self.transitivity(int, zero, cur_op, next_t, sym_z, step.eq_expr_next);
                        let z_le_z = self.le_refl(zero)?;
                        cur_ev = self
                            .ord_subst(false, !cur_lower, zero, next_t, zero, z_eq_next, z_le_z)?;
                        cur_val = zero_big.clone();
                    } else {
                        let is_neg = constant_value.is_negative();
                        let val_op = self.binary_terms(BinaryOp::Mul, cur_val_t, c_t)?;
                        let (ord_l, ord_r) = if cur_lower {
                            (cur_val_t, cur_t)
                        } else {
                            (cur_t, cur_val_t)
                        };
                        let ord_raw = if !is_neg {
                            let Some(z_le_c) = self.big_le_numeral(&zero_big, &constant_value)?
                            else {
                                return Ok(None);
                            };
                            self.app_const(
                                mul_laws.int_mul_le_mono_right,
                                &[ord_l, ord_r, c_t, z_le_c, cur_ev],
                            )
                        } else {
                            let neg_one_big = BigInt::from_i64(-1);
                            let Some(c_le_n1) =
                                self.big_le_numeral(&constant_value, &neg_one_big)?
                            else {
                                return Ok(None);
                            };
                            self.app_const(
                                mul_laws.int_mul_antitone_neg,
                                &[ord_l, ord_r, c_t, cur_ev, c_le_n1],
                            )
                        };
                        let next_lower = cur_lower ^ is_neg;
                        let val_eq = self.rem_eval_mul_big(&cur_val, &constant_value)?;
                        let step_1 = self.ord_subst(
                            false, next_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            false,
                            !next_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            step.eq_expr_next,
                            step_1,
                        )?;
                        cur_lower = next_lower;
                        cur_val = next_val;
                    }
                }
                ChainOp::Div {
                    divisor: constant_value,
                    policy,
                } => {
                    if strict {
                        return Ok(None);
                    }
                    let Some((q_val, next_lower, raw)) = self.quot_const_bound_evidence(
                        cur_t,
                        &cur_val,
                        cur_lower,
                        cur_ev,
                        &constant_value,
                    )?
                    else {
                        return Ok(None);
                    };
                    let c_t = self.math_literal(constant_value.clone())?;
                    let q_t = self.math_literal(q_val.clone())?;
                    let quot_t = self.int_quot_terms(cur_t, c_t)?;
                    match policy {
                        DivPolicy::Exact => {
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                quot_t,
                                next_t,
                                q_t,
                                step.eq_expr_next,
                                raw,
                            )?;
                            cur_lower = next_lower;
                            cur_val = q_val;
                        }
                        DivPolicy::SignedSat => {
                            let Some((clamped_val, next_ev)) = self.apply_clamp_range_chain_step(
                                integer_type,
                                next_lower,
                                &q_val,
                                q_t,
                                quot_t,
                                raw,
                                next_t,
                                step.eq_expr_next,
                            )?
                            else {
                                return Ok(None);
                            };
                            cur_ev = next_ev;
                            cur_lower = next_lower;
                            cur_val = clamped_val;
                        }
                        DivPolicy::SignedWrap => {
                            let (Some(min_bound), Some(max_bound)) =
                                (integer_type.minimum_big(), integer_type.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let (_, lo_le_cur) =
                                self.carrier_bound(&cur_term, true, &integer_type)?;
                            let (_, cur_le_hi) =
                                self.carrier_bound(&cur_term, false, &integer_type)?;
                            let Some((b1_val, b1_lower, b1_ev)) = self.quot_const_bound_evidence(
                                cur_t,
                                &min_bound,
                                true,
                                lo_le_cur,
                                &constant_value,
                            )?
                            else {
                                return Ok(None);
                            };
                            let Some((b2_val, b2_lower, b2_ev)) = self.quot_const_bound_evidence(
                                cur_t,
                                &max_bound,
                                false,
                                cur_le_hi,
                                &constant_value,
                            )?
                            else {
                                return Ok(None);
                            };
                            let Some(((q_lo_val, q_lo_ev), (q_hi_val, q_hi_ev))) =
                                (match (b1_lower, b2_lower) {
                                    (true, false) => Some(((b1_val, b1_ev), (b2_val, b2_ev))),
                                    (false, true) => Some(((b2_val, b2_ev), (b1_val, b1_ev))),
                                    (true, true) | (false, false) => None,
                                })
                            else {
                                return Ok(None);
                            };
                            let q_lo_t = self.math_literal(q_lo_val.clone())?;
                            let q_hi_t = self.math_literal(q_hi_val.clone())?;
                            let Some((wrap_t, wrap_eq)) = self.wrap_range_identity(
                                integer_type,
                                quot_t,
                                &q_lo_val,
                                q_lo_t,
                                q_lo_ev,
                                &q_hi_val,
                                q_hi_t,
                                q_hi_ev,
                            )?
                            else {
                                return Ok(None);
                            };
                            let reversed_wrap_equality =
                                self.symmetry(int, wrap_t, quot_t, wrap_eq);
                            let full_eq = self.transitivity(
                                int,
                                quot_t,
                                wrap_t,
                                next_t,
                                reversed_wrap_equality,
                                step.eq_expr_next,
                            );
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                quot_t,
                                next_t,
                                q_t,
                                full_eq,
                                raw,
                            )?;
                            cur_lower = next_lower;
                            cur_val = q_val;
                        }
                    }
                }
                ChainOp::Rem(constant_value) => {
                    let (_, _, _, _, div_laws) = self.integer_div_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(constant_value.clone())?;
                    let rem_t = self.int_rem_terms(cur_t, c_t)?;
                    let c_abs = constant_value.abs();
                    let max_mag = c_abs.sub(&one_big);
                    let (next_val, raw) = if cur_lower {
                        if integer_type.sign() == IntegerSign::Signed && cur_val.is_negative() {
                            let target_val = max_mag.negate();
                            let target_t = self.math_literal(target_val.clone())?;
                            let (neg_cap_lt_rem, neg_cap_t) = if !constant_value.is_negative() {
                                let Some(z_lt_c) =
                                    self.big_lt_numeral(&zero_big, &constant_value)?
                                else {
                                    return Ok(None);
                                };
                                let ev = self
                                    .app_const(div_laws.int_rem_gt_neg_pos, &[cur_t, c_t, z_lt_c]);
                                (ev, self.app(neg_fn, c_t))
                            } else {
                                let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                    return Ok(None);
                                };
                                let neg_c = self.app(neg_fn, c_t);
                                let abs_t = self.math_literal(c_abs.clone())?;
                                let nn_eq = self.app_const1(order.int_neg_neg, abs_t);
                                let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                                let z_lt_nc = self
                                    .ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                                let raw_gt = self.app_const(
                                    div_laws.int_rem_gt_neg_pos,
                                    &[cur_t, neg_c, z_lt_nc],
                                );
                                let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                                let rem_eq =
                                    self.app_const2(div_laws.int_rem_neg_divisor, cur_t, c_t);
                                let neg_nc = self.app(neg_fn, neg_c);
                                let step_1 = self.ord_subst(
                                    true, false, rem_nc, rem_t, neg_nc, rem_eq, raw_gt,
                                )?;
                                let nn_c = self.app_const1(order.int_neg_neg, c_t);
                                let ev =
                                    self.ord_subst(true, true, neg_nc, c_t, rem_t, nn_c, step_1)?;
                                (ev, c_t)
                            };
                            let add1_le = self.app_const(
                                order.int_lt_to_add_one_le,
                                &[neg_cap_t, rem_t, neg_cap_lt_rem],
                            );
                            let cap_p1 = self.binary_terms(BinaryOp::Add, neg_cap_t, one)?;
                            let eq_t = self.rem_neg_plus_one_eq(&c_abs, neg_cap_t, target_t)?;
                            let ev = self
                                .ord_subst(false, true, cap_p1, target_t, rem_t, eq_t, add1_le)?;
                            (target_val, ev)
                        } else {
                            let z_le_cur = if cur_val.is_zero() {
                                cur_ev
                            } else {
                                let Some(z_le_v) = self.big_le_numeral(&zero_big, &cur_val)? else {
                                    return Ok(None);
                                };
                                self.ord_trans(
                                    false, false, zero, cur_val_t, cur_t, z_le_v, cur_ev,
                                )?
                            };
                            let ev =
                                self.app_const(div_laws.int_rem_nonneg, &[cur_t, c_t, z_le_cur]);
                            (zero_big.clone(), ev)
                        }
                    } else if integer_type.sign() == IntegerSign::Signed && cur_val <= zero_big {
                        let cur_le_z = if cur_val.is_zero() {
                            cur_ev
                        } else {
                            let Some(v_le_z) = self.big_le_numeral(&cur_val, &zero_big)? else {
                                return Ok(None);
                            };
                            self.ord_trans(false, false, cur_t, cur_val_t, zero, cur_ev, v_le_z)?
                        };
                        let ev = self.app_const(div_laws.int_rem_nonpos, &[cur_t, c_t, cur_le_z]);
                        (zero_big.clone(), ev)
                    } else if integer_type.sign() == IntegerSign::Unsigned && cur_val <= max_mag {
                        let Some(z_le_v) = self.big_le_numeral(&zero_big, &cur_val)? else {
                            return Ok(None);
                        };
                        let ev = self.app_const(
                            div_laws.int_rem_le_upper,
                            &[cur_t, c_t, cur_val_t, cur_ev, z_le_v],
                        );
                        (cur_val.clone(), ev)
                    } else {
                        let abs_t = self.math_literal(c_abs.clone())?;
                        let rem_lt_abs = if !constant_value.is_negative() {
                            let Some(z_lt_c) = self.big_lt_numeral(&zero_big, &constant_value)?
                            else {
                                return Ok(None);
                            };
                            self.app_const(div_laws.int_rem_lt_pos, &[cur_t, c_t, z_lt_c])
                        } else {
                            let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                return Ok(None);
                            };
                            let neg_c = self.app(neg_fn, c_t);
                            let nn_eq = self.app_const1(order.int_neg_neg, abs_t);
                            let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                            let z_lt_nc =
                                self.ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                            let raw_lt =
                                self.app_const(div_laws.int_rem_lt_pos, &[cur_t, neg_c, z_lt_nc]);
                            let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                            let rem_eq = self.app_const2(div_laws.int_rem_neg_divisor, cur_t, c_t);
                            let step_1 =
                                self.ord_subst(true, true, rem_nc, rem_t, neg_c, rem_eq, raw_lt)?;
                            self.ord_subst(true, false, neg_c, abs_t, rem_t, nn_eq, step_1)?
                        };
                        let (_, ev) =
                            self.strict_upper_to_le_pred(int, rem_t, &max_mag, abs_t, rem_lt_abs)?;
                        (max_mag, ev)
                    };
                    let next_val_t = self.math_literal(next_val.clone())?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        rem_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::BitAnd(mask) => {
                    let (_, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let mask_t = self.math_literal(mask.clone())?;
                    let and_t = self.int_and_terms(cur_t, mask_t)?;
                    let Some(z_le_mask) = self.big_le_numeral(&zero_big, &mask)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let ev = self.app_const(
                            bw_laws.int_and_nonneg_any_left,
                            &[cur_t, mask_t, z_le_mask],
                        );
                        (zero_big.clone(), zero, ev)
                    } else {
                        let ev = self.app_const(
                            bw_laws.int_and_le_right_any_left,
                            &[cur_t, mask_t, z_le_mask],
                        );
                        (mask.clone(), mask_t, ev)
                    };
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        and_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::BitOr(lit) => {
                    let (_, _, _, pow2, _, bw_laws) = self.integer_bitwise_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let lit_t = self.math_literal(lit.clone())?;
                    let or_t = self.int_or_terms(cur_t, lit_t)?;
                    let Some(z_le_lit) = self.big_le_numeral(&zero_big, &lit)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let cur_le_or = self
                            .app_const(bw_laws.int_or_ge_left_any_left, &[cur_t, lit_t, z_le_lit]);
                        let val_le_or = self
                            .ord_trans(false, false, cur_val_t, cur_t, or_t, cur_ev, cur_le_or)?;
                        (cur_val.clone(), cur_val_t, val_le_or)
                    } else if cur_val.is_negative() {
                        let Some(v_lt_z) = self.big_lt_numeral(&cur_val, &zero_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_z =
                            self.ord_trans(false, true, cur_t, cur_val_t, zero, cur_ev, v_lt_z)?;
                        let ev = self.app_const(
                            bw_laws.int_or_neg_le_neg_one,
                            &[cur_t, lit_t, cur_lt_z, z_le_lit],
                        );
                        (BigInt::from_i64(-1), self.app(neg_fn, one), ev)
                    } else {
                        let width = cur_val.bit_length().max(lit.bit_length());
                        let pow_big = one_big.shl_bits(width);
                        let max_val = pow_big.sub(&one_big);
                        let pow_t = self.math_literal(pow_big.clone())?;
                        let (k_nat, pow_app, pow_eq) = self.rem_pow2_eq_big(width)?;
                        let pk_t = self.app_const1(pow2.nat_pow2, k_nat);
                        let reversed_power_equality = self.symmetry(int, pk_t, pow_app, pow_eq);
                        let Some(v_lt_pow) = self.big_lt_numeral(&cur_val, &pow_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_pow =
                            self.ord_trans(false, true, cur_t, cur_val_t, pow_t, cur_ev, v_lt_pow)?;
                        let cur_lt_pk = self.ord_subst(
                            true,
                            false,
                            pow_t,
                            pk_t,
                            cur_t,
                            reversed_power_equality,
                            cur_lt_pow,
                        )?;
                        let Some(lit_lt_pow) = self.big_lt_numeral(&lit, &pow_big)? else {
                            return Ok(None);
                        };
                        let lit_lt_pk = self.ord_subst(
                            true,
                            false,
                            pow_t,
                            pk_t,
                            lit_t,
                            reversed_power_equality,
                            lit_lt_pow,
                        )?;
                        let or_lt_pk = self.app_const(
                            bw_laws.int_or_lt_pow2_any_left,
                            &[k_nat, cur_t, lit_t, cur_lt_pk, z_le_lit, lit_lt_pk],
                        );
                        let or_lt_pow =
                            self.ord_subst(true, false, pk_t, pow_t, or_t, pow_eq, or_lt_pk)?;
                        let (max_t, ev) =
                            self.strict_upper_to_le_pred(int, or_t, &max_val, pow_t, or_lt_pow)?;
                        (max_val, max_t, ev)
                    };
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        or_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::SaturatingAdd(ref constant_value)
                | ChainOp::SaturatingSubSigned(ref constant_value) => {
                    if strict {
                        return Ok(None);
                    }
                    let is_sub = matches!(step.op, ChainOp::SaturatingSubSigned(_));
                    let c_t = self.math_literal(constant_value.clone())?;
                    let (raw_val, raw_val_t, cur_op, step_1) = self.apply_additive_chain_order(
                        is_sub,
                        false,
                        cur_lower,
                        &cur_val,
                        cur_val_t,
                        cur_t,
                        constant_value,
                        c_t,
                        cur_ev,
                    )?;
                    let Some((clamped_val, next_ev)) = self.apply_clamp_range_chain_step(
                        integer_type,
                        cur_lower,
                        &raw_val,
                        raw_val_t,
                        cur_op,
                        step_1,
                        next_t,
                        step.eq_expr_next,
                    )?
                    else {
                        return Ok(None);
                    };
                    cur_ev = next_ev;
                    cur_val = clamped_val;
                }
                ChainOp::SaturatingSubUnsigned(constant_value) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(constant_value.clone())?;
                    let (diff_val, diff_t, cur_op, step_1) = self.apply_additive_chain_order(
                        true,
                        false,
                        cur_lower,
                        &cur_val,
                        cur_val_t,
                        cur_t,
                        &constant_value,
                        c_t,
                        cur_ev,
                    )?;
                    let (mono_l, mono_r) = if cur_lower {
                        (diff_t, cur_op)
                    } else {
                        (cur_op, diff_t)
                    };
                    let clamped_ord =
                        self.app_const(clamp_laws.int_clamp_nonneg_mono, &[mono_l, mono_r, step_1]);
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_nonneg_numeral_eq(&diff_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_val_t = self.clamp_nonneg_term(diff_t)?;
                    let clamp_cur_t = self.clamp_nonneg_term(cur_op)?;
                    let step_2 = self.ord_subst(
                        false,
                        cur_lower,
                        clamp_val_t,
                        clamped_t,
                        clamp_cur_t,
                        clamped_eq,
                        clamped_ord,
                    )?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        clamp_cur_t,
                        next_t,
                        clamped_t,
                        step.eq_expr_next,
                        step_2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub,
                    operand,
                } => {
                    let (Some(min_bound), Some(max_bound)) =
                        (integer_type.minimum_big(), integer_type.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let next_val = if is_sub {
                        cur_val.sub(&raw_val)
                    } else {
                        cur_val.add(&raw_val)
                    };
                    let next_val_t = self.math_literal(next_val.clone())?;
                    if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        integer_type,
                        &operand,
                        &raw_val,
                        is_sub,
                        &extra_evidences,
                        Some((cur_lower, strict, &cur_val, cur_ev)),
                    )? {
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        let raw_t = self.math_literal(raw_val.clone())?;
                        let (_, _, cur_op, step_1) = self.apply_additive_chain_order(
                            is_sub, strict, cur_lower, &cur_val, cur_val_t, cur_t, &raw_val, raw_t,
                            cur_ev,
                        )?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, cur_op)?;
                        let reversed_wrap_equality = self.symmetry(int, wrap_t, cur_op, wrap_eq);
                        let exact_eq_next = self.transitivity(
                            int,
                            cur_op,
                            wrap_t,
                            next_t,
                            reversed_wrap_equality,
                            step.eq_expr_next,
                        );
                        cur_ev = self.ord_subst(
                            strict,
                            !cur_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            exact_eq_next,
                            step_1,
                        )?;
                        cur_val = next_val;
                    } else if !strict && !cur_lower && next_val >= max_bound {
                        let (_, next_le_hi) =
                            self.carrier_bound(&step.next, false, &integer_type)?;
                        let hi_t = self.math_literal(max_bound.clone())?;
                        let Some(hi_le_nv) = self.big_le_numeral(&max_bound, &next_val)? else {
                            return Ok(None);
                        };
                        cur_ev = self.ord_trans(
                            false, false, next_t, hi_t, next_val_t, next_le_hi, hi_le_nv,
                        )?;
                        cur_val = next_val;
                    } else if !strict && cur_lower && next_val <= min_bound {
                        let (_, lo_le_next) =
                            self.carrier_bound(&step.next, true, &integer_type)?;
                        let lo_t = self.math_literal(min_bound.clone())?;
                        let Some(nv_le_lo) = self.big_le_numeral(&next_val, &min_bound)? else {
                            return Ok(None);
                        };
                        cur_ev = self.ord_trans(
                            false, false, next_val_t, lo_t, next_t, nv_le_lo, lo_le_next,
                        )?;
                        cur_val = next_val;
                    } else {
                        return Ok(None);
                    }
                }
                ChainOp::WrappingAddBackward {
                    val: endpoint_value,
                    operand,
                } => {
                    let (Some(min_bound), Some(max_bound)) =
                        (integer_type.minimum_big(), integer_type.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let lo_t = self.math_literal(min_bound.clone())?;
                    let hi_t = self.math_literal(max_bound.clone())?;
                    let mod_t = self.math_literal(modulus.clone())?;
                    let c_t = self.math_literal(endpoint_value.clone())?;
                    let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                    let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                    let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                    let ord_sum = if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        integer_type,
                        &operand,
                        &endpoint_value,
                        false,
                        &extra_evidences,
                        None,
                    )? {
                        let cur_eq_sum = self.transitivity(
                            int,
                            cur_t,
                            wrap_t,
                            next_plus_c,
                            cur_eq_wrap,
                            wrap_eq,
                        );
                        self.ord_subst(
                            strict,
                            !cur_lower,
                            cur_t,
                            next_plus_c,
                            cur_val_t,
                            cur_eq_sum,
                            cur_ev,
                        )?
                    } else if (endpoint_value > zero_big && cur_lower && cur_val <= max_bound)
                        || (endpoint_value < zero_big && !cur_lower && cur_val >= min_bound)
                    {
                        let Some(split_ev) = self.prove_wrapping_backward_case_split(
                            integer_type,
                            &operand,
                            &endpoint_value,
                            cur_lower,
                            strict,
                            &cur_val,
                            cur_val_t,
                            cur_t,
                            cur_ev,
                            next_t,
                            c_t,
                            next_plus_c,
                            wrap_t,
                            cur_eq_wrap,
                            &min_bound,
                            &max_bound,
                            &modulus,
                            lo_t,
                            hi_t,
                            mod_t,
                        )?
                        else {
                            return Ok(None);
                        };
                        split_ev
                    } else {
                        return Ok(None);
                    };

                    // Subtract `c_t` from both sides and cancel `(next_t + c_t) - c_t = next_t`.
                    let (next_val, next_val_t, sum_sub_c, step_1) = self
                        .apply_additive_chain_order(
                            true,
                            strict,
                            cur_lower,
                            &cur_val,
                            cur_val_t,
                            next_plus_c,
                            &endpoint_value,
                            c_t,
                            ord_sum,
                        )?;
                    let cancel_eq = self.app_const2(bw_laws.int_sub_add_cancel_right, next_t, c_t);
                    cur_ev = self.ord_subst(
                        strict, !cur_lower, sum_sub_c, next_t, next_val_t, cancel_eq, step_1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::ShiftLeft(count) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, mul_laws, _) = self.ensure_integer_pow2_laws()?;
                    let (count_t, _, pow_eq) = self.pow2_binary_literal_eq(u64::from(count))?;
                    let d_val = BigInt::from_u64(1).shl_bits(count as usize);
                    let d_t = self.math_literal(d_val.clone())?;
                    let pow_t = self.pow2_term(count_t)?;
                    let Some(z_le_d) = self.big_le_numeral(&zero_big, &d_val)? else {
                        return Ok(None);
                    };
                    let next_val = cur_val.shl_bits(count as usize);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_mul_d = self.binary_terms(BinaryOp::Mul, cur_t, d_t)?;
                    let val_mul_d = self.binary_terms(BinaryOp::Mul, cur_val_t, d_t)?;
                    let cur_mul_pow = self.binary_terms(BinaryOp::Mul, cur_t, pow_t)?;
                    let (ord_l, ord_r) = if cur_lower {
                        (cur_val_t, cur_t)
                    } else {
                        (cur_t, cur_val_t)
                    };
                    let ord_raw = self.app_const(
                        mul_laws.int_mul_le_mono_right,
                        &[ord_l, ord_r, d_t, z_le_d, cur_ev],
                    );
                    let val_eq = self.rem_eval_mul_big(&cur_val, &d_val)?;
                    let step_1 = self.ord_subst(
                        false, cur_lower, val_mul_d, next_val_t, cur_mul_d, val_eq, ord_raw,
                    )?;
                    let sym_pow = self.symmetry(int, pow_t, d_t, pow_eq);
                    let eq_d_pow = self.cong_binary_decl_side(
                        int,
                        core.int_mul,
                        true,
                        cur_t,
                        d_t,
                        pow_t,
                        sym_pow,
                    );
                    let full_eq = self.transitivity(
                        int,
                        cur_mul_d,
                        cur_mul_pow,
                        next_t,
                        eq_d_pow,
                        step.eq_expr_next,
                    );
                    cur_ev = self.ord_subst(
                        false, !cur_lower, cur_mul_d, next_t, next_val_t, full_eq, step_1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::ShiftRight(count) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, _, floor_div) = self.integer_floor_div_laws()?;
                    let (_, div_ops) = self.integer_div_ops()?;
                    let (count_t, _, pow_eq) = self.pow2_binary_literal_eq(u64::from(count))?;
                    let d_val = BigInt::from_u64(1).shl_bits(count as usize);
                    let d_t = self.math_literal(d_val.clone())?;
                    let pow_t = self.pow2_term(count_t)?;
                    let Some(z_lt_d) = self.big_lt_numeral(&zero_big, &d_val)? else {
                        return Ok(None);
                    };
                    let k_val = cur_val.shr_bits(count as usize);
                    let k_t = self.math_literal(k_val.clone())?;
                    let fd_d = self.floor_div_term(cur_t, d_t)?;
                    let fd_pow = self.floor_div_term(cur_t, pow_t)?;
                    let fd_ord = if cur_lower {
                        let prod_val = k_val.mul(&d_val);
                        let prod_t = self.math_literal(prod_val.clone())?;
                        let kd_t = self.binary_terms(BinaryOp::Mul, k_t, d_t)?;
                        let mul_eq = self.rem_eval_mul_big(&k_val, &d_val)?;
                        let reversed_product_equality = self.symmetry(int, kd_t, prod_t, mul_eq);
                        let Some(prod_le_v) = self.big_le_numeral(&prod_val, &cur_val)? else {
                            return Ok(None);
                        };
                        let kd_le_v = self.ord_subst(
                            false,
                            true,
                            prod_t,
                            kd_t,
                            cur_val_t,
                            reversed_product_equality,
                            prod_le_v,
                        )?;
                        let kd_le_cur =
                            self.ord_trans(false, false, kd_t, cur_val_t, cur_t, kd_le_v, cur_ev)?;
                        self.app_const(
                            floor_div.int_floor_div_lower,
                            &[cur_t, d_t, k_t, z_lt_d, kd_le_cur],
                        )
                    } else {
                        let k1_val = k_val.add(&one_big);
                        let k1_t = self.math_literal(k1_val.clone())?;
                        let k_add_1 = self.binary_terms(BinaryOp::Add, k_t, one)?;
                        let prod_val = k1_val.mul(&d_val);
                        let prod_t = self.math_literal(prod_val.clone())?;
                        let k1d_t = self.binary_terms(BinaryOp::Mul, k1_t, d_t)?;
                        let kadd1_d_t = self.binary_terms(BinaryOp::Mul, k_add_1, d_t)?;
                        let Some(v_lt_prod) = self.big_lt_numeral(&cur_val, &prod_val)? else {
                            return Ok(None);
                        };
                        let cur_lt_prod = self
                            .ord_trans(false, true, cur_t, cur_val_t, prod_t, cur_ev, v_lt_prod)?;
                        let mul_eq = self.rem_eval_mul_big(&k1_val, &d_val)?;
                        let reversed_product_equality = self.symmetry(int, k1d_t, prod_t, mul_eq);
                        let cur_lt_k1d = self.ord_subst(
                            true,
                            false,
                            prod_t,
                            k1d_t,
                            cur_t,
                            reversed_product_equality,
                            cur_lt_prod,
                        )?;
                        let add1_eq = self.rem_eval_add_big(&k_val, &one_big)?;
                        let sym_add1 = self.symmetry(int, k_add_1, k1_t, add1_eq);
                        let eq_k1d = self.cong_binary_decl_side(
                            int,
                            core.int_mul,
                            false,
                            d_t,
                            k1_t,
                            k_add_1,
                            sym_add1,
                        );
                        let cur_lt_kadd1_d = self
                            .ord_subst(true, false, k1d_t, kadd1_d_t, cur_t, eq_k1d, cur_lt_k1d)?;
                        self.app_const(
                            floor_div.int_floor_div_upper,
                            &[cur_t, d_t, k_t, z_lt_d, cur_lt_kadd1_d],
                        )
                    };
                    let sym_pow = self.symmetry(int, pow_t, d_t, pow_eq);
                    let eq_d_pow = self.cong_binary_decl_side(
                        int,
                        div_ops.int_floor_div,
                        true,
                        cur_t,
                        d_t,
                        pow_t,
                        sym_pow,
                    );
                    let full_eq =
                        self.transitivity(int, fd_d, fd_pow, next_t, eq_d_pow, step.eq_expr_next);
                    cur_ev =
                        self.ord_subst(false, !cur_lower, fd_d, next_t, k_t, full_eq, fd_ord)?;
                    cur_val = k_val;
                }
            }
            cur_term = step.next;
            cur_t = next_t;
        }

        if cur_term != witness.target || cur_lower != goal_lower {
            return Ok(None);
        }
        if cur_val == g_val && strict == goal_strict {
            return Ok(Some(cur_ev));
        }
        let need_strict_bridge = !strict && goal_strict;
        let valid_weakening = if goal_lower {
            if need_strict_bridge {
                g_val < cur_val
            } else {
                g_val <= cur_val
            }
        } else if need_strict_bridge {
            cur_val < g_val
        } else {
            cur_val <= g_val
        };
        if !valid_weakening {
            return Ok(None);
        }
        let target_t = cur_t;
        let cur_val_t = self.math_literal(cur_val.clone())?;
        let g_t = self.fixed_scalar_term(goal_lit)?;
        let (base_strict, base_ev) = if strict && !goal_strict {
            let le_ev = if goal_lower {
                self.le_of_lt(cur_val_t, target_t, cur_ev)?
            } else {
                self.le_of_lt(target_t, cur_val_t, cur_ev)?
            };
            if cur_val == g_val {
                return Ok(Some(le_ev));
            }
            (false, le_ev)
        } else {
            (strict, cur_ev)
        };
        let (low_val, high_val) = if goal_lower {
            (&g_val, &cur_val)
        } else {
            (&cur_val, &g_val)
        };
        let Some(bridge) = (if need_strict_bridge {
            self.big_lt_numeral(low_val, high_val)?
        } else {
            self.big_le_numeral(low_val, high_val)?
        }) else {
            return Ok(None);
        };
        if goal_lower {
            Ok(Some(self.ord_trans(
                need_strict_bridge,
                base_strict,
                g_t,
                cur_val_t,
                target_t,
                bridge,
                base_ev,
            )?))
        } else {
            Ok(Some(self.ord_trans(
                base_strict,
                need_strict_bridge,
                target_t,
                cur_val_t,
                g_t,
                base_ev,
                bridge,
            )?))
        }
    }
}
