use super::*;

// ============================================================================
// Parameterized arithmetic bounds, casts, order translation & forbidden roots
// ============================================================================

pub(super) struct BinaryBoundSpec {
    pub(super) op: BinaryOp,
    pub(super) target: TermMatcher,
    pub(super) is_target_math: fn(&IntegerMathTerm) -> bool,
    pub(super) right_antitone: bool,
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
fn big_trailing_ones(n: &BigInt) -> usize {
    let mut count = 0usize;
    for &word in n.magnitude_words() {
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
fn big_naf_weight(n: &BigInt) -> usize {
    let words = n.magnitude_words();
    if words.is_empty() {
        return 0;
    }
    let total_bits = n.bit_length();
    let bit_at = |i: usize| -> u8 {
        let w = i / 64;
        if w >= words.len() {
            0
        } else {
            ((words[w] >> (i % 64)) & 1) as u8
        }
    };
    let mut weight = 0usize;
    let mut carry = 0u8;
    let mut i = 0usize;
    while i < total_bits || carry != 0 {
        let b0 = bit_at(i) + carry;
        if b0 == 0 || b0 == 2 {
            carry = b0 >> 1;
        } else {
            weight += 1;
            carry = bit_at(i + 1);
        }
        i += 1;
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
            let t = self.fixed_scalar_term(op)?;
            return Ok(Some((op.clone(), self.le_refl(t)?)));
        }
        match prop {
            Proposition::Truth if op.scalar_type() == ScalarType::Integer(*ity) => {
                self.carrier_bound(op, lower, ity).map(Some)
            }
            Proposition::Equal(a, b) => {
                let lit = if a == op {
                    b
                } else if b == op {
                    a
                } else {
                    return Ok(None);
                };
                if !matches!(lit.integer_big(), Some((t, _)) if t == *ity) {
                    return Ok(None);
                }
                let (ot, lt) = (self.fixed_scalar_term(op)?, self.fixed_scalar_term(lit)?);
                let (wf, wt) = if lower { (lt, ot) } else { (ot, lt) };
                let Some(eq) = self.directed_prop_eq(prop, ev, wf, wt)? else {
                    return Ok(None);
                };
                self.le_of_eq(wf, wt, eq).map(|o| Some((lit.clone(), o)))
            }
            Proposition::LessOrEqual(a, b) if a != b => {
                let bd = if b == op && lower {
                    a
                } else if a == op && !lower {
                    b
                } else {
                    return Ok(None);
                };
                if !matches!(bd.integer_big(), Some((t, _)) if t == *ity) {
                    return Ok(None);
                }
                Ok(Some((bd.clone(), ev)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn binary_bound_chain(
        &mut self,
        spec: &BinaryBoundSpec,
        l: (&ScalarTerm, &Proposition, TermHandle),
        r: (&ScalarTerm, &Proposition, TermHandle),
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<BinaryBoundChain>, BoundedDenotationError> {
        let r_lower = if spec.right_antitone { !lower } else { lower };
        let (Some((left_ep, left_ord)), Some((right_ep, right_ord))) = (
            self.bound_endpoint(l.0, l.1, l.2, lower, ity)?,
            self.bound_endpoint(r.0, r.1, r.2, r_lower, ity)?,
        ) else {
            return Ok(None);
        };
        let (left_ep_t, right_ep_t, left_t, right_t) = (
            self.fixed_scalar_term(&left_ep)?,
            self.fixed_scalar_term(&right_ep)?,
            self.fixed_scalar_term(l.0)?,
            self.fixed_scalar_term(r.0)?,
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
        c: &BinaryBoundChain,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let args = if lower {
            [
                c.left_ep_t,
                c.left_t,
                c.right_ep_t,
                c.right_t,
                c.left_ord,
                c.right_ord,
            ]
        } else {
            [
                c.left_t,
                c.left_ep_t,
                c.right_t,
                c.right_ep_t,
                c.left_ord,
                c.right_ord,
            ]
        };
        self.law(spec.monotone_law, &args)
    }

    pub(super) fn direct_binary_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        prem: &Proposition,
        ev: TermHandle,
        w: &IntegerAffineWitness,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(bs) = prem else {
            return Ok(None);
        };
        let [lb, rb] = bs.as_slice() else {
            return Ok(None);
        };
        let Some((ty, l, r)) = (spec.target)(&w.target) else {
            return Ok(None);
        };
        if !ty.is_computational()
            || w.root != *l
            || !w.definition_axioms.is_empty()
            || !w.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let Some((lower, bd, res)) = math_less_or_equal_sides(concl, spec.is_target_math) else {
            return Ok(None);
        };
        let Some(bv) = eval_closed_math(bd)? else {
            return Ok(None);
        };
        let (le, re) = (self.fst(ev), self.snd(ev));
        let Some(c) = self.binary_bound_chain(spec, (l, lb, le), (r, rb, re), lower, ty)? else {
            return Ok(None);
        };
        let rt = self.math_term(res)?;
        if !self.arena.structurally_equal(rt, c.operand_op) {
            return Ok(None);
        }
        let ord = self.binary_bound_order(spec, lower, &c)?;
        let (Some((_, lv)), Some((_, rv))) = (c.left_ep.integer_big(), c.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let bt = self.math_term(bd)?;
        let Some(eq) =
            self.numeral_binary_equation_big(spec.op, lv, rv, bv, c.left_ep_t, c.right_ep_t, bt)?
        else {
            return Ok(None);
        };
        self.ord_subst(false, lower, c.bound_op, bt, c.operand_op, eq, ord)
            .map(Some)
    }

    /// Prove `Id Int (int_clamp_nonneg x_t) clamped_t` for an arbitrary `BigInt` numeral
    /// without unfolding unary `Nat` recursion.
    pub(super) fn clamp_nonneg_numeral_eq(
        &mut self,
        x: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let x_t = self.math_literal(x.clone())?;
        let zero = BigInt::zero();
        if !x.is_negative() {
            let Some(h) = self.big_le_numeral(&zero, x)? else {
                return Ok(None);
            };
            let head = self.constant(clamp.int_clamp_nonneg_of_nonneg);
            let eq = self.arena.apply_arguments(head, &[x_t, h]);
            Ok(Some((x.clone(), x_t, eq)))
        } else {
            let z_t = self.math_literal(zero.clone())?;
            let Some(h) = self.big_le_numeral(x, &zero)? else {
                return Ok(None);
            };
            let head = self.constant(clamp.int_clamp_nonneg_of_le_zero);
            let eq = self.arena.apply_arguments(head, &[x_t, h]);
            Ok(Some((zero, z_t, eq)))
        }
    }

    /// Prove `Id Int (int_clamp_range lo_t hi_t x_t) clamped_t` for arbitrary `BigInt` numerals.
    pub(super) fn clamp_range_numeral_eq(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
        x: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (core, _, clamp) = self.integer_clamp_laws()?;
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);
        let clamp_fn = self.constant(clamp.int_clamp_nonneg);
        let lo_t = self.math_literal(lo.clone())?;
        let hi_t = self.math_literal(hi.clone())?;
        let x_t = self.math_literal(x.clone())?;
        if x >= lo && x <= hi {
            let Some(lo_le_x) = self.big_le_numeral(lo, x)? else {
                return Ok(None);
            };
            let Some(x_le_hi) = self.big_le_numeral(x, hi)? else {
                return Ok(None);
            };
            let id_fn = self.constant(clamp.int_clamp_range_id);
            let eq = self
                .arena
                .apply_arguments(id_fn, &[lo_t, hi_t, x_t, lo_le_x, x_le_hi]);
            return Ok(Some((x.clone(), x_t, eq)));
        }

        // Step 1: x - lo == d1
        let d1 = x.sub(lo);
        let d1_t = self.math_literal(d1.clone())?;
        let x_sub_lo = self.binary_terms(BinaryOp::Sub, x_t, lo_t)?;
        let eq1 = self.rem_eval_sub_big(x, lo)?;

        // Step 2: int_clamp_nonneg (x - lo) == m1
        let Some((m1, m1_t, eq2_raw)) = self.clamp_nonneg_numeral_eq(&d1)? else {
            return Ok(None);
        };
        let cx_lo = self.app(clamp_fn, x_sub_lo);
        let cd1 = self.app(clamp_fn, d1_t);
        let eq2_congr = self.source_congruence(clamp_fn, x_sub_lo, d1_t, eq1)?;
        let eq2 = self.transitivity(int, cx_lo, cd1, m1_t, eq2_congr, eq2_raw);

        // Step 3: lo + int_clamp_nonneg (x - lo) == a1
        let a1 = lo.add(&m1);
        let a1_t = self.math_literal(a1.clone())?;
        let add_lo_fn = self.app(add_fn, lo_t);
        let ax = self.app(add_lo_fn, cx_lo);
        let am1 = self.app(add_lo_fn, m1_t);
        let eq3_congr = self.source_congruence(add_lo_fn, cx_lo, m1_t, eq2)?;
        let eq3_raw = self.rem_eval_add_big(lo, &m1)?;
        let eq3 = self.transitivity(int, ax, am1, a1_t, eq3_congr, eq3_raw);

        // Step 4: hi - (lo + int_clamp_nonneg (x - lo)) == d2
        let d2 = hi.sub(&a1);
        let d2_t = self.math_literal(d2.clone())?;
        let sub_hi_fn = self.app(sub_fn, hi_t);
        let hx = self.app(sub_hi_fn, ax);
        let ha1 = self.app(sub_hi_fn, a1_t);
        let eq4_congr = self.source_congruence(sub_hi_fn, ax, a1_t, eq3)?;
        let eq4_raw = self.rem_eval_sub_big(hi, &a1)?;
        let eq4 = self.transitivity(int, hx, ha1, d2_t, eq4_congr, eq4_raw);

        // Step 5: int_clamp_nonneg (hi - ...) == m2
        let Some((m2, m2_t, eq5_raw)) = self.clamp_nonneg_numeral_eq(&d2)? else {
            return Ok(None);
        };
        let chx = self.app(clamp_fn, hx);
        let cd2 = self.app(clamp_fn, d2_t);
        let eq5_congr = self.source_congruence(clamp_fn, hx, d2_t, eq4)?;
        let eq5 = self.transitivity(int, chx, cd2, m2_t, eq5_congr, eq5_raw);

        // Step 6: hi - int_clamp_nonneg (...) == res, bridged from int_clamp_range lo hi x
        // via int_clamp_range_def_eq so conversion never unfolds closed numerals.
        let res = hi.sub(&m2);
        let res_t = self.math_literal(res.clone())?;
        let rhs_full = self.app(sub_hi_fn, chx);
        let hm2 = self.app(sub_hi_fn, m2_t);
        let eq6_congr = self.source_congruence(sub_hi_fn, chx, m2_t, eq5)?;
        let eq6_raw = self.rem_eval_sub_big(hi, &m2)?;
        let eq6 = self.transitivity(int, rhs_full, hm2, res_t, eq6_congr, eq6_raw);
        let clamped_x = self.clamp_range_term(lo_t, hi_t, x_t)?;
        let def_eq_head = self.constant(clamp.int_clamp_range_def_eq);
        let def_eq = self.arena.apply_arguments(def_eq_head, &[lo_t, hi_t, x_t]);
        let full_eq = self.transitivity(int, clamped_x, rhs_full, res_t, def_eq, eq6);
        Ok(Some((res, res_t, full_eq)))
    }

    /// Derive `L <= sat_op(a, b)` or `sat_op(a, b) <= U` for `BoundRoute::DirectAdd` /
    /// `BoundRoute::DirectSubtract` on `SaturatingIntegerAdd` and `SaturatingIntegerSubtract`.
    pub(super) fn direct_saturating_binary_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        w: &IntegerAffineWitness,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(bs) = prem else {
            return Ok(None);
        };
        let [lb, rb] = bs.as_slice() else {
            return Ok(None);
        };
        let (spec, ty, l, r, is_unsigned_sub) = match &w.target {
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } => (
                &BINARY_BOUND_SPECS[0],
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                false,
            ),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => (
                &BINARY_BOUND_SPECS[1],
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                scalar_type.sign() == IntegerSign::Unsigned,
            ),
            _ => return Ok(None),
        };
        if !ty.is_computational()
            || ty.bits().is_none()
            || w.root != *l
            || !w.definition_axioms.is_empty()
            || !w.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let (lower, g_val, g_t) = match concl {
            Proposition::LessOrEqual(lhs, rhs) if rhs == &w.target => {
                let Some((actual, val)) = lhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (true, val, self.fixed_scalar_term(lhs)?)
            }
            Proposition::LessOrEqual(lhs, rhs) if lhs == &w.target => {
                let Some((actual, val)) = rhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (false, val, self.fixed_scalar_term(rhs)?)
            }
            _ => return Ok(None),
        };
        let (le, re) = (self.fst(ev), self.snd(ev));
        let Some(c) = self.binary_bound_chain(spec, (l, lb, le), (r, rb, re), lower, &ty)? else {
            return Ok(None);
        };
        let ord = self.binary_bound_order(spec, lower, &c)?;
        let (Some((_, lv)), Some((_, rv))) = (c.left_ep.integer_big(), c.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let (raw_val, eq_raw) = match spec.op {
            BinaryOp::Add => (lv.add(&rv), self.rem_eval_add_big(&lv, &rv)?),
            BinaryOp::Sub => (lv.sub(&rv), self.rem_eval_sub_big(&lv, &rv)?),
            _ => return Ok(None),
        };
        let raw_t = self.math_literal(raw_val.clone())?;
        let ord_raw = self.ord_subst(false, lower, c.bound_op, raw_t, c.operand_op, eq_raw, ord)?;
        let (_, _, clamp) = self.integer_clamp_laws()?;
        if is_unsigned_sub {
            let mono = self.constant(clamp.int_clamp_nonneg_mono);
            let clamped_raw = self.clamp_nonneg_term(raw_t)?;
            let clamped_op = self.clamp_nonneg_term(c.operand_op)?;
            let mono_ev = if lower {
                self.arena
                    .apply_arguments(mono, &[raw_t, c.operand_op, ord_raw])
            } else {
                self.arena
                    .apply_arguments(mono, &[c.operand_op, raw_t, ord_raw])
            };
            let Some((clamped_val, clamped_t, eq_clamp)) =
                self.clamp_nonneg_numeral_eq(&raw_val)?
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
                clamped_op,
                eq_clamp,
                mono_ev,
            )
            .map(Some)
        } else {
            let (Some(lo), Some(hi)) = (ty.minimum_big(), ty.maximum_big()) else {
                return Ok(None);
            };
            let lo_t = self.math_literal(lo.clone())?;
            let hi_t = self.math_literal(hi.clone())?;
            let mono = self.constant(clamp.int_clamp_range_mono);
            let clamped_raw = self.clamp_range_term(lo_t, hi_t, raw_t)?;
            let clamped_op = self.clamp_range_term(lo_t, hi_t, c.operand_op)?;
            let mono_ev = if lower {
                self.arena
                    .apply_arguments(mono, &[lo_t, hi_t, raw_t, c.operand_op, ord_raw])
            } else {
                self.arena
                    .apply_arguments(mono, &[lo_t, hi_t, c.operand_op, raw_t, ord_raw])
            };
            let Some((clamped_val, clamped_t, eq_clamp)) =
                self.clamp_range_numeral_eq(&lo, &hi, &raw_val)?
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
                clamped_op,
                eq_clamp,
                mono_ev,
            )
            .map(Some)
        }
    }

    /// Prove `Id Int (int_wrap_range lo modulus raw) raw` when `min_le_raw : min_t <= raw`
    /// and `raw_le_max : raw <= max_t` keep `raw` strictly within `[lo, lo + modulus)`.
    #[allow(clippy::too_many_arguments)]
    fn wrap_range_identity(
        &mut self,
        ty: IntegerType,
        raw: TermHandle,
        min_val: &BigInt,
        min_t: TermHandle,
        min_le_raw: TermHandle,
        max_val: &BigInt,
        max_t: TermHandle,
        raw_le_max: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (Some(lo), Some(hi)) = (ty.minimum_big(), ty.maximum_big()) else {
            return Ok(None);
        };
        if min_val < &lo || max_val > &hi {
            return Ok(None);
        }
        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
        let hi_plus_1 = lo.add(&modulus);
        let lo_t = self.math_literal(lo.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let hi1_t = self.math_literal(hi_plus_1.clone())?;
        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let (core, order, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);

        let Some(lo_le_min) = self.big_le_numeral(&lo, min_val)? else {
            return Ok(None);
        };
        let lo_le_raw = self.ord_trans(false, false, lo_t, min_t, raw, lo_le_min, min_le_raw)?;

        let Some(max_lt_hi1) = self.big_lt_numeral(max_val, &hi_plus_1)? else {
            return Ok(None);
        };
        let lom_eq = self.rem_eval_add_big(&lo, &modulus)?;
        let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
        let max_lt_lom = self.ord_subst(true, false, hi1_t, lom_t, max_t, sym_lom, max_lt_hi1)?;
        let le_lt_trans = self.constant(order.int_le_lt_trans);
        let raw_lt_lom = self
            .arena
            .apply_arguments(le_lt_trans, &[raw, max_t, lom_t, raw_le_max, max_lt_lom]);

        let wrapped = self.wrap_range_term(lo_t, mod_t, raw)?;
        let id_head = self.constant(wrap_laws.int_wrap_range_id);
        let wrap_eq = self
            .arena
            .apply_arguments(id_head, &[lo_t, mod_t, raw, lo_le_raw, raw_lt_lom]);
        Ok(Some((wrapped, wrap_eq)))
    }

    /// Prove `Id Int (int_wrap_range lo modulus x) wrapped` for arbitrary `BigInt` numerals.
    pub(super) fn wrap_range_numeral_eq(
        &mut self,
        lo: &BigInt,
        modulus: &BigInt,
        x: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if modulus <= &BigInt::zero() {
            return Ok(None);
        }
        let lo_t = self.math_literal(lo.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let x_t = self.math_literal(x.clone())?;
        let hi_plus_1 = lo.add(modulus);
        if x >= lo && x < &hi_plus_1 {
            let (core, _, wrap_laws) = self.integer_wrap_laws()?;
            let int = self.constant(core.int);
            let Some(lo_le_x) = self.big_le_numeral(lo, x)? else {
                return Ok(None);
            };
            let Some(x_lt_hi1) = self.big_lt_numeral(x, &hi_plus_1)? else {
                return Ok(None);
            };
            let hi1_t = self.math_literal(hi_plus_1)?;
            let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
            let lom_eq = self.rem_eval_add_big(lo, modulus)?;
            let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
            let x_lt_lom = self.ord_subst(true, false, hi1_t, lom_t, x_t, sym_lom, x_lt_hi1)?;
            let id_head = self.constant(wrap_laws.int_wrap_range_id);
            let eq = self
                .arena
                .apply_arguments(id_head, &[lo_t, mod_t, x_t, lo_le_x, x_lt_lom]);
            return Ok(Some((x.clone(), x_t, eq)));
        }
        let diff = x.sub(lo);
        if !closed_predicates::PredicateBudget::admits_literal_bits(diff.bit_length()) {
            return Ok(None);
        }
        let diff_t = self.math_literal(diff.clone())?;
        let sub_eq = self.rem_eval_sub_big(x, lo)?;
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
        let sub_t = self.binary_terms(BinaryOp::Sub, x_t, lo_t)?;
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
            let pos = self.position()?;
            self.declarations
                .push(Declaration::definition(0, pi_outer, outer));
            let head = self.constant(pos);
            self.arena.apply_arguments(head, &[lo_t, mod_t, x_t])
        };
        // Transport `int_sub x lo = diff` into `int_rem (_) mod_t` and compose with `rem_eq`.
        let step_rem_sub = {
            let shifted_lhs = shift(&mut self.arena, rem_sub_t, 0, 2);
            let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
            let v1 = self.var(1);
            let rhs = self.arena.apply_binary(rem_fn, v1, shifted_mod);
            let body = self.id(int, shifted_lhs, rhs);
            let base = self.refl(int, rem_sub_t);
            self.id_elim(int, sub_t, diff_t, sub_eq, base, body)
        };
        let full_rem_eq =
            self.transitivity(int, rem_sub_t, rem_diff_t, rem_t, step_rem_sub, rem_eq);
        // Transport `int_rem (int_sub x lo) mod_t = rem_t` into `int_add lo (int_euc_mod_adjust (_) mod_t)`.
        let wrap_t = self.wrap_range_term(lo_t, mod_t, x_t)?;
        let adj_rem_t = self.arena.apply_binary(adj_fn, rem_t, mod_t);
        let add_adj_t = self.arena.apply_binary(add_fn, lo_t, adj_rem_t);
        let step_wrap = {
            let shifted_wrap = shift(&mut self.arena, wrap_t, 0, 2);
            let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
            let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
            let v1 = self.var(1);
            let adj_v1 = self.arena.apply_binary(adj_fn, v1, shifted_mod);
            let rhs = self.arena.apply_binary(add_fn, shifted_lo, adj_v1);
            let body = self.id(int, shifted_wrap, rhs);
            self.id_elim(int, rem_sub_t, rem_t, full_rem_eq, wrap_def_eq, body)
        };
        let (r, r_t, adj_eq) = if !rem_trunc.is_negative() {
            let Some(zero_le_rem) = self.big_le_numeral(&BigInt::zero(), &rem_trunc)? else {
                return Ok(None);
            };
            let head = self.constant(wrap_laws.int_euc_mod_adjust_of_nonneg);
            let eq = self
                .arena
                .apply_arguments(head, &[rem_t, mod_t, zero_le_rem]);
            (rem_trunc, rem_t, eq)
        } else {
            // `int_euc_mod_adjust (NegSucc k) mv = int_add (NegSucc k) mv` via
            // bound `(k, mv)` so WHNF never unfolds `int_add`.
            let r = rem_trunc.add(modulus);
            if !closed_predicates::PredicateBudget::admits_literal_bits(r.bit_length()) {
                return Ok(None);
            }
            let r_t = self.math_literal(r.clone())?;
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
                let add_zero_left = self.constant(order.int_add_zero_left);
                let le_lt_trans = self.constant(order.int_le_lt_trans);
                let lt_irrefl = self.constant(order.int_lt_irrefl);
                // Under `(r, mv)`:
                // motive : λx. int_lt x 0 -> Id Int (int_euc_mod_adjust x mv) (int_add x mv)
                let motive = {
                    let x = self.var(0);
                    let mv = self.var(1);
                    let lt_x_0 = self.arena.apply_binary(lt_fn, x, zero);
                    let adj_x = self.arena.apply_binary(adj_fn, x, mv);
                    let add_x = self.arena.apply_binary(add_fn, x, mv);
                    let eq_x = self.id(int, adj_x, add_x);
                    let eq_x_shifted = shift(&mut self.arena, eq_x, 0, 1);
                    let arr = self.pi(lt_x_0, eq_x_shifted);
                    self.lam(int, arr)
                };
                // nonneg : λk. λh : int_lt (NonNeg k) 0. empty_elim target (int_lt_irrefl 0 (int_le_lt_trans 0 (NonNeg k) 0 (k, int_add_zero_left (NonNeg k)) h))
                let nonneg_branch = {
                    let k = self.var(1);
                    let h = self.var(0);
                    let mv = self.var(2);
                    let nk = self.app(nonneg, k);
                    let z_plus_nk_eq = self.app(add_zero_left, nk);
                    let z_le_nk = self.pair(k, z_plus_nk_eq);
                    let z_lt_z = self
                        .arena
                        .apply_arguments(le_lt_trans, &[zero, nk, zero, z_le_nk, h]);
                    let absurd = self.arena.apply_binary(lt_irrefl, zero, z_lt_z);
                    let adj_nk = self.arena.apply_binary(adj_fn, nk, mv);
                    let add_nk = self.arena.apply_binary(add_fn, nk, mv);
                    let target = self.id(int, adj_nk, add_nk);
                    let body = self.empty_elim(target, absurd);
                    let k0 = self.var(0);
                    let nk0 = self.app(nonneg, k0);
                    let h_ty = self.arena.apply_binary(lt_fn, nk0, zero);
                    let lam_h = self.lam(h_ty, body);
                    self.lam(nat, lam_h)
                };
                // negsucc : λk. λ_h : int_lt (NegSucc k) 0. Refl (int_add (NegSucc k) mv)
                let negsucc_branch = {
                    let k = self.var(1);
                    let mv = self.var(2);
                    let nk = self.app(negsucc, k);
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
                // Type: Π(r mv : Int). int_lt r 0 -> Id Int (int_euc_mod_adjust r mv) (int_add r mv)
                let ty = {
                    let r_v = self.var(1);
                    let mv_v = self.var(0);
                    let lt_r_0 = self.arena.apply_binary(lt_fn, r_v, zero);
                    let adj_r = self.arena.apply_binary(adj_fn, r_v, mv_v);
                    let add_r = self.arena.apply_binary(add_fn, r_v, mv_v);
                    let eq_r = self.id(int, adj_r, add_r);
                    let eq_r_shifted = shift(&mut self.arena, eq_r, 0, 1);
                    let arr = self.pi(lt_r_0, eq_r_shifted);
                    let pi_mv = self.pi(int, arr);
                    self.pi(int, pi_mv)
                };
                let pos = self.position()?;
                self.declarations
                    .push(Declaration::definition(0, ty, lam_r));
                let head = self.constant(pos);
                self.arena
                    .apply_arguments(head, &[rem_t, mod_t, rem_lt_zero])
            };
            let add_rem_mod = self.arena.apply_binary(add_fn, rem_t, mod_t);
            let add_eq = self.rem_eval_add_big(&rem_trunc, modulus)?;
            let eq = self.transitivity(int, adj_rem_t, add_rem_mod, r_t, adj_def_eq, add_eq);
            (r, r_t, eq)
        };
        let add_r_t = self.arena.apply_binary(add_fn, lo_t, r_t);
        let step_adj = {
            let shifted_lhs = shift(&mut self.arena, add_adj_t, 0, 2);
            let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
            let v1 = self.var(1);
            let rhs = self.arena.apply_binary(add_fn, shifted_lo, v1);
            let body = self.id(int, shifted_lhs, rhs);
            let base = self.refl(int, add_adj_t);
            self.id_elim(int, adj_rem_t, r_t, adj_eq, base, body)
        };
        let step_to_add_r = self.transitivity(int, wrap_t, add_adj_t, add_r_t, step_wrap, step_adj);
        let res = lo.add(&r);
        if !closed_predicates::PredicateBudget::admits_literal_bits(res.bit_length()) {
            return Ok(None);
        }
        let res_t = self.math_literal(res.clone())?;
        let final_add_eq = self.rem_eval_add_big(lo, &r)?;
        let evidence = self.transitivity(int, wrap_t, add_r_t, res_t, step_to_add_r, final_add_eq);
        Ok(Some((res, res_t, evidence)))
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
        let (ty, left, right, subtract) = match &witness.target {
            ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (*scalar_type, left.as_ref(), right.as_ref(), false)
            }
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (*scalar_type, left.as_ref(), right.as_ref(), true)
            }
            _ => return Ok(None),
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_val, g_t, goal_wrap_t) = match goal {
            Proposition::LessOrEqual(lhs, rhs) if rhs == &witness.target => {
                let Some((actual, val)) = lhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (
                    true,
                    val,
                    self.fixed_scalar_term(lhs)?,
                    self.fixed_scalar_term(rhs)?,
                )
            }
            Proposition::LessOrEqual(lhs, rhs) if lhs == &witness.target => {
                let Some((actual, val)) = rhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (
                    false,
                    val,
                    self.fixed_scalar_term(rhs)?,
                    self.fixed_scalar_term(lhs)?,
                )
            }
            _ => return Ok(None),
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
            self.four_corner_endpoint(left, lp_lo, le_lo, true, &ty)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, &ty)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, &ty)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, &ty)?,
        )
        else {
            return Ok(None);
        };
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let a = self.fixed_scalar_term(left)?;
        let b = self.fixed_scalar_term(right)?;
        let (min_val, max_val) = if subtract {
            (left_lo.sub(&right_hi), left_hi.sub(&right_lo))
        } else {
            (left_lo.add(&right_lo), left_hi.add(&right_hi))
        };
        let (Some(lo), Some(hi)) = (ty.minimum_big(), ty.maximum_big()) else {
            return Ok(None);
        };
        if min_val < lo || max_val > hi {
            return Ok(None);
        }
        if (lower && min_val != g_val) || (!lower && max_val != g_val) {
            return Ok(None);
        }
        let (raw, min_t, min_le_raw, max_t, raw_le_max) = if subtract {
            let raw = self.binary_terms(BinaryOp::Sub, a, b)?;
            let mono = self.constant(order.int_sub_monotone_antitone);
            let min_t = self.math_literal(min_val.clone())?;
            let min_op = self.binary_terms(BinaryOp::Sub, left_lo_t, right_hi_t)?;
            let min_ord = self.arena.apply_arguments(
                mono,
                &[left_lo_t, a, right_hi_t, b, left_lo_ev, right_hi_ev],
            );
            let min_eq = self.rem_eval_sub_big(&left_lo, &right_hi)?;
            let min_le_raw = self.ord_subst(false, true, min_op, min_t, raw, min_eq, min_ord)?;

            let max_t = self.math_literal(max_val.clone())?;
            let max_op = self.binary_terms(BinaryOp::Sub, left_hi_t, right_lo_t)?;
            let max_ord = self.arena.apply_arguments(
                mono,
                &[a, left_hi_t, b, right_lo_t, left_hi_ev, right_lo_ev],
            );
            let max_eq = self.rem_eval_sub_big(&left_hi, &right_lo)?;
            let raw_le_max = self.ord_subst(false, false, max_op, max_t, raw, max_eq, max_ord)?;
            (raw, min_t, min_le_raw, max_t, raw_le_max)
        } else {
            let raw = self.binary_terms(BinaryOp::Add, a, b)?;
            let mono = self.constant(order.int_add_monotone_both);
            let min_t = self.math_literal(min_val.clone())?;
            let min_op = self.binary_terms(BinaryOp::Add, left_lo_t, right_lo_t)?;
            let min_ord = self.arena.apply_arguments(
                mono,
                &[left_lo_t, a, right_lo_t, b, left_lo_ev, right_lo_ev],
            );
            let min_eq = self.rem_eval_add_big(&left_lo, &right_lo)?;
            let min_le_raw = self.ord_subst(false, true, min_op, min_t, raw, min_eq, min_ord)?;

            let max_t = self.math_literal(max_val.clone())?;
            let max_op = self.binary_terms(BinaryOp::Add, left_hi_t, right_hi_t)?;
            let max_ord = self.arena.apply_arguments(
                mono,
                &[a, left_hi_t, b, right_hi_t, left_hi_ev, right_hi_ev],
            );
            let max_eq = self.rem_eval_add_big(&left_hi, &right_hi)?;
            let raw_le_max = self.ord_subst(false, false, max_op, max_t, raw, max_eq, max_ord)?;
            (raw, min_t, min_le_raw, max_t, raw_le_max)
        };
        let Some((wrapped, wrap_eq)) = self.wrap_range_identity(
            ty, raw, &min_val, min_t, min_le_raw, &max_val, max_t, raw_le_max,
        )?
        else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(goal_wrap_t, wrapped) {
            return Ok(None);
        }
        let sym_wrap = self.symmetry(int, wrapped, raw, wrap_eq);
        if lower {
            if min_val != g_val || !self.arena.structurally_equal(min_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(false, false, raw, wrapped, g_t, sym_wrap, min_le_raw)
                .map(Some)
        } else {
            if max_val != g_val || !self.arena.structurally_equal(max_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(false, true, raw, wrapped, g_t, sym_wrap, raw_le_max)
                .map(Some)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn exact_binary_definition_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        lb: &Proposition,
        lev: TermHandle,
        rb: &Proposition,
        rev: TermHandle,
        def: &Proposition,
        dev: TermHandle,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessOrEqual(cl, cr) = concl else {
            return Ok(None);
        };
        let (lit, out, lower) = if cl.integer_big().is_some() {
            (cl, cr, true)
        } else if cr.integer_big().is_some() {
            (cr, cl, false)
        } else {
            return Ok(None);
        };
        let (dout, expr) = match def {
            Proposition::Equal(a, b)
                if matches!(a, ScalarTerm::Value { .. }) && (spec.target)(b).is_some() =>
            {
                (a, b)
            }
            Proposition::Equal(a, b)
                if matches!(b, ScalarTerm::Value { .. }) && (spec.target)(a).is_some() =>
            {
                (b, a)
            }
            _ => return Ok(None),
        };
        let Some((ty, l, r)) = (spec.target)(expr) else {
            return Ok(None);
        };
        if !ty.is_computational() || dout != out || out.scalar_type() != ScalarType::Integer(*ty) {
            return Ok(None);
        }
        let Some(c) = self.binary_bound_chain(spec, (l, lb, lev), (r, rb, rev), lower, ty)? else {
            return Ok(None);
        };
        let ord = self.binary_bound_order(spec, lower, &c)?;
        let (ot, et) = (self.fixed_scalar_term(out)?, self.fixed_scalar_term(expr)?);
        let res_eq = if self.arena.structurally_equal(et, c.operand_op) {
            let Some(eq) = self.directed_prop_eq(def, dev, c.operand_op, ot)? else {
                return Ok(None);
            };
            eq
        } else {
            let (Some((_, lv)), Some((_, rv)), Some((_, ev))) =
                (l.integer_big(), r.integer_big(), expr.integer_big())
            else {
                return Ok(None);
            };
            let Some(br) =
                self.numeral_binary_equation_big(spec.op, lv, rv, ev, c.left_t, c.right_t, et)?
            else {
                return Ok(None);
            };
            let Some(fwd) = self.directed_prop_eq(def, dev, et, ot)? else {
                return Ok(None);
            };
            let int = self.integer_constant()?;
            self.transitivity(int, c.operand_op, et, ot, br, fwd)
        };
        let ord = self.ord_subst(false, !lower, c.operand_op, ot, c.bound_op, res_eq, ord)?;
        let (Some((_, lv)), Some((_, rv)), Some((_, bv))) = (
            c.left_ep.integer_big(),
            c.right_ep.integer_big(),
            lit.integer_big(),
        ) else {
            return Ok(None);
        };
        let lt = self.fixed_scalar_term(lit)?;
        let Some(eq) =
            self.numeral_binary_equation_big(spec.op, lv, rv, bv, c.left_ep_t, c.right_ep_t, lt)?
        else {
            return Ok(None);
        };
        self.ord_subst(false, lower, c.bound_op, lt, ot, eq, ord)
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

    pub(super) fn correlated_add_sub_bound_evidence(
        &mut self,
        is_add: bool,
        prem: &Proposition,
        mut ev: TermHandle,
        w: &IntegerAffineWitness,
        concl: &Proposition,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ty, l, r)) = (if is_add {
            exact_integer_add(&w.target)
        } else {
            exact_integer_subtract(&w.target)
        }) else {
            return Ok(None);
        };
        if !ty.is_computational() {
            return Ok(None);
        }
        let Some((lower, bd, em)) = math_less_or_equal_sides(
            concl,
            if is_add {
                is_math_add
            } else {
                is_math_subtract
            },
        ) else {
            return Ok(None);
        };
        let (bv, ev_v) = (eval_closed_math(bd)?, eval_closed_math(em)?);
        if let (Some(bv), Some(ev_v)) = (&bv, &ev_v) {
            let (gl, gr, lv, rv) = if lower {
                (bd, em, bv, ev_v)
            } else {
                (em, bd, ev_v, bv)
            };
            return match lv.cmp(rv) {
                Ordering::Less => match (integer_value_of(lv), integer_value_of(rv)) {
                    (Some(lo), Some(hi)) => {
                        let (s, lt, rt) = (
                            self.literal_order(lo, hi)?,
                            self.math_term(gl)?,
                            self.math_term(gr)?,
                        );
                        self.le_of_lt(lt, rt, s).map(Some)
                    }
                    _ => Ok(None),
                },
                Ordering::Equal => {
                    let (lt, rt, int) = (
                        self.math_term(gl)?,
                        self.math_term(gr)?,
                        self.integer_constant()?,
                    );
                    let rf = self.refl(int, lt);
                    self.le_of_eq(lt, rt, rf).map(Some)
                }
                Ordering::Greater => {
                    let Proposition::LessOrEqual(pl, pr) = prem else {
                        return Ok(None);
                    };
                    let (Some((_, plv)), Some((_, prv))) = (pl.integer_big(), pr.integer_big())
                    else {
                        return Ok(None);
                    };
                    let Some(s) = self.big_lt_numeral(&prv, &plv)? else {
                        return Ok(None);
                    };
                    let (plt, prt) = (self.fixed_scalar_term(pl)?, self.fixed_scalar_term(pr)?);
                    let loop_ev = self.ord_trans(true, false, prt, plt, prt, s, ev)?;
                    let absurd = self.irreflexive(prt, loop_ev)?;
                    let ty = self.denote(concl)?;
                    Ok(Some(self.empty_elim(ty, absurd)))
                }
            };
        }
        if ev_v.is_some() && !is_add {
            return Ok(None);
        }
        let Some((rexpr, req)) = affine_witness_root_expression(w, defs) else {
            return Ok(None);
        };
        let Some((ity, ep, sib)) = (if is_add {
            exact_integer_subtract(rexpr)
        } else {
            exact_integer_add(rexpr)
        }) else {
            return Ok(None);
        };
        if ity != ty || sib != r || prem != &affine_root_premise(w, lower, l) {
            return Ok(None);
        }
        let (epeq, eplit) = if is_add {
            if w.literal_axioms.first().copied().flatten().is_some() {
                let Some((other, ev, prop)) =
                    crate::bounded_denotation::vocabulary::affine_equality_for(defs, ep)
                else {
                    return Ok(None);
                };
                (Some((ev, prop)), other.clone())
            } else {
                (None, ep.clone())
            }
        } else {
            let Some((epeq, eplit)) = affine_carrier_endpoint_equality(*ty, lower, ep, defs) else {
                return Ok(None);
            };
            (epeq, eplit)
        };
        let (lt, rt, ept, rext, roott) = (
            self.fixed_scalar_term(l)?,
            self.fixed_scalar_term(r)?,
            self.fixed_scalar_term(ep)?,
            self.fixed_scalar_term(rexpr)?,
            self.fixed_scalar_term(&w.root)?,
        );
        let Some(step) = self.substitute_endpoint_order(lower, req, roott, rext, lt, ev)? else {
            return Ok(None);
        };
        ev = step;
        let (ord, swapped) = if is_add {
            let (sum, canc) = (
                self.binary_terms(BinaryOp::Add, lt, rt)?,
                self.binary_terms(BinaryOp::Add, rext, rt)?,
            );
            let args = if lower {
                [rext, lt, rt, ev]
            } else {
                [lt, rext, rt, ev]
            };
            let ord = self.law(CoreLaw::AddMonotone, &args)?;
            let eq = if rexpr.integer_big().is_some() {
                let (Some((_, dv)), Some((_, rv)), Some((_, evv))) =
                    (rexpr.integer_big(), sib.integer_big(), ep.integer_big())
                else {
                    return Ok(None);
                };
                let Some(e) =
                    self.numeral_binary_equation_big(BinaryOp::Add, dv, rv, evv, rext, rt, ept)?
                else {
                    return Ok(None);
                };
                e
            } else {
                self.law(CoreLaw::AddCancelSub, &[ept, rt])?
            };
            (self.ord_subst(false, lower, canc, ept, sum, eq, ord)?, sum)
        } else {
            let sum = self.binary_terms(BinaryOp::Add, ept, rt)?;
            if !self.arena.structurally_equal(rext, sum) {
                let (Some((_, evv)), Some((_, av)), Some((_, tv))) =
                    (ep.integer_big(), r.integer_big(), rexpr.integer_big())
                else {
                    return Ok(None);
                };
                let Some(eq) =
                    self.numeral_binary_equation_big(BinaryOp::Add, evv, av, tv, ept, rt, rext)?
                else {
                    return Ok(None);
                };
                let int = self.integer_constant()?;
                let eq = self.symmetry(int, sum, rext, eq);
                ev = self.ord_subst(false, lower, rext, sum, lt, eq, ev)?;
            }
            let law = if lower {
                CoreLaw::SubCancelAddLeft
            } else {
                CoreLaw::SubCancelAddRight
            };
            (
                self.law(law, &[ept, lt, rt, ev])?,
                self.binary_terms(BinaryOp::Sub, lt, rt)?,
            )
        };
        let litt = self.fixed_scalar_term(&eplit)?;
        let expected_bd = self.math_term(bd)?;
        if !self.arena.structurally_equal(litt, expected_bd) {
            return Ok(None);
        }
        let Some(mut res) = self.substitute_endpoint_order(lower, epeq, ept, litt, swapped, ord)?
        else {
            return Ok(None);
        };
        if let Some(em_v) = &ev_v {
            let em_t = self.math_term(em)?;
            if !self.arena.structurally_equal(swapped, em_t) {
                let (Some((_, lv)), Some((_, rv))) = (l.integer_big(), r.integer_big()) else {
                    return Ok(None);
                };
                let Some(eq) = self.numeral_binary_equation_big(
                    BinaryOp::Add,
                    lv,
                    rv,
                    em_v.clone(),
                    lt,
                    rt,
                    em_t,
                )?
                else {
                    return Ok(None);
                };
                res = self.ord_subst(false, !lower, swapped, em_t, litt, eq, res)?;
            }
        }
        Ok(Some(res))
    }

    pub(super) fn correlated_multiply_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        w: &IntegerAffineWitness,
        concl: &Proposition,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::ExactIntegerMultiply {
            scalar_type: ty,
            left: l,
            right: r,
        } = &w.target
        else {
            return Ok(None);
        };
        if !ty.is_computational() {
            return Ok(None);
        }
        let Some((lower, bd, prod)) = math_less_or_equal_sides(concl, is_math_multiply) else {
            return Ok(None);
        };
        let IntegerMathTerm::IntegerLiteral(blit) = bd else {
            return Ok(None);
        };
        let Some(epv) = (if lower {
            ty.minimum_value()
        } else {
            ty.maximum_value()
        }) else {
            return Ok(None);
        };
        if math_literal_value(*blit).map(unbounded_integer) != Some(unbounded_integer(epv)) {
            return Ok(None);
        }
        let Proposition::Conjunction(parts) = prem else {
            return Ok(None);
        };
        let [sign_p, bd_p] = parts.as_slice() else {
            return Ok(None);
        };
        let positive = ScalarTerm::integer(*ty, ty.one())
            .ok()
            .is_some_and(|o| sign_p == &Proposition::LessOrEqual(o, (**r).clone()));
        let negative = ScalarTerm::integer(*ty, IntegerValue::Signed(-2))
            .ok()
            .is_some_and(|n| sign_p == &Proposition::LessOrEqual((**r).clone(), n));
        if (!positive && !negative) || bd_p != &affine_root_premise(w, lower == positive, l) {
            return Ok(None);
        }
        let Some((expr, deq)) = affine_witness_root_expression(w, defs) else {
            return Ok(None);
        };
        let ScalarTerm::ExactIntegerDivide {
            scalar_type: dty,
            left: ep,
            right: div,
        } = expr
        else {
            return Ok(None);
        };
        if dty != ty || div != r {
            return Ok(None);
        }
        let Some((epeq, eplit)) = affine_carrier_endpoint_equality(*ty, lower, ep, defs) else {
            return Ok(None);
        };
        let (lt, rt, ept, et, bt, litt, roott) = (
            self.fixed_scalar_term(l)?,
            self.fixed_scalar_term(r)?,
            self.fixed_scalar_term(ep)?,
            self.fixed_scalar_term(expr)?,
            self.math_term(bd)?,
            self.fixed_scalar_term(&eplit)?,
            self.fixed_scalar_term(&w.root)?,
        );
        let (pt, op_prod) = (
            self.math_term(prod)?,
            self.binary_terms(BinaryOp::Mul, lt, rt)?,
        );
        if !self.arena.structurally_equal(bt, litt) || !self.arena.structurally_equal(pt, op_prod) {
            return Ok(None);
        }
        let (sign, bev) = (self.fst(ev), self.snd(ev));
        let Some(bev) =
            self.substitute_endpoint_order(lower == positive, deq, roott, et, lt, bev)?
        else {
            return Ok(None);
        };
        let zero = self.binary_term(false, 0)?;
        let sign_t = if positive {
            sign
        } else {
            let (m1, m2, s) = (
                self.binary_term(true, 1)?,
                self.binary_term(true, 2)?,
                self.literal_order(IntegerValue::Signed(-2), IntegerValue::Signed(-1))?,
            );
            let step = self.le_of_lt(m2, m1, s)?;
            self.ord_trans(false, false, rt, m2, m1, sign, step)?
        };
        let Some(num) = (if lower {
            self.integer_le_numeral(epv, IntegerValue::Unsigned(0))
        } else {
            self.integer_le_numeral(IntegerValue::Unsigned(0), epv)
        })?
        else {
            return Ok(None);
        };
        let Some(eside) = self.substitute_endpoint_order(lower, epeq, litt, ept, zero, num)? else {
            return Ok(None);
        };
        let (_, _, _, _, div_laws) = self.integer_div_laws()?;
        let res_head = self.constant(if lower {
            div_laws.int_div_bound_nonpos
        } else {
            div_laws.int_div_bound_nonneg
        });
        let res = self.arena.apply_arguments(res_head, &[ept, rt, eside]);
        let (a, b) = if lower == positive {
            (et, lt)
        } else {
            (lt, et)
        };
        let mono = self.law(
            if positive {
                CoreLaw::MulMonotonePos
            } else {
                CoreLaw::MulAntitoneNeg
            },
            &[a, b, rt, bev, sign_t],
        )?;
        let eprod = self.binary_terms(BinaryOp::Mul, et, rt)?;
        let comb = if lower {
            self.ord_trans(false, false, ept, eprod, op_prod, res, mono)?
        } else {
            self.ord_trans(false, false, op_prod, eprod, ept, mono, res)?
        };
        self.substitute_endpoint_order(lower, epeq, ept, litt, op_prod, comb)
    }

    /// Derive `result <= dividend` or `result < dividend` from the checked
    /// `IntegerDivLaws` theorems (`int_quot_le_dividend` / `int_quot_lt_dividend`)
    /// without a provisional rule instance.
    pub(super) fn quotient_at_most_dividend_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let [(Proposition::Equal(result, expr), def_eq)] = defs else {
            return Ok(None);
        };
        let ScalarTerm::ExactIntegerDivide {
            scalar_type: ty,
            left: dividend,
            right: divisor,
        } = expr
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p1, p2] = parts.as_slice() else {
            return Ok(None);
        };
        let (int, a, b, res, quot) = (
            self.integer_constant()?,
            self.fixed_scalar_term(dividend)?,
            self.fixed_scalar_term(divisor)?,
            self.fixed_scalar_term(result)?,
            self.fixed_scalar_term(expr)?,
        );
        let sym_def = self.symmetry(int, res, quot, *def_eq);
        let (ev1, ev2) = (self.fst(root_ev), self.snd(root_ev));
        let (_, _, _, _, div_laws) = self.integer_div_laws()?;
        match (p1, p2, goal) {
            (
                Proposition::LessOrEqual(lower, num),
                Proposition::LessThan(zero_term, den),
                Proposition::LessOrEqual(g_res, g_div),
            ) if num == dividend.as_ref()
                && den == divisor.as_ref()
                && g_res == result
                && g_div == dividend.as_ref() =>
            {
                let Some((_, lv)) = lower.integer_big() else {
                    return Ok(None);
                };
                let zero_val = BigInt::from_u64(0);
                let z = self.fixed_scalar_term(zero_term)?;
                let h_0_le_a = if lower == zero_term {
                    ev1
                } else {
                    let lt_term = self.fixed_scalar_term(lower)?;
                    let Some(z_le_l) = self.big_le_numeral(&zero_val, &lv)? else {
                        return Ok(None);
                    };
                    self.ord_trans(false, false, z, lt_term, a, z_le_l, ev1)?
                };
                let head = self.constant(div_laws.int_quot_le_dividend);
                let raw = self.arena.apply_arguments(head, &[a, b, h_0_le_a, ev2]);
                let _ = ty;
                Ok(Some(
                    self.ord_subst(false, true, quot, res, a, sym_def, raw)?,
                ))
            }
            (
                Proposition::LessThan(_, num),
                Proposition::LessThan(_, den),
                Proposition::LessThan(g_res, g_div),
            ) if num == dividend.as_ref()
                && den == divisor.as_ref()
                && g_res == result
                && g_div == dividend.as_ref() =>
            {
                let head = self.constant(div_laws.int_quot_lt_dividend);
                let raw = self.arena.apply_arguments(head, &[a, b, ev1, ev2]);
                Ok(Some(
                    self.ord_subst(true, true, quot, res, a, sym_def, raw)?,
                ))
            }
            _ => Ok(None),
        }
    }

    /// Derive `result <= max(U, 0)` or `min(L, 0) <= result` from the checked
    /// `IntegerDivLaws` theorems (`int_rem_le_upper` / `int_rem_ge_lower`)
    /// without a provisional rule instance.
    pub(super) fn remainder_within_dividend_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let [(Proposition::Equal(result, expr), def_eq)] = defs else {
            return Ok(None);
        };
        let (ScalarTerm::ExactIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }
        | ScalarTerm::WrappingIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }) = expr
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [Proposition::LessOrEqual(bl, br), _] = parts.as_slice() else {
            return Ok(None);
        };
        let Proposition::LessOrEqual(gl, gr) = goal else {
            return Ok(None);
        };
        let (int, a, b, res, rem) = (
            self.integer_constant()?,
            self.fixed_scalar_term(dividend)?,
            self.fixed_scalar_term(divisor)?,
            self.fixed_scalar_term(result)?,
            self.fixed_scalar_term(expr)?,
        );
        let sym_def = self.symmetry(int, res, rem, *def_eq);
        let ev_div = self.fst(root_ev);
        let (_, _, _, _, div_laws) = self.integer_div_laws()?;
        let zero_val = BigInt::from_u64(0);
        if bl == dividend.as_ref() && gl == result {
            // Upper bound: dividend <= U  ==>  result <= U' where U' = max(U, 0).
            let (Some((_, uv)), Some((_, gv))) = (br.integer_big(), gr.integer_big()) else {
                return Ok(None);
            };
            let (u_term, g_term) = (self.fixed_scalar_term(br)?, self.fixed_scalar_term(gr)?);
            let h_a_g = if br == gr {
                ev_div
            } else {
                let Some(u_le_g) = self.big_le_numeral(&uv, &gv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, a, u_term, g_term, ev_div, u_le_g)?
            };
            let Some(h_0_g) = self.big_le_numeral(&zero_val, &gv)? else {
                return Ok(None);
            };
            let head = self.constant(div_laws.int_rem_le_upper);
            let raw = self
                .arena
                .apply_arguments(head, &[a, b, g_term, h_a_g, h_0_g]);
            return Ok(Some(
                self.ord_subst(false, true, rem, res, g_term, sym_def, raw)?,
            ));
        }
        if br == dividend.as_ref() && gr == result {
            // Lower bound: L <= dividend  ==>  L' <= result where L' = min(L, 0).
            let (Some((_, lv)), Some((_, gv))) = (bl.integer_big(), gl.integer_big()) else {
                return Ok(None);
            };
            let (l_term, g_term) = (self.fixed_scalar_term(bl)?, self.fixed_scalar_term(gl)?);
            let h_g_a = if bl == gl {
                ev_div
            } else {
                let Some(g_le_l) = self.big_le_numeral(&gv, &lv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, g_term, l_term, a, g_le_l, ev_div)?
            };
            let Some(h_g_0) = self.big_le_numeral(&gv, &zero_val)? else {
                return Ok(None);
            };
            let head = self.constant(div_laws.int_rem_ge_lower);
            let raw = self
                .arena
                .apply_arguments(head, &[a, b, g_term, h_g_a, h_g_0]);
            return Ok(Some(
                self.ord_subst(false, false, rem, res, g_term, sym_def, raw)?,
            ));
        }
        Ok(None)
    }

    /// Derive `int_neg y <= int_neg x` from `x <= y` using checked `IntegerOrderLaws`.
    fn int_neg_le_antitone(
        &mut self,
        x: TermHandle,
        y: TermHandle,
        x_le_y: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, clamp) = self.integer_clamp_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let z_le_z = self.le_refl(zero)?;
        let sub_mono = self.constant(order.int_sub_monotone_antitone);
        let sub_le = self
            .arena
            .apply_arguments(sub_mono, &[zero, zero, y, x, z_le_z, x_le_y]);
        let neg_fn = self.constant(core.int_neg);
        let neg_x = self.app(neg_fn, x);
        let neg_y = self.app(neg_fn, y);
        let sub_zy = self.binary_terms(BinaryOp::Sub, zero, y)?;
        let sub_zx = self.binary_terms(BinaryOp::Sub, zero, x)?;
        let add_zy = self.binary_terms(BinaryOp::Add, zero, neg_y)?;
        let add_zx = self.binary_terms(BinaryOp::Add, zero, neg_x)?;
        let sub_def = self.constant(clamp.int_sub_def_eq);
        let sub_def_y = self.arena.apply_binary(sub_def, zero, y);
        let sub_def_x = self.arena.apply_binary(sub_def, zero, x);
        let add_z_l = self.constant(order.int_add_zero_left);
        let add_y_eq = self.app(add_z_l, neg_y);
        let add_x_eq = self.app(add_z_l, neg_x);
        let eq_y = self.transitivity(int, sub_zy, add_zy, neg_y, sub_def_y, add_y_eq);
        let eq_x = self.transitivity(int, sub_zx, add_zx, neg_x, sub_def_x, add_x_eq);
        let s1 = self.ord_subst(false, true, sub_zy, neg_y, sub_zx, eq_y, sub_le)?;
        self.ord_subst(false, false, sub_zx, neg_x, neg_y, eq_x, s1)
    }

    /// Prove `lo < hi` for arbitrary-precision `BigInt` numerals without assumptions.
    fn big_lt_numeral(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if lo >= hi {
            return Ok(None);
        }
        if let (Some(lv), Some(hv)) = (integer_value_of(lo), integer_value_of(hi)) {
            return self.literal_order(lv, hv).map(Some);
        }
        let (core, order) = self.ensure_integer_order_laws()?;
        let zero = self.binary_term(false, 0)?;
        let neg_fn = self.constant(core.int_neg);
        let neg_ord = self.constant(order.int_negate_order);
        let neg_zero = self.constant(order.int_negate_zero);
        if !lo.is_negative() {
            return self.positive_order_big(lo, hi).map(Some);
        }
        if hi.is_zero() {
            let pos = lo.abs();
            let pos_t = self.math_literal(pos.clone())?;
            let z_lt_p = self.zero_less_than_positive_big(&pos)?;
            let raw = self.arena.apply_arguments(neg_ord, &[zero, pos_t, z_lt_p]);
            let neg_p = self.app(neg_fn, pos_t);
            let neg_z = self.app(neg_fn, zero);
            return self
                .ord_subst(true, false, neg_z, zero, neg_p, neg_zero, raw)
                .map(Some);
        }
        if !hi.is_negative() {
            let z = BigInt::zero();
            let Some(lo_lt_z) = self.big_lt_numeral(lo, &z)? else {
                return Ok(None);
            };
            let z_lt_hi = self.zero_less_than_positive_big(hi)?;
            let lt = self.math_literal(lo.clone())?;
            let ht = self.math_literal(hi.clone())?;
            return self
                .ord_trans(true, true, lt, zero, ht, lo_lt_z, z_lt_hi)
                .map(Some);
        }
        let hi_abs = hi.abs();
        let lo_abs = lo.abs();
        let hi_abs_t = self.math_literal(hi_abs.clone())?;
        let lo_abs_t = self.math_literal(lo_abs.clone())?;
        let abs_lt = self.positive_order_big(&hi_abs, &lo_abs)?;
        Ok(Some(
            self.arena
                .apply_arguments(neg_ord, &[hi_abs_t, lo_abs_t, abs_lt]),
        ))
    }

    /// Prove `lo <= hi` for arbitrary-precision `BigInt` numerals without assumptions.
    fn big_le_numeral(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if lo > hi {
            return Ok(None);
        }
        let lt = self.math_literal(lo.clone())?;
        if lo == hi {
            return self.le_refl(lt).map(Some);
        }
        let ht = self.math_literal(hi.clone())?;
        let Some(strict) = self.big_lt_numeral(lo, hi)? else {
            return Ok(None);
        };
        self.le_of_lt(lt, ht, strict).map(Some)
    }

    /// Prove `Id Int (int_add (int_neg applied(k)) int_one) target` where `k >= 1`
    /// and `target` denotes `-(k - 1)`, with zero assumptions.
    fn rem_neg_plus_one_eq(
        &mut self,
        k: &BigInt,
        neg_k_t: TermHandle,
        target: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let one_big = BigInt::from_u64(1);
        if k == &one_big {
            let add_neg_l = self.constant(order.int_add_neg_left);
            return Ok(self.app(add_neg_l, one));
        }
        let m = k.sub(&one_big);
        let m_app = self.rem_applied_big(&m)?;
        let k_app = self.rem_applied_big(k)?;
        let m_plus_1 = self.binary_terms(BinaryOp::Add, m_app, one)?;
        let eq_m1 = self.rem_succ_applied_big(&m)?;
        let sym_m1 = self.symmetry(int, m_plus_1, k_app, eq_m1);
        let neg_fn = self.constant(core.int_neg);
        let neg_k_app = self.app(neg_fn, k_app);
        let neg_m_app = self.app(neg_fn, m_app);
        let neg_one = self.app(neg_fn, one);
        let neg_m1 = self.app(neg_fn, m_plus_1);
        let e1 = {
            let shifted_l = shift(&mut self.arena, neg_k_app, 0, 2);
            let v1 = self.var(1);
            let neg_v1 = self.app(neg_fn, v1);
            let body = self.id(int, shifted_l, neg_v1);
            let base = self.refl(int, neg_k_app);
            self.id_elim(int, k_app, m_plus_1, sym_m1, base, body)
        };
        let neg_add = self.constant(order.int_neg_add);
        let e2 = self.arena.apply_binary(neg_add, m_app, one);
        let neg_m_plus_neg1 = self.binary_terms(BinaryOp::Add, neg_m_app, neg_one)?;
        let neg_k_eq = self.transitivity(int, neg_k_app, neg_m1, neg_m_plus_neg1, e1, e2);
        let add_fn = self.constant(core.int_add);
        let s0 = self.binary_terms(BinaryOp::Add, neg_k_app, one)?;
        let s1 = self.binary_terms(BinaryOp::Add, neg_m_plus_neg1, one)?;
        let neg1_plus_1 = self.binary_terms(BinaryOp::Add, neg_one, one)?;
        let s2 = self.binary_terms(BinaryOp::Add, neg_m_app, neg1_plus_1)?;
        let zero = self.constant(core.int_zero);
        let s3 = self.binary_terms(BinaryOp::Add, neg_m_app, zero)?;
        let c01 = {
            let shifted_l = shift(&mut self.arena, s0, 0, 2);
            let v1 = self.var(1);
            let v1_plus_one = self.arena.apply_binary(add_fn, v1, one);
            let body = self.id(int, shifted_l, v1_plus_one);
            let base = self.refl(int, s0);
            self.id_elim(int, neg_k_app, neg_m_plus_neg1, neg_k_eq, base, body)
        };
        let assoc = self.constant(order.int_add_assoc);
        let c12 = self
            .arena
            .apply_arguments(assoc, &[neg_m_app, neg_one, one]);
        let add_neg_l = self.constant(order.int_add_neg_left);
        let neg1_eq_0 = self.app(add_neg_l, one);
        let c23 = {
            let shifted_l = shift(&mut self.arena, s2, 0, 2);
            let shifted_nm = shift(&mut self.arena, neg_m_app, 0, 2);
            let v1 = self.var(1);
            let nm_plus_v1 = self.arena.apply_binary(add_fn, shifted_nm, v1);
            let body = self.id(int, shifted_l, nm_plus_v1);
            let base = self.refl(int, s2);
            self.id_elim(int, neg1_plus_1, zero, neg1_eq_0, base, body)
        };
        let add_z_r = self.constant(order.int_add_zero_right);
        let c34 = self.app(add_z_r, neg_m_app);
        let t1 = self.transitivity(int, s0, s1, s2, c01, c12);
        let t2 = self.transitivity(int, s0, s2, s3, t1, c23);
        let res = self.transitivity(int, s0, s3, neg_m_app, t2, c34);
        let _ = (neg_k_t, target);
        Ok(res)
    }

    /// Derive `rem < divisor` for `BoundRoute::Remainder` (`CorrelatedUnsignedRemainder`
    /// and `CorrelatedSignedRemainder`) using checked `IntegerDivLaws::int_rem_lt_pos`.
    pub(super) fn correlated_remainder_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessThan(g_target, g_divisor) = goal else {
            return Ok(None);
        };
        if g_target != &witness.target || g_divisor != &witness.root {
            return Ok(None);
        }
        let (integer_type, dividend, divisor, def_info) = match (&witness.target, defs) {
            (
                ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                },
                [],
            ) if right.as_ref() == &witness.root => {
                (*scalar_type, left.as_ref(), right.as_ref(), None)
            }
            (_, [(def_prop, def_ev)]) => {
                let Proposition::Equal(result, expr) = def_prop else {
                    return Ok(None);
                };
                if result != &witness.target {
                    return Ok(None);
                }
                let (ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }) = expr
                else {
                    return Ok(None);
                };
                if right.as_ref() != &witness.root {
                    return Ok(None);
                }
                (
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    Some((def_prop, *def_ev, expr)),
                )
            }
            _ => return Ok(None),
        };
        let (divisor_prop, divisor_ev) = match (integer_type.sign(), root_bound) {
            (IntegerSign::Unsigned, prop) => (prop, root_ev),
            (IntegerSign::Signed, Proposition::Conjunction(parts)) => {
                let [_, divisor_pos] = parts.as_slice() else {
                    return Ok(None);
                };
                (divisor_pos, self.snd(root_ev))
            }
            _ => return Ok(None),
        };
        let (core, _, _, _, div_laws) = self.integer_div_laws()?;
        let zero = self.constant(core.int_zero);
        let a = self.fixed_scalar_term(dividend)?;
        let b = self.fixed_scalar_term(divisor)?;
        let zero_lt_b = match divisor_prop {
            Proposition::LessThan(lower, d) if d == divisor => {
                let Some((ty, lv)) = lower.integer_big() else {
                    return Ok(None);
                };
                if ty != integer_type || lv.is_negative() {
                    return Ok(None);
                }
                if lv.is_zero() {
                    divisor_ev
                } else {
                    let lt = self.fixed_scalar_term(lower)?;
                    let Some(z_le_l) = self.big_le_numeral(&BigInt::zero(), &lv)? else {
                        return Ok(None);
                    };
                    self.ord_trans(false, true, zero, lt, b, z_le_l, divisor_ev)?
                }
            }
            Proposition::LessOrEqual(lower, d) if d == divisor => {
                let Some((ty, lv)) = lower.integer_big() else {
                    return Ok(None);
                };
                if ty != integer_type || lv <= BigInt::zero() {
                    return Ok(None);
                }
                let lt = self.fixed_scalar_term(lower)?;
                let Some(z_lt_l) = self.big_lt_numeral(&BigInt::zero(), &lv)? else {
                    return Ok(None);
                };
                self.ord_trans(true, false, zero, lt, b, z_lt_l, divisor_ev)?
            }
            _ => return Ok(None),
        };
        let rem_lt_b_fn = self.constant(div_laws.int_rem_lt_pos);
        let raw = self.arena.apply_arguments(rem_lt_b_fn, &[a, b, zero_lt_b]);
        if let Some((def_prop, def_ev, expr)) = def_info {
            let rem_t = self.fixed_scalar_term(expr)?;
            let target_t = self.fixed_scalar_term(&witness.target)?;
            let Some(rem_eq_target) = self.directed_prop_eq(def_prop, def_ev, rem_t, target_t)?
            else {
                return Ok(None);
            };
            Ok(Some(self.ord_subst(
                true,
                true,
                rem_t,
                target_t,
                b,
                rem_eq_target,
                raw,
            )?))
        } else {
            Ok(Some(raw))
        }
    }

    fn four_corner_endpoint(
        &mut self,
        operand: &ScalarTerm,
        prop: &Proposition,
        ev: TermHandle,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if let Some((ty, val)) = operand.integer_big() {
            if ty != *ity || prop != &Proposition::Truth {
                return Ok(None);
            }
            let t = self.fixed_scalar_term(operand)?;
            return Ok(Some((val, t, self.le_refl(t)?)));
        }
        match prop {
            Proposition::Truth if operand.scalar_type() == ScalarType::Integer(*ity) => {
                let (ep, ord) = self.carrier_bound(operand, lower, ity)?;
                let Some((_, val)) = ep.integer_big() else {
                    return Ok(None);
                };
                let t = self.fixed_scalar_term(&ep)?;
                Ok(Some((val, t, ord)))
            }
            Proposition::Equal(a, b) => {
                let lit = if a == operand {
                    b
                } else if b == operand {
                    a
                } else {
                    return Ok(None);
                };
                let Some((ty, val)) = lit.integer_big() else {
                    return Ok(None);
                };
                if ty != *ity {
                    return Ok(None);
                }
                let (ot, lt) = (
                    self.fixed_scalar_term(operand)?,
                    self.fixed_scalar_term(lit)?,
                );
                let (wf, wt) = if lower { (lt, ot) } else { (ot, lt) };
                let Some(eq) = self.directed_prop_eq(prop, ev, wf, wt)? else {
                    return Ok(None);
                };
                Ok(Some((val, lt, self.le_of_eq(wf, wt, eq)?)))
            }
            Proposition::LessOrEqual(a, b) if a != b => {
                let bd = if b == operand && lower {
                    a
                } else if a == operand && !lower {
                    b
                } else {
                    return Ok(None);
                };
                let Some((ty, val)) = bd.integer_big() else {
                    return Ok(None);
                };
                if ty != *ity {
                    return Ok(None);
                }
                let t = self.fixed_scalar_term(bd)?;
                Ok(Some((val, t, ev)))
            }
            _ => Ok(None),
        }
    }

    /// Derive `L <= a % b` or `a % b <= U` for `BoundRoute::DirectDivision`
    /// (`ExactIntegerRemainder`) from four corner bounds using checked `IntegerDivLaws`.
    pub(super) fn direct_remainder_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !defs.is_empty() {
            return Ok(None);
        }
        let (ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        }) = &witness.target
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_lit) = match goal {
            Proposition::LessOrEqual(lit, target) if target == &witness.target => (true, lit),
            Proposition::LessOrEqual(target, lit) if target == &witness.target => (false, lit),
            _ => return Ok(None),
        };
        let Some((g_ty, g_val)) = g_lit.integer_big() else {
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
        let zero_big = BigInt::zero();
        let right_pos = if right_lo > zero_big {
            true
        } else if right_hi.is_negative() {
            false
        } else {
            return Ok(None);
        };

        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let a = self.fixed_scalar_term(left)?;
        let b = self.fixed_scalar_term(right)?;
        let rem = self.fixed_scalar_term(&witness.target)?;
        let g_t = self.fixed_scalar_term(g_lit)?;

        if lower {
            // Subcase L1: non-negative dividend => `0 <= a % b`.
            if !left_lo.is_negative() && g_val.is_zero() {
                let zero_le_a = if left_lo.is_zero() {
                    left_lo_ev
                } else {
                    let Some(z_le_lo) = self.big_le_numeral(&zero_big, &left_lo)? else {
                        return Ok(None);
                    };
                    self.ord_trans(false, false, zero, left_lo_t, a, z_le_lo, left_lo_ev)?
                };
                let head = self.constant(div_laws.int_rem_nonneg);
                return Ok(Some(self.arena.apply_arguments(head, &[a, b, zero_le_a])));
            }
            // Subcase L2: negative dividend tighter than divisor bound => `left_lo <= a % b`.
            if left_lo.is_negative() && g_val == left_lo {
                let Some(lo_le_z) = self.big_le_numeral(&left_lo, &zero_big)? else {
                    return Ok(None);
                };
                let head = self.constant(div_laws.int_rem_ge_lower);
                return Ok(Some(
                    self.arena
                        .apply_arguments(head, &[a, b, left_lo_t, left_lo_ev, lo_le_z]),
                ));
            }
            // Subcase L3: divisor-capped lower bound `-(max(|right_lo|, |right_hi|) - 1) <= a % b`.
            let (bound_lt_rem, bound_t, bound_mag_u128) = if right_pos {
                let Some(z_lt_rlo) = self.big_lt_numeral(&zero_big, &right_lo)? else {
                    return Ok(None);
                };
                let z_lt_b =
                    self.ord_trans(true, false, zero, right_lo_t, b, z_lt_rlo, right_lo_ev)?;
                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                let neg_b_lt_rem = self.arena.apply_arguments(gt_fn, &[a, b, z_lt_b]);
                let neg_rhi_le_neg_b = self.int_neg_le_antitone(b, right_hi_t, right_hi_ev)?;
                let neg_b = self.app(neg_fn, b);
                let neg_rhi = self.app(neg_fn, right_hi_t);
                let lt_rem = self.ord_trans(
                    false,
                    true,
                    neg_rhi,
                    neg_b,
                    rem,
                    neg_rhi_le_neg_b,
                    neg_b_lt_rem,
                )?;
                (lt_rem, neg_rhi, right_hi.clone())
            } else {
                let Some(rhi_lt_z) = self.big_lt_numeral(&right_hi, &zero_big)? else {
                    return Ok(None);
                };
                let b_lt_z =
                    self.ord_trans(false, true, b, right_hi_t, zero, right_hi_ev, rhi_lt_z)?;
                let neg_ord = self.constant(order.int_negate_order);
                let neg_z_lt_neg_b = self.arena.apply_arguments(neg_ord, &[b, zero, b_lt_z]);
                let neg_z = self.app(neg_fn, zero);
                let neg_b = self.app(neg_fn, b);
                let neg_zero_eq = self.constant(order.int_negate_zero);
                let z_lt_neg_b =
                    self.ord_subst(true, true, neg_z, zero, neg_b, neg_zero_eq, neg_z_lt_neg_b)?;
                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                let raw = self.arena.apply_arguments(gt_fn, &[a, neg_b, z_lt_neg_b]);
                let neg_neg_b = self.app(neg_fn, neg_b);
                let rem_neg_b = self.int_rem_terms(a, neg_b)?;
                let neg_neg_fn = self.constant(order.int_neg_neg);
                let nn_eq = self.app(neg_neg_fn, b);
                let s1 = self.ord_subst(true, true, neg_neg_b, b, rem_neg_b, nn_eq, raw)?;
                let rem_neg_div_fn = self.constant(div_laws.int_rem_neg_divisor);
                let rem_eq = self.arena.apply_binary(rem_neg_div_fn, a, b);
                let b_lt_rem = self.ord_subst(true, false, rem_neg_b, rem, b, rem_eq, s1)?;
                let lt_rem =
                    self.ord_trans(false, true, right_lo_t, b, rem, right_lo_ev, b_lt_rem)?;
                (lt_rem, right_lo_t, right_lo.abs())
            };
            let to_add1 = self.constant(order.int_lt_to_add_one_le);
            let add1_le_rem = self
                .arena
                .apply_arguments(to_add1, &[bound_t, rem, bound_lt_rem]);
            let bound_plus_1 = self.binary_terms(BinaryOp::Add, bound_t, one)?;
            let eq_g = self.rem_neg_plus_one_eq(&bound_mag_u128, bound_t, g_t)?;
            Ok(Some(self.ord_subst(
                false,
                true,
                bound_plus_1,
                g_t,
                rem,
                eq_g,
                add1_le_rem,
            )?))
        } else {
            // Subcase U1: non-positive dividend => `a % b <= 0`.
            if left_hi <= zero_big && g_val.is_zero() {
                let a_le_zero = if left_hi.is_zero() {
                    left_hi_ev
                } else {
                    let Some(hi_le_z) = self.big_le_numeral(&left_hi, &zero_big)? else {
                        return Ok(None);
                    };
                    self.ord_trans(false, false, a, left_hi_t, zero, left_hi_ev, hi_le_z)?
                };
                let head = self.constant(div_laws.int_rem_nonpos);
                return Ok(Some(self.arena.apply_arguments(head, &[a, b, a_le_zero])));
            }
            // Subcase U2: positive dividend tighter than divisor bound => `a % b <= left_hi`.
            if left_hi > zero_big && g_val == left_hi {
                let Some(z_le_hi) = self.big_le_numeral(&zero_big, &left_hi)? else {
                    return Ok(None);
                };
                let head = self.constant(div_laws.int_rem_le_upper);
                return Ok(Some(
                    self.arena
                        .apply_arguments(head, &[a, b, left_hi_t, left_hi_ev, z_le_hi]),
                ));
            }
            // Subcase U3: divisor-capped upper bound `a % b <= max(|right_lo|, |right_hi|) - 1`.
            if g_val.is_negative() {
                return Ok(None);
            }
            let (rem_lt_cap, cap_t) = if right_pos {
                let Some(z_lt_rlo) = self.big_lt_numeral(&zero_big, &right_lo)? else {
                    return Ok(None);
                };
                let z_lt_b =
                    self.ord_trans(true, false, zero, right_lo_t, b, z_lt_rlo, right_lo_ev)?;
                let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                let rem_lt_b = self.arena.apply_arguments(lt_fn, &[a, b, z_lt_b]);
                let rem_lt_rhi =
                    self.ord_trans(true, false, rem, b, right_hi_t, rem_lt_b, right_hi_ev)?;
                (rem_lt_rhi, right_hi_t)
            } else {
                let Some(rhi_lt_z) = self.big_lt_numeral(&right_hi, &zero_big)? else {
                    return Ok(None);
                };
                let b_lt_z =
                    self.ord_trans(false, true, b, right_hi_t, zero, right_hi_ev, rhi_lt_z)?;
                let neg_ord = self.constant(order.int_negate_order);
                let neg_z_lt_neg_b = self.arena.apply_arguments(neg_ord, &[b, zero, b_lt_z]);
                let neg_z = self.app(neg_fn, zero);
                let neg_b = self.app(neg_fn, b);
                let neg_zero_eq = self.constant(order.int_negate_zero);
                let z_lt_neg_b =
                    self.ord_subst(true, true, neg_z, zero, neg_b, neg_zero_eq, neg_z_lt_neg_b)?;
                let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                let raw = self.arena.apply_arguments(lt_fn, &[a, neg_b, z_lt_neg_b]);
                let rem_neg_b = self.int_rem_terms(a, neg_b)?;
                let rem_neg_div_fn = self.constant(div_laws.int_rem_neg_divisor);
                let rem_eq = self.arena.apply_binary(rem_neg_div_fn, a, b);
                let rem_lt_neg_b =
                    self.ord_subst(true, true, rem_neg_b, rem, neg_b, rem_eq, raw)?;
                let neg_b_le_neg_rlo = self.int_neg_le_antitone(right_lo_t, b, right_lo_ev)?;
                let neg_rlo = self.app(neg_fn, right_lo_t);
                let rem_lt_neg_rlo = self.ord_trans(
                    true,
                    false,
                    rem,
                    neg_b,
                    neg_rlo,
                    rem_lt_neg_b,
                    neg_b_le_neg_rlo,
                )?;
                // `right_lo = int_neg |right_lo|`, so `int_neg right_lo = |right_lo|`.
                let abs_rlo = self.math_literal(right_lo.abs())?;
                let neg_neg_fn = self.constant(order.int_neg_neg);
                let nn_eq = self.app(neg_neg_fn, abs_rlo);
                let rem_lt_abs =
                    self.ord_subst(true, false, neg_rlo, abs_rlo, rem, nn_eq, rem_lt_neg_rlo)?;
                (rem_lt_abs, abs_rlo)
            };
            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
            let to_add1 = self.constant(order.int_lt_to_add_one_le);
            let rem1_le_cap = self
                .arena
                .apply_arguments(to_add1, &[rem, cap_t, rem_lt_cap]);
            let rem1 = self.binary_terms(BinaryOp::Add, rem, one)?;
            let one_big = BigInt::from_u64(1);
            let g_app = self.rem_applied_big(&g_val)?;
            let cap_app = self.rem_applied_big(&g_val.add(&one_big))?;
            let g_plus_1 = self.binary_terms(BinaryOp::Add, g_app, one)?;
            let g1_eq_cap = self.rem_succ_applied_big(&g_val)?;
            let cap_eq_g1 = self.symmetry(int, g_plus_1, cap_app, g1_eq_cap);
            let rem1_le_g1 =
                self.ord_subst(false, false, cap_t, g_plus_1, rem1, cap_eq_g1, rem1_le_cap)?;
            let cancel_r = self.constant(order.int_sub_cancel_add_right);
            let rem1_sub1_le_g = self
                .arena
                .apply_arguments(cancel_r, &[g_app, rem1, one, rem1_le_g1]);
            let rem1_sub1 = self.binary_terms(BinaryOp::Sub, rem1, one)?;
            let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
            let eq_rem = self.arena.apply_binary(sub_cancel, rem, one);
            Ok(Some(self.ord_subst(
                false,
                true,
                rem1_sub1,
                rem,
                g_t,
                eq_rem,
                rem1_sub1_le_g,
            )?))
        }
    }

    /// Build `int_double`/`int_odd` applications directly for any nonnegative `BigInt`.
    fn rem_applied_big(&mut self, mag: &BigInt) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _) = self.integer_bitwise_ops()?;
        let mut cur = self.binary_term(false, 0)?;
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        for bit in magnitude_bits(mag) {
            cur = self.app(if bit { odd } else { dbl }, cur);
        }
        Ok(cur)
    }

    /// Congruence for a binary integer operation on one operand:
    /// given `eq : Id Int from to`, prove `Id Int (op fixed from) (op fixed to)`
    /// (when `fixed_left`) or `Id Int (op from fixed) (op to fixed)` otherwise.
    fn cong_int_binary(
        &mut self,
        op: BinaryOp,
        fixed_left: bool,
        fixed: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _) = self.integer_bitwise_ops()?;
        let int = self.constant(core.int);
        let f_from = if fixed_left {
            self.binary_terms(op, fixed, from)?
        } else {
            self.binary_terms(op, from, fixed)?
        };
        let shifted_f_from = shift(&mut self.arena, f_from, 0, 2);
        let shifted_fixed = shift(&mut self.arena, fixed, 0, 2);
        let v1 = self.var(1);
        let f_v1 = if fixed_left {
            self.binary_terms(op, shifted_fixed, v1)?
        } else {
            self.binary_terms(op, v1, shifted_fixed)?
        };
        let body = self.id(int, shifted_f_from, f_v1);
        let base = self.refl(int, f_from);
        Ok(self.id_elim(int, from, to, eq, base, body))
    }

    /// Prove `Id Int (int_add applied(n) int_one) applied(n + 1)` and return
    /// `(applied(n), applied(n + 1), proof)` in O(bit_length(n)) term steps.
    fn rem_succ_applied_big_inner(
        &mut self,
        n: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if n.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let one_t = self.app(odd, zero);
            let eq_dx = self.constant(order.int_double_zero);
            let eq_ox = self.refl(int, one_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[zero, zero, one_t, eq_dx, eq_ox]);
            return Ok((zero, one_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (h, r) = n.div_rem(&two).expect("divide by 2");
        if r.is_zero() {
            let h_t = self.rem_applied_big(&h)?;
            let n_t = self.app(dbl, h_t);
            let next_t = self.app(odd, h_t);
            let eq_dx = self.refl(int, n_t);
            let eq_ox = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, n_t, next_t, eq_dx, eq_ox]);
            Ok((n_t, next_t, proof))
        } else {
            let (h_t, h1_t, eq_h1) = self.rem_succ_applied_big_inner(&h)?;
            let n_t = self.app(odd, h_t);
            let next_t = self.app(dbl, h1_t);
            let eq_ox = self.refl(int, n_t);
            let eq_ds = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, h1_t, n_t, next_t, eq_ox, eq_h1, eq_ds]);
            Ok((n_t, next_t, proof))
        }
    }

    /// Prove `Id Int (int_add applied(n) int_one) applied(n + 1)` for any nonnegative `BigInt`.
    fn rem_succ_applied_big(&mut self, n: &BigInt) -> Result<TermHandle, BoundedDenotationError> {
        Ok(self.rem_succ_applied_big_inner(n)?.2)
    }

    /// Prove `Id Int (int_add applied(a) applied(b)) applied(a + b)` and return
    /// `(applied(a), applied(b), applied(a + b), proof)` in O(bit_length) term steps.
    fn rem_eval_add_applied_big_inner(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a.is_zero() {
            let a_t = self.binary_term(false, 0)?;
            let b_t = self.rem_applied_big(b)?;
            let head = self.constant(order.int_add_zero_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, b_t, proof));
        }
        if b.is_zero() {
            let a_t = self.rem_applied_big(a)?;
            let b_t = self.binary_term(false, 0)?;
            let head = self.constant(order.int_add_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, b_t, a_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (ah, ra) = a.div_rem(&two).expect("divide by 2");
        let (bh, rb) = b.div_rem(&two).expect("divide by 2");
        let (ah_t, bh_t, sh_t, eq_sh) = self.rem_eval_add_applied_big_inner(&ah, &bh)?;
        let a_t = self.app(if ra.is_zero() { dbl } else { odd }, ah_t);
        let b_t = self.app(if rb.is_zero() { dbl } else { odd }, bh_t);
        let eq_a = self.refl(int, a_t);
        let eq_b = self.refl(int, b_t);
        match (ra.is_zero(), rb.is_zero()) {
            (true, true) => {
                let s_t = self.app(dbl, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_dd);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (true, false) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_do);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, true) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_od);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, false) => {
                let sh = ah.add(&bh);
                let (_, sh1_t, eq_sh1) = self.rem_succ_applied_big_inner(&sh)?;
                let s_t = self.app(dbl, sh1_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_oo);
                let proof = self.arena.apply_arguments(
                    head,
                    &[
                        a_t, b_t, s_t, ah_t, bh_t, sh_t, sh1_t, eq_a, eq_b, eq_s, eq_sh, eq_sh1,
                    ],
                );
                Ok((a_t, b_t, s_t, proof))
            }
        }
    }

    /// Prove `Id Int (int_add applied(a) applied(b)) applied(a + b)` for nonnegative `BigInt`s.
    fn rem_eval_add_applied_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        Ok(self.rem_eval_add_applied_big_inner(a, b)?.3)
    }

    /// Prove `Id Int (int_mul applied(a) b_t) applied(a * b)` and return
    /// `(applied(a), applied(a * b), proof)` for nonnegative `BigInt`s, using
    /// unit laws and Non-Adjacent Form (`a + 1` on runs of >= 3 trailing `1` bits)
    /// to avoid O(bit_length) additions on bounds such as `2^63 - 1`.
    fn rem_eval_mul_applied_big_inner(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        b_t: TermHandle,
        can_swap: bool,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, mul_laws, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_left);
            let proof = self.app(head, b_t);
            return Ok((zero, zero, proof));
        }
        if b.is_zero() {
            let a_t = self.rem_applied_big(a)?;
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, zero, proof));
        }
        if a.bit_length() == 1 {
            let zero = self.binary_term(false, 0)?;
            let a_t = self.app(odd, zero);
            let head = self.constant(mul_laws.int_mul_one_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, proof));
        }
        if b.bit_length() == 1 {
            let a_t = self.rem_applied_big(a)?;
            let head = self.constant(mul_laws.int_mul_one_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, a_t, proof));
        }
        if can_swap {
            let weight_a = big_naf_weight(a);
            let weight_b = big_naf_weight(b);
            if weight_a > weight_b || (weight_a == weight_b && a.bit_length() > b.bit_length()) {
                let a_t = self.rem_applied_big(a)?;
                let (_, r_t, swapped) = self.rem_eval_mul_applied_big_inner(b, a, a_t, false)?;
                let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
                let ba_t = self.binary_terms(BinaryOp::Mul, b_t, a_t)?;
                let comm_fn = self.constant(mul_laws.int_mul_comm);
                let comm = self.arena.apply_binary(comm_fn, a_t, b_t);
                let proof = self.transitivity(int, ab_t, ba_t, r_t, comm, swapped);
                return Ok((a_t, r_t, proof));
            }
        }
        // Collapse runs of >= 3 trailing `1` bits via `(a + 1) * b = r + b`:
        // `a + 1` is divisible by `2^k` (`k >= 3`), so the recursive call
        // strips all `k` bits via `int_mul_step_double` without additions.
        if big_trailing_ones(a) >= 3 {
            let (a_t, a1_t, eq_succ) = self.rem_succ_applied_big_inner(a)?;
            let a1 = a.add(&BigInt::from_u64(1));
            let (_, r1_t, eq_a1b) = self.rem_eval_mul_applied_big_inner(&a1, b, b_t, false)?;
            let r = a.mul(b);
            let (r_t, _, _, eq_rb) = self.rem_eval_add_applied_big_inner(&r, b)?;
            let one = self.constant(core.int_one);
            let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
            let one_b_t = self.binary_terms(BinaryOp::Mul, one, b_t)?;
            let a_plus_1_t = self.binary_terms(BinaryOp::Add, a_t, one)?;
            let a_plus_1_b_t = self.binary_terms(BinaryOp::Mul, a_plus_1_t, b_t)?;
            let a1_b_t = self.binary_terms(BinaryOp::Mul, a1_t, b_t)?;
            let ab_plus_b = self.binary_terms(BinaryOp::Add, ab_t, b_t)?;
            let ab_plus_one_b = self.binary_terms(BinaryOp::Add, ab_t, one_b_t)?;
            let r_plus_b = self.binary_terms(BinaryOp::Add, r_t, b_t)?;

            let one_left = self.constant(mul_laws.int_mul_one_left);
            let eq_1b = self.app(one_left, b_t);
            let sym_1b = self.symmetry(int, one_b_t, b_t, eq_1b);
            let e1 = self.cong_int_binary(BinaryOp::Add, true, ab_t, b_t, one_b_t, sym_1b)?;
            let distrib_fn = self.constant(mul_laws.int_mul_distrib_add_right);
            let distrib = self.arena.apply_arguments(distrib_fn, &[a_t, one, b_t]);
            let e2 = self.symmetry(int, a_plus_1_b_t, ab_plus_one_b, distrib);
            let e3 = self.cong_int_binary(BinaryOp::Mul, false, b_t, a_plus_1_t, a1_t, eq_succ)?;
            let sym_rb = self.symmetry(int, r_plus_b, r1_t, eq_rb);
            let e4 = self.transitivity(int, a1_b_t, r1_t, r_plus_b, eq_a1b, sym_rb);
            let t12 = self.transitivity(int, ab_plus_b, ab_plus_one_b, a_plus_1_b_t, e1, e2);
            let t123 = self.transitivity(int, ab_plus_b, a_plus_1_b_t, a1_b_t, t12, e3);
            let e_add = self.transitivity(int, ab_plus_b, a1_b_t, r_plus_b, t123, e4);

            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
            let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
            let sub_ab = self.binary_terms(BinaryOp::Sub, ab_plus_b, b_t)?;
            let sub_r = self.binary_terms(BinaryOp::Sub, r_plus_b, b_t)?;
            let cancel_l = self.arena.apply_binary(sub_cancel, ab_t, b_t);
            let sym_cancel_l = self.symmetry(int, sub_ab, ab_t, cancel_l);
            let sub_cong =
                self.cong_int_binary(BinaryOp::Sub, false, b_t, ab_plus_b, r_plus_b, e_add)?;
            let cancel_r = self.arena.apply_binary(sub_cancel, r_t, b_t);
            let p1 = self.transitivity(int, ab_t, sub_ab, sub_r, sym_cancel_l, sub_cong);
            let proof = self.transitivity(int, ab_t, sub_r, r_t, p1, cancel_r);
            return Ok((a_t, r_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (ah, ra) = a.div_rem(&two).expect("divide by 2");
        let (ah_t, rh_t, eh) = self.rem_eval_mul_applied_big_inner(&ah, b, b_t, false)?;
        if ra.is_zero() {
            let a_t = self.app(dbl, ah_t);
            let r_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let er = self.refl(int, r_t);
            let head = self.constant(div_laws.int_mul_step_double);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, ea, er, eh]);
            Ok((a_t, r_t, proof))
        } else {
            let a_t = self.app(odd, ah_t);
            let drh = ah.mul(b).mul(&two);
            let drh_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let ed = self.refl(int, drh_t);
            let (_, _, r_t, er) = self.rem_eval_add_applied_big_inner(&drh, b)?;
            let head = self.constant(div_laws.int_mul_step_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, drh_t, ea, ed, eh, er]);
            Ok((a_t, r_t, proof))
        }
    }

    /// Prove `Id Int (int_mul a_term b_term) r_term` for arbitrary signed `BigInt`s without assumptions.
    pub(super) fn rem_eval_mul_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, mul_laws, _, _) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let neg_fn = self.constant(core.int_neg);
        let a_abs = a.abs();
        let b_abs = b.abs();
        let b_app = self.rem_applied_big(&b_abs)?;
        if a.is_negative() && b.is_zero() {
            let a_app = self.rem_applied_big(&a_abs)?;
            let neg_a = self.app(neg_fn, a_app);
            let head = self.constant(mul_laws.int_mul_zero_right);
            return Ok(self.app(head, neg_a));
        }
        if b.is_negative() && a.is_zero() {
            let neg_b = self.app(neg_fn, b_app);
            let head = self.constant(mul_laws.int_mul_zero_left);
            return Ok(self.app(head, neg_b));
        }
        let (a_app, r_app, pos_eq) =
            self.rem_eval_mul_applied_big_inner(&a_abs, &b_abs, b_app, true)?;
        let ab_pos = self.binary_terms(BinaryOp::Mul, a_app, b_app)?;
        match (a.is_negative(), b.is_negative()) {
            (false, false) => Ok(pos_eq),
            (true, false) => {
                let neg_a = self.app(neg_fn, a_app);
                let s0 = self.binary_terms(BinaryOp::Mul, neg_a, b_app)?;
                let s1 = self.app(neg_fn, ab_pos);
                let s2 = self.app(neg_fn, r_app);
                let mul_neg_l = self.constant(mul_laws.int_mul_neg_left);
                let e1 = self.arena.apply_binary(mul_neg_l, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, ab_pos, r_app, pos_eq, base, body)
                };
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (false, true) => {
                let neg_b = self.app(neg_fn, b_app);
                let s0 = self.binary_terms(BinaryOp::Mul, a_app, neg_b)?;
                let s1 = self.app(neg_fn, ab_pos);
                let s2 = self.app(neg_fn, r_app);
                let mul_neg_r = self.constant(mul_laws.int_mul_neg_right);
                let e1 = self.arena.apply_binary(mul_neg_r, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, ab_pos, r_app, pos_eq, base, body)
                };
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (true, true) => {
                let neg_a = self.app(neg_fn, a_app);
                let neg_b = self.app(neg_fn, b_app);
                let a_nb = self.binary_terms(BinaryOp::Mul, a_app, neg_b)?;
                let neg_ab = self.app(neg_fn, ab_pos);
                let s0 = self.binary_terms(BinaryOp::Mul, neg_a, neg_b)?;
                let s1 = self.app(neg_fn, a_nb);
                let s2 = self.app(neg_fn, neg_ab);
                let mul_neg_l = self.constant(mul_laws.int_mul_neg_left);
                let e1 = self.arena.apply_binary(mul_neg_l, a_app, neg_b);
                let mul_neg_r = self.constant(mul_laws.int_mul_neg_right);
                let inner = self.arena.apply_binary(mul_neg_r, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, a_nb, neg_ab, inner, base, body)
                };
                let neg_neg = self.constant(order.int_neg_neg);
                let e3 = self.app(neg_neg, ab_pos);
                let t12 = self.transitivity(int, s0, s1, s2, e1, e2);
                let t34 = self.transitivity(int, s2, ab_pos, r_app, e3, pos_eq);
                Ok(self.transitivity(int, s0, s2, r_app, t12, t34))
            }
        }
    }

    /// Prove `Id Int (int_sub applied_signed(c) int_one) applied_signed(c - 1)` for `c <= 0`.
    fn rem_nonpos_sub_one_eq(&mut self, c: &BigInt) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let neg_one = self.app(neg_fn, one);
        if c.is_zero() {
            let head = self.constant(order.int_add_zero_left);
            return Ok(self.app(head, neg_one));
        }
        let k = c.abs();
        let k1 = k.add(&BigInt::from_u64(1));
        let k_app = self.rem_applied_big(&k)?;
        let k1_app = self.rem_applied_big(&k1)?;
        let neg_k = self.app(neg_fn, k_app);
        let k_plus_1 = self.binary_terms(BinaryOp::Add, k_app, one)?;
        let s0 = self.binary_terms(BinaryOp::Add, neg_k, neg_one)?;
        let s1 = self.app(neg_fn, k_plus_1);
        let s2 = self.app(neg_fn, k1_app);
        let neg_add_fn = self.constant(order.int_neg_add);
        let neg_add_app = self.arena.apply_binary(neg_add_fn, k_app, one);
        let e1 = self.symmetry(int, s1, s0, neg_add_app);
        let succ_eq = self.rem_succ_applied_big(&k)?;
        let e2 = {
            let shifted = shift(&mut self.arena, s1, 0, 2);
            let v1 = self.var(1);
            let nv1 = self.app(neg_fn, v1);
            let body = self.id(int, shifted, nv1);
            let base = self.refl(int, s1);
            self.id_elim(int, k_plus_1, k1_app, succ_eq, base, body)
        };
        Ok(self.transitivity(int, s0, s1, s2, e1, e2))
    }

    /// Derive `c * y <= c * x` from `x <= y` and `c <= -1`.
    fn int_mul_le_anti_left(
        &mut self,
        c: TermHandle,
        x: TermHandle,
        y: TermHandle,
        x_le_y: TermHandle,
        c_le_neg1: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
        let anti_fn = self.constant(mul_laws.int_mul_antitone_neg);
        let yc_le_xc = self
            .arena
            .apply_arguments(anti_fn, &[x, y, c, x_le_y, c_le_neg1]);
        let comm_fn = self.constant(mul_laws.int_mul_comm);
        let yc = self.binary_terms(BinaryOp::Mul, y, c)?;
        let cy = self.binary_terms(BinaryOp::Mul, c, y)?;
        let xc = self.binary_terms(BinaryOp::Mul, x, c)?;
        let cx = self.binary_terms(BinaryOp::Mul, c, x)?;
        let comm_yc = self.arena.apply_binary(comm_fn, y, c);
        let comm_xc = self.arena.apply_binary(comm_fn, x, c);
        let s1 = self.ord_subst(false, true, yc, cy, xc, comm_yc, yc_le_xc)?;
        self.ord_subst(false, false, xc, cx, cy, comm_xc, s1)
    }

    /// Derive a `BoundRoute::DirectShift` bound (`ExactIntegerShiftLeft` or
    /// `ExactIntegerShiftRight`) directly in the checked mathematical kernel using
    /// `int_pow2_mono`, `int_mul_le_mono_*`, and `int_floor_div_{lower,upper}`.
    pub(super) fn direct_shift_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        let (value_type, count_type, value, count, left_shift) = match &witness.target {
            ScalarTerm::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => (
                *value_type,
                *count_type,
                value.as_ref(),
                count.as_ref(),
                true,
            ),
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => (
                *value_type,
                *count_type,
                value.as_ref(),
                count.as_ref(),
                false,
            ),
            _ => return Ok(None),
        };
        if value != &witness.root || !value_type.is_computational() {
            return Ok(None);
        }
        let Some(bits) = value_type.bits() else {
            return Ok(None);
        };

        // Unpack `root_bound` conjunction into `(prop, ev)` parts.
        let parts: Vec<(&Proposition, TermHandle)> = match root_bound {
            Proposition::Conjunction(ps) if ps.len() == 1 => vec![(&ps[0], root_ev)],
            Proposition::Conjunction(ps) if ps.len() >= 2 => {
                let mut out = Vec::with_capacity(ps.len());
                let mut rest = root_ev;
                for (i, p) in ps.iter().enumerate() {
                    if i + 1 < ps.len() {
                        out.push((p, self.fst(rest)));
                        rest = self.snd(rest);
                    } else {
                        out.push((p, rest));
                    }
                }
                out
            }
            _ => vec![(root_bound, root_ev)],
        };

        let mut val_bound: Option<(bool, BigInt, TermHandle, TermHandle)> = None;
        let mut exact_count: Option<(BigInt, TermHandle, &Proposition, TermHandle)> = None;
        let mut count_lo: Option<(BigInt, TermHandle, TermHandle)> = None;
        let mut count_hi: Option<(BigInt, TermHandle, TermHandle)> = None;

        for (part, ev) in &parts {
            match part {
                Proposition::LessOrEqual(l, r) if r == &witness.root => {
                    let Some((ty, v)) = l.integer_big() else {
                        return Ok(None);
                    };
                    if ty != value_type || val_bound.is_some() {
                        return Ok(None);
                    }
                    let lt = self.fixed_scalar_term(l)?;
                    val_bound = Some((true, v, lt, *ev));
                }
                Proposition::LessOrEqual(l, r) if l == &witness.root => {
                    let Some((ty, v)) = r.integer_big() else {
                        return Ok(None);
                    };
                    if ty != value_type || val_bound.is_some() {
                        return Ok(None);
                    }
                    let rt = self.fixed_scalar_term(r)?;
                    val_bound = Some((false, v, rt, *ev));
                }
                Proposition::Equal(l, r) if l == count || r == count => {
                    let lit = if l == count { r } else { l };
                    let Some((ty, v)) = lit.integer_big() else {
                        return Ok(None);
                    };
                    if ty != count_type || exact_count.is_some() {
                        return Ok(None);
                    }
                    let lt = self.fixed_scalar_term(lit)?;
                    exact_count = Some((v, lt, *part, *ev));
                }
                Proposition::LessOrEqual(l, r) if r == count => {
                    let Some((ty, v)) = l.integer_big() else {
                        return Ok(None);
                    };
                    if ty != count_type || v.is_negative() {
                        return Ok(None);
                    }
                    if count_lo.as_ref().is_none_or(|(prior, _, _)| *prior < v) {
                        let lt = self.fixed_scalar_term(l)?;
                        count_lo = Some((v, lt, *ev));
                    }
                }
                Proposition::LessOrEqual(l, r) if l == count => {
                    let Some((ty, v)) = r.integer_big() else {
                        return Ok(None);
                    };
                    if ty != count_type || count_hi.is_some() {
                        return Ok(None);
                    }
                    let rt = self.fixed_scalar_term(r)?;
                    count_hi = Some((v, rt, *ev));
                }
                _ => return Ok(None),
            }
        }

        let Some((root_is_lower, bound_val, bound_t, val_ev)) = val_bound else {
            return Ok(None);
        };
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
            let Some(c_u64) = emb.to_u64() else {
                return Ok(None);
            };
            let Ok(c_u32) = u32::try_from(c_u64) else {
                return Ok(None);
            };
            let refl = self.le_refl(count_t)?;
            (c_u32, refl, c_u32, refl)
        } else if let Some((val, lit_t, eq_prop, eq_ev)) = exact_count {
            if count_hi.is_some() {
                return Ok(None);
            }
            let Some(c_u64) = val.to_u64() else {
                return Ok(None);
            };
            let Ok(c_u32) = u32::try_from(c_u64) else {
                return Ok(None);
            };
            let Some(eq_lc) = self.directed_prop_eq(eq_prop, eq_ev, lit_t, count_t)? else {
                return Ok(None);
            };
            let Some(eq_cl) = self.directed_prop_eq(eq_prop, eq_ev, count_t, lit_t)? else {
                return Ok(None);
            };
            let eq_to_le = self.constant(order.int_eq_to_le);
            let le1 = self
                .arena
                .apply_arguments(eq_to_le, &[lit_t, count_t, eq_lc]);
            let le2 = self
                .arena
                .apply_arguments(eq_to_le, &[count_t, lit_t, eq_cl]);
            (c_u32, le1, c_u32, le2)
        } else {
            let (lo_v, lo_ev) = if let Some((v, _, ev)) = count_lo {
                (v, ev)
            } else if count_type.sign() == IntegerSign::Unsigned {
                let (ep, ev) = self.carrier_bound(count, true, &count_type)?;
                let Some((_, v)) = ep.integer_big() else {
                    return Ok(None);
                };
                (v, ev)
            } else {
                return Ok(None);
            };
            let (hi_v, hi_ev) = if let Some((v, _, ev)) = count_hi {
                (v, ev)
            } else {
                let (ep, ev) = self.carrier_bound(count, false, &count_type)?;
                let Some((_, v)) = ep.integer_big() else {
                    return Ok(None);
                };
                (v, ev)
            };
            let (Some(lo_u64), Some(hi_u64)) = (lo_v.to_u64(), hi_v.to_u64()) else {
                return Ok(None);
            };
            let (Ok(lo_u32), Ok(hi_u32)) = (u32::try_from(lo_u64), u32::try_from(hi_u64)) else {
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
        let (c_max_t, _, pow_cmax_eq) = self.pow2_binary_literal_eq(u64::from(c_max_u32))?;
        let d_min_val = BigInt::from_u64(1).shl_bits(c_min_u32 as usize);
        let d_max_val = BigInt::from_u64(1).shl_bits(c_max_u32 as usize);
        let d_min_t = self.math_literal(d_min_val.clone())?;
        let d_max_t = self.math_literal(d_max_val.clone())?;
        let d_t = self.pow2_term(count_t)?;
        let pow_cmin_t = self.pow2_term(c_min_t)?;
        let pow_cmax_t = self.pow2_term(c_max_t)?;
        let pow_mono = self.constant(pow2.int_pow2_mono);
        let raw_lo_pow = self
            .arena
            .apply_arguments(pow_mono, &[c_min_t, count_t, z_le_cmin, c_min_le_count]);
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
        let raw_hi_pow = self
            .arena
            .apply_arguments(pow_mono, &[count_t, c_max_t, z_le_count, count_le_c_max]);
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
        let lt_to_le = self.constant(order.int_lt_to_le);
        let z_le_d = self.arena.apply_arguments(lt_to_le, &[zero_t, d_t, z_lt_d]);

        if left_shift {
            // Goal is `IntegerMathLessOrEqual(lit, shifted)` or `IntegerMathLessOrEqual(shifted, lit)`.
            let (goal_lower, goal_lit_t, goal_shift_t) = match goal {
                Proposition::IntegerMathLessOrEqual(l, r) if root_is_lower => {
                    (true, self.math_term(l)?, self.math_term(r)?)
                }
                Proposition::IntegerMathLessOrEqual(l, r) if !root_is_lower => {
                    (false, self.math_term(r)?, self.math_term(l)?)
                }
                _ => return Ok(None),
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

            // Step 1: `bound * d <= val * d` (if lower) or `val * d <= bound * d` (if upper).
            let mono_r = self.constant(mul_laws.int_mul_le_mono_right);
            let step1 = if goal_lower {
                self.arena
                    .apply_arguments(mono_r, &[bound_t, val_t, d_t, z_le_d, val_ev])
            } else {
                self.arena
                    .apply_arguments(mono_r, &[val_t, bound_t, d_t, z_le_d, val_ev])
            };

            // Step 2: compare `bound * d_ch` with `bound * d`.
            let step2 = if !bound_val.is_negative() {
                let Some(z_le_b) = self.big_le_numeral(&zero_big, &bound_val)? else {
                    return Ok(None);
                };
                let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                if goal_lower {
                    self.arena
                        .apply_arguments(mono_l, &[bound_t, d_min_t, d_t, z_le_b, d_min_le_d])
                } else {
                    self.arena
                        .apply_arguments(mono_l, &[bound_t, d_t, d_max_t, z_le_b, d_le_d_max])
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
                && value
                    .integer_big()
                    .is_some_and(|(_, v)| v == BigInt::from_u64(1))
            {
                let one_left = self.constant(mul_laws.int_mul_one_left);
                let eq_1d = self.app(one_left, d_t);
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
            if self.arena.structurally_equal(shifted_t, goal_lit_t) {
                return Ok(Some(with_target));
            }
            return Ok(None);
        }

        // Right shift: goal is `LessOrEqual(lit, target)` or `LessOrEqual(target, lit)`.
        let (goal_lower, goal_lit) = match goal {
            Proposition::LessOrEqual(l, r) if r == &witness.target && root_is_lower => (true, l),
            Proposition::LessOrEqual(l, r) if l == &witness.target && !root_is_lower => (false, r),
            _ => return Ok(None),
        };
        let Some((g_ty, g_val)) = goal_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != value_type {
            return Ok(None);
        }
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
            // Need `k * d <= val_t`, then `int_floor_div_lower`.
            let kd_t = self.binary_terms(BinaryOp::Mul, k_t, d_t)?;
            let kd_ch_t = self.binary_terms(BinaryOp::Mul, k_t, d_ch_t)?;
            let kd_le_kdch = if !k_val.is_negative() {
                // `k >= 0`, `chosen = c_max`, `d <= d_max` => `k * d <= k * d_max`.
                let Some(z_le_k) = self.big_le_numeral(&zero_big, &k_val)? else {
                    return Ok(None);
                };
                let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                self.arena
                    .apply_arguments(mono_l, &[k_t, d_t, d_max_t, z_le_k, d_le_d_max])
            } else {
                // `k < 0`, `chosen = c_min`, `d_min <= d` => `k * d <= k * d_min`.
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
            let head = self.constant(floor_div.int_floor_div_lower);
            self.arena
                .apply_arguments(head, &[val_t, d_t, k_t, z_lt_d, kd_le_val])
        } else {
            // Need `val_t < (k + 1) * d`, then `int_floor_div_upper`.
            let one_big = BigInt::from_u64(1);
            let one_t = self.constant(core.int_one);
            let k1_val = k_val.add(&one_big);
            let k1_t = self.math_literal(k1_val.clone())?;
            let k_add_1 = self.binary_terms(BinaryOp::Add, k_t, one_t)?;
            let k1_d_t = self.binary_terms(BinaryOp::Mul, k1_t, d_t)?;
            let k1_dch_t = self.binary_terms(BinaryOp::Mul, k1_t, d_ch_t)?;
            let k1dch_le_k1d = if !k1_val.is_negative() {
                // `k + 1 >= 0`, `chosen = c_min`, `d_min <= d` => `(k+1)*d_min <= (k+1)*d`.
                let Some(z_le_k1) = self.big_le_numeral(&zero_big, &k1_val)? else {
                    return Ok(None);
                };
                let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                self.arena
                    .apply_arguments(mono_l, &[k1_t, d_min_t, d_t, z_le_k1, d_min_le_d])
            } else {
                // `k + 1 < 0`, `chosen = c_max`, `d <= d_max` => `(k+1)*d_max <= (k+1)*d`.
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
            // Rewrite `k1_t * d_t` to `(k_t + 1) * d_t` via `rem_eval_add_big(&k_val, &1)`.
            let add1_eq = self.rem_eval_add_big(&k_val, &one_big)?;
            let sym_add1 = self.symmetry(int, k_add_1, k1_t, add1_eq);
            let kadd1_d_t = self.binary_terms(BinaryOp::Mul, k_add_1, d_t)?;
            let mul_fn = self.constant(core.int_mul);
            let eq_k1d = {
                let shifted_l = shift(&mut self.arena, k1_d_t, 0, 2);
                let shifted_d = shift(&mut self.arena, d_t, 0, 2);
                let v1 = self.var(1);
                let rhs = self.arena.apply_binary(mul_fn, v1, shifted_d);
                let body = self.id(int, shifted_l, rhs);
                let base = self.refl(int, k1_d_t);
                self.id_elim(int, k1_t, k_add_1, sym_add1, base, body)
            };
            let val_lt_kadd1_d =
                self.ord_subst(true, false, k1_d_t, kadd1_d_t, val_t, eq_k1d, val_lt_k1d)?;
            let head = self.constant(floor_div.int_floor_div_upper);
            self.arena
                .apply_arguments(head, &[val_t, d_t, k_t, z_lt_d, val_lt_kadd1_d])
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
    pub(super) fn direct_multiply_bound_evidence(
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
        let (scalar_type, left, right, policy) = match &witness.target {
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } => (scalar_type, left, right, MulPolicy::Exact),
            ScalarTerm::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (scalar_type, left, right, MulPolicy::Saturating)
            }
            ScalarTerm::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (scalar_type, left, right, MulPolicy::Wrapping)
            }
            _ => return Ok(None),
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_val, g_t, goal_prod_t) = match goal {
            Proposition::IntegerMathLessOrEqual(lhs, rhs) if policy == MulPolicy::Exact => {
                if matches!(rhs, IntegerMathTerm::Multiply(..))
                    && let Some(val) = eval_closed_math(lhs)?
                {
                    (true, val, self.math_term(lhs)?, self.math_term(rhs)?)
                } else if matches!(lhs, IntegerMathTerm::Multiply(..))
                    && let Some(val) = eval_closed_math(rhs)?
                {
                    (false, val, self.math_term(rhs)?, self.math_term(lhs)?)
                } else {
                    return Ok(None);
                }
            }
            Proposition::LessOrEqual(lhs, rhs) => {
                if rhs == &witness.target
                    && let Some((ty, val)) = lhs.integer_big()
                    && ty == *scalar_type
                {
                    (
                        true,
                        val,
                        self.fixed_scalar_term(lhs)?,
                        self.fixed_scalar_term(rhs)?,
                    )
                } else if lhs == &witness.target
                    && let Some((ty, val)) = rhs.integer_big()
                    && ty == *scalar_type
                {
                    (
                        false,
                        val,
                        self.fixed_scalar_term(rhs)?,
                        self.fixed_scalar_term(lhs)?,
                    )
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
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
        let (core, _, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let a = self.fixed_scalar_term(left)?;
        let b = self.fixed_scalar_term(right)?;
        let prod = self.binary_terms(BinaryOp::Mul, a, b)?;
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
            // Reject out-of-range or mismatched wrapping goals before proving
            // the four corner products (which can involve wide carrier bounds).
            let (Some(lo), Some(hi)) = (scalar_type.minimum_big(), scalar_type.maximum_big())
            else {
                return Ok(None);
            };
            if min_val < lo || max_val > hi {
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
            let mut lower_evs = Vec::with_capacity(4);
            let mut upper_evs = Vec::with_capacity(4);
            let mut seen: Vec<(TermHandle, TermHandle, TermHandle, TermHandle)> =
                Vec::with_capacity(4);
            for ((xv, xt, yv, yt), pv) in corners.into_iter().zip(pvs.iter()) {
                if let Some(&(_, _, lev, uev)) = seen
                    .iter()
                    .find(|&&(cxt, cyt, _, _)| cxt == xt && cyt == yt)
                {
                    lower_evs.push(lev);
                    upper_evs.push(uev);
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
                seen.push((xt, yt, lev, uev));
                lower_evs.push(lev);
                upper_evs.push(uev);
            }
            let lo_head = self.constant(div_laws.int_mul_interval_lower);
            let hi_head = self.constant(div_laws.int_mul_interval_upper);
            let min_le_prod = self.arena.apply_arguments(
                lo_head,
                &[
                    a,
                    b,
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
            let prod_le_max = self.arena.apply_arguments(
                hi_head,
                &[
                    a,
                    b,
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
            return if lower {
                self.ord_subst(false, false, prod, wrapped, g_t, sym_wrap, min_le_prod)
                    .map(Some)
            } else {
                self.ord_subst(false, true, prod, wrapped, g_t, sym_wrap, prod_le_max)
                    .map(Some)
            };
        }
        let (raw_val, raw_t, sat_bounds) = if policy == MulPolicy::Saturating {
            let ep = if lower {
                pvs.iter().min()
            } else {
                pvs.iter().max()
            }
            .expect("four product corners")
            .clone();
            let (Some(lo), Some(hi)) = (scalar_type.minimum_big(), scalar_type.maximum_big())
            else {
                return Ok(None);
            };
            let clamped = if ep < lo {
                &lo
            } else if ep > hi {
                &hi
            } else {
                &ep
            };
            if clamped != &g_val {
                return Ok(None);
            }
            let lo_t = self.math_literal(lo.clone())?;
            let hi_t = self.math_literal(hi.clone())?;
            let clamped_prod = self.clamp_range_term(lo_t, hi_t, prod)?;
            if !self.arena.structurally_equal(goal_prod_t, clamped_prod) {
                return Ok(None);
            }
            let ep_t = self.math_literal(ep.clone())?;
            (ep, ep_t, Some((lo, hi, lo_t, hi_t, clamped_prod)))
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
        let mut corner_evs = Vec::with_capacity(4);
        let mut seen: Vec<(TermHandle, TermHandle, TermHandle)> = Vec::with_capacity(4);
        for ((xv, xt, yv, yt), pv) in corners.into_iter().zip(pvs.iter()) {
            if let Some(&(_, _, ev)) = seen.iter().find(|&&(cxt, cyt, _)| cxt == xt && cyt == yt) {
                corner_evs.push(ev);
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
            seen.push((xt, yt, ev));
            corner_evs.push(ev);
        }
        let head = self.constant(if lower {
            div_laws.int_mul_interval_lower
        } else {
            div_laws.int_mul_interval_upper
        });
        let raw_ev = self.arena.apply_arguments(
            head,
            &[
                a,
                b,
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
        let Some((lo, hi, lo_t, hi_t, clamped_prod)) = sat_bounds else {
            return Ok(Some(raw_ev));
        };
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let mono = self.constant(clamp.int_clamp_range_mono);
        let clamped_raw = self.clamp_range_term(lo_t, hi_t, raw_t)?;
        let mono_ev = if lower {
            self.arena
                .apply_arguments(mono, &[lo_t, hi_t, raw_t, prod, raw_ev])
        } else {
            self.arena
                .apply_arguments(mono, &[lo_t, hi_t, prod, raw_t, raw_ev])
        };
        let Some((clamped_val, clamped_t, eq_clamp)) =
            self.clamp_range_numeral_eq(&lo, &hi, &raw_val)?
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
    pub(super) fn direct_quotient_bound_evidence(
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
        let (scalar_type, left, right, kind) = match &witness.target {
            ScalarTerm::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            } => (scalar_type, left, right, QuotKind::Exact),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            } => (
                scalar_type,
                left,
                right,
                if scalar_type.sign() == IntegerSign::Signed
                    && scalar_type.is_computational()
                    && scalar_type.bits().is_some()
                {
                    QuotKind::SignedWrap
                } else {
                    QuotKind::Exact
                },
            ),
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            } => (
                scalar_type,
                left,
                right,
                if scalar_type.sign() == IntegerSign::Signed
                    && scalar_type.is_computational()
                    && scalar_type.bits().is_some()
                {
                    QuotKind::SignedSat
                } else {
                    QuotKind::Exact
                },
            ),
            _ => return Ok(None),
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_lit) = match goal {
            Proposition::LessOrEqual(lit, target) if target == &witness.target => (true, lit),
            Proposition::LessOrEqual(target, lit) if target == &witness.target => (false, lit),
            _ => return Ok(None),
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
        let a = self.fixed_scalar_term(left)?;
        let b = self.fixed_scalar_term(right)?;
        let c_t = self.fixed_scalar_term(g_lit)?;
        let Some(quot_ord) = self.direct_quotient_core_bound(
            lower,
            &c_val,
            c_t,
            a,
            b,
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
                let (Some(lo), Some(hi)) = (scalar_type.minimum_big(), scalar_type.maximum_big())
                else {
                    return Ok(None);
                };
                let (core, _, wrap_laws) = self.integer_wrap_laws()?;
                let int = self.constant(core.int);
                let lo_t = self.math_literal(lo.clone())?;
                let hi_t = self.math_literal(hi.clone())?;
                let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                let mod_t = self.math_literal(modulus.clone())?;
                let Some(lo_le_q) = self.direct_quotient_core_bound(
                    true,
                    &lo,
                    lo_t,
                    a,
                    b,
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
                    &hi,
                    hi_t,
                    a,
                    b,
                    (&left_lo, left_lo_t, left_lo_ev),
                    (&left_hi, left_hi_t, left_hi_ev),
                    (&right_lo, right_lo_t, right_lo_ev),
                    (&right_hi, right_hi_t, right_hi_ev),
                )?
                else {
                    return Ok(None);
                };
                let quot_t = self.int_quot_terms(a, b)?;
                let lom_val = lo.add(&modulus);
                let lom_lit_t = self.math_literal(lom_val.clone())?;
                let lom_expr_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
                let lom_eq = self.rem_eval_add_big(&lo, &modulus)?;
                let sym_lom = self.symmetry(int, lom_expr_t, lom_lit_t, lom_eq);
                let Some(hi_lt_lom_lit) = self.big_lt_numeral(&hi, &lom_val)? else {
                    return Ok(None);
                };
                let hi_lt_lom = self.ord_subst(
                    true,
                    false,
                    lom_lit_t,
                    lom_expr_t,
                    hi_t,
                    sym_lom,
                    hi_lt_lom_lit,
                )?;
                let q_lt_lom =
                    self.ord_trans(false, true, quot_t, hi_t, lom_expr_t, q_le_hi, hi_lt_lom)?;
                let wrap_id = self.constant(wrap_laws.int_wrap_range_id);
                let wrap_eq = self
                    .arena
                    .apply_arguments(wrap_id, &[lo_t, mod_t, quot_t, lo_le_q, q_lt_lom]);
                let wrap_t = self.wrap_range_term(lo_t, mod_t, quot_t)?;
                let sym_wrap = self.symmetry(int, wrap_t, quot_t, wrap_eq);
                self.ord_subst(false, !lower, quot_t, wrap_t, c_t, sym_wrap, quot_ord)
                    .map(Some)
            }
            QuotKind::SignedSat => {
                let (Some(lo), Some(hi)) = (scalar_type.minimum_big(), scalar_type.maximum_big())
                else {
                    return Ok(None);
                };
                let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                let lo_t = self.math_literal(lo.clone())?;
                let hi_t = self.math_literal(hi.clone())?;
                let quot_t = self.int_quot_terms(a, b)?;
                let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                let clamped_ord = if lower {
                    self.arena
                        .apply_arguments(mono_clamp, &[lo_t, hi_t, c_t, quot_t, quot_ord])
                } else {
                    self.arena
                        .apply_arguments(mono_clamp, &[lo_t, hi_t, quot_t, c_t, quot_ord])
                };
                let Some((clamped_val, clamped_t, clamped_eq)) =
                    self.clamp_range_numeral_eq(&lo, &hi, &c_val)?
                else {
                    return Ok(None);
                };
                if clamped_val != c_val {
                    return Ok(None);
                }
                let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                let clamp_c_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, c_t]);
                let clamp_q_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, quot_t]);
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
    fn direct_quotient_core_bound(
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
        let (core, _, mul_laws, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let mul_fn = self.constant(core.int_mul);
        let neg_one = self.app(neg_fn, one);
        if right_pos {
            let Some(one_le_rlo) = self.big_le_numeral(&one_big, right_lo)? else {
                return Ok(None);
            };
            let one_le_b =
                self.ord_trans(false, false, one, right_lo_t, b, one_le_rlo, right_lo_ev)?;
            if !lower {
                if c_val.is_negative() {
                    // a <= left_hi <= c * right_hi <= c * b
                    let prod = c_val.mul(right_hi);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(hi_le_prod) = self.big_le_numeral(left_hi, &prod)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(c_val, right_hi)?;
                    let c_rhi = self.binary_terms(BinaryOp::Mul, c_t, right_hi_t)?;
                    let sym_eq = self.symmetry(int, c_rhi, prod_t, mul_eq);
                    let hi_le_crhi =
                        self.ord_subst(false, false, prod_t, c_rhi, left_hi_t, sym_eq, hi_le_prod)?;
                    let Some(c_le_n1) = self.big_le_numeral(c_val, &neg_one_big)? else {
                        return Ok(None);
                    };
                    let crhi_le_cb =
                        self.int_mul_le_anti_left(c_t, b, right_hi_t, right_hi_ev, c_le_n1)?;
                    let cb = self.binary_terms(BinaryOp::Mul, c_t, b)?;
                    let a_le_crhi =
                        self.ord_trans(false, false, a, left_hi_t, c_rhi, left_hi_ev, hi_le_crhi)?;
                    let a_le_cb =
                        self.ord_trans(false, false, a, c_rhi, cb, a_le_crhi, crhi_le_cb)?;
                    let head = self.constant(div_laws.int_quot_bound_pos_upper);
                    Ok(Some(
                        self.arena
                            .apply_arguments(head, &[b, a, c_t, one_le_b, a_le_cb]),
                    ))
                } else {
                    // 0 <= c, a <= left_hi < (c + 1) * right_lo <= (c + 1) * b
                    let Some(zero_le_c) = self.big_le_numeral(&zero_big, c_val)? else {
                        return Ok(None);
                    };
                    let c1 = c_val.add(&one_big);
                    let c1_t = self.math_literal(c1.clone())?;
                    let Some(zero_le_c1) = self.big_le_numeral(&zero_big, &c1)? else {
                        return Ok(None);
                    };
                    let prod = c1.mul(right_lo);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(hi_lt_prod) = self.big_lt_numeral(left_hi, &prod)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&c1, right_lo)?;
                    let c1_rlo = self.binary_terms(BinaryOp::Mul, c1_t, right_lo_t)?;
                    let sym_eq = self.symmetry(int, c1_rlo, prod_t, mul_eq);
                    let hi_lt_c1rlo =
                        self.ord_subst(true, false, prod_t, c1_rlo, left_hi_t, sym_eq, hi_lt_prod)?;
                    let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                    let c1rlo_le_c1b = self
                        .arena
                        .apply_arguments(mono_l, &[c1_t, right_lo_t, b, zero_le_c1, right_lo_ev]);
                    let c1_b = self.binary_terms(BinaryOp::Mul, c1_t, b)?;
                    let a_lt_c1rlo =
                        self.ord_trans(false, true, a, left_hi_t, c1_rlo, left_hi_ev, hi_lt_c1rlo)?;
                    let a_lt_c1b =
                        self.ord_trans(true, false, a, c1_rlo, c1_b, a_lt_c1rlo, c1rlo_le_c1b)?;
                    let c_plus_1 = self.binary_terms(BinaryOp::Add, c_t, one)?;
                    let c_plus_1_b = self.binary_terms(BinaryOp::Mul, c_plus_1, b)?;
                    let succ_eq = self.rem_succ_applied_big(c_val)?;
                    let sym_succ = self.symmetry(int, c_plus_1, c1_t, succ_eq);
                    let mul_c1_eq = {
                        let shifted_kb = shift(&mut self.arena, c1_b, 0, 2);
                        let shifted_b = shift(&mut self.arena, b, 0, 2);
                        let v1 = self.var(1);
                        let v1_b = self.arena.apply_binary(mul_fn, v1, shifted_b);
                        let body = self.id(int, shifted_kb, v1_b);
                        let base = self.refl(int, c1_b);
                        self.id_elim(int, c1_t, c_plus_1, sym_succ, base, body)
                    };
                    let a_lt_expr =
                        self.ord_subst(true, false, c1_b, c_plus_1_b, a, mul_c1_eq, a_lt_c1b)?;
                    let head = self.constant(div_laws.int_quot_bound_pos_upper_strict);
                    Ok(Some(self.arena.apply_arguments(
                        head,
                        &[b, a, c_t, zero_le_c, one_le_b, a_lt_expr],
                    )))
                }
            } else if *c_val > zero_big {
                // c * b <= c * right_hi <= left_lo <= a
                let Some(zero_le_c) = self.big_le_numeral(&zero_big, c_val)? else {
                    return Ok(None);
                };
                let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                let cb_le_crhi = self
                    .arena
                    .apply_arguments(mono_l, &[c_t, b, right_hi_t, zero_le_c, right_hi_ev]);
                let prod = c_val.mul(right_hi);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(prod_le_lo) = self.big_le_numeral(&prod, left_lo)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(c_val, right_hi)?;
                let c_rhi = self.binary_terms(BinaryOp::Mul, c_t, right_hi_t)?;
                let sym_eq = self.symmetry(int, c_rhi, prod_t, mul_eq);
                let crhi_le_lo =
                    self.ord_subst(false, true, prod_t, c_rhi, left_lo_t, sym_eq, prod_le_lo)?;
                let cb = self.binary_terms(BinaryOp::Mul, c_t, b)?;
                let cb_le_lo =
                    self.ord_trans(false, false, cb, c_rhi, left_lo_t, cb_le_crhi, crhi_le_lo)?;
                let cb_le_a =
                    self.ord_trans(false, false, cb, left_lo_t, a, cb_le_lo, left_lo_ev)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower);
                Ok(Some(
                    self.arena
                        .apply_arguments(head, &[b, a, c_t, one_le_b, cb_le_a]),
                ))
            } else {
                // c <= 0, (c - 1) * b <= (c - 1) * right_lo < left_lo <= a
                let Some(c_le_zero) = self.big_le_numeral(c_val, &zero_big)? else {
                    return Ok(None);
                };
                let cm1 = c_val.sub(&one_big);
                let cm1_t = self.math_literal(cm1.clone())?;
                let Some(cm1_le_n1) = self.big_le_numeral(&cm1, &neg_one_big)? else {
                    return Ok(None);
                };
                let cm1b_le_cm1rlo =
                    self.int_mul_le_anti_left(cm1_t, right_lo_t, b, right_lo_ev, cm1_le_n1)?;
                let prod = cm1.mul(right_lo);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(prod_lt_lo) = self.big_lt_numeral(&prod, left_lo)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&cm1, right_lo)?;
                let cm1_rlo = self.binary_terms(BinaryOp::Mul, cm1_t, right_lo_t)?;
                let sym_eq = self.symmetry(int, cm1_rlo, prod_t, mul_eq);
                let cm1rlo_lt_lo =
                    self.ord_subst(true, true, prod_t, cm1_rlo, left_lo_t, sym_eq, prod_lt_lo)?;
                let cm1_b = self.binary_terms(BinaryOp::Mul, cm1_t, b)?;
                let cm1b_lt_lo = self.ord_trans(
                    false,
                    true,
                    cm1_b,
                    cm1_rlo,
                    left_lo_t,
                    cm1b_le_cm1rlo,
                    cm1rlo_lt_lo,
                )?;
                let cm1b_lt_a =
                    self.ord_trans(true, false, cm1_b, left_lo_t, a, cm1b_lt_lo, left_lo_ev)?;
                let c_sub_1 = self.binary_terms(BinaryOp::Sub, c_t, one)?;
                let c_sub_1_b = self.binary_terms(BinaryOp::Mul, c_sub_1, b)?;
                let sub_eq = self.rem_nonpos_sub_one_eq(c_val)?;
                let sym_sub = self.symmetry(int, c_sub_1, cm1_t, sub_eq);
                let mul_cm1_eq = {
                    let shifted_kb = shift(&mut self.arena, cm1_b, 0, 2);
                    let shifted_b = shift(&mut self.arena, b, 0, 2);
                    let v1 = self.var(1);
                    let v1_b = self.arena.apply_binary(mul_fn, v1, shifted_b);
                    let body = self.id(int, shifted_kb, v1_b);
                    let base = self.refl(int, cm1_b);
                    self.id_elim(int, cm1_t, c_sub_1, sym_sub, base, body)
                };
                let expr_lt_a =
                    self.ord_subst(true, true, cm1_b, c_sub_1_b, a, mul_cm1_eq, cm1b_lt_a)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower_strict);
                Ok(Some(self.arena.apply_arguments(
                    head,
                    &[b, a, c_t, c_le_zero, one_le_b, expr_lt_a],
                )))
            }
        } else {
            let Some(rhi_le_n1) = self.big_le_numeral(right_hi, &neg_one_big)? else {
                return Ok(None);
            };
            let b_le_neg1 =
                self.ord_trans(false, false, b, right_hi_t, neg_one, right_hi_ev, rhi_le_n1)?;
            if !lower {
                if c_val.is_negative() {
                    // c * b <= c * right_lo <= left_lo <= a
                    let Some(c_le_n1) = self.big_le_numeral(c_val, &neg_one_big)? else {
                        return Ok(None);
                    };
                    let cb_le_crlo =
                        self.int_mul_le_anti_left(c_t, right_lo_t, b, right_lo_ev, c_le_n1)?;
                    let prod = c_val.mul(right_lo);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(prod_le_lo) = self.big_le_numeral(&prod, left_lo)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(c_val, right_lo)?;
                    let c_rlo = self.binary_terms(BinaryOp::Mul, c_t, right_lo_t)?;
                    let sym_eq = self.symmetry(int, c_rlo, prod_t, mul_eq);
                    let crlo_le_lo =
                        self.ord_subst(false, true, prod_t, c_rlo, left_lo_t, sym_eq, prod_le_lo)?;
                    let cb = self.binary_terms(BinaryOp::Mul, c_t, b)?;
                    let cb_le_lo =
                        self.ord_trans(false, false, cb, c_rlo, left_lo_t, cb_le_crlo, crlo_le_lo)?;
                    let cb_le_a =
                        self.ord_trans(false, false, cb, left_lo_t, a, cb_le_lo, left_lo_ev)?;
                    let head = self.constant(div_laws.int_quot_bound_neg_upper);
                    Ok(Some(
                        self.arena
                            .apply_arguments(head, &[b, a, c_t, b_le_neg1, cb_le_a]),
                    ))
                } else {
                    // 0 <= c, (c + 1) * b <= (c + 1) * right_hi < left_lo <= a
                    let Some(zero_le_c) = self.big_le_numeral(&zero_big, c_val)? else {
                        return Ok(None);
                    };
                    let c1 = c_val.add(&one_big);
                    let c1_t = self.math_literal(c1.clone())?;
                    let Some(zero_le_c1) = self.big_le_numeral(&zero_big, &c1)? else {
                        return Ok(None);
                    };
                    let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                    let c1b_le_c1rhi = self
                        .arena
                        .apply_arguments(mono_l, &[c1_t, b, right_hi_t, zero_le_c1, right_hi_ev]);
                    let prod = c1.mul(right_hi);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(prod_lt_lo) = self.big_lt_numeral(&prod, left_lo)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&c1, right_hi)?;
                    let c1_rhi = self.binary_terms(BinaryOp::Mul, c1_t, right_hi_t)?;
                    let sym_eq = self.symmetry(int, c1_rhi, prod_t, mul_eq);
                    let c1rhi_lt_lo =
                        self.ord_subst(true, true, prod_t, c1_rhi, left_lo_t, sym_eq, prod_lt_lo)?;
                    let c1_b = self.binary_terms(BinaryOp::Mul, c1_t, b)?;
                    let c1b_lt_lo = self.ord_trans(
                        false,
                        true,
                        c1_b,
                        c1_rhi,
                        left_lo_t,
                        c1b_le_c1rhi,
                        c1rhi_lt_lo,
                    )?;
                    let c1b_lt_a =
                        self.ord_trans(true, false, c1_b, left_lo_t, a, c1b_lt_lo, left_lo_ev)?;
                    let c_plus_1 = self.binary_terms(BinaryOp::Add, c_t, one)?;
                    let c_plus_1_b = self.binary_terms(BinaryOp::Mul, c_plus_1, b)?;
                    let succ_eq = self.rem_succ_applied_big(c_val)?;
                    let sym_succ = self.symmetry(int, c_plus_1, c1_t, succ_eq);
                    let mul_c1_eq = {
                        let shifted_kb = shift(&mut self.arena, c1_b, 0, 2);
                        let shifted_b = shift(&mut self.arena, b, 0, 2);
                        let v1 = self.var(1);
                        let v1_b = self.arena.apply_binary(mul_fn, v1, shifted_b);
                        let body = self.id(int, shifted_kb, v1_b);
                        let base = self.refl(int, c1_b);
                        self.id_elim(int, c1_t, c_plus_1, sym_succ, base, body)
                    };
                    let expr_lt_a =
                        self.ord_subst(true, true, c1_b, c_plus_1_b, a, mul_c1_eq, c1b_lt_a)?;
                    let head = self.constant(div_laws.int_quot_bound_neg_upper_strict);
                    Ok(Some(self.arena.apply_arguments(
                        head,
                        &[b, a, c_t, zero_le_c, b_le_neg1, expr_lt_a],
                    )))
                }
            } else if *c_val > zero_big {
                // a <= left_hi <= c * right_lo <= c * b
                let Some(zero_le_c) = self.big_le_numeral(&zero_big, c_val)? else {
                    return Ok(None);
                };
                let prod = c_val.mul(right_lo);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(hi_le_prod) = self.big_le_numeral(left_hi, &prod)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(c_val, right_lo)?;
                let c_rlo = self.binary_terms(BinaryOp::Mul, c_t, right_lo_t)?;
                let sym_eq = self.symmetry(int, c_rlo, prod_t, mul_eq);
                let hi_le_crlo =
                    self.ord_subst(false, false, prod_t, c_rlo, left_hi_t, sym_eq, hi_le_prod)?;
                let mono_l = self.constant(mul_laws.int_mul_le_mono_left);
                let crlo_le_cb = self
                    .arena
                    .apply_arguments(mono_l, &[c_t, right_lo_t, b, zero_le_c, right_lo_ev]);
                let cb = self.binary_terms(BinaryOp::Mul, c_t, b)?;
                let a_le_crlo =
                    self.ord_trans(false, false, a, left_hi_t, c_rlo, left_hi_ev, hi_le_crlo)?;
                let a_le_cb = self.ord_trans(false, false, a, c_rlo, cb, a_le_crlo, crlo_le_cb)?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower);
                Ok(Some(
                    self.arena
                        .apply_arguments(head, &[b, a, c_t, b_le_neg1, a_le_cb]),
                ))
            } else {
                // c <= 0, a <= left_hi < (c - 1) * right_hi <= (c - 1) * b
                let Some(c_le_zero) = self.big_le_numeral(c_val, &zero_big)? else {
                    return Ok(None);
                };
                let cm1 = c_val.sub(&one_big);
                let cm1_t = self.math_literal(cm1.clone())?;
                let Some(cm1_le_n1) = self.big_le_numeral(&cm1, &neg_one_big)? else {
                    return Ok(None);
                };
                let prod = cm1.mul(right_hi);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(hi_lt_prod) = self.big_lt_numeral(left_hi, &prod)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&cm1, right_hi)?;
                let cm1_rhi = self.binary_terms(BinaryOp::Mul, cm1_t, right_hi_t)?;
                let sym_eq = self.symmetry(int, cm1_rhi, prod_t, mul_eq);
                let hi_lt_cm1rhi =
                    self.ord_subst(true, false, prod_t, cm1_rhi, left_hi_t, sym_eq, hi_lt_prod)?;
                let cm1rhi_le_cm1b =
                    self.int_mul_le_anti_left(cm1_t, b, right_hi_t, right_hi_ev, cm1_le_n1)?;
                let cm1_b = self.binary_terms(BinaryOp::Mul, cm1_t, b)?;
                let a_lt_cm1rhi =
                    self.ord_trans(false, true, a, left_hi_t, cm1_rhi, left_hi_ev, hi_lt_cm1rhi)?;
                let a_lt_cm1b =
                    self.ord_trans(true, false, a, cm1_rhi, cm1_b, a_lt_cm1rhi, cm1rhi_le_cm1b)?;
                let c_sub_1 = self.binary_terms(BinaryOp::Sub, c_t, one)?;
                let c_sub_1_b = self.binary_terms(BinaryOp::Mul, c_sub_1, b)?;
                let sub_eq = self.rem_nonpos_sub_one_eq(c_val)?;
                let sym_sub = self.symmetry(int, c_sub_1, cm1_t, sub_eq);
                let mul_cm1_eq = {
                    let shifted_kb = shift(&mut self.arena, cm1_b, 0, 2);
                    let shifted_b = shift(&mut self.arena, b, 0, 2);
                    let v1 = self.var(1);
                    let v1_b = self.arena.apply_binary(mul_fn, v1, shifted_b);
                    let body = self.id(int, shifted_kb, v1_b);
                    let base = self.refl(int, cm1_b);
                    self.id_elim(int, cm1_t, c_sub_1, sym_sub, base, body)
                };
                let a_lt_expr =
                    self.ord_subst(true, false, cm1_b, c_sub_1_b, a, mul_cm1_eq, a_lt_cm1b)?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower_strict);
                Ok(Some(self.arena.apply_arguments(
                    head,
                    &[b, a, c_t, c_le_zero, b_le_neg1, a_lt_expr],
                )))
            }
        }
    }

    /// Build `int_double`/`int_odd` (and outer `int_neg` if negative) directly for any `BigInt`.
    fn rem_applied_signed_big(
        &mut self,
        val: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let abs_t = self.rem_applied_big(&val.abs())?;
        if val.is_negative() {
            let (core, _) = self.integer_bitwise_ops()?;
            let neg_fn = self.constant(core.int_neg);
            Ok(self.app(neg_fn, abs_t))
        } else {
            Ok(abs_t)
        }
    }

    /// Prove `Id Int (int_add applied_signed(a) applied_signed(b)) applied_signed(a + b)`
    /// for arbitrary signed `BigInt`s with zero assumptions.
    pub(super) fn rem_eval_add_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let neg_fn = self.constant(core.int_neg);
        let add_fn = self.constant(core.int_add);
        let a_s = self.rem_applied_signed_big(a)?;
        let b_s = self.rem_applied_signed_big(b)?;
        if a.is_zero() {
            let head = self.constant(order.int_add_zero_left);
            return Ok(self.app(head, b_s));
        }
        if b.is_zero() {
            let head = self.constant(order.int_add_zero_right);
            return Ok(self.app(head, a_s));
        }
        match (a.is_negative(), b.is_negative()) {
            (false, false) => self.rem_eval_add_applied_big(a, b),
            (true, true) => {
                let a_abs = a.abs();
                let b_abs = b.abs();
                let s_abs = a_abs.add(&b_abs);
                let a_app = self.rem_applied_big(&a_abs)?;
                let b_app = self.rem_applied_big(&b_abs)?;
                let s_app = self.rem_applied_big(&s_abs)?;
                let ab_add = self.binary_terms(BinaryOp::Add, a_app, b_app)?;
                let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                let s1 = self.app(neg_fn, ab_add);
                let s2 = self.app(neg_fn, s_app);
                let neg_add_fn = self.constant(order.int_neg_add);
                let neg_add_app = self.arena.apply_binary(neg_add_fn, a_app, b_app);
                let e1 = self.symmetry(int, s1, s0, neg_add_app);
                let pos_eq = self.rem_eval_add_applied_big(&a_abs, &b_abs)?;
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, ab_add, s_app, pos_eq, base, body)
                };
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (false, true) => {
                let b_abs = b.abs();
                let b_app = self.rem_applied_big(&b_abs)?;
                if *a == b_abs {
                    let head = self.constant(order.int_add_neg_right);
                    return Ok(self.app(head, a_s));
                }
                if *a > b_abs {
                    // a = d + b_abs => a + (-b_abs) = (d + b_abs) - b_abs = d
                    let d = a.sub(&b_abs);
                    let d_app = self.rem_applied_big(&d)?;
                    let db = self.binary_terms(BinaryOp::Add, d_app, b_app)?;
                    let eq_db = self.rem_eval_add_applied_big(&d, &b_abs)?;
                    let sym_db = self.symmetry(int, db, a_s, eq_db);
                    let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                    let s1 = self.binary_terms(BinaryOp::Add, db, b_s)?;
                    let e1 = {
                        let shifted_l = shift(&mut self.arena, s0, 0, 2);
                        let shifted_bs = shift(&mut self.arena, b_s, 0, 2);
                        let v1 = self.var(1);
                        let v1_bs = self.arena.apply_binary(add_fn, v1, shifted_bs);
                        let body = self.id(int, shifted_l, v1_bs);
                        let base = self.refl(int, s0);
                        self.id_elim(int, a_s, db, sym_db, base, body)
                    };
                    let (_, _, clamp) = self.integer_clamp_laws()?;
                    let sub_def_fn = self.constant(clamp.int_sub_def_eq);
                    let sub_db = self.binary_terms(BinaryOp::Sub, db, b_app)?;
                    let def_eq = self.arena.apply_binary(sub_def_fn, db, b_app);
                    let sym_def = self.symmetry(int, sub_db, s1, def_eq);
                    let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                    let e2 = self.arena.apply_binary(cancel_fn, d_app, b_app);
                    let s1_eq_d = self.transitivity(int, s1, sub_db, d_app, sym_def, e2);
                    Ok(self.transitivity(int, s0, s1, d_app, e1, s1_eq_d))
                } else {
                    // b_abs = a + d => a + (-b_abs) = a + ((-a) + (-d)) = (a + (-a)) + (-d) = 0 + (-d) = -d
                    let d = b_abs.sub(a);
                    let d_app = self.rem_applied_big(&d)?;
                    let ad = self.binary_terms(BinaryOp::Add, a_s, d_app)?;
                    let eq_ad = self.rem_eval_add_applied_big(a, &d)?;
                    let sym_ad = self.symmetry(int, ad, b_app, eq_ad);
                    let neg_a = self.app(neg_fn, a_s);
                    let neg_d = self.app(neg_fn, d_app);
                    let neg_ad = self.app(neg_fn, ad);
                    let na_nd = self.binary_terms(BinaryOp::Add, neg_a, neg_d)?;
                    let nb_eq_nad = {
                        let shifted = shift(&mut self.arena, b_s, 0, 2);
                        let v1 = self.var(1);
                        let nv1 = self.app(neg_fn, v1);
                        let body = self.id(int, shifted, nv1);
                        let base = self.refl(int, b_s);
                        self.id_elim(int, b_app, ad, sym_ad, base, body)
                    };
                    let neg_add_fn = self.constant(order.int_neg_add);
                    let nad_eq_nand = self.arena.apply_binary(neg_add_fn, a_s, d_app);
                    let nb_eq = self.transitivity(int, b_s, neg_ad, na_nd, nb_eq_nad, nad_eq_nand);
                    let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                    let s1 = self.binary_terms(BinaryOp::Add, a_s, na_nd)?;
                    let a_na = self.binary_terms(BinaryOp::Add, a_s, neg_a)?;
                    let s2 = self.binary_terms(BinaryOp::Add, a_na, neg_d)?;
                    let s3 = self.binary_terms(BinaryOp::Add, zero, neg_d)?;
                    let e01 = {
                        let shifted_l = shift(&mut self.arena, s0, 0, 2);
                        let shifted_a = shift(&mut self.arena, a_s, 0, 2);
                        let v1 = self.var(1);
                        let a_v1 = self.arena.apply_binary(add_fn, shifted_a, v1);
                        let body = self.id(int, shifted_l, a_v1);
                        let base = self.refl(int, s0);
                        self.id_elim(int, b_s, na_nd, nb_eq, base, body)
                    };
                    let assoc_fn = self.constant(order.int_add_assoc);
                    let assoc_app = self.arena.apply_arguments(assoc_fn, &[a_s, neg_a, neg_d]);
                    let e12 = self.symmetry(int, s2, s1, assoc_app);
                    let add_neg_r = self.constant(order.int_add_neg_right);
                    let ana_eq_0 = self.app(add_neg_r, a_s);
                    let e23 = {
                        let shifted_l = shift(&mut self.arena, s2, 0, 2);
                        let shifted_nd = shift(&mut self.arena, neg_d, 0, 2);
                        let v1 = self.var(1);
                        let v1_nd = self.arena.apply_binary(add_fn, v1, shifted_nd);
                        let body = self.id(int, shifted_l, v1_nd);
                        let base = self.refl(int, s2);
                        self.id_elim(int, a_na, zero, ana_eq_0, base, body)
                    };
                    let add_z_l = self.constant(order.int_add_zero_left);
                    let e34 = self.app(add_z_l, neg_d);
                    let t1 = self.transitivity(int, s0, s1, s2, e01, e12);
                    let t2 = self.transitivity(int, s0, s2, s3, t1, e23);
                    Ok(self.transitivity(int, s0, s3, neg_d, t2, e34))
                }
            }
            (true, false) => {
                let s0 = self.binary_terms(BinaryOp::Add, a_s, b_s)?;
                let s1 = self.binary_terms(BinaryOp::Add, b_s, a_s)?;
                let sum = a.add(b);
                let s2 = self.rem_applied_signed_big(&sum)?;
                let comm_fn = self.constant(order.int_add_comm);
                let e1 = self.arena.apply_binary(comm_fn, a_s, b_s);
                let e2 = self.rem_eval_add_big(b, a)?;
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
        }
    }

    /// Prove `Id Int (int_sub applied_signed(a) applied_signed(b)) applied_signed(a - b)`
    /// for arbitrary signed `BigInt`s with zero assumptions.
    pub(super) fn rem_eval_sub_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, clamp) = self.integer_clamp_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let neg_fn = self.constant(core.int_neg);
        let add_fn = self.constant(core.int_add);
        let sub_def_fn = self.constant(clamp.int_sub_def_eq);
        let a_s = self.rem_applied_signed_big(a)?;
        let b_s = self.rem_applied_signed_big(b)?;
        let sub_ab = self.binary_terms(BinaryOp::Sub, a_s, b_s)?;
        let neg_b_s = self.app(neg_fn, b_s);
        let add_a_neg_b = self.binary_terms(BinaryOp::Add, a_s, neg_b_s)?;
        let def_eq = self.arena.apply_binary(sub_def_fn, a_s, b_s);
        let diff = a.sub(b);
        let diff_s = self.rem_applied_signed_big(&diff)?;
        let add_eq = if b.is_zero() {
            let s1 = self.binary_terms(BinaryOp::Add, a_s, zero)?;
            let nz_eq = self.constant(order.int_negate_zero);
            let e1 = {
                let shifted_l = shift(&mut self.arena, add_a_neg_b, 0, 2);
                let shifted_a = shift(&mut self.arena, a_s, 0, 2);
                let v1 = self.var(1);
                let a_v1 = self.arena.apply_binary(add_fn, shifted_a, v1);
                let body = self.id(int, shifted_l, a_v1);
                let base = self.refl(int, add_a_neg_b);
                self.id_elim(int, neg_b_s, zero, nz_eq, base, body)
            };
            let add_z_r = self.constant(order.int_add_zero_right);
            let e2 = self.app(add_z_r, a_s);
            self.transitivity(int, add_a_neg_b, s1, a_s, e1, e2)
        } else if !b.is_negative() {
            self.rem_eval_add_big(a, &b.negate())?
        } else {
            let b_abs = b.abs();
            let b_app = self.rem_applied_big(&b_abs)?;
            let s1 = self.binary_terms(BinaryOp::Add, a_s, b_app)?;
            let neg_neg = self.constant(order.int_neg_neg);
            let nn_eq = self.app(neg_neg, b_app);
            let e1 = {
                let shifted_l = shift(&mut self.arena, add_a_neg_b, 0, 2);
                let shifted_a = shift(&mut self.arena, a_s, 0, 2);
                let v1 = self.var(1);
                let a_v1 = self.arena.apply_binary(add_fn, shifted_a, v1);
                let body = self.id(int, shifted_l, a_v1);
                let base = self.refl(int, add_a_neg_b);
                self.id_elim(int, neg_b_s, b_app, nn_eq, base, body)
            };
            let e2 = self.rem_eval_add_big(a, &b_abs)?;
            self.transitivity(int, add_a_neg_b, s1, diff_s, e1, e2)
        };
        Ok(self.transitivity(int, sub_ab, add_a_neg_b, diff_s, def_eq, add_eq))
    }

    /// Derive `a + c < b + c` from `a < b` using checked `IntegerOrderLaws`.
    fn int_add_lt_mono_right(
        &mut self,
        a: TermHandle,
        b: TermHandle,
        c: TermHandle,
        a_lt_b: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let add_fn = self.constant(core.int_add);
        let to_add1 = self.constant(order.int_lt_to_add_one_le);
        let a1_le_b = self.arena.apply_arguments(to_add1, &[a, b, a_lt_b]);
        let a1 = self.binary_terms(BinaryOp::Add, a, one)?;
        let c_le_c = self.le_refl(c)?;
        let mono = self.constant(order.int_add_monotone_both);
        let a1c_le_bc = self
            .arena
            .apply_arguments(mono, &[a1, b, c, c, a1_le_b, c_le_c]);
        // (a + 1) + c = a + (1 + c) = a + (c + 1) = (a + c) + 1
        let a1c = self.binary_terms(BinaryOp::Add, a1, c)?;
        let one_c = self.binary_terms(BinaryOp::Add, one, c)?;
        let c_one = self.binary_terms(BinaryOp::Add, c, one)?;
        let a_1c = self.binary_terms(BinaryOp::Add, a, one_c)?;
        let a_c1 = self.binary_terms(BinaryOp::Add, a, c_one)?;
        let ac = self.binary_terms(BinaryOp::Add, a, c)?;
        let ac1 = self.binary_terms(BinaryOp::Add, ac, one)?;
        let bc = self.binary_terms(BinaryOp::Add, b, c)?;
        let assoc = self.constant(order.int_add_assoc);
        let comm = self.constant(order.int_add_comm);
        let e1 = self.arena.apply_arguments(assoc, &[a, one, c]);
        let comm_1c = self.arena.apply_binary(comm, one, c);
        let e2 = {
            let shifted_l = shift(&mut self.arena, a_1c, 0, 2);
            let shifted_a = shift(&mut self.arena, a, 0, 2);
            let v1 = self.var(1);
            let a_v1 = self.arena.apply_binary(add_fn, shifted_a, v1);
            let body = self.id(int, shifted_l, a_v1);
            let base = self.refl(int, a_1c);
            self.id_elim(int, one_c, c_one, comm_1c, base, body)
        };
        let assoc_ac1 = self.arena.apply_arguments(assoc, &[a, c, one]);
        let e3 = self.symmetry(int, ac1, a_c1, assoc_ac1);
        let t12 = self.transitivity(int, a1c, a_1c, a_c1, e1, e2);
        let eq = self.transitivity(int, a1c, a_c1, ac1, t12, e3);
        let ac1_le_bc = self.ord_subst(false, true, a1c, ac1, bc, eq, a1c_le_bc)?;
        let to_lt = self.constant(order.int_add_one_le_to_lt);
        Ok(self.arena.apply_arguments(to_lt, &[ac, bc, ac1_le_bc]))
    }

    /// Prove `Id Int (nat_pow2 k_nat) applied(2^k)` in `O(k)` zero-conversion steps.
    fn rem_pow2_eq_big(
        &mut self,
        k: usize,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let succ = self.constant(core.nat_succ);
        let one_lit = self.rem_applied_big(&BigInt::from_u64(1))?;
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
    #[allow(clippy::too_many_arguments)]
    fn prove_wrap_no_wrap_eq(
        &mut self,
        ity: IntegerType,
        operand: &ScalarTerm,
        raw_val: &BigInt,
        is_sub: bool,
        extra_evidences: &[(&Proposition, TermHandle)],
        current_bound: Option<(bool, bool, &BigInt, TermHandle)>,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
            return Ok(None);
        };
        let delta = if is_sub {
            raw_val.negate()
        } else {
            raw_val.clone()
        };
        let (_, order) = self.ensure_integer_order_laws()?;
        let op_t = self.fixed_scalar_term(operand)?;
        let raw_t = self.math_literal(raw_val.clone())?;
        let exact_t = self.binary_terms(
            if is_sub { BinaryOp::Sub } else { BinaryOp::Add },
            op_t,
            raw_t,
        )?;
        let raw_le_raw = self.le_refl(raw_t)?;

        // Find lower bound `op_lo_val <= op_t` with `op_lo_val + delta >= lo`.
        let op_lo = if lo.add(&delta) >= lo {
            let (_, ev) = self.carrier_bound(operand, true, &ity)?;
            Some((lo.clone(), ev))
        } else if let Some((v, ev)) = extra_evidences.iter().find_map(|(prop, ev)| {
            let Proposition::LessOrEqual(l, r) = prop else {
                return None;
            };
            if r != operand {
                return None;
            }
            let (ty, val) = l.integer_big()?;
            (ty == ity && val.add(&delta) >= lo).then_some((val, *ev))
        }) {
            Some((v, ev))
        } else if let Some((true, strict, cur_val, cur_ev)) = current_bound
            && cur_val.add(&delta) >= lo
        {
            let le_ev = if strict {
                let cv_t = self.math_literal(cur_val.clone())?;
                let lt_to_le = self.constant(order.int_lt_to_le);
                self.arena.apply_arguments(lt_to_le, &[cv_t, op_t, cur_ev])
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
        let op_hi = if hi.add(&delta) <= hi {
            let (_, ev) = self.carrier_bound(operand, false, &ity)?;
            Some((hi.clone(), ev))
        } else if let Some((v, ev)) = extra_evidences.iter().find_map(|(prop, ev)| {
            let Proposition::LessOrEqual(l, r) = prop else {
                return None;
            };
            if l != operand {
                return None;
            }
            let (ty, val) = r.integer_big()?;
            (ty == ity && val.add(&delta) <= hi).then_some((val, *ev))
        }) {
            Some((v, ev))
        } else if let Some((false, strict, cur_val, cur_ev)) = current_bound
            && cur_val.add(&delta) <= hi
        {
            let le_ev = if strict {
                let cv_t = self.math_literal(cur_val.clone())?;
                let lt_to_le = self.constant(order.int_lt_to_le);
                self.arena.apply_arguments(lt_to_le, &[op_t, cv_t, cur_ev])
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

        let min_val = op_lo_val.add(&delta);
        let max_val = op_hi_val.add(&delta);
        let min_t = self.math_literal(min_val.clone())?;
        let max_t = self.math_literal(max_val.clone())?;
        let op_lo_t = self.math_literal(op_lo_val.clone())?;
        let op_hi_t = self.math_literal(op_hi_val.clone())?;
        let (mono_fn, op_kind) = if is_sub {
            (
                self.constant(order.int_sub_monotone_antitone),
                BinaryOp::Sub,
            )
        } else {
            (self.constant(order.int_add_monotone_both), BinaryOp::Add)
        };
        let lo_op_raw = self.binary_terms(op_kind, op_lo_t, raw_t)?;
        let hi_op_raw = self.binary_terms(op_kind, op_hi_t, raw_t)?;
        let raw_min_le = self.arena.apply_arguments(
            mono_fn,
            &[op_lo_t, op_t, raw_t, raw_t, op_lo_ev, raw_le_raw],
        );
        let raw_le_max = self.arena.apply_arguments(
            mono_fn,
            &[op_t, op_hi_t, raw_t, raw_t, op_hi_ev, raw_le_raw],
        );
        let eq_min = if is_sub {
            self.rem_eval_sub_big(&op_lo_val, raw_val)?
        } else {
            self.rem_eval_add_big(&op_lo_val, raw_val)?
        };
        let eq_max = if is_sub {
            self.rem_eval_sub_big(&op_hi_val, raw_val)?
        } else {
            self.rem_eval_add_big(&op_hi_val, raw_val)?
        };
        let min_le_exact =
            self.ord_subst(false, true, lo_op_raw, min_t, exact_t, eq_min, raw_min_le)?;
        let exact_le_max =
            self.ord_subst(false, false, hi_op_raw, max_t, exact_t, eq_max, raw_le_max)?;
        let Some((_, wrap_eq)) = self.wrap_range_identity(
            ity,
            exact_t,
            &min_val,
            min_t,
            min_le_exact,
            &max_val,
            max_t,
            exact_le_max,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(wrap_eq))
    }

    /// Derive a `BoundRoute::Chain` (or `Truth`-rooted or relative-translation) bound
    /// composed of exact, saturating, wrapping, and bitwise steps directly in the checked
    /// mathematical kernel without rule assumptions.
    pub(super) fn chain_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum DivPolicy {
            Exact,
            SignedWrap,
            SignedSat,
        }
        enum ChainOp {
            Add(BigInt),
            Sub(BigInt),
            Mul(BigInt),
            Div {
                divisor: BigInt,
                policy: DivPolicy,
            },
            Rem(BigInt),
            BitAnd(BigInt),
            BitOr(BigInt),
            SaturatingAdd(BigInt),
            SaturatingSubUnsigned(BigInt),
            SaturatingSubSigned(BigInt),
            WrappingAdd {
                raw_val: BigInt,
                is_sub: bool,
                operand: ScalarTerm,
            },
            WrappingAddBackward {
                val: BigInt,
                operand: ScalarTerm,
            },
            ShiftLeft(u32),
            ShiftRight(u32),
        }
        struct ParsedStep {
            op: ChainOp,
            next: ScalarTerm,
            /// `Id Int canonical_expr_t next_t` (with literal substituted & operand normalized).
            eq_expr_next: TermHandle,
        }

        let Some(ity) = witness.root.scalar_type().as_integer() else {
            return Ok(None);
        };
        if !ity.is_computational()
            || witness.definition_axioms.len() != witness.literal_axioms.len()
        {
            return Ok(None);
        }

        // Unpack `defs` into `(opt_lit, def)` pairs matching `witness.literal_axioms`.
        let mut raw_steps = Vec::with_capacity(witness.definition_axioms.len());
        let mut idx = 0;
        for opt_lit in &witness.literal_axioms {
            let lit = if opt_lit.is_some() {
                let Some(entry) = defs.get(idx) else {
                    return Ok(None);
                };
                idx += 1;
                Some(entry)
            } else {
                None
            };
            let Some(def) = defs.get(idx) else {
                return Ok(None);
            };
            idx += 1;
            raw_steps.push((lit, def));
        }
        if idx != defs.len() {
            return Ok(None);
        }

        // Helper closure-free parser for one `(expr, opt_lit)` against `current`.
        // Returns `Some((op, canon_t, eq_canon_to_expr))` where `canon_t` has `current` on the left and literal on the right.
        let parse_expr = |this: &mut Self,
                          expr: &ScalarTerm,
                          current: &ScalarTerm,
                          opt_lit: Option<&(Proposition, TermHandle)>|
         -> Result<
            Option<(ChainOp, TermHandle, TermHandle)>,
            BoundedDenotationError,
        > {
            let resolve_lit = |this: &mut Self,
                               sibling: &ScalarTerm,
                               opt_lit: Option<&(Proposition, TermHandle)>|
             -> Result<
                Option<(BigInt, TermHandle, Option<TermHandle>)>,
                BoundedDenotationError,
            > {
                if let Some((ty, val)) = sibling.integer_big() {
                    if ty != ity || opt_lit.is_some() {
                        return Ok(None);
                    }
                    let t = this.fixed_scalar_term(sibling)?;
                    return Ok(Some((val, t, None)));
                }
                let Some((lit_prop, lit_ev)) = opt_lit else {
                    return Ok(None);
                };
                let Proposition::Equal(a, b) = lit_prop else {
                    return Ok(None);
                };
                let lit_term = if a == sibling {
                    b
                } else if b == sibling {
                    a
                } else {
                    return Ok(None);
                };
                let Some((ty, val)) = lit_term.integer_big() else {
                    return Ok(None);
                };
                if ty != ity {
                    return Ok(None);
                }
                let var_t = this.fixed_scalar_term(sibling)?;
                let lit_t = this.fixed_scalar_term(lit_term)?;
                let Some(eq_var_lit) = this.directed_prop_eq(lit_prop, *lit_ev, var_t, lit_t)?
                else {
                    return Ok(None);
                };
                Ok(Some((val, lit_t, Some(eq_var_lit))))
            };

            let (core, order) = this.ensure_integer_order_laws()?;
            let int = this.constant(core.int);
            let cur_t = this.fixed_scalar_term(current)?;

            // Build `(canon, Id Int (op_fn cur_t lit_t) expr_t)` given optional swap + optional landed literal eq.
            let subst_rhs = |this: &mut Self,
                             op_fn: TermHandle,
                             swapped: bool,
                             lit_t: TermHandle,
                             sibling_t: TermHandle,
                             eq_var_lit: Option<TermHandle>,
                             comm_law: Option<u32>|
             -> (TermHandle, TermHandle) {
                let canon = this.arena.apply_binary(op_fn, cur_t, lit_t);
                let with_lit = if swapped {
                    let swapped_lit = this.arena.apply_binary(op_fn, lit_t, cur_t);
                    let comm_fn = this.constant(comm_law.expect("commutative op"));
                    let comm_eq = this.arena.apply_binary(comm_fn, cur_t, lit_t);
                    (swapped_lit, comm_eq)
                } else {
                    (canon, this.refl(int, canon))
                };
                let Some(eq_var_lit) = eq_var_lit else {
                    return (canon, with_lit.1);
                };
                let sym_lit = this.symmetry(int, sibling_t, lit_t, eq_var_lit);
                let expr_t = if swapped {
                    this.arena.apply_binary(op_fn, sibling_t, cur_t)
                } else {
                    this.arena.apply_binary(op_fn, cur_t, sibling_t)
                };
                let e_lit = {
                    let shifted_l = shift(&mut this.arena, with_lit.0, 0, 2);
                    let shifted_c = shift(&mut this.arena, cur_t, 0, 2);
                    let v1 = this.var(1);
                    let rhs = if swapped {
                        this.arena.apply_binary(op_fn, v1, shifted_c)
                    } else {
                        this.arena.apply_binary(op_fn, shifted_c, v1)
                    };
                    let body = this.id(int, shifted_l, rhs);
                    let base = this.refl(int, with_lit.0);
                    this.id_elim(int, lit_t, sibling_t, sym_lit, base, body)
                };
                (
                    canon,
                    this.transitivity(int, canon, with_lit.0, expr_t, with_lit.1, e_lit),
                )
            };

            match expr {
                ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(core.int_add);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    Ok(Some((ChainOp::Add(val), canon, eq)))
                }
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, right, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(right)?;
                    let op_fn = this.constant(core.int_sub);
                    let (canon, eq) = subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    Ok(Some((ChainOp::Sub(val), canon, eq)))
                }
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    let (_, _, mul_laws) = this.ensure_integer_mul_laws()?;
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(core.int_mul);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(mul_laws.int_mul_comm),
                    );
                    Ok(Some((ChainOp::Mul(val), canon, eq)))
                }
                ScalarTerm::ExactIntegerDivide {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerDivide {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerDivide {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, right, opt_lit)? else {
                        return Ok(None);
                    };
                    if val.is_zero() {
                        return Ok(None);
                    }
                    let policy = if matches!(expr, ScalarTerm::ExactIntegerDivide { .. })
                        || ity.sign() == IntegerSign::Unsigned
                    {
                        DivPolicy::Exact
                    } else if ity.bits().is_none() || val == BigInt::from_i64(-1) {
                        return Ok(None);
                    } else if matches!(expr, ScalarTerm::WrappingIntegerDivide { .. }) {
                        DivPolicy::SignedWrap
                    } else {
                        DivPolicy::SignedSat
                    };
                    let (_, div_ops) = this.integer_div_ops()?;
                    let sib_t = this.fixed_scalar_term(right)?;
                    let op_fn = this.constant(div_ops.int_quot);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let (canon, eq) = match policy {
                        DivPolicy::Exact => (inner_canon, eq_inner),
                        DivPolicy::SignedWrap => {
                            let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                            let lo_t = this.math_literal(lo)?;
                            let mod_t = this.math_literal(modulus)?;
                            let wrap_fn = this.constant(div_ops.int_wrap_range);
                            let canon = this
                                .arena
                                .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                            let expr_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                            let eq = {
                                let shifted_c = shift(&mut this.arena, canon, 0, 2);
                                let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                                let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                                let v1 = this.var(1);
                                let rhs = this
                                    .arena
                                    .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                                let body = this.id(int, shifted_c, rhs);
                                let base = this.refl(int, canon);
                                this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                            };
                            (canon, eq)
                        }
                        DivPolicy::SignedSat => {
                            let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let lo_t = this.math_literal(lo)?;
                            let hi_t = this.math_literal(hi)?;
                            let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                            let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                            let canon = this
                                .arena
                                .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                            let expr_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                            let eq = {
                                let shifted_c = shift(&mut this.arena, canon, 0, 2);
                                let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                                let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                                let v1 = this.var(1);
                                let rhs = this
                                    .arena
                                    .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                                let body = this.id(int, shifted_c, rhs);
                                let base = this.refl(int, canon);
                                this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                            };
                            (canon, eq)
                        }
                    };
                    Ok(Some((
                        ChainOp::Div {
                            divisor: val,
                            policy,
                        },
                        canon,
                        eq,
                    )))
                }
                ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, right, opt_lit)? else {
                        return Ok(None);
                    };
                    if val.is_zero() {
                        return Ok(None);
                    }
                    let (_, div_ops) = this.integer_div_ops()?;
                    let sib_t = this.fixed_scalar_term(right)?;
                    let op_fn = this.constant(div_ops.int_rem);
                    let (canon, eq) = subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    Ok(Some((ChainOp::Rem(val), canon, eq)))
                }
                ScalarTerm::IntegerBitwiseAnd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    if val.is_negative() {
                        return Ok(None);
                    }
                    let (_, _, _, _, bw_ops, bw_laws) = this.integer_bitwise_laws()?;
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(bw_ops.int_and);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(bw_laws.int_and_comm),
                    );
                    Ok(Some((ChainOp::BitAnd(val), canon, eq)))
                }
                ScalarTerm::IntegerBitwiseOr {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    if val.is_negative() {
                        return Ok(None);
                    }
                    let (_, _, _, _, bw_ops, bw_laws) = this.integer_bitwise_laws()?;
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(bw_ops.int_or);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(bw_laws.int_or_comm),
                    );
                    Ok(Some((ChainOp::BitOr(val), canon, eq)))
                }
                ScalarTerm::SaturatingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && ity.bits().is_some()
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(core.int_add);
                    let (inner_canon, eq_inner) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    let lo_t = this.math_literal(lo)?;
                    let hi_t = this.math_literal(hi)?;
                    let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                    let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                    let canon = this
                        .arena
                        .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                    let expr_inner = if swapped {
                        this.arena.apply_binary(op_fn, sib_t, cur_t)
                    } else {
                        this.arena.apply_binary(op_fn, cur_t, sib_t)
                    };
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                        let v1 = this.var(1);
                        let rhs = this
                            .arena
                            .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                        let body = this.id(int, shifted_c, rhs);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                    };
                    Ok(Some((ChainOp::SaturatingAdd(val), canon, eq)))
                }
                ScalarTerm::SaturatingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() && left.as_ref() == current => {
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, right, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(right)?;
                    let op_fn = this.constant(core.int_sub);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let expr_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                    let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                    if ity.sign() == IntegerSign::Unsigned {
                        let clamp_fn = this.constant(clamp_laws.int_clamp_nonneg);
                        let canon = this.app(clamp_fn, inner_canon);
                        let eq = {
                            let shifted_c = shift(&mut this.arena, canon, 0, 2);
                            let v1 = this.var(1);
                            let rhs = this.app(clamp_fn, v1);
                            let body = this.id(int, shifted_c, rhs);
                            let base = this.refl(int, canon);
                            this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                        };
                        Ok(Some((ChainOp::SaturatingSubUnsigned(val), canon, eq)))
                    } else {
                        let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                            return Ok(None);
                        };
                        let lo_t = this.math_literal(lo)?;
                        let hi_t = this.math_literal(hi)?;
                        let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                        let canon = this
                            .arena
                            .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                        let eq = {
                            let shifted_c = shift(&mut this.arena, canon, 0, 2);
                            let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                            let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                            let v1 = this.var(1);
                            let rhs = this
                                .arena
                                .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                            let body = this.id(int, shifted_c, rhs);
                            let base = this.refl(int, canon);
                            this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                        };
                        Ok(Some((ChainOp::SaturatingSubSigned(val), canon, eq)))
                    }
                }
                ScalarTerm::WrappingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity
                    && ity.bits().is_some()
                    && (left.as_ref() == current || right.as_ref() == current) =>
                {
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                    let swapped = left.as_ref() != current;
                    let sibling = if swapped { left } else { right };
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, sibling, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(sibling)?;
                    let op_fn = this.constant(core.int_add);
                    let (inner_canon, eq_inner) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    let lo_t = this.math_literal(lo)?;
                    let mod_t = this.math_literal(modulus)?;
                    let (_, div_ops) = this.integer_div_ops()?;
                    let wrap_fn = this.constant(div_ops.int_wrap_range);
                    let canon = this
                        .arena
                        .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                    let expr_inner = if swapped {
                        this.arena.apply_binary(op_fn, sib_t, cur_t)
                    } else {
                        this.arena.apply_binary(op_fn, cur_t, sib_t)
                    };
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                        let v1 = this.var(1);
                        let rhs = this
                            .arena
                            .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                        let body = this.id(int, shifted_c, rhs);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                    };
                    Ok(Some((
                        ChainOp::WrappingAdd {
                            raw_val: val,
                            is_sub: false,
                            operand: current.clone(),
                        },
                        canon,
                        eq,
                    )))
                }
                ScalarTerm::WrappingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() && left.as_ref() == current => {
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                    let Some((val, lit_t, eq_vl)) = resolve_lit(this, right, opt_lit)? else {
                        return Ok(None);
                    };
                    let sib_t = this.fixed_scalar_term(right)?;
                    let op_fn = this.constant(core.int_sub);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let lo_t = this.math_literal(lo)?;
                    let mod_t = this.math_literal(modulus)?;
                    let (_, div_ops) = this.integer_div_ops()?;
                    let wrap_fn = this.constant(div_ops.int_wrap_range);
                    let canon = this
                        .arena
                        .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                    let expr_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                        let v1 = this.var(1);
                        let rhs = this
                            .arena
                            .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                        let body = this.id(int, shifted_c, rhs);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                    };
                    Ok(Some((
                        ChainOp::WrappingAdd {
                            raw_val: val,
                            is_sub: true,
                            operand: current.clone(),
                        },
                        canon,
                        eq,
                    )))
                }
                ScalarTerm::ExactIntegerShiftLeft {
                    value_type,
                    count_type,
                    value,
                    count,
                }
                | ScalarTerm::ExactIntegerShiftRight {
                    value_type,
                    count_type,
                    value,
                    count,
                } if *value_type == ity && value.as_ref() == current => {
                    let is_left = matches!(expr, ScalarTerm::ExactIntegerShiftLeft { .. });
                    let Some(bits) = ity.bits() else {
                        return Ok(None);
                    };
                    let (count_val, lit_t, eq_vl) = if let Some((ty, val)) = count.integer_big() {
                        if ty != *count_type || opt_lit.is_some() {
                            return Ok(None);
                        }
                        (val, this.fixed_scalar_term(count)?, None)
                    } else if let Some((lit_prop, lit_ev)) = opt_lit
                        && let Proposition::Equal(a, b) = lit_prop
                    {
                        let lit_term = if a == count.as_ref() {
                            b
                        } else if b == count.as_ref() {
                            a
                        } else {
                            return Ok(None);
                        };
                        let Some((ty, val)) = lit_term.integer_big() else {
                            return Ok(None);
                        };
                        if ty != *count_type {
                            return Ok(None);
                        }
                        let vt = this.fixed_scalar_term(count)?;
                        let ltt = this.fixed_scalar_term(lit_term)?;
                        let Some(eq_vl) = this.directed_prop_eq(lit_prop, *lit_ev, vt, ltt)? else {
                            return Ok(None);
                        };
                        (val, ltt, Some(eq_vl))
                    } else {
                        return Ok(None);
                    };
                    let Some(c_u64) = count_val.to_u64() else {
                        return Ok(None);
                    };
                    let Ok(c_u32) = u32::try_from(c_u64) else {
                        return Ok(None);
                    };
                    if c_u32 >= u32::from(bits) {
                        return Ok(None);
                    }
                    let (_, _, _, pow2) = this.ensure_integer_pow2_laws()?;
                    let pow2_fn = this.constant(pow2.int_pow2);
                    let pow_lit = this.pow2_term(lit_t)?;
                    let op_fn = if is_left {
                        this.constant(core.int_mul)
                    } else {
                        let (_, div_ops) = this.integer_div_ops()?;
                        this.constant(div_ops.int_floor_div)
                    };
                    let canon = this.arena.apply_binary(op_fn, cur_t, pow_lit);
                    let eq = if let Some(eq_vl) = eq_vl {
                        let cnt_t = this.fixed_scalar_term(count)?;
                        let sym_lit = this.symmetry(int, cnt_t, lit_t, eq_vl);
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_cur = shift(&mut this.arena, cur_t, 0, 2);
                        let v1 = this.var(1);
                        let pv1 = this.app(pow2_fn, v1);
                        let rhs = this.arena.apply_binary(op_fn, shifted_cur, pv1);
                        let body = this.id(int, shifted_c, rhs);
                        let base = this.refl(int, canon);
                        this.id_elim(int, lit_t, cnt_t, sym_lit, base, body)
                    } else {
                        this.refl(int, canon)
                    };
                    let op = if is_left {
                        ChainOp::ShiftLeft(c_u32)
                    } else {
                        ChainOp::ShiftRight(c_u32)
                    };
                    Ok(Some((op, canon, eq)))
                }
                _ => Ok(None),
            }
        };

        // Parse each definition step in order (including inverse exact add `cur = next + c`).
        let mut parsed = Vec::with_capacity(raw_steps.len() + 1);
        let mut current = witness.root.clone();
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);

        for (opt_lit, (def_prop, def_ev)) in raw_steps {
            let Proposition::Equal(lhs, rhs) = def_prop else {
                return Ok(None);
            };
            let mut found = None;
            for (cand_next, cand_expr) in [(lhs, rhs), (rhs, lhs)] {
                if matches!(cand_next, ScalarTerm::Value { .. })
                    && cand_next.scalar_type() == ScalarType::Integer(ity)
                    && let Some((op, canon_t, eq_canon_expr)) =
                        parse_expr(self, cand_expr, &current, opt_lit)?
                {
                    let expr_t = self.fixed_scalar_term(cand_expr)?;
                    let next_t = self.fixed_scalar_term(cand_next)?;
                    let Some(eq_expr_next) =
                        self.directed_prop_eq(def_prop, *def_ev, expr_t, next_t)?
                    else {
                        return Ok(None);
                    };
                    let full_eq = self.transitivity(
                        int,
                        canon_t,
                        expr_t,
                        next_t,
                        eq_canon_expr,
                        eq_expr_next,
                    );
                    found = Some(ParsedStep {
                        op,
                        next: cand_next.clone(),
                        eq_expr_next: full_eq,
                    });
                    break;
                }
                // Inverse exact add: `current = next + c` (or `c + next`) => `next = current - c`.
                if cand_next == &current
                    && let ScalarTerm::ExactIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = cand_expr
                    && *scalar_type == ity
                {
                    for (cand_op, sibling, swapped) in [(left, right, false), (right, left, true)] {
                        if !matches!(cand_op.as_ref(), ScalarTerm::Value { .. }) {
                            continue;
                        }
                        let lit_info = if let Some((ty, val)) = sibling.integer_big() {
                            if ty != ity || opt_lit.is_some() {
                                None
                            } else {
                                Some((val, self.fixed_scalar_term(sibling)?, None))
                            }
                        } else if let Some((lp, lev)) = opt_lit
                            && let Proposition::Equal(a, b) = lp
                        {
                            let lt = if a == sibling.as_ref() {
                                Some(b)
                            } else if b == sibling.as_ref() {
                                Some(a)
                            } else {
                                None
                            };
                            if let Some(lt) = lt
                                && let Some((ty, val)) = lt.integer_big()
                                && ty == ity
                            {
                                let vt = self.fixed_scalar_term(sibling)?;
                                let ltt = self.fixed_scalar_term(lt)?;
                                self.directed_prop_eq(lp, *lev, vt, ltt)?
                                    .map(|e| (val, ltt, Some(e)))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((val, lit_t, eq_vl)) = lit_info {
                            // Prove `Id Int (int_sub cur_t lit_t) next_t`:
                            // cur_t = expr_t = next_t + lit_t => cur_t - lit_t = (next_t + lit_t) - lit_t = next_t.
                            let cur_t = self.fixed_scalar_term(&current)?;
                            let expr_t = self.fixed_scalar_term(cand_expr)?;
                            let next_t = self.fixed_scalar_term(cand_op)?;
                            let sib_t = self.fixed_scalar_term(sibling)?;
                            let Some(cur_eq_expr) =
                                self.directed_prop_eq(def_prop, *def_ev, cur_t, expr_t)?
                            else {
                                return Ok(None);
                            };
                            let expr_lit_t = if swapped {
                                self.binary_terms(BinaryOp::Add, lit_t, next_t)?
                            } else {
                                self.binary_terms(BinaryOp::Add, next_t, lit_t)?
                            };
                            let cur_eq_el = if let Some(eq_vl) = eq_vl {
                                let e_sub = {
                                    let shifted_l = shift(&mut self.arena, expr_t, 0, 2);
                                    let shifted_n = shift(&mut self.arena, next_t, 0, 2);
                                    let v1 = self.var(1);
                                    let rhs = if swapped {
                                        self.arena.apply_binary(add_fn, v1, shifted_n)
                                    } else {
                                        self.arena.apply_binary(add_fn, shifted_n, v1)
                                    };
                                    let body = self.id(int, shifted_l, rhs);
                                    let base = self.refl(int, expr_t);
                                    self.id_elim(int, sib_t, lit_t, eq_vl, base, body)
                                };
                                self.transitivity(
                                    int,
                                    cur_t,
                                    expr_t,
                                    expr_lit_t,
                                    cur_eq_expr,
                                    e_sub,
                                )
                            } else {
                                cur_eq_expr
                            };
                            let next_plus_lit = self.binary_terms(BinaryOp::Add, next_t, lit_t)?;
                            let cur_eq_npl = if swapped {
                                let comm_fn = self.constant(order.int_add_comm);
                                let comm = self.arena.apply_binary(comm_fn, lit_t, next_t);
                                self.transitivity(
                                    int,
                                    cur_t,
                                    expr_lit_t,
                                    next_plus_lit,
                                    cur_eq_el,
                                    comm,
                                )
                            } else {
                                cur_eq_el
                            };
                            let cur_sub_lit = self.binary_terms(BinaryOp::Sub, cur_t, lit_t)?;
                            let npl_sub_lit =
                                self.binary_terms(BinaryOp::Sub, next_plus_lit, lit_t)?;
                            let e1 = {
                                let shifted_l = shift(&mut self.arena, cur_sub_lit, 0, 2);
                                let shifted_lit = shift(&mut self.arena, lit_t, 0, 2);
                                let v1 = self.var(1);
                                let v1_sub = self.arena.apply_binary(sub_fn, v1, shifted_lit);
                                let body = self.id(int, shifted_l, v1_sub);
                                let base = self.refl(int, cur_sub_lit);
                                self.id_elim(int, cur_t, next_plus_lit, cur_eq_npl, base, body)
                            };
                            let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                            let e2 = self.arena.apply_binary(cancel_fn, next_t, lit_t);
                            let full_eq =
                                self.transitivity(int, cur_sub_lit, npl_sub_lit, next_t, e1, e2);
                            found = Some(ParsedStep {
                                op: ChainOp::Sub(val),
                                next: cand_op.as_ref().clone(),
                                eq_expr_next: full_eq,
                            });
                            break;
                        }
                    }
                    if found.is_some() {
                        break;
                    }
                }
                // Inverse wrapping add: `current = wrap_add(next, c)` (or `wrap_add(c, next)`).
                if cand_next == &current
                    && let ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = cand_expr
                    && *scalar_type == ity
                    && ity.bits().is_some()
                    && let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big())
                {
                    let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                    for (cand_op, sibling, swapped) in [(left, right, false), (right, left, true)] {
                        if !matches!(cand_op.as_ref(), ScalarTerm::Value { .. }) {
                            continue;
                        }
                        let lit_info = if let Some((ty, val)) = sibling.integer_big() {
                            if ty != ity || opt_lit.is_some() {
                                None
                            } else {
                                Some((val, self.fixed_scalar_term(sibling)?, None))
                            }
                        } else if let Some((lp, lev)) = opt_lit
                            && let Proposition::Equal(a, b) = lp
                        {
                            let lt = if a == sibling.as_ref() {
                                Some(b)
                            } else if b == sibling.as_ref() {
                                Some(a)
                            } else {
                                None
                            };
                            if let Some(lt) = lt
                                && let Some((ty, val)) = lt.integer_big()
                                && ty == ity
                            {
                                let vt = self.fixed_scalar_term(sibling)?;
                                let ltt = self.fixed_scalar_term(lt)?;
                                self.directed_prop_eq(lp, *lev, vt, ltt)?
                                    .map(|e| (val, ltt, Some(e)))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((val, lit_t, eq_vl)) = lit_info {
                            // Build `Id Int (int_wrap_range lo mod (next_t + lit_t)) cur_t`.
                            let cur_t = self.fixed_scalar_term(&current)?;
                            let expr_t = self.fixed_scalar_term(cand_expr)?;
                            let next_t = self.fixed_scalar_term(cand_op)?;
                            let sib_t = self.fixed_scalar_term(sibling)?;
                            let Some(expr_eq_cur) =
                                self.directed_prop_eq(def_prop, *def_ev, expr_t, cur_t)?
                            else {
                                return Ok(None);
                            };
                            let inner_canon = self.binary_terms(BinaryOp::Add, next_t, lit_t)?;
                            let with_lit = if swapped {
                                let swapped_lit =
                                    self.binary_terms(BinaryOp::Add, lit_t, next_t)?;
                                let comm_fn = self.constant(order.int_add_comm);
                                let comm_eq = self.arena.apply_binary(comm_fn, next_t, lit_t);
                                (swapped_lit, comm_eq)
                            } else {
                                (inner_canon, self.refl(int, inner_canon))
                            };
                            let expr_inner = if swapped {
                                self.binary_terms(BinaryOp::Add, sib_t, next_t)?
                            } else {
                                self.binary_terms(BinaryOp::Add, next_t, sib_t)?
                            };
                            let eq_inner = if let Some(eq_vl) = eq_vl {
                                let sym_lit = self.symmetry(int, sib_t, lit_t, eq_vl);
                                let e_lit = {
                                    let shifted_l = shift(&mut self.arena, with_lit.0, 0, 2);
                                    let shifted_n = shift(&mut self.arena, next_t, 0, 2);
                                    let v1 = self.var(1);
                                    let rhs = if swapped {
                                        self.arena.apply_binary(add_fn, v1, shifted_n)
                                    } else {
                                        self.arena.apply_binary(add_fn, shifted_n, v1)
                                    };
                                    let body = self.id(int, shifted_l, rhs);
                                    let base = self.refl(int, with_lit.0);
                                    self.id_elim(int, lit_t, sib_t, sym_lit, base, body)
                                };
                                self.transitivity(
                                    int,
                                    inner_canon,
                                    with_lit.0,
                                    expr_inner,
                                    with_lit.1,
                                    e_lit,
                                )
                            } else {
                                with_lit.1
                            };
                            let lo_t = self.math_literal(lo.clone())?;
                            let mod_t = self.math_literal(modulus.clone())?;
                            let (_, div_ops) = self.integer_div_ops()?;
                            let wrap_fn = self.constant(div_ops.int_wrap_range);
                            let wrap_canon = self
                                .arena
                                .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                            let eq_wrap_expr = {
                                let shifted_c = shift(&mut self.arena, wrap_canon, 0, 2);
                                let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
                                let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
                                let v1 = self.var(1);
                                let rhs = self
                                    .arena
                                    .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                                let body = self.id(int, shifted_c, rhs);
                                let base = self.refl(int, wrap_canon);
                                self.id_elim(int, inner_canon, expr_inner, eq_inner, base, body)
                            };
                            let full_eq = self.transitivity(
                                int,
                                wrap_canon,
                                expr_t,
                                cur_t,
                                eq_wrap_expr,
                                expr_eq_cur,
                            );
                            found = Some(ParsedStep {
                                op: ChainOp::WrappingAddBackward {
                                    val,
                                    operand: cand_op.as_ref().clone(),
                                },
                                next: cand_op.as_ref().clone(),
                                eq_expr_next: full_eq,
                            });
                            break;
                        }
                    }
                    if found.is_some() {
                        break;
                    }
                }
            }
            let Some(step) = found else {
                return Ok(None);
            };
            current = step.next.clone();
            parsed.push(step);
        }
        if current != witness.target {
            let Some((op, _, eq_canon_expr)) = parse_expr(self, &witness.target, &current, None)?
            else {
                return Ok(None);
            };
            parsed.push(ParsedStep {
                op,
                next: witness.target.clone(),
                eq_expr_next: eq_canon_expr,
            });
        }
        if parsed.is_empty() {
            return Ok(None);
        }

        // Unpack `root_bound` when wrapping headroom premises are conjoined after the main bound.
        let (main_root_bound, main_root_ev, extra_evidences): (
            &Proposition,
            TermHandle,
            Vec<(&Proposition, TermHandle)>,
        ) = match root_bound {
            Proposition::Conjunction(parts) if parts.len() == 1 => (&parts[0], root_ev, Vec::new()),
            Proposition::Conjunction(parts) if parts.len() >= 2 => {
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
            _ => (root_bound, root_ev, Vec::new()),
        };

        // Branch R: Relative translation (`root <= root` => `root < target` or `target < root`).
        if let Proposition::LessOrEqual(rl, rr) = main_root_bound
            && rl == &witness.root
            && rr == &witness.root
            && matches!(goal, Proposition::LessThan(..))
        {
            let root_t = self.fixed_scalar_term(&witness.root)?;
            let mut disp = BigInt::zero();
            let mut cur_t = root_t;
            let add_z_r = self.constant(order.int_add_zero_right);
            let mut eq_disp = self.app(add_z_r, root_t);
            let assoc_fn = self.constant(order.int_add_assoc);
            let neg_fn = self.constant(core.int_neg);
            for step in &parsed {
                let next_t = self.fixed_scalar_term(&step.next)?;
                let (delta, is_sub, step_eq) = match &step.op {
                    ChainOp::Add(v) => (v.clone(), false, step.eq_expr_next),
                    ChainOp::Sub(v) => (v.clone(), true, step.eq_expr_next),
                    ChainOp::WrappingAdd {
                        raw_val,
                        is_sub,
                        operand,
                    } => {
                        let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                            ity,
                            operand,
                            raw_val,
                            *is_sub,
                            &extra_evidences,
                            None,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                            return Ok(None);
                        };
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        let raw_t = self.math_literal(raw_val.clone())?;
                        let exact_t = self.binary_terms(
                            if *is_sub {
                                BinaryOp::Sub
                            } else {
                                BinaryOp::Add
                            },
                            cur_t,
                            raw_t,
                        )?;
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
                        (raw_val.clone(), *is_sub, exact_eq_next)
                    }
                    ChainOp::WrappingAddBackward { val, operand } => {
                        let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                            ity,
                            operand,
                            val,
                            false,
                            &extra_evidences,
                            None,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                            return Ok(None);
                        };
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        let c_t = self.math_literal(val.clone())?;
                        let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                        let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                        let cur_eq_npc = self.transitivity(
                            int,
                            cur_t,
                            wrap_t,
                            next_plus_c,
                            cur_eq_wrap,
                            wrap_eq,
                        );
                        let cur_sub_c = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                        let npc_sub_c = self.binary_terms(BinaryOp::Sub, next_plus_c, c_t)?;
                        let e1 = {
                            let shifted_l = shift(&mut self.arena, cur_sub_c, 0, 2);
                            let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                            let v1 = self.var(1);
                            let v1_sub = self.arena.apply_binary(sub_fn, v1, shifted_c);
                            let body = self.id(int, shifted_l, v1_sub);
                            let base = self.refl(int, cur_sub_c);
                            self.id_elim(int, cur_t, next_plus_c, cur_eq_npc, base, body)
                        };
                        let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                        let e2 = self.arena.apply_binary(cancel_fn, next_t, c_t);
                        let eq_sub = self.transitivity(int, cur_sub_c, npc_sub_c, next_t, e1, e2);
                        (val.clone(), true, eq_sub)
                    }
                    _ => return Ok(None),
                };
                let d_t = self.math_literal(disp.clone())?;
                let c_t = self.math_literal(delta.clone())?;
                let new_disp = if is_sub {
                    disp.sub(&delta)
                } else {
                    disp.add(&delta)
                };
                let new_d_t = self.math_literal(new_disp.clone())?;
                let r_plus_d = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
                let rhs_add = if is_sub { self.app(neg_fn, c_t) } else { c_t };
                let s0 = self.binary_terms(BinaryOp::Add, root_t, new_d_t)?;
                let d_op_c = self.binary_terms(BinaryOp::Add, d_t, rhs_add)?;
                let s1 = self.binary_terms(BinaryOp::Add, root_t, d_op_c)?;
                let s2 = self.binary_terms(BinaryOp::Add, r_plus_d, rhs_add)?;
                let s3 = self.binary_terms(BinaryOp::Add, cur_t, rhs_add)?;
                let lit_eq = if is_sub {
                    self.rem_eval_sub_big(&disp, &delta)?
                } else {
                    self.rem_eval_add_big(&disp, &delta)?
                };
                let sym_lit = self.symmetry(int, d_op_c, new_d_t, lit_eq);
                let e01 = {
                    let shifted_l = shift(&mut self.arena, s0, 0, 2);
                    let shifted_r = shift(&mut self.arena, root_t, 0, 2);
                    let v1 = self.var(1);
                    let r_v1 = self.arena.apply_binary(add_fn, shifted_r, v1);
                    let body = self.id(int, shifted_l, r_v1);
                    let base = self.refl(int, s0);
                    self.id_elim(int, new_d_t, d_op_c, sym_lit, base, body)
                };
                let assoc_app = self
                    .arena
                    .apply_arguments(assoc_fn, &[root_t, d_t, rhs_add]);
                let e12 = self.symmetry(int, s2, s1, assoc_app);
                let e23 = {
                    let shifted_l = shift(&mut self.arena, s2, 0, 2);
                    let shifted_rc = shift(&mut self.arena, rhs_add, 0, 2);
                    let v1 = self.var(1);
                    let v1_rc = self.arena.apply_binary(add_fn, v1, shifted_rc);
                    let body = self.id(int, shifted_l, v1_rc);
                    let base = self.refl(int, s2);
                    self.id_elim(int, r_plus_d, cur_t, eq_disp, base, body)
                };
                let t1 = self.transitivity(int, s0, s1, s2, e01, e12);
                let t2 = self.transitivity(int, s0, s2, s3, t1, e23);
                eq_disp = self.transitivity(int, s0, s3, next_t, t2, step_eq);
                disp = new_disp;
                cur_t = next_t;
            }
            let zero_big = BigInt::zero();
            let zero = self.constant(core.int_zero);
            let one = self.constant(core.int_one);
            let disp_t = self.math_literal(disp.clone())?;
            let r_plus_disp = self.binary_terms(BinaryOp::Add, root_t, disp_t)?;
            let mono = self.constant(order.int_add_monotone_both);
            let to_add1 = self.constant(order.int_lt_to_add_one_le);
            let to_lt = self.constant(order.int_add_one_le_to_lt);
            match goal {
                Proposition::LessThan(gl, gr)
                    if gl == &witness.root && gr == &witness.target && disp > zero_big =>
                {
                    let Some(z_lt_d) = self.big_lt_numeral(&zero_big, &disp)? else {
                        return Ok(None);
                    };
                    let z1_le_d = self.arena.apply_arguments(to_add1, &[zero, disp_t, z_lt_d]);
                    let z1 = self.binary_terms(BinaryOp::Add, zero, one)?;
                    let add_z_l = self.constant(order.int_add_zero_left);
                    let z1_eq_1 = self.app(add_z_l, one);
                    let one_le_d =
                        self.ord_subst(false, true, z1, one, disp_t, z1_eq_1, z1_le_d)?;
                    let r_le_r = self.le_refl(root_t)?;
                    let r1_le_rd = self
                        .arena
                        .apply_arguments(mono, &[root_t, root_t, one, disp_t, r_le_r, one_le_d]);
                    let r_lt_rd = self
                        .arena
                        .apply_arguments(to_lt, &[root_t, r_plus_disp, r1_le_rd]);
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
                Proposition::LessThan(gl, gr)
                    if gl == &witness.target && gr == &witness.root && disp.is_negative() =>
                {
                    let Some(d_lt_z) = self.big_lt_numeral(&disp, &zero_big)? else {
                        return Ok(None);
                    };
                    let d1_le_z = self.arena.apply_arguments(to_add1, &[disp_t, zero, d_lt_z]);
                    let d1 = self.binary_terms(BinaryOp::Add, disp_t, one)?;
                    let r_le_r = self.le_refl(root_t)?;
                    let rd1_le_rz = self
                        .arena
                        .apply_arguments(mono, &[root_t, root_t, d1, zero, r_le_r, d1_le_z]);
                    let r_d1 = self.binary_terms(BinaryOp::Add, root_t, d1)?;
                    let rd_1 = self.binary_terms(BinaryOp::Add, r_plus_disp, one)?;
                    let rz = self.binary_terms(BinaryOp::Add, root_t, zero)?;
                    let assoc_app = self.arena.apply_arguments(assoc_fn, &[root_t, disp_t, one]);
                    let sym_assoc = self.symmetry(int, rd_1, r_d1, assoc_app);
                    let s1 = self.ord_subst(false, true, r_d1, rd_1, rz, sym_assoc, rd1_le_rz)?;
                    let rz_eq_r = self.app(add_z_r, root_t);
                    let rd1_le_r = self.ord_subst(false, false, rz, root_t, rd_1, rz_eq_r, s1)?;
                    let rd_lt_r = self
                        .arena
                        .apply_arguments(to_lt, &[r_plus_disp, root_t, rd1_le_r]);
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
                _ => return Ok(None),
            }
        }

        // Branch C: Endpoint chain (`LessOrEqual` or `LessThan` against a typed literal).
        let (goal_strict, goal_lower, goal_lit) = match goal {
            Proposition::LessOrEqual(l, r) if r == &witness.target => (false, true, l),
            Proposition::LessOrEqual(l, r) if l == &witness.target => (false, false, r),
            Proposition::LessThan(l, r) if r == &witness.target => (true, true, l),
            Proposition::LessThan(l, r) if l == &witness.target => (true, false, r),
            _ => return Ok(None),
        };
        let Some((g_ty, g_val)) = goal_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != ity {
            return Ok(None);
        }

        let is_truth_root = *main_root_bound == Proposition::Truth;
        let (mut cur_val, mut cur_lower, strict, mut cur_ev) = if is_truth_root {
            let reversals = parsed
                .iter()
                .filter(|s| match &s.op {
                    ChainOp::Mul(v) | ChainOp::Div { divisor: v, .. } => v.is_negative(),
                    _ => false,
                })
                .count();
            let start_lower = goal_lower ^ (reversals % 2 == 1);
            let (ep, ord) = self.carrier_bound(&witness.root, start_lower, &ity)?;
            let Some((_, val)) = ep.integer_big() else {
                return Ok(None);
            };
            (val, start_lower, false, ord)
        } else {
            let (rb_strict, rl, rr) = match main_root_bound {
                Proposition::LessOrEqual(l, r) => (false, l, r),
                Proposition::LessThan(l, r) => (true, l, r),
                _ => return Ok(None),
            };
            let (bound_lit, lower) = if rr == &witness.root {
                (rl, true)
            } else if rl == &witness.root {
                (rr, false)
            } else {
                return Ok(None);
            };
            let Some((b_ty, b_val)) = bound_lit.integer_big() else {
                return Ok(None);
            };
            if b_ty != ity {
                return Ok(None);
            }
            (b_val, lower, rb_strict, main_root_ev)
        };

        let zero_big = BigInt::zero();
        let one_big = BigInt::from_i64(1);
        let neg_one_big = BigInt::from_i64(-1);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let mul_fn = self.constant(core.int_mul);
        let neg_one = self.app(neg_fn, one);
        let mut cur_term = witness.root.clone();

        for step in parsed {
            if is_truth_root
                && matches!(step.op, ChainOp::Div { .. })
                && matches!(cur_term, ScalarTerm::Value { .. })
            {
                let (ep, ord) = self.carrier_bound(&cur_term, cur_lower, &ity)?;
                let Some((_, val)) = ep.integer_big() else {
                    return Ok(None);
                };
                cur_val = val;
                cur_ev = ord;
            }
            let cur_t = self.fixed_scalar_term(&cur_term)?;
            let next_t = self.fixed_scalar_term(&step.next)?;
            let cur_val_t = self.math_literal(cur_val.clone())?;
            match step.op {
                ChainOp::Add(c) => {
                    let c_t = self.math_literal(c.clone())?;
                    let next_val = cur_val.add(&c);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Add, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Add, cur_val_t, c_t)?;
                    let ord_raw = if strict {
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, cur_t, c_t, cur_ev)?
                        } else {
                            self.int_add_lt_mono_right(cur_t, cur_val_t, c_t, cur_ev)?
                        }
                    } else {
                        let mono = self.constant(order.int_add_monotone_both);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_add_big(&cur_val, &c)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                    )?;
                    cur_ev = self.ord_subst(
                        strict,
                        !cur_lower,
                        cur_op,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::Sub(c) => {
                    let c_t = self.math_literal(c.clone())?;
                    let neg_c = self.app(neg_fn, c_t);
                    let next_val = cur_val.sub(&c);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let ord_raw = if strict {
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, cur_t, neg_c, cur_ev)?
                        } else {
                            self.int_add_lt_mono_right(cur_t, cur_val_t, neg_c, cur_ev)?
                        }
                    } else {
                        let mono = self.constant(order.int_sub_monotone_antitone);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &c)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                    )?;
                    cur_ev = self.ord_subst(
                        strict,
                        !cur_lower,
                        cur_op,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::Mul(c) => {
                    let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(c.clone())?;
                    let next_val = cur_val.mul(&c);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Mul, cur_t, c_t)?;
                    if c.is_zero() {
                        let zero_r = self.constant(mul_laws.int_mul_zero_right);
                        let cur_eq_z = self.app(zero_r, cur_t);
                        let sym_z = self.symmetry(int, cur_op, zero, cur_eq_z);
                        let z_eq_next =
                            self.transitivity(int, zero, cur_op, next_t, sym_z, step.eq_expr_next);
                        let z_le_z = self.le_refl(zero)?;
                        cur_ev = self
                            .ord_subst(false, !cur_lower, zero, next_t, zero, z_eq_next, z_le_z)?;
                        cur_val = zero_big.clone();
                    } else if !c.is_negative() {
                        let Some(z_le_c) = self.big_le_numeral(&zero_big, &c)? else {
                            return Ok(None);
                        };
                        let mono_r = self.constant(mul_laws.int_mul_le_mono_right);
                        let val_op = self.binary_terms(BinaryOp::Mul, cur_val_t, c_t)?;
                        let ord_raw = if cur_lower {
                            self.arena
                                .apply_arguments(mono_r, &[cur_val_t, cur_t, c_t, z_le_c, cur_ev])
                        } else {
                            self.arena
                                .apply_arguments(mono_r, &[cur_t, cur_val_t, c_t, z_le_c, cur_ev])
                        };
                        let val_eq = self.rem_eval_mul_big(&cur_val, &c)?;
                        let s1 = self.ord_subst(
                            false, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            false,
                            !cur_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            step.eq_expr_next,
                            s1,
                        )?;
                        cur_val = next_val;
                    } else {
                        let Some(c_le_n1) = self.big_le_numeral(&c, &neg_one_big)? else {
                            return Ok(None);
                        };
                        let anti = self.constant(mul_laws.int_mul_antitone_neg);
                        let val_op = self.binary_terms(BinaryOp::Mul, cur_val_t, c_t)?;
                        let ord_raw = if cur_lower {
                            self.arena
                                .apply_arguments(anti, &[cur_val_t, cur_t, c_t, cur_ev, c_le_n1])
                        } else {
                            self.arena
                                .apply_arguments(anti, &[cur_t, cur_val_t, c_t, cur_ev, c_le_n1])
                        };
                        let next_lower = !cur_lower;
                        let val_eq = self.rem_eval_mul_big(&cur_val, &c)?;
                        let s1 = self.ord_subst(
                            false, next_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            false,
                            !next_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            step.eq_expr_next,
                            s1,
                        )?;
                        cur_lower = next_lower;
                        cur_val = next_val;
                    }
                }
                ChainOp::Div { divisor: c, policy } => {
                    if strict {
                        return Ok(None);
                    }
                    let Some((q_val, next_lower, raw)) =
                        self.quot_const_bound_evidence(cur_t, &cur_val, cur_lower, cur_ev, &c)?
                    else {
                        return Ok(None);
                    };
                    let c_t = self.math_literal(c.clone())?;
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
                            let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                            let lo_t = self.math_literal(lo.clone())?;
                            let hi_t = self.math_literal(hi.clone())?;
                            let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                            let clamped_ord = if next_lower {
                                self.arena
                                    .apply_arguments(mono_clamp, &[lo_t, hi_t, q_t, quot_t, raw])
                            } else {
                                self.arena
                                    .apply_arguments(mono_clamp, &[lo_t, hi_t, quot_t, q_t, raw])
                            };
                            let Some((clamped_val, clamped_t, clamped_eq)) =
                                self.clamp_range_numeral_eq(&lo, &hi, &q_val)?
                            else {
                                return Ok(None);
                            };
                            let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                            let clamp_q_t =
                                self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, q_t]);
                            let clamp_cur_t =
                                self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, quot_t]);
                            let s2 = self.ord_subst(
                                false,
                                next_lower,
                                clamp_q_t,
                                clamped_t,
                                clamp_cur_t,
                                clamped_eq,
                                clamped_ord,
                            )?;
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                clamp_cur_t,
                                next_t,
                                clamped_t,
                                step.eq_expr_next,
                                s2,
                            )?;
                            cur_lower = next_lower;
                            cur_val = clamped_val;
                        }
                        DivPolicy::SignedWrap => {
                            let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let (_, _, wrap_laws) = self.integer_wrap_laws()?;
                            let lo_t = self.math_literal(lo.clone())?;
                            let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                            let mod_t = self.math_literal(modulus.clone())?;
                            let (_, lo_le_cur) = self.carrier_bound(&cur_term, true, &ity)?;
                            let (_, cur_le_hi) = self.carrier_bound(&cur_term, false, &ity)?;
                            let Some((b1_val, b1_lower, b1_ev)) =
                                self.quot_const_bound_evidence(cur_t, &lo, true, lo_le_cur, &c)?
                            else {
                                return Ok(None);
                            };
                            let Some((b2_val, b2_lower, b2_ev)) =
                                self.quot_const_bound_evidence(cur_t, &hi, false, cur_le_hi, &c)?
                            else {
                                return Ok(None);
                            };
                            let ((q_lo_val, q_lo_ev), (q_hi_val, q_hi_ev)) =
                                match (b1_lower, b2_lower) {
                                    (true, false) => ((b1_val, b1_ev), (b2_val, b2_ev)),
                                    (false, true) => ((b2_val, b2_ev), (b1_val, b1_ev)),
                                    _ => return Ok(None),
                                };
                            let q_lo_t = self.math_literal(q_lo_val.clone())?;
                            let q_hi_t = self.math_literal(q_hi_val.clone())?;
                            let Some(lo_le_qlo) = self.big_le_numeral(&lo, &q_lo_val)? else {
                                return Ok(None);
                            };
                            let lo_le_q = self.ord_trans(
                                false, false, lo_t, q_lo_t, quot_t, lo_le_qlo, q_lo_ev,
                            )?;
                            let lom_val = lo.add(&modulus);
                            let lom_lit_t = self.math_literal(lom_val.clone())?;
                            let lom_expr_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
                            let lom_eq = self.rem_eval_add_big(&lo, &modulus)?;
                            let sym_lom = self.symmetry(int, lom_expr_t, lom_lit_t, lom_eq);
                            let Some(qhi_lt_lom_lit) = self.big_lt_numeral(&q_hi_val, &lom_val)?
                            else {
                                return Ok(None);
                            };
                            let qhi_lt_lom = self.ord_subst(
                                true,
                                false,
                                lom_lit_t,
                                lom_expr_t,
                                q_hi_t,
                                sym_lom,
                                qhi_lt_lom_lit,
                            )?;
                            let q_lt_lom = self.ord_trans(
                                false, true, quot_t, q_hi_t, lom_expr_t, q_hi_ev, qhi_lt_lom,
                            )?;
                            let wrap_id = self.constant(wrap_laws.int_wrap_range_id);
                            let wrap_eq = self.arena.apply_arguments(
                                wrap_id,
                                &[lo_t, mod_t, quot_t, lo_le_q, q_lt_lom],
                            );
                            let wrap_t = self.wrap_range_term(lo_t, mod_t, quot_t)?;
                            let sym_wrap = self.symmetry(int, wrap_t, quot_t, wrap_eq);
                            let full_eq = self.transitivity(
                                int,
                                quot_t,
                                wrap_t,
                                next_t,
                                sym_wrap,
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
                ChainOp::Rem(c) => {
                    let (_, _, _, _, div_laws) = self.integer_div_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(c.clone())?;
                    let rem_t = self.int_rem_terms(cur_t, c_t)?;
                    let c_abs = c.abs();
                    let max_mag = c_abs.sub(&one_big);
                    let (next_val, raw) = if cur_lower {
                        if ity.sign() == IntegerSign::Signed && cur_val.is_negative() {
                            let target_val = max_mag.negate();
                            let target_t = self.math_literal(target_val.clone())?;
                            let (neg_cap_lt_rem, neg_cap_t) = if !c.is_negative() {
                                let Some(z_lt_c) = self.big_lt_numeral(&zero_big, &c)? else {
                                    return Ok(None);
                                };
                                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                                let ev = self.arena.apply_arguments(gt_fn, &[cur_t, c_t, z_lt_c]);
                                (ev, self.app(neg_fn, c_t))
                            } else {
                                let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                    return Ok(None);
                                };
                                let neg_c = self.app(neg_fn, c_t);
                                let abs_t = self.math_literal(c_abs.clone())?;
                                let neg_neg = self.constant(order.int_neg_neg);
                                let nn_eq = self.app(neg_neg, abs_t);
                                let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                                let z_lt_nc = self
                                    .ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                                let raw_gt =
                                    self.arena.apply_arguments(gt_fn, &[cur_t, neg_c, z_lt_nc]);
                                let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                                let rem_neg_div = self.constant(div_laws.int_rem_neg_divisor);
                                let rem_eq = self.arena.apply_binary(rem_neg_div, cur_t, c_t);
                                let neg_nc = self.app(neg_fn, neg_c);
                                let s1 = self.ord_subst(
                                    true, false, rem_nc, rem_t, neg_nc, rem_eq, raw_gt,
                                )?;
                                let nn_c = self.app(neg_neg, c_t);
                                let ev =
                                    self.ord_subst(true, true, neg_nc, c_t, rem_t, nn_c, s1)?;
                                (ev, c_t)
                            };
                            let to_add1 = self.constant(order.int_lt_to_add_one_le);
                            let add1_le = self
                                .arena
                                .apply_arguments(to_add1, &[neg_cap_t, rem_t, neg_cap_lt_rem]);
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
                            let head = self.constant(div_laws.int_rem_nonneg);
                            let ev = self.arena.apply_arguments(head, &[cur_t, c_t, z_le_cur]);
                            (zero_big.clone(), ev)
                        }
                    } else if ity.sign() == IntegerSign::Signed && cur_val <= zero_big {
                        let cur_le_z = if cur_val.is_zero() {
                            cur_ev
                        } else {
                            let Some(v_le_z) = self.big_le_numeral(&cur_val, &zero_big)? else {
                                return Ok(None);
                            };
                            self.ord_trans(false, false, cur_t, cur_val_t, zero, cur_ev, v_le_z)?
                        };
                        let head = self.constant(div_laws.int_rem_nonpos);
                        let ev = self.arena.apply_arguments(head, &[cur_t, c_t, cur_le_z]);
                        (zero_big.clone(), ev)
                    } else if ity.sign() == IntegerSign::Unsigned && cur_val <= max_mag {
                        let Some(z_le_v) = self.big_le_numeral(&zero_big, &cur_val)? else {
                            return Ok(None);
                        };
                        let head = self.constant(div_laws.int_rem_le_upper);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, c_t, cur_val_t, cur_ev, z_le_v]);
                        (cur_val.clone(), ev)
                    } else {
                        let abs_t = self.math_literal(c_abs.clone())?;
                        let rem_lt_abs = if !c.is_negative() {
                            let Some(z_lt_c) = self.big_lt_numeral(&zero_big, &c)? else {
                                return Ok(None);
                            };
                            let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                            self.arena.apply_arguments(lt_fn, &[cur_t, c_t, z_lt_c])
                        } else {
                            let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                return Ok(None);
                            };
                            let neg_c = self.app(neg_fn, c_t);
                            let neg_neg = self.constant(order.int_neg_neg);
                            let nn_eq = self.app(neg_neg, abs_t);
                            let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                            let z_lt_nc =
                                self.ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                            let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                            let raw_lt =
                                self.arena.apply_arguments(lt_fn, &[cur_t, neg_c, z_lt_nc]);
                            let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                            let rem_neg_div = self.constant(div_laws.int_rem_neg_divisor);
                            let rem_eq = self.arena.apply_binary(rem_neg_div, cur_t, c_t);
                            let s1 =
                                self.ord_subst(true, true, rem_nc, rem_t, neg_c, rem_eq, raw_lt)?;
                            self.ord_subst(true, false, neg_c, abs_t, rem_t, nn_eq, s1)?
                        };
                        let to_add1 = self.constant(order.int_lt_to_add_one_le);
                        let rem1_le_abs = self
                            .arena
                            .apply_arguments(to_add1, &[rem_t, abs_t, rem_lt_abs]);
                        let rem1 = self.binary_terms(BinaryOp::Add, rem_t, one)?;
                        let max_app = self.rem_applied_big(&max_mag)?;
                        let abs_app = self.rem_applied_big(&c_abs)?;
                        let max_p1 = self.binary_terms(BinaryOp::Add, max_app, one)?;
                        let succ_eq = self.rem_succ_applied_big(&max_mag)?;
                        let abs_eq_mp1 = self.symmetry(int, max_p1, abs_app, succ_eq);
                        let rem1_le_mp1 = self.ord_subst(
                            false,
                            false,
                            abs_t,
                            max_p1,
                            rem1,
                            abs_eq_mp1,
                            rem1_le_abs,
                        )?;
                        let cancel_r = self.constant(order.int_sub_cancel_add_right);
                        let rem1_sub1_le = self
                            .arena
                            .apply_arguments(cancel_r, &[max_app, rem1, one, rem1_le_mp1]);
                        let rem1_sub1 = self.binary_terms(BinaryOp::Sub, rem1, one)?;
                        let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
                        let eq_rem = self.arena.apply_binary(sub_cancel, rem_t, one);
                        let max_t = self.math_literal(max_mag.clone())?;
                        let ev = self.ord_subst(
                            false,
                            true,
                            rem1_sub1,
                            rem_t,
                            max_t,
                            eq_rem,
                            rem1_sub1_le,
                        )?;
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
                    let (_, bw_ops) = self.integer_bitwise_ops()?;
                    let and_fn = self.constant(bw_ops.int_and);
                    let and_t = self.arena.apply_binary(and_fn, cur_t, mask_t);
                    let Some(z_le_mask) = self.big_le_numeral(&zero_big, &mask)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let head = self.constant(bw_laws.int_and_nonneg_any_left);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, mask_t, z_le_mask]);
                        (zero_big.clone(), zero, ev)
                    } else {
                        let head = self.constant(bw_laws.int_and_le_right_any_left);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, mask_t, z_le_mask]);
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
                    let (_, bw_ops) = self.integer_bitwise_ops()?;
                    let or_fn = self.constant(bw_ops.int_or);
                    let or_t = self.arena.apply_binary(or_fn, cur_t, lit_t);
                    let Some(z_le_lit) = self.big_le_numeral(&zero_big, &lit)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let head = self.constant(bw_laws.int_or_ge_left_any_left);
                        let cur_le_or = self.arena.apply_arguments(head, &[cur_t, lit_t, z_le_lit]);
                        let val_le_or = self
                            .ord_trans(false, false, cur_val_t, cur_t, or_t, cur_ev, cur_le_or)?;
                        (cur_val.clone(), cur_val_t, val_le_or)
                    } else if cur_val.is_negative() {
                        let Some(v_lt_z) = self.big_lt_numeral(&cur_val, &zero_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_z =
                            self.ord_trans(false, true, cur_t, cur_val_t, zero, cur_ev, v_lt_z)?;
                        let head = self.constant(bw_laws.int_or_neg_le_neg_one);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, lit_t, cur_lt_z, z_le_lit]);
                        (neg_one_big.clone(), neg_one, ev)
                    } else {
                        let width = cur_val.bit_length().max(lit.bit_length());
                        let pow_big = one_big.shl_bits(width);
                        let max_val = pow_big.sub(&one_big);
                        let max_t = self.math_literal(max_val.clone())?;
                        let pow_t = self.math_literal(pow_big.clone())?;
                        let (k_nat, pow_app, pow_eq) = self.rem_pow2_eq_big(width)?;
                        let nat_pow2_fn = self.constant(pow2.nat_pow2);
                        let pk_t = self.app(nat_pow2_fn, k_nat);
                        let sym_pow = self.symmetry(int, pk_t, pow_app, pow_eq);
                        let Some(v_lt_pow) = self.big_lt_numeral(&cur_val, &pow_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_pow =
                            self.ord_trans(false, true, cur_t, cur_val_t, pow_t, cur_ev, v_lt_pow)?;
                        let cur_lt_pk =
                            self.ord_subst(true, false, pow_t, pk_t, cur_t, sym_pow, cur_lt_pow)?;
                        let Some(lit_lt_pow) = self.big_lt_numeral(&lit, &pow_big)? else {
                            return Ok(None);
                        };
                        let lit_lt_pk =
                            self.ord_subst(true, false, pow_t, pk_t, lit_t, sym_pow, lit_lt_pow)?;
                        let head = self.constant(bw_laws.int_or_lt_pow2_any_left);
                        let or_lt_pk = self.arena.apply_arguments(
                            head,
                            &[k_nat, cur_t, lit_t, cur_lt_pk, z_le_lit, lit_lt_pk],
                        );
                        let or_lt_pow =
                            self.ord_subst(true, false, pk_t, pow_t, or_t, pow_eq, or_lt_pk)?;
                        let to_add1 = self.constant(order.int_lt_to_add_one_le);
                        let or1_le_pow = self
                            .arena
                            .apply_arguments(to_add1, &[or_t, pow_t, or_lt_pow]);
                        let or1 = self.binary_terms(BinaryOp::Add, or_t, one)?;
                        let max_app = self.rem_applied_big(&max_val)?;
                        let max_p1 = self.binary_terms(BinaryOp::Add, max_app, one)?;
                        let succ_eq = self.rem_succ_applied_big(&max_val)?;
                        let pow_eq_mp1 = self.symmetry(int, max_p1, pow_app, succ_eq);
                        let or1_le_mp1 = self
                            .ord_subst(false, false, pow_t, max_p1, or1, pow_eq_mp1, or1_le_pow)?;
                        let cancel_r = self.constant(order.int_sub_cancel_add_right);
                        let or1_sub1_le = self
                            .arena
                            .apply_arguments(cancel_r, &[max_app, or1, one, or1_le_mp1]);
                        let or1_sub1 = self.binary_terms(BinaryOp::Sub, or1, one)?;
                        let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
                        let eq_or = self.arena.apply_binary(sub_cancel, or_t, one);
                        let ev =
                            self.ord_subst(false, true, or1_sub1, or_t, max_t, eq_or, or1_sub1_le)?;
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
                ChainOp::SaturatingAdd(c) => {
                    if strict {
                        return Ok(None);
                    }
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(c.clone())?;
                    let sum_val = cur_val.add(&c);
                    let sum_t = self.math_literal(sum_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Add, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Add, cur_val_t, c_t)?;
                    let mono_add = self.constant(order.int_add_monotone_both);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_add,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_add,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_add_big(&cur_val, &c)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, sum_t, cur_op, val_eq, ord_raw)?;
                    let lo_t = self.math_literal(lo.clone())?;
                    let hi_t = self.math_literal(hi.clone())?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, sum_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, cur_op, sum_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_range_numeral_eq(&lo, &hi, &sum_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                    let clamp_val_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, sum_t]);
                    let clamp_cur_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, cur_op]);
                    let s2 = self.ord_subst(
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
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::SaturatingSubUnsigned(c) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(c.clone())?;
                    let diff_val = cur_val.sub(&c);
                    let diff_t = self.math_literal(diff_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let mono_sub = self.constant(order.int_sub_monotone_antitone);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &c)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, diff_t, cur_op, val_eq, ord_raw)?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_nonneg_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[diff_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[cur_op, diff_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_nonneg_numeral_eq(&diff_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_nonneg);
                    let clamp_val_t = self.app(clamp_fn, diff_t);
                    let clamp_cur_t = self.app(clamp_fn, cur_op);
                    let s2 = self.ord_subst(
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
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::SaturatingSubSigned(c) => {
                    if strict {
                        return Ok(None);
                    }
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(c.clone())?;
                    let diff_val = cur_val.sub(&c);
                    let diff_t = self.math_literal(diff_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let mono_sub = self.constant(order.int_sub_monotone_antitone);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &c)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, diff_t, cur_op, val_eq, ord_raw)?;
                    let lo_t = self.math_literal(lo.clone())?;
                    let hi_t = self.math_literal(hi.clone())?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, diff_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, cur_op, diff_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_range_numeral_eq(&lo, &hi, &diff_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                    let clamp_val_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, diff_t]);
                    let clamp_cur_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, cur_op]);
                    let s2 = self.ord_subst(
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
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub,
                    operand,
                } => {
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let delta = if is_sub {
                        raw_val.negate()
                    } else {
                        raw_val.clone()
                    };
                    let next_val = cur_val.add(&delta);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        ity,
                        &operand,
                        &raw_val,
                        is_sub,
                        &extra_evidences,
                        Some((cur_lower, strict, &cur_val, cur_ev)),
                    )? {
                        let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(lo)?;
                        let mod_t = self.math_literal(modulus)?;
                        let raw_t = self.math_literal(raw_val.clone())?;
                        let op_kind = if is_sub { BinaryOp::Sub } else { BinaryOp::Add };
                        let cur_op = self.binary_terms(op_kind, cur_t, raw_t)?;
                        let val_op = self.binary_terms(op_kind, cur_val_t, raw_t)?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, cur_op)?;
                        let sym_wrap = self.symmetry(int, wrap_t, cur_op, wrap_eq);
                        let exact_eq_next = self.transitivity(
                            int,
                            cur_op,
                            wrap_t,
                            next_t,
                            sym_wrap,
                            step.eq_expr_next,
                        );
                        let ord_raw = if strict {
                            let shift_t = if is_sub {
                                self.app(neg_fn, raw_t)
                            } else {
                                raw_t
                            };
                            if cur_lower {
                                self.int_add_lt_mono_right(cur_val_t, cur_t, shift_t, cur_ev)?
                            } else {
                                self.int_add_lt_mono_right(cur_t, cur_val_t, shift_t, cur_ev)?
                            }
                        } else {
                            let mono = self.constant(if is_sub {
                                order.int_sub_monotone_antitone
                            } else {
                                order.int_add_monotone_both
                            });
                            let r_le_r = self.le_refl(raw_t)?;
                            if cur_lower {
                                self.arena.apply_arguments(
                                    mono,
                                    &[cur_val_t, cur_t, raw_t, raw_t, cur_ev, r_le_r],
                                )
                            } else {
                                self.arena.apply_arguments(
                                    mono,
                                    &[cur_t, cur_val_t, raw_t, raw_t, cur_ev, r_le_r],
                                )
                            }
                        };
                        let val_eq = if is_sub {
                            self.rem_eval_sub_big(&cur_val, &raw_val)?
                        } else {
                            self.rem_eval_add_big(&cur_val, &raw_val)?
                        };
                        let s1 = self.ord_subst(
                            strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            strict,
                            !cur_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            exact_eq_next,
                            s1,
                        )?;
                        cur_val = next_val;
                    } else if !strict && !cur_lower && next_val >= hi {
                        let (_, next_le_hi) = self.carrier_bound(&step.next, false, &ity)?;
                        let hi_t = self.math_literal(hi.clone())?;
                        let Some(hi_le_nv) = self.big_le_numeral(&hi, &next_val)? else {
                            return Ok(None);
                        };
                        cur_ev = self.ord_trans(
                            false, false, next_t, hi_t, next_val_t, next_le_hi, hi_le_nv,
                        )?;
                        cur_val = next_val;
                    } else if !strict && cur_lower && next_val <= lo {
                        let (_, lo_le_next) = self.carrier_bound(&step.next, true, &ity)?;
                        let lo_t = self.math_literal(lo.clone())?;
                        let Some(nv_le_lo) = self.big_le_numeral(&next_val, &lo)? else {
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
                ChainOp::WrappingAddBackward { val, operand } => {
                    let (Some(lo), Some(hi)) = (ity.minimum_big(), ity.maximum_big()) else {
                        return Ok(None);
                    };
                    let modulus = hi.sub(&lo).add(&BigInt::from(1u64));
                    let lo_t = self.math_literal(lo.clone())?;
                    let hi_t = self.math_literal(hi.clone())?;
                    let mod_t = self.math_literal(modulus.clone())?;
                    let c_t = self.math_literal(val.clone())?;
                    let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                    let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                    let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                    let ord_sum = if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        ity,
                        &operand,
                        &val,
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
                    } else if (val > zero_big && cur_lower && cur_val <= hi)
                        || (val < zero_big && !cur_lower && cur_val >= lo)
                    {
                        let (_, _, cmp_ops, cmp_laws) = self.integer_compare_laws()?;
                        let (_, _, wrap_laws) = self.integer_wrap_laws()?;
                        let hi_plus_1 = lo.add(&modulus);
                        let hi1_t = self.math_literal(hi_plus_1.clone())?;
                        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
                        let Some(hi_lt_hi1) = self.big_lt_numeral(&hi, &hi_plus_1)? else {
                            return Ok(None);
                        };
                        let lom_eq = self.rem_eval_add_big(&lo, &modulus)?;
                        let sym_lom = self.symmetry(int, lom_t, hi1_t, lom_eq);
                        let hi_lt_lom =
                            self.ord_subst(true, false, hi1_t, lom_t, hi_t, sym_lom, hi_lt_hi1)?;

                        let le_bool_fn = self.constant(cmp_ops.int_le_bool);
                        let true_to_le = self.constant(cmp_laws.int_le_bool_true_to_le);
                        let false_to_lt = self.constant(cmp_laws.int_le_bool_false_to_lt);
                        let le_lt_trans = self.constant(order.int_le_lt_trans);
                        let lt_le_trans = self.constant(order.int_lt_le_trans);
                        let lt_to_le = self.constant(order.int_lt_to_le);
                        let wrap_id = self.constant(wrap_laws.int_wrap_range_id);
                        let rel_fn = self.constant(if strict { core.int_lt } else { core.int_le });
                        let goal_ty = if cur_lower {
                            self.arena.apply_binary(rel_fn, cur_val_t, next_plus_c)
                        } else {
                            self.arena.apply_binary(rel_fn, next_plus_c, cur_val_t)
                        };

                        let (scrut, zero_branch, one_branch) = if cur_lower {
                            // `val > 0 && cur_val <= hi`: we already know `lo <= next_plus_c`.
                            let (_, lo_le_next) = self.carrier_bound(&operand, true, &ity)?;
                            let lo_plus_c_val = lo.add(&val);
                            let lo_plus_c_t = self.math_literal(lo_plus_c_val.clone())?;
                            let lo_op_c = self.binary_terms(BinaryOp::Add, lo_t, c_t)?;
                            let c_le_c = self.le_refl(c_t)?;
                            let mono_add = self.constant(order.int_add_monotone_both);
                            let raw_lo = self.arena.apply_arguments(
                                mono_add,
                                &[lo_t, next_t, c_t, c_t, lo_le_next, c_le_c],
                            );
                            let eq_lpc = self.rem_eval_add_big(&lo, &val)?;
                            let lpc_le_sum = self.ord_subst(
                                false,
                                true,
                                lo_op_c,
                                lo_plus_c_t,
                                next_plus_c,
                                eq_lpc,
                                raw_lo,
                            )?;
                            let Some(lo_le_lpc) = self.big_le_numeral(&lo, &lo_plus_c_val)? else {
                                return Ok(None);
                            };
                            let lo_le_sum = self.ord_trans(
                                false,
                                false,
                                lo_t,
                                lo_plus_c_t,
                                next_plus_c,
                                lo_le_lpc,
                                lpc_le_sum,
                            )?;
                            let Some(cv_le_hi) = self.big_le_numeral(&cur_val, &hi)? else {
                                return Ok(None);
                            };

                            let scrut = self.arena.apply_binary(le_bool_fn, next_plus_c, hi_t);
                            // one_branch (`next_plus_c <= hi`): `wrap_range_id` rewrites `cur = next_plus_c`.
                            let one_dom = self.id(self.two, scrut, self.two_one);
                            let s_sum = shift(&mut self.arena, next_plus_c, 0, 1);
                            let s_hi = shift(&mut self.arena, hi_t, 0, 1);
                            let s_lo = shift(&mut self.arena, lo_t, 0, 1);
                            let s_mod = shift(&mut self.arena, mod_t, 0, 1);
                            let s_lom = shift(&mut self.arena, lom_t, 0, 1);
                            let s_hi_lt_lom = shift(&mut self.arena, hi_lt_lom, 0, 1);
                            let s_lo_le_sum = shift(&mut self.arena, lo_le_sum, 0, 1);
                            let s_cur = shift(&mut self.arena, cur_t, 0, 1);
                            let s_wrap = shift(&mut self.arena, wrap_t, 0, 1);
                            let s_cur_eq_wrap = shift(&mut self.arena, cur_eq_wrap, 0, 1);
                            let s_cv = shift(&mut self.arena, cur_val_t, 0, 1);
                            let s_cur_ev = shift(&mut self.arena, cur_ev, 0, 1);
                            let v0 = self.var(0);
                            let sum_le_hi =
                                self.arena.apply_arguments(true_to_le, &[s_sum, s_hi, v0]);
                            let sum_lt_lom = self.arena.apply_arguments(
                                le_lt_trans,
                                &[s_sum, s_hi, s_lom, sum_le_hi, s_hi_lt_lom],
                            );
                            let wrap_eq_sum = self.arena.apply_arguments(
                                wrap_id,
                                &[s_lo, s_mod, s_sum, s_lo_le_sum, sum_lt_lom],
                            );
                            let cur_eq_sum = self.transitivity(
                                int,
                                s_cur,
                                s_wrap,
                                s_sum,
                                s_cur_eq_wrap,
                                wrap_eq_sum,
                            );
                            let one_body = self.ord_subst(
                                strict, false, s_cur, s_sum, s_cv, cur_eq_sum, s_cur_ev,
                            )?;
                            let one_branch = self.arena.insert(Term::Lambda {
                                domain: one_dom,
                                body: one_body,
                            });

                            // zero_branch (`hi < next_plus_c`): `cur_val <= hi < next_plus_c`.
                            let zero_dom = self.id(self.two, scrut, self.two_zero);
                            let s_cv_le_hi = shift(&mut self.arena, cv_le_hi, 0, 1);
                            let hi_lt_sum =
                                self.arena.apply_arguments(false_to_lt, &[s_sum, s_hi, v0]);
                            let cv_lt_sum = self.arena.apply_arguments(
                                le_lt_trans,
                                &[s_cv, s_hi, s_sum, s_cv_le_hi, hi_lt_sum],
                            );
                            let zero_body = if strict {
                                cv_lt_sum
                            } else {
                                self.arena
                                    .apply_arguments(lt_to_le, &[s_cv, s_sum, cv_lt_sum])
                            };
                            let zero_branch = self.arena.insert(Term::Lambda {
                                domain: zero_dom,
                                body: zero_body,
                            });
                            (scrut, zero_branch, one_branch)
                        } else {
                            // `val < 0 && lo <= cur_val`: we already know `next_plus_c <= hi`.
                            let (_, next_le_hi) = self.carrier_bound(&operand, false, &ity)?;
                            let hi_plus_c_val = hi.add(&val);
                            let hi_plus_c_t = self.math_literal(hi_plus_c_val.clone())?;
                            let hi_op_c = self.binary_terms(BinaryOp::Add, hi_t, c_t)?;
                            let c_le_c = self.le_refl(c_t)?;
                            let mono_add = self.constant(order.int_add_monotone_both);
                            let raw_hi = self.arena.apply_arguments(
                                mono_add,
                                &[next_t, hi_t, c_t, c_t, next_le_hi, c_le_c],
                            );
                            let eq_hpc = self.rem_eval_add_big(&hi, &val)?;
                            let sum_le_hpc = self.ord_subst(
                                false,
                                false,
                                hi_op_c,
                                hi_plus_c_t,
                                next_plus_c,
                                eq_hpc,
                                raw_hi,
                            )?;
                            let Some(hpc_le_hi) = self.big_le_numeral(&hi_plus_c_val, &hi)? else {
                                return Ok(None);
                            };
                            let sum_le_hi = self.ord_trans(
                                false,
                                false,
                                next_plus_c,
                                hi_plus_c_t,
                                hi_t,
                                sum_le_hpc,
                                hpc_le_hi,
                            )?;
                            let sum_lt_lom = self.arena.apply_arguments(
                                le_lt_trans,
                                &[next_plus_c, hi_t, lom_t, sum_le_hi, hi_lt_lom],
                            );
                            let Some(lo_le_cv) = self.big_le_numeral(&lo, &cur_val)? else {
                                return Ok(None);
                            };

                            let scrut = self.arena.apply_binary(le_bool_fn, lo_t, next_plus_c);
                            // one_branch (`lo <= next_plus_c`): `wrap_range_id` rewrites `cur = next_plus_c`.
                            let one_dom = self.id(self.two, scrut, self.two_one);
                            let s_sum = shift(&mut self.arena, next_plus_c, 0, 1);
                            let s_lo = shift(&mut self.arena, lo_t, 0, 1);
                            let s_mod = shift(&mut self.arena, mod_t, 0, 1);
                            let s_sum_lt_lom = shift(&mut self.arena, sum_lt_lom, 0, 1);
                            let s_cur = shift(&mut self.arena, cur_t, 0, 1);
                            let s_wrap = shift(&mut self.arena, wrap_t, 0, 1);
                            let s_cur_eq_wrap = shift(&mut self.arena, cur_eq_wrap, 0, 1);
                            let s_cv = shift(&mut self.arena, cur_val_t, 0, 1);
                            let s_cur_ev = shift(&mut self.arena, cur_ev, 0, 1);
                            let v0 = self.var(0);
                            let lo_le_sum =
                                self.arena.apply_arguments(true_to_le, &[s_lo, s_sum, v0]);
                            let wrap_eq_sum = self.arena.apply_arguments(
                                wrap_id,
                                &[s_lo, s_mod, s_sum, lo_le_sum, s_sum_lt_lom],
                            );
                            let cur_eq_sum = self.transitivity(
                                int,
                                s_cur,
                                s_wrap,
                                s_sum,
                                s_cur_eq_wrap,
                                wrap_eq_sum,
                            );
                            let one_body = self.ord_subst(
                                strict, true, s_cur, s_sum, s_cv, cur_eq_sum, s_cur_ev,
                            )?;
                            let one_branch = self.arena.insert(Term::Lambda {
                                domain: one_dom,
                                body: one_body,
                            });

                            // zero_branch (`next_plus_c < lo`): `next_plus_c < lo <= cur_val`.
                            let zero_dom = self.id(self.two, scrut, self.two_zero);
                            let s_lo_le_cv = shift(&mut self.arena, lo_le_cv, 0, 1);
                            let sum_lt_lo =
                                self.arena.apply_arguments(false_to_lt, &[s_lo, s_sum, v0]);
                            let sum_lt_cv = self.arena.apply_arguments(
                                lt_le_trans,
                                &[s_sum, s_lo, s_cv, sum_lt_lo, s_lo_le_cv],
                            );
                            let zero_body = if strict {
                                sum_lt_cv
                            } else {
                                self.arena
                                    .apply_arguments(lt_to_le, &[s_sum, s_cv, sum_lt_cv])
                            };
                            let zero_branch = self.arena.insert(Term::Lambda {
                                domain: zero_dom,
                                body: zero_body,
                            });
                            (scrut, zero_branch, one_branch)
                        };

                        let scrut_s1 = shift(&mut self.arena, scrut, 0, 1);
                        let goal_s2 = shift(&mut self.arena, goal_ty, 0, 2);
                        let v0 = self.var(0);
                        let eq_scrut_v0 = self.id(self.two, scrut_s1, v0);
                        let motive_body = self.pi(eq_scrut_v0, goal_s2);
                        let motive = self.arena.insert(Term::Lambda {
                            domain: self.two,
                            body: motive_body,
                        });
                        let split_fn = self.arena.insert(Term::CaseTwo {
                            motive,
                            zero_branch,
                            one_branch,
                            scrutinee: scrut,
                        });
                        let scrut_refl = self.refl(self.two, scrut);
                        self.app(split_fn, scrut_refl)
                    } else {
                        return Ok(None);
                    };

                    // Subtract `c_t` from both sides and cancel `(next_t + c_t) - c_t = next_t`.
                    let next_val = cur_val.sub(&val);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let sum_sub_c = self.binary_terms(BinaryOp::Sub, next_plus_c, c_t)?;
                    let val_sub_c = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let ord_sub = if strict {
                        let neg_c = self.app(neg_fn, c_t);
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, next_plus_c, neg_c, ord_sum)?
                        } else {
                            self.int_add_lt_mono_right(next_plus_c, cur_val_t, neg_c, ord_sum)?
                        }
                    } else {
                        let mono_sub = self.constant(order.int_sub_monotone_antitone);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono_sub,
                                &[cur_val_t, next_plus_c, c_t, c_t, ord_sum, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono_sub,
                                &[next_plus_c, cur_val_t, c_t, c_t, ord_sum, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &val)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_sub_c, next_val_t, sum_sub_c, val_eq, ord_sub,
                    )?;
                    let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                    let cancel_eq = self.arena.apply_binary(cancel_fn, next_t, c_t);
                    cur_ev = self.ord_subst(
                        strict, !cur_lower, sum_sub_c, next_t, next_val_t, cancel_eq, s1,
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
                    let mono_r = self.constant(mul_laws.int_mul_le_mono_right);
                    let ord_raw = if cur_lower {
                        self.arena
                            .apply_arguments(mono_r, &[cur_val_t, cur_t, d_t, z_le_d, cur_ev])
                    } else {
                        self.arena
                            .apply_arguments(mono_r, &[cur_t, cur_val_t, d_t, z_le_d, cur_ev])
                    };
                    let val_eq = self.rem_eval_mul_big(&cur_val, &d_val)?;
                    let s1 = self.ord_subst(
                        false, cur_lower, val_mul_d, next_val_t, cur_mul_d, val_eq, ord_raw,
                    )?;
                    let sym_pow = self.symmetry(int, pow_t, d_t, pow_eq);
                    let eq_d_pow = {
                        let shifted_l = shift(&mut self.arena, cur_mul_d, 0, 2);
                        let shifted_c = shift(&mut self.arena, cur_t, 0, 2);
                        let v1 = self.var(1);
                        let rhs = self.arena.apply_binary(mul_fn, shifted_c, v1);
                        let body = self.id(int, shifted_l, rhs);
                        let base = self.refl(int, cur_mul_d);
                        self.id_elim(int, d_t, pow_t, sym_pow, base, body)
                    };
                    let full_eq = self.transitivity(
                        int,
                        cur_mul_d,
                        cur_mul_pow,
                        next_t,
                        eq_d_pow,
                        step.eq_expr_next,
                    );
                    cur_ev = self.ord_subst(
                        false, !cur_lower, cur_mul_d, next_t, next_val_t, full_eq, s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::ShiftRight(count) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, _, floor_div) = self.integer_floor_div_laws()?;
                    let (_, div_ops) = self.integer_div_ops()?;
                    let fd_fn = self.constant(div_ops.int_floor_div);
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
                        let sym_mul = self.symmetry(int, kd_t, prod_t, mul_eq);
                        let Some(prod_le_v) = self.big_le_numeral(&prod_val, &cur_val)? else {
                            return Ok(None);
                        };
                        let kd_le_v = self
                            .ord_subst(false, true, prod_t, kd_t, cur_val_t, sym_mul, prod_le_v)?;
                        let kd_le_cur =
                            self.ord_trans(false, false, kd_t, cur_val_t, cur_t, kd_le_v, cur_ev)?;
                        let head = self.constant(floor_div.int_floor_div_lower);
                        self.arena
                            .apply_arguments(head, &[cur_t, d_t, k_t, z_lt_d, kd_le_cur])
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
                        let sym_mul = self.symmetry(int, k1d_t, prod_t, mul_eq);
                        let cur_lt_k1d = self.ord_subst(
                            true,
                            false,
                            prod_t,
                            k1d_t,
                            cur_t,
                            sym_mul,
                            cur_lt_prod,
                        )?;
                        let add1_eq = self.rem_eval_add_big(&k_val, &one_big)?;
                        let sym_add1 = self.symmetry(int, k_add_1, k1_t, add1_eq);
                        let eq_k1d = {
                            let shifted_l = shift(&mut self.arena, k1d_t, 0, 2);
                            let shifted_d = shift(&mut self.arena, d_t, 0, 2);
                            let v1 = self.var(1);
                            let rhs = self.arena.apply_binary(mul_fn, v1, shifted_d);
                            let body = self.id(int, shifted_l, rhs);
                            let base = self.refl(int, k1d_t);
                            self.id_elim(int, k1_t, k_add_1, sym_add1, base, body)
                        };
                        let cur_lt_kadd1_d = self
                            .ord_subst(true, false, k1d_t, kadd1_d_t, cur_t, eq_k1d, cur_lt_k1d)?;
                        let head = self.constant(floor_div.int_floor_div_upper);
                        self.arena
                            .apply_arguments(head, &[cur_t, d_t, k_t, z_lt_d, cur_lt_kadd1_d])
                    };
                    let sym_pow = self.symmetry(int, pow_t, d_t, pow_eq);
                    let eq_d_pow = {
                        let shifted_l = shift(&mut self.arena, fd_d, 0, 2);
                        let shifted_c = shift(&mut self.arena, cur_t, 0, 2);
                        let v1 = self.var(1);
                        let rhs = self.arena.apply_binary(fd_fn, shifted_c, v1);
                        let body = self.id(int, shifted_l, rhs);
                        let base = self.refl(int, fd_d);
                        self.id_elim(int, d_t, pow_t, sym_pow, base, body)
                    };
                    let full_eq =
                        self.transitivity(int, fd_d, fd_pow, next_t, eq_d_pow, step.eq_expr_next);
                    cur_ev =
                        self.ord_subst(false, !cur_lower, fd_d, next_t, k_t, full_eq, fd_ord)?;
                    cur_val = k_val;
                }
            }
            cur_term = step.next;
        }

        if cur_term != witness.target || cur_lower != goal_lower {
            return Ok(None);
        }
        if cur_val == g_val && strict == goal_strict {
            return Ok(Some(cur_ev));
        }
        let target_t = self.fixed_scalar_term(&witness.target)?;
        let cur_val_t = self.math_literal(cur_val.clone())?;
        let g_t = self.fixed_scalar_term(goal_lit)?;
        if strict == goal_strict {
            if goal_lower {
                let Some(g_le_cur) = self.big_le_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, strict, g_t, cur_val_t, target_t, g_le_cur, cur_ev,
                )?))
            } else {
                let Some(cur_le_g) = self.big_le_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    strict, false, target_t, cur_val_t, g_t, cur_ev, cur_le_g,
                )?))
            }
        } else if !strict && goal_strict {
            if goal_lower {
                let Some(g_lt_cur) = self.big_lt_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    true, false, g_t, cur_val_t, target_t, g_lt_cur, cur_ev,
                )?))
            } else {
                let Some(cur_lt_g) = self.big_lt_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, true, target_t, cur_val_t, g_t, cur_ev, cur_lt_g,
                )?))
            }
        } else {
            // `strict && !goal_strict`
            let le_ev = if goal_lower {
                self.le_of_lt(cur_val_t, target_t, cur_ev)?
            } else {
                self.le_of_lt(target_t, cur_val_t, cur_ev)?
            };
            if cur_val == g_val {
                return Ok(Some(le_ev));
            }
            if goal_lower {
                let Some(g_le_cur) = self.big_le_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, false, g_t, cur_val_t, target_t, g_le_cur, le_ev,
                )?))
            } else {
                let Some(cur_le_g) = self.big_le_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, false, target_t, cur_val_t, g_t, le_ev, cur_le_g,
                )?))
            }
        }
    }

    /// Derive `q_val <= int_quot(cur_t, c)` or `int_quot(cur_t, c) <= q_val` from
    /// `cur_val <= cur_t` (or `cur_t <= cur_val`) for any nonzero literal divisor `c`.
    fn quot_const_bound_evidence(
        &mut self,
        cur_t: TermHandle,
        cur_val: &BigInt,
        cur_lower: bool,
        cur_ev: TermHandle,
        c: &BigInt,
    ) -> Result<Option<(BigInt, bool, TermHandle)>, BoundedDenotationError> {
        let (core, _, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let mul_fn = self.constant(core.int_mul);
        let zero_big = BigInt::zero();
        let one_big = BigInt::from_i64(1);
        let neg_one_big = BigInt::from_i64(-1);
        let Some((q_val, _)) = cur_val.div_rem(c) else {
            return Ok(None);
        };
        let next_lower = cur_lower ^ c.is_negative();
        let c_t = self.math_literal(c.clone())?;
        let q_t = self.math_literal(q_val.clone())?;
        let cur_val_t = self.math_literal(cur_val.clone())?;
        let raw = if !c.is_negative() {
            let Some(one_le_c) = self.big_le_numeral(&one_big, c)? else {
                return Ok(None);
            };
            if !next_lower {
                if q_val.is_negative() {
                    let prod = q_val.mul(c);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(v_le_p) = self.big_le_numeral(cur_val, &prod)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&q_val, c)?;
                    let qc = self.binary_terms(BinaryOp::Mul, q_t, c_t)?;
                    let sym_eq = self.symmetry(int, qc, prod_t, mul_eq);
                    let v_le_qc =
                        self.ord_subst(false, false, prod_t, qc, cur_val_t, sym_eq, v_le_p)?;
                    let cur_le_qc =
                        self.ord_trans(false, false, cur_t, cur_val_t, qc, cur_ev, v_le_qc)?;
                    let head = self.constant(div_laws.int_quot_bound_pos_upper);
                    self.arena
                        .apply_arguments(head, &[c_t, cur_t, q_t, one_le_c, cur_le_qc])
                } else {
                    let Some(z_le_q) = self.big_le_numeral(&zero_big, &q_val)? else {
                        return Ok(None);
                    };
                    let q1 = q_val.add(&one_big);
                    let q1_t = self.math_literal(q1.clone())?;
                    let prod = q1.mul(c);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(v_lt_p) = self.big_lt_numeral(cur_val, &prod)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&q1, c)?;
                    let q1c = self.binary_terms(BinaryOp::Mul, q1_t, c_t)?;
                    let sym_eq = self.symmetry(int, q1c, prod_t, mul_eq);
                    let v_lt_q1c =
                        self.ord_subst(true, false, prod_t, q1c, cur_val_t, sym_eq, v_lt_p)?;
                    let cur_lt_q1c =
                        self.ord_trans(false, true, cur_t, cur_val_t, q1c, cur_ev, v_lt_q1c)?;
                    let q_plus_1 = self.binary_terms(BinaryOp::Add, q_t, one)?;
                    let qp1_c = self.binary_terms(BinaryOp::Mul, q_plus_1, c_t)?;
                    let succ_eq = self.rem_succ_applied_big(&q_val)?;
                    let sym_succ = self.symmetry(int, q_plus_1, q1_t, succ_eq);
                    let mul_q1_eq = {
                        let shifted_kb = shift(&mut self.arena, q1c, 0, 2);
                        let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                        let v1 = self.var(1);
                        let v1_c = self.arena.apply_binary(mul_fn, v1, shifted_c);
                        let body = self.id(int, shifted_kb, v1_c);
                        let base = self.refl(int, q1c);
                        self.id_elim(int, q1_t, q_plus_1, sym_succ, base, body)
                    };
                    let cur_lt_expr =
                        self.ord_subst(true, false, q1c, qp1_c, cur_t, mul_q1_eq, cur_lt_q1c)?;
                    let head = self.constant(div_laws.int_quot_bound_pos_upper_strict);
                    self.arena
                        .apply_arguments(head, &[c_t, cur_t, q_t, z_le_q, one_le_c, cur_lt_expr])
                }
            } else if q_val > zero_big {
                let prod = q_val.mul(c);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(p_le_v) = self.big_le_numeral(&prod, cur_val)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&q_val, c)?;
                let qc = self.binary_terms(BinaryOp::Mul, q_t, c_t)?;
                let sym_eq = self.symmetry(int, qc, prod_t, mul_eq);
                let qc_le_v = self.ord_subst(false, true, prod_t, qc, cur_val_t, sym_eq, p_le_v)?;
                let qc_le_cur =
                    self.ord_trans(false, false, qc, cur_val_t, cur_t, qc_le_v, cur_ev)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower);
                self.arena
                    .apply_arguments(head, &[c_t, cur_t, q_t, one_le_c, qc_le_cur])
            } else {
                let Some(q_le_z) = self.big_le_numeral(&q_val, &zero_big)? else {
                    return Ok(None);
                };
                let qm1 = q_val.sub(&one_big);
                let qm1_t = self.math_literal(qm1.clone())?;
                let prod = qm1.mul(c);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(p_lt_v) = self.big_lt_numeral(&prod, cur_val)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&qm1, c)?;
                let qm1c = self.binary_terms(BinaryOp::Mul, qm1_t, c_t)?;
                let sym_eq = self.symmetry(int, qm1c, prod_t, mul_eq);
                let qm1c_lt_v =
                    self.ord_subst(true, true, prod_t, qm1c, cur_val_t, sym_eq, p_lt_v)?;
                let qm1c_lt_cur =
                    self.ord_trans(true, false, qm1c, cur_val_t, cur_t, qm1c_lt_v, cur_ev)?;
                let q_sub_1 = self.binary_terms(BinaryOp::Sub, q_t, one)?;
                let qm1_expr_c = self.binary_terms(BinaryOp::Mul, q_sub_1, c_t)?;
                let sub_eq = self.rem_nonpos_sub_one_eq(&q_val)?;
                let sym_sub = self.symmetry(int, q_sub_1, qm1_t, sub_eq);
                let mul_qm1_eq = {
                    let shifted_kb = shift(&mut self.arena, qm1c, 0, 2);
                    let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                    let v1 = self.var(1);
                    let v1_c = self.arena.apply_binary(mul_fn, v1, shifted_c);
                    let body = self.id(int, shifted_kb, v1_c);
                    let base = self.refl(int, qm1c);
                    self.id_elim(int, qm1_t, q_sub_1, sym_sub, base, body)
                };
                let expr_lt_cur =
                    self.ord_subst(true, true, qm1c, qm1_expr_c, cur_t, mul_qm1_eq, qm1c_lt_cur)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower_strict);
                self.arena
                    .apply_arguments(head, &[c_t, cur_t, q_t, q_le_z, one_le_c, expr_lt_cur])
            }
        } else {
            let Some(c_le_n1) = self.big_le_numeral(c, &neg_one_big)? else {
                return Ok(None);
            };
            if !next_lower {
                if q_val.is_negative() {
                    let prod = q_val.mul(c);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(p_le_v) = self.big_le_numeral(&prod, cur_val)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&q_val, c)?;
                    let qc = self.binary_terms(BinaryOp::Mul, q_t, c_t)?;
                    let sym_eq = self.symmetry(int, qc, prod_t, mul_eq);
                    let qc_le_v =
                        self.ord_subst(false, true, prod_t, qc, cur_val_t, sym_eq, p_le_v)?;
                    let qc_le_cur =
                        self.ord_trans(false, false, qc, cur_val_t, cur_t, qc_le_v, cur_ev)?;
                    let head = self.constant(div_laws.int_quot_bound_neg_upper);
                    self.arena
                        .apply_arguments(head, &[c_t, cur_t, q_t, c_le_n1, qc_le_cur])
                } else {
                    let Some(z_le_q) = self.big_le_numeral(&zero_big, &q_val)? else {
                        return Ok(None);
                    };
                    let q1 = q_val.add(&one_big);
                    let q1_t = self.math_literal(q1.clone())?;
                    let prod = q1.mul(c);
                    let prod_t = self.math_literal(prod.clone())?;
                    let Some(p_lt_v) = self.big_lt_numeral(&prod, cur_val)? else {
                        return Ok(None);
                    };
                    let mul_eq = self.rem_eval_mul_big(&q1, c)?;
                    let q1c = self.binary_terms(BinaryOp::Mul, q1_t, c_t)?;
                    let sym_eq = self.symmetry(int, q1c, prod_t, mul_eq);
                    let q1c_lt_v =
                        self.ord_subst(true, true, prod_t, q1c, cur_val_t, sym_eq, p_lt_v)?;
                    let q1c_lt_cur =
                        self.ord_trans(true, false, q1c, cur_val_t, cur_t, q1c_lt_v, cur_ev)?;
                    let q_plus_1 = self.binary_terms(BinaryOp::Add, q_t, one)?;
                    let qp1_c = self.binary_terms(BinaryOp::Mul, q_plus_1, c_t)?;
                    let succ_eq = self.rem_succ_applied_big(&q_val)?;
                    let sym_succ = self.symmetry(int, q_plus_1, q1_t, succ_eq);
                    let mul_q1_eq = {
                        let shifted_kb = shift(&mut self.arena, q1c, 0, 2);
                        let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                        let v1 = self.var(1);
                        let v1_c = self.arena.apply_binary(mul_fn, v1, shifted_c);
                        let body = self.id(int, shifted_kb, v1_c);
                        let base = self.refl(int, q1c);
                        self.id_elim(int, q1_t, q_plus_1, sym_succ, base, body)
                    };
                    let expr_lt_cur =
                        self.ord_subst(true, true, q1c, qp1_c, cur_t, mul_q1_eq, q1c_lt_cur)?;
                    let head = self.constant(div_laws.int_quot_bound_neg_upper_strict);
                    self.arena
                        .apply_arguments(head, &[c_t, cur_t, q_t, z_le_q, c_le_n1, expr_lt_cur])
                }
            } else if q_val > zero_big {
                let prod = q_val.mul(c);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(v_le_p) = self.big_le_numeral(cur_val, &prod)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&q_val, c)?;
                let qc = self.binary_terms(BinaryOp::Mul, q_t, c_t)?;
                let sym_eq = self.symmetry(int, qc, prod_t, mul_eq);
                let v_le_qc =
                    self.ord_subst(false, false, prod_t, qc, cur_val_t, sym_eq, v_le_p)?;
                let cur_le_qc =
                    self.ord_trans(false, false, cur_t, cur_val_t, qc, cur_ev, v_le_qc)?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower);
                self.arena
                    .apply_arguments(head, &[c_t, cur_t, q_t, c_le_n1, cur_le_qc])
            } else {
                let Some(q_le_z) = self.big_le_numeral(&q_val, &zero_big)? else {
                    return Ok(None);
                };
                let qm1 = q_val.sub(&one_big);
                let qm1_t = self.math_literal(qm1.clone())?;
                let prod = qm1.mul(c);
                let prod_t = self.math_literal(prod.clone())?;
                let Some(v_lt_p) = self.big_lt_numeral(cur_val, &prod)? else {
                    return Ok(None);
                };
                let mul_eq = self.rem_eval_mul_big(&qm1, c)?;
                let qm1c = self.binary_terms(BinaryOp::Mul, qm1_t, c_t)?;
                let sym_eq = self.symmetry(int, qm1c, prod_t, mul_eq);
                let v_lt_qm1c =
                    self.ord_subst(true, false, prod_t, qm1c, cur_val_t, sym_eq, v_lt_p)?;
                let cur_lt_qm1c =
                    self.ord_trans(false, true, cur_t, cur_val_t, qm1c, cur_ev, v_lt_qm1c)?;
                let q_sub_1 = self.binary_terms(BinaryOp::Sub, q_t, one)?;
                let qm1_expr_c = self.binary_terms(BinaryOp::Mul, q_sub_1, c_t)?;
                let sub_eq = self.rem_nonpos_sub_one_eq(&q_val)?;
                let sym_sub = self.symmetry(int, q_sub_1, qm1_t, sub_eq);
                let mul_qm1_eq = {
                    let shifted_kb = shift(&mut self.arena, qm1c, 0, 2);
                    let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                    let v1 = self.var(1);
                    let v1_c = self.arena.apply_binary(mul_fn, v1, shifted_c);
                    let body = self.id(int, shifted_kb, v1_c);
                    let base = self.refl(int, qm1c);
                    self.id_elim(int, qm1_t, q_sub_1, sym_sub, base, body)
                };
                let cur_lt_expr = self.ord_subst(
                    true,
                    false,
                    qm1c,
                    qm1_expr_c,
                    cur_t,
                    mul_qm1_eq,
                    cur_lt_qm1c,
                )?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower_strict);
                self.arena
                    .apply_arguments(head, &[c_t, cur_t, q_t, q_le_z, c_le_n1, cur_lt_expr])
            }
        };
        Ok(Some((q_val, next_lower, raw)))
    }

    pub(super) fn unsigned_subtract_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        w: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::ExactIntegerSubtract {
            scalar_type: ty,
            left: l,
            right: r,
        } = &w.target
        else {
            return Ok(None);
        };
        let direct =
            |t: &ScalarTerm| matches!(t, ScalarTerm::Value { .. } | ScalarTerm::Integer { .. });
        if !ty.is_computational()
            || ty.sign() != IntegerSign::Unsigned
            || !w.definition_axioms.is_empty()
            || !w.literal_axioms.is_empty()
            || &w.root != r.as_ref()
            || l == r
            || !direct(l)
            || !direct(r)
            || prem != &Proposition::LessOrEqual((**r).clone(), (**l).clone())
        {
            return Ok(None);
        }
        let (lt, rt, z, gty) = (
            self.fixed_scalar_term(l)?,
            self.fixed_scalar_term(r)?,
            self.binary_term(false, 0)?,
            self.denote(goal)?,
        );
        let Some(IntegerRelation::LessOrEqual { right: diff, .. }) = self.integer_relation(gty)
        else {
            unreachable!()
        };
        if let (Some((_, IntegerValue::Unsigned(lv))), Some((_, IntegerValue::Unsigned(rv)))) =
            (l.integer_value(), r.integer_value())
        {
            if lv < rv {
                let ord =
                    self.literal_order(IntegerValue::Unsigned(lv), IntegerValue::Unsigned(rv))?;
                let c = self.ord_trans(true, false, lt, rt, lt, ord, ev)?;
                let absurd = self.irreflexive(lt, c)?;
                return Ok(Some(self.empty_elim(gty, absurd)));
            }
            let s =
                self.literal_order(IntegerValue::Unsigned(0), IntegerValue::Unsigned(lv - rv))?;
            return self.le_of_lt(z, diff, s).map(Some);
        }
        let sdiff = self.binary_terms(BinaryOp::Sub, lt, lt)?;
        let (ord, eq) = (
            self.law(CoreLaw::SubLeAntitone, &[lt, rt, lt, ev])?,
            self.law(CoreLaw::SubSelfZero, &[lt])?,
        );
        self.ord_subst(false, true, sdiff, z, diff, eq, ord)
            .map(Some)
    }

    pub(super) fn sub_below_self(
        &mut self,
        minuend: TermHandle,
        subtrahend: TermHandle,
        diff: TermHandle,
        pos_ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let z = self.binary_term(false, 0)?;
        let sz = self.binary_terms(BinaryOp::Sub, minuend, z)?;
        let (dec, eq) = (
            self.law(CoreLaw::SubAntitone, &[minuend, z, subtrahend, pos_ev])?,
            self.law(CoreLaw::SubZero, &[minuend])?,
        );
        self.ord_subst(true, false, sz, minuend, diff, eq, dec)
    }

    pub(super) fn subtraction_evidence(
        &mut self,
        diff: &Proposition,
        dev: TermHandle,
        pev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::Equal(res, sub @ ScalarTerm::ExactIntegerSubtract { left, right, .. }) =
            diff
        else {
            unreachable!()
        };
        let (rest, lt, rt, subt, z) = (
            self.fixed_scalar_term(res)?,
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
            self.fixed_scalar_term(sub)?,
            self.binary_term(false, 0)?,
        );
        let dec = if let Some((_, v)) = sub.integer_value() {
            let (_, d) = right.integer_value().expect("evaluated operands");
            if matches!(d, IntegerValue::Signed(x) if x <= 0) || d == IntegerValue::Unsigned(0) {
                let absurd = if d == IntegerValue::Signed(0) || d == IntegerValue::Unsigned(0) {
                    self.irreflexive(z, pev)?
                } else {
                    self.order_contradiction(true, z, rt, IntegerValue::Signed(0), d, pev)?
                };
                let ty = self.denote(goal)?;
                return Ok(self.empty_elim(ty, absurd));
            }
            self.literal_order(v, left.integer_value().expect("evaluated").1)?
        } else {
            self.sub_below_self(lt, rt, subt, pev)?
        };
        let int = self.integer_constant()?;
        let eq = self.symmetry(int, rest, subt, dev);
        self.ord_subst(true, true, subt, rest, lt, eq, dec)
    }

    pub(super) fn addition_order_evidence(
        &mut self,
        sum: &Proposition,
        sev: TermHandle,
        pev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::Equal(res, add @ ScalarTerm::ExactIntegerAdd { left, right, .. }) = sum
        else {
            unreachable!()
        };
        let (int, rest, orig, inc, addt, z) = (
            self.integer_constant()?,
            self.fixed_scalar_term(res)?,
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
            self.fixed_scalar_term(add)?,
            self.binary_term(false, 0)?,
        );
        if let Some((_, v)) = add.integer_value() {
            let (_, d) = right.integer_value().expect("evaluated operands");
            if matches!(d, IntegerValue::Signed(x) if x <= 0) || d == IntegerValue::Unsigned(0) {
                let absurd = if d == IntegerValue::Signed(0) || d == IntegerValue::Unsigned(0) {
                    self.irreflexive(z, pev)?
                } else {
                    self.order_contradiction(true, z, inc, IntegerValue::Signed(0), d, pev)?
                };
                let ty = self.denote(goal)?;
                return Ok(self.empty_elim(ty, absurd));
            }
            let lt_ev = self.literal_order(left.integer_value().expect("evaluated").1, v)?;
            let eq = self.symmetry(int, rest, addt, sev);
            return self.ord_subst(true, false, addt, rest, orig, eq, lt_ev);
        }
        let fwd = self.symmetry(int, rest, addt, sev);
        let inv = self.law(CoreLaw::AddRightInv, &[orig, inc, rest, fwd])?;
        let diff = self.binary_terms(BinaryOp::Sub, rest, inc)?;
        let below = self.sub_below_self(rest, inc, diff, pev)?;
        let back = self.symmetry(int, orig, diff, inv);
        self.ord_subst(true, true, diff, orig, rest, back, below)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn subtraction_antitone_evidence(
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
                    left: m,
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
            self.fixed_scalar_term(m)?,
            self.fixed_scalar_term(big)?,
            self.fixed_scalar_term(sml)?,
            self.fixed_scalar_term(low)?,
            self.fixed_scalar_term(high)?,
        );
        if let (Some((_, lv)), Some((_, hv))) = (low.integer_value(), high.integer_value()) {
            let (_, sv) = sml.integer_value().expect("evaluated small");
            let (_, bv) = big.integer_value().expect("evaluated big");
            if unbounded_integer(sv) >= unbounded_integer(bv) {
                let absurd = self.order_contradiction(true, smt, bgt, sv, bv, oev)?;
                let ty = self.denote(goal)?;
                return Ok(Some(self.empty_elim(ty, absurd)));
            }
            let dec = self.literal_order(lv, hv)?;
            let lb = self.symmetry(int, st, lot, sev);
            let left = self.ord_subst(true, true, lot, st, hit, lb, dec)?;
            let hb = self.symmetry(int, lt, hit, lev);
            return self.ord_subst(true, false, hit, lt, st, hb, left).map(Some);
        }
        let dec = self.law(CoreLaw::SubAntitone, &[mt, smt, bgt, oev])?;
        let app_low = self.binary_terms(BinaryOp::Sub, mt, bgt)?;
        let app_high = self.binary_terms(BinaryOp::Sub, mt, smt)?;
        let eq_low = if self.arena.structurally_equal(app_low, lot) {
            self.symmetry(int, st, lot, sev)
        } else {
            let (Some((_, mv)), Some((_, bv)), Some((_, lv))) =
                (m.integer_value(), big.integer_value(), low.integer_value())
            else {
                return Ok(None);
            };
            let Some(br) = self.numeral_binary_equation(BinaryOp::Sub, mv, bv, lv, mt, bgt, lot)?
            else {
                return Ok(None);
            };
            let back = self.symmetry(int, st, lot, sev);
            self.transitivity(int, app_low, lot, st, br, back)
        };
        let eq_high = if self.arena.structurally_equal(app_high, hit) {
            self.symmetry(int, lt, hit, lev)
        } else {
            let (Some((_, mv)), Some((_, sv)), Some((_, hv))) =
                (m.integer_value(), sml.integer_value(), high.integer_value())
            else {
                return Ok(None);
            };
            let Some(br) = self.numeral_binary_equation(BinaryOp::Sub, mv, sv, hv, mt, smt, hit)?
            else {
                return Ok(None);
            };
            let back = self.symmetry(int, lt, hit, lev);
            self.transitivity(int, app_high, hit, lt, br, back)
        };
        let left = self.ord_subst(true, true, app_low, st, app_high, eq_low, dec)?;
        self.ord_subst(true, false, app_high, lt, st, eq_high, left)
            .map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    fn unsigned_diff_target_eq(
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
            let sub_zero = self.constant(ord_laws.int_sub_zero);
            return Ok(Some((diff_t, self.app(sub_zero, res_t))));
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
        // Congruence: `diff_t = raw_diff_t |- clamp(diff_t) = clamp(raw_diff_t)`.
        let clamp_fn = self.constant(clamp.int_clamp_nonneg);
        let shifted_target = shift(&mut self.arena, target, 0, 2);
        let var_w = self.var(1);
        let clamp_w = self.app(clamp_fn, var_w);
        let cong_body = self.id(int, shifted_target, clamp_w);
        let base = self.refl(int, target);
        let target_eq_clamp_raw = self.id_elim(int, diff_t, raw_diff_t, sub_eq, base, cong_body);
        let clamp_raw_eq_rhs = if raw_diff_big.is_negative() {
            if !self.arena.structurally_equal(zero, rhs_t) {
                return Ok(None);
            }
            let lt_zero = self.literal_order(raw_diff_iv, IntegerValue::Unsigned(0))?;
            let le_zero = self.le_of_lt(raw_diff_t, zero, lt_zero)?;
            let zero_refl = self.le_refl(zero)?;
            let le_of_le = self.constant(clamp.int_clamp_nonneg_le_of_le);
            let hi = self
                .arena
                .apply_arguments(le_of_le, &[raw_diff_t, zero, le_zero, zero_refl]);
            let nonneg_fn = self.constant(clamp.int_clamp_nonneg_nonneg);
            let lo = self.app(nonneg_fn, raw_diff_t);
            let antisym = self.constant(ord_laws.int_le_antisym);
            self.arena
                .apply_arguments(antisym, &[clamp_raw, zero, hi, lo])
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
            let of_nonneg = self.constant(clamp.int_clamp_nonneg_of_nonneg);
            self.arena.apply_arguments(of_nonneg, &[raw_diff_t, nonneg])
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

    #[allow(clippy::too_many_arguments)]
    fn unsigned_saturating_subtraction_antitone_evidence(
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
        let (core, ord_laws, clamp) = self.integer_clamp_laws()?;
        let int = self.integer_constant()?;
        let zero = self.constant(core.int_zero);
        let (s, m1, b1) = (
            self.fixed_scalar_term(after.result)?,
            self.fixed_scalar_term(after.minuend)?,
            self.fixed_scalar_term(&after.subtrahend)?,
        );
        let (l, m2, b2) = (
            self.fixed_scalar_term(before.result)?,
            self.fixed_scalar_term(before.minuend)?,
            self.fixed_scalar_term(&before.subtrahend)?,
        );
        let diff1 = self.binary_terms(BinaryOp::Sub, m1, b1)?;
        let diff2 = self.binary_terms(BinaryOp::Sub, m2, b2)?;
        let Some((target1, eq1)) =
            self.unsigned_diff_target_eq(sm, after, s, sev, m1, b1, diff1)?
        else {
            return Ok(None);
        };
        let Some((target2, eq2)) =
            self.unsigned_diff_target_eq(lg, before, l, lev, m2, b2, diff2)?
        else {
            return Ok(None);
        };
        match parts.as_slice() {
            [minuends, subtrahends] => {
                let mut h_m = self.fst(oev);
                if matches!(minuends, Proposition::LessThan(..)) {
                    h_m = self.le_of_lt(m1, m2, h_m)?;
                }
                let mut h_b = self.snd(oev);
                if matches!(subtrahends, Proposition::LessThan(..)) {
                    h_b = self.le_of_lt(b2, b1, h_b)?;
                }
                let sub_mono = self.constant(ord_laws.int_sub_monotone_antitone);
                let d_le = self
                    .arena
                    .apply_arguments(sub_mono, &[m1, m2, b1, b2, h_m, h_b]);
                let ord = match (after.saturated, before.saturated) {
                    (true, true) => {
                        let le_clamp_fn = self.constant(clamp.int_le_clamp_nonneg);
                        let d2_le_c2 = self.app(le_clamp_fn, diff2);
                        let d1_le_c2 =
                            self.ord_trans(false, false, diff1, diff2, target2, d_le, d2_le_c2)?;
                        let nonneg_fn = self.constant(clamp.int_clamp_nonneg_nonneg);
                        let c2_nonneg = self.app(nonneg_fn, diff2);
                        let clamp_le = self.constant(clamp.int_clamp_nonneg_le_of_le);
                        self.arena
                            .apply_arguments(clamp_le, &[diff1, target2, d1_le_c2, c2_nonneg])
                    }
                    (true, false) => {
                        let (_, l_nonneg) = self.carrier_bound(before.result, true, &integer)?;
                        let l_eq_d2 = self.symmetry(int, target2, l, eq2);
                        let d2_nonneg =
                            self.ord_subst(false, false, l, target2, zero, l_eq_d2, l_nonneg)?;
                        let clamp_le = self.constant(clamp.int_clamp_nonneg_le_of_le);
                        self.arena
                            .apply_arguments(clamp_le, &[diff1, target2, d_le, d2_nonneg])
                    }
                    (false, true) => {
                        let le_clamp_fn = self.constant(clamp.int_le_clamp_nonneg);
                        let d2_le_c2 = self.app(le_clamp_fn, diff2);
                        self.ord_trans(false, false, diff1, diff2, target2, d_le, d2_le_c2)?
                    }
                    (false, false) => unreachable!(),
                };
                let left = self.ord_subst(false, true, target1, s, target2, eq1, ord)?;
                self.ord_subst(false, false, target2, l, s, eq2, left)
                    .map(Some)
            }
            [minuends, subtrahends, _positive] => {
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
                    let f = self.constant(clamp.int_sub_lt_monotone_antitone_left);
                    self.arena
                        .apply_arguments(f, &[m1, m2, b1, b2, h_m, h_b_le])
                } else {
                    let f = self.constant(clamp.int_sub_lt_monotone_antitone_right);
                    self.arena.apply_arguments(f, &[m1, m2, b1, b2, h_m, h_b])
                };
                let to_pos = self.constant(clamp.int_lt_to_sub_pos);
                let pos2 = self.arena.apply_arguments(to_pos, &[b2, m2, h_pos]);
                let lt_diff2 = if after.saturated {
                    let clamp_lt = self.constant(clamp.int_clamp_nonneg_lt_of_lt);
                    self.arena
                        .apply_arguments(clamp_lt, &[diff1, diff2, d_lt, pos2])
                } else {
                    d_lt
                };
                let ord = if before.saturated {
                    let nonneg2 = self.le_of_lt(zero, diff2, pos2)?;
                    let of_nonneg = self.constant(clamp.int_clamp_nonneg_of_nonneg);
                    let c2_eq_d2 = self.arena.apply_arguments(of_nonneg, &[diff2, nonneg2]);
                    let d2_eq_c2 = self.symmetry(int, target2, diff2, c2_eq_d2);
                    self.ord_subst(true, false, diff2, target2, target1, d2_eq_c2, lt_diff2)?
                } else {
                    lt_diff2
                };
                let left = self.ord_subst(true, true, target1, s, target2, eq1, ord)?;
                self.ord_subst(true, false, target2, l, s, eq2, left)
                    .map(Some)
            }
            _ => Ok(None),
        }
    }

    /// Elaborates `IntegerMultiplyOrder` using checked `int_mul_le_mono_left`
    /// or `int_mul_le_mono_right` from `mathematical_kernel::arithmetic`.
    pub(super) fn multiply_order_evidence(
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
            return Err(BoundedDenotationError::Certificate(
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
        let (mut res, prod_l, prod_r, l_operands, r_operands) = if left_multiplied {
            let law = self.constant(mul.int_mul_le_mono_left);
            (
                self.arena
                    .apply_arguments(law, &[ft, lt, rt, nonnegative_ev, relation_ev]),
                self.binary_terms(BinaryOp::Mul, ft, lt)?,
                self.binary_terms(BinaryOp::Mul, ft, rt)?,
                (ft, lt),
                (ft, rt),
            )
        } else {
            let law = self.constant(mul.int_mul_le_mono_right);
            (
                self.arena
                    .apply_arguments(law, &[lt, rt, ft, nonnegative_ev, relation_ev]),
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
                res = self.ord_subst(false, left_side, prod, target, other, eq, res)?;
            }
        }
        Ok(res)
    }

    /// Elaborates `IntegerPowerOfTwoOrder` using checked `int_pow2_mono` and
    /// checked binary power-of-two evaluation from `mathematical_kernel::arithmetic`.
    pub(super) fn power_of_two_order_evidence(
        &mut self,
        order: &Proposition,
        order_ev: TermHandle,
        goal: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let lifted = lift_fixed_integer_relation(order);
        let Some(Proposition::IntegerMathLessOrEqual(low, high)) = (match order {
            Proposition::IntegerMathLessOrEqual(..) => Some(order),
            _ => lifted.as_ref(),
        }) else {
            return Err(BoundedDenotationError::Certificate(
                ProofError::RulePremiseMismatch("power-of-two order"),
            ));
        };
        let IntegerMathTerm::IntegerLiteral(lit) = low else {
            return Err(BoundedDenotationError::Certificate(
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
            let Some(low_shift) = low_val.to_u64().and_then(|v| usize::try_from(v).ok()) else {
                return Err(BoundedDenotationError::Unsupported(
                    "power-of-two exponent exceeds literal bit budget",
                ));
            };
            let Some(high_shift) = high_val.to_u64().and_then(|v| usize::try_from(v).ok()) else {
                return Err(BoundedDenotationError::Unsupported(
                    "power-of-two exponent exceeds literal bit budget",
                ));
            };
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
            .and_then(|v| v.checked_add(1))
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
        let mono_fn = self.constant(pow2.int_pow2_mono);
        let mono = self
            .arena
            .apply_arguments(mono_fn, &[low_t, high_t, zero_le_low, order_ev]);
        let pow2_low = self.pow2_term(low_t)?;
        let pow2_high = self.pow2_term(high_t)?;
        let lit_pow2 = self.math_literal(BigInt::from_u64(1).shl_bits(low_u64 as usize))?;
        self.ord_subst(false, true, pow2_low, lit_pow2, pow2_high, pow2_eq, mono)
    }

    pub(super) fn mathematical_order_translation(
        &mut self,
        rel: &Proposition,
        addend: &IntegerMathTerm,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::IntegerMathLessOrEqual(l, r) = rel else {
            return Err(BoundedDenotationError::Certificate(
                ProofError::RulePremiseMismatch("mathematical integer order translation"),
            ));
        };
        let (lt, rt, at) = (
            self.math_term(l)?,
            self.math_term(r)?,
            self.math_term(addend)?,
        );
        let mut res = self.law(CoreLaw::AddMonotone, &[lt, rt, at, ev])?;
        let (ls, rs) = (
            self.binary_terms(BinaryOp::Add, lt, at)?,
            self.binary_terms(BinaryOp::Add, rt, at)?,
        );
        let (lr, rr) = (
            self.math_term(&IntegerMathTerm::Add(
                Box::new(l.clone()),
                Box::new(addend.clone()),
            ))?,
            self.math_term(&IntegerMathTerm::Add(
                Box::new(r.clone()),
                Box::new(addend.clone()),
            ))?,
        );
        for (left_side, sum, target, orig, other) in
            [(true, ls, lr, lt, rs), (false, rs, rr, rt, lr)]
        {
            if !self.arena.structurally_equal(sum, target) {
                let (Some(a), Some(b), Some(c)) = (
                    self.closed_math_value(orig),
                    self.closed_math_value(at),
                    self.closed_math_value(target),
                ) else {
                    return Err(BoundedDenotationError::Unsupported(
                        "translated numeral exceeds existing numeral evidence",
                    ));
                };
                let eq = self
                    .numeral_binary_equation_big(BinaryOp::Add, a, b, c, orig, at, target)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "translated numeral lacks exact addition evidence",
                    ))?;
                res = self.ord_subst(false, left_side, sum, target, other, eq, res)?;
            }
        }
        Ok(res)
    }

    pub(super) fn order_antisymmetry_evidence(
        &mut self,
        order: &Proposition,
        fwd: TermHandle,
        bwd: TermHandle,
        concl: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (lt, rt) = match order {
            Proposition::LessOrEqual(left, right) => (
                self.fixed_scalar_term(left)?,
                self.fixed_scalar_term(right)?,
            ),
            Proposition::IntegerMathLessOrEqual(left, right) => {
                (self.math_term(left)?, self.math_term(right)?)
            }
            _ => return Err(BoundedDenotationError::Unsupported("antisymmetry order")),
        };
        let ev = self.law(CoreLaw::LeAntisym, &[lt, rt, fwd, bwd])?;
        let Some((c, al, ar)) = self.identity_parts(concl) else {
            return Err(BoundedDenotationError::Unsupported(
                "antisymmetry conclusion is not an identity",
            ));
        };
        if self.arena.structurally_equal(al, lt) && self.arena.structurally_equal(ar, rt) {
            Ok(ev)
        } else if self.arena.structurally_equal(al, rt) && self.arena.structurally_equal(ar, lt) {
            Ok(self.symmetry(c, lt, rt, ev))
        } else {
            Err(BoundedDenotationError::Unsupported(
                "antisymmetry denotation changed endpoints",
            ))
        }
    }

    pub(super) fn cast_bound_evidence(
        &mut self,
        root_bd: &Proposition,
        root_ev: TermHandle,
        chain: &CheckedIntegerCastChain,
        ax_ev: &[TermHandle],
        axioms: &[Proposition],
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let goal = self.denote(concl)?;
        let (strict, gl, gr) = match self.integer_relation(goal) {
            Some(IntegerRelation::LessThan { left, right }) => (true, left, right),
            Some(IntegerRelation::LessOrEqual { left, right }) => (false, left, right),
            _ => return Ok(None),
        };
        let (mut edges, mut vals, mut prev) = (
            Vec::with_capacity(chain.definition_axioms().len()),
            vec![chain.root().clone()],
            self.fixed_scalar_term(chain.root())?,
        );
        for (&idx, &ax) in chain.definition_axioms().iter().zip(ax_ev) {
            let Some((lhs, rhs)) = axioms.get(idx).and_then(Proposition::as_equal) else {
                return Ok(None);
            };
            let cast_op = |term: &ScalarTerm| match term {
                ScalarTerm::IntegerWiden {
                    source_type: s,
                    target_type: t,
                    ..
                } => Some(IntegerOperation::Unary(UnaryOp::Widen(*t), *s)),
                ScalarTerm::IntegerExactCast {
                    source_type: s,
                    target_type: t,
                    ..
                } => Some(IntegerOperation::Unary(UnaryOp::ExactCast(*t), *s)),
                _ => None,
            };
            let (next, def, op, ax) = if let Some(op) = cast_op(rhs) {
                (lhs, rhs, op, ax)
            } else if let Some(op) = cast_op(lhs) {
                let int = self.integer_constant()?;
                let (lt, rt) = (self.fixed_scalar_term(lhs)?, self.fixed_scalar_term(rhs)?);
                (rhs, lhs, op, self.symmetry(int, lt, rt, ax))
            } else {
                return Ok(None);
            };
            let (app, nt) = (self.fixed_scalar_term(def)?, self.fixed_scalar_term(next)?);
            edges.push((op, prev, nt, app, ax));
            prev = nt;
            vals.push(next.clone());
        }
        let target = self.fixed_scalar_term(chain.target())?;
        let (mut bd, mut bty, ep, moving, start) = if *root_bd == Proposition::Truth {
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
            let mut sel: Option<(usize, BigInt)> = None;
            for (i, c) in chain.carriers().iter().enumerate() {
                let endpoint = if lower {
                    c.minimum_value()
                } else {
                    c.maximum_value()
                };
                let Some(cand) = endpoint.map(unbounded_integer) else {
                    continue;
                };
                if sel
                    .as_ref()
                    .is_none_or(|(_, cur)| if lower { cand > *cur } else { cand < *cur })
                {
                    sel = Some((i, cand));
                }
            }
            let Some((origin, _)) = sel else {
                return Ok(None);
            };
            let (eps, ev) = self.carrier_bound(&vals[origin], lower, &chain.carriers()[origin])?;
            let (ep, vt) = (
                self.fixed_scalar_term(&eps)?,
                self.fixed_scalar_term(&vals[origin])?,
            );
            let bt = if lower {
                self.order_term(false, ep, vt)?
            } else {
                self.order_term(false, vt, ep)?
            };
            (ev, bt, ep, usize::from(lower), origin)
        } else {
            let rty = self.denote(root_bd)?;
            let (l, r) = match self.integer_relation(rty) {
                Some(IntegerRelation::LessThan { left, right }) if strict => (left, right),
                Some(IntegerRelation::LessOrEqual { left, right }) if !strict => (left, right),
                _ => return Ok(None),
            };
            let root = self.fixed_scalar_term(chain.root())?;
            let (ep, mv) = if self.arena.structurally_equal(r, root) {
                (l, 1)
            } else if self.arena.structurally_equal(l, root) {
                (r, 0)
            } else {
                return Ok(None);
            };
            (root_ev, rty, ep, mv, 0)
        };
        let int = self.integer_constant()?;
        for &(op, prev, next, app, def) in &edges[start..] {
            let id_ev = self.law(CoreLaw::CastId(op), &[prev])?;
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
    pub(super) fn integer_float_exact_evidence(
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

        let all_values = carrier.width() - u64::from(carrier.is_signed()) <= precision
            && carrier.width() - 1 <= maximum_exponent;

        let (s_t, e_t, ev_c1, ev_c2, ev_c3, ev_c4, k, n_lt_two_k, neg_two_k_lt_n) =
            if let ScalarTerm::Integer { value, .. } = source {
                let (val_big, magnitude) = match value {
                    IntegerValue::Signed(v) => (BigInt::from_i128(*v), v.unsigned_abs()),
                    IntegerValue::Unsigned(v) => (BigInt::from_u128(*v), *v),
                };
                let (s_big, tz, k) = if magnitude == 0 {
                    (BigInt::zero(), 0u64, 1u64)
                } else {
                    let tz = u64::from(magnitude.trailing_zeros());
                    let odd = magnitude >> tz;
                    let s_big = if val_big.is_negative() {
                        BigInt::from_u128(odd).negate()
                    } else {
                        BigInt::from_u128(odd)
                    };
                    let k = u64::from(u128::BITS - magnitude.leading_zeros());
                    (s_big, tz, k)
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
                let two_k_big = BigInt::from_u64(1).shl_bits(k as usize);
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
                    k,
                    n_lt_two_k,
                    neg_two_k_lt_n,
                )
            } else if all_values {
                let ev_c1 = self.le_refl(zero)?;
                let mul_one_right = self.constant(mul.int_mul_one_right);
                let ev_c2 = self.app(mul_one_right, n_t);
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

                let k = precision + 1;
                let two_k_big = BigInt::from_u64(1).shl_bits(k as usize);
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
                    k,
                    n_lt_two_k,
                    neg_two_k_lt_n,
                )
            } else {
                return Err(BoundedDenotationError::Unsupported(
                    "integer-to-float exactness requires a representable carrier or literal",
                ));
            };

        let (k_t, k_nonneg, pow2_k_eq) = self.pow2_binary_literal_eq(k)?;
        let pow2_k = self.app(int_pow2, k_t);
        let two_k_big = BigInt::from_u64(1).shl_bits(k as usize);
        let two_k_t = self.math_literal(two_k_big)?;
        let k_le_lim = self
            .big_le_numeral(&BigInt::from_u64(k), &exp_limit_big)?
            .ok_or(BoundedDenotationError::Unsupported(
                "exponent exceeds IEEE maximum exponent",
            ))?;
        let pow2_mono = self.constant(pow2.int_pow2_mono);
        let pow2_k_le_exp = self
            .arena
            .apply_arguments(pow2_mono, &[k_t, exp_limit, k_nonneg, k_le_lim]);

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
        let goal_ty = self.app(exact_pred, n_t);
        Ok(self.ascribe(goal_ty, ps))
    }
}

#[cfg(test)]
mod tests {
    use crate::AcceptedProofRule;
    use crate::bounded_denotation::denote_bounded_certificate;
    use mathematical_kernel::certificate_assumption_closure;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use terminal_psi::{IntegerAffineWitness, ProofNode, ProofRule};

    #[test]
    fn quotient_and_remainder_dividend_bounds_derive_without_rule_axioms() {
        let i16_ty = IntegerType::new(IntegerSign::Signed, 16).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let r_id = ValueId::new(3).unwrap();
        let a = ScalarTerm::value(a_id, ScalarType::Integer(i16_ty));
        let b = ScalarTerm::value(b_id, ScalarType::Integer(i16_ty));
        let r = ScalarTerm::value(r_id, ScalarType::Integer(i16_ty));
        let lit = |v: i128| ScalarTerm::integer(i16_ty, IntegerValue::Signed(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i16_ty)),
            (b_id, ScalarType::Integer(i16_ty)),
            (r_id, ScalarType::Integer(i16_ty)),
        ])
        .unwrap();

        let quot_def = Proposition::Equal(
            r.clone(),
            ScalarTerm::ExactIntegerDivide {
                scalar_type: i16_ty,
                left: Box::new(a.clone()),
                right: Box::new(b.clone()),
            },
        );
        let witness = IntegerAffineWitness {
            root: a.clone(),
            target: r.clone(),
            definition_axioms: vec![0],
            literal_axioms: vec![None],
        };

        // 1. Quotient <= dividend (with L = 2 >= 0 and 0 < b): only {a, b, r, quot_def} in closure.
        let p_le = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(lit(2), a.clone()),
            Proposition::LessThan(lit(0), b.clone()),
        ]);
        let g_le = Proposition::LessOrEqual(r.clone(), a.clone());
        let proof_le = ProofNode {
            conclusion: g_le.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_le.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        let d_le = denote_bounded_certificate(
            &ctx,
            &g_le,
            std::slice::from_ref(&p_le),
            std::slice::from_ref(&quot_def),
            &proof_le,
        )
        .expect("non-strict quotient bound derives cleanly");
        assert!(
            d_le.rules
                .contains(&AcceptedProofRule::IntegerQuotientAtMostDividend)
        );
        assert_eq!(
            certificate_assumption_closure(&d_le.arena, &d_le.certificate).len(),
            3,
            "only a, b, and r may appear as signature assumptions"
        );

        // 2. Quotient < dividend (0 < a and 1 < b): zero rule_instance or law axioms.
        let p_lt = Proposition::Conjunction(vec![
            Proposition::LessThan(lit(0), a.clone()),
            Proposition::LessThan(lit(1), b.clone()),
        ]);
        let g_lt = Proposition::LessThan(r.clone(), a.clone());
        let proof_lt = ProofNode {
            conclusion: g_lt.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_lt.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        let d_lt = denote_bounded_certificate(
            &ctx,
            &g_lt,
            std::slice::from_ref(&p_lt),
            std::slice::from_ref(&quot_def),
            &proof_lt,
        )
        .expect("strict quotient bound derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_lt.arena, &d_lt.certificate).len(),
            3
        );

        // 3. Negative twin: strict quotient decrease must fail when divisor is only > 0.
        let bad_lt = ProofNode {
            conclusion: g_lt.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: p_le.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: witness.clone(),
            },
        };
        assert!(
            denote_bounded_certificate(
                &ctx,
                &g_lt,
                std::slice::from_ref(&p_le),
                std::slice::from_ref(&quot_def),
                &bad_lt,
            )
            .is_err()
        );

        // 4. Remainder within dividend (both upper clamping negative U -> 0 and lower clamping positive L -> 0).
        let rem_def = Proposition::Equal(
            r.clone(),
            ScalarTerm::ExactIntegerRemainder {
                scalar_type: i16_ty,
                left: Box::new(a.clone()),
                right: Box::new(b.clone()),
            },
        );
        for (div_bound, goal) in [
            (
                Proposition::LessOrEqual(a.clone(), lit(-5)),
                Proposition::LessOrEqual(r.clone(), lit(0)),
            ),
            (
                Proposition::LessOrEqual(lit(5), a.clone()),
                Proposition::LessOrEqual(lit(0), r.clone()),
            ),
            (
                Proposition::LessOrEqual(lit(-9), a.clone()),
                Proposition::LessOrEqual(lit(-9), r.clone()),
            ),
        ] {
            let p_rem = Proposition::Conjunction(vec![
                div_bound,
                Proposition::LessThan(b.clone(), lit(-1)),
            ]);
            let proof_rem = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_rem.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: witness.clone(),
                },
            };
            let d_rem = denote_bounded_certificate(
                &ctx,
                &goal,
                std::slice::from_ref(&p_rem),
                std::slice::from_ref(&rem_def),
                &proof_rem,
            )
            .expect("remainder dividend bound derives cleanly");
            assert!(
                d_rem
                    .rules
                    .contains(&AcceptedProofRule::IntegerRemainderWithinDividend)
            );
            assert_eq!(
                certificate_assumption_closure(&d_rem.arena, &d_rem.certificate).len(),
                3
            );
        }
    }

    #[test]
    fn correlated_add_arbitrary_and_open_endpoints_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_certificate;
        use mathematical_kernel::Budget;
        use semantic_vocabulary::IntegerMathTerm;

        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let pos_id = ValueId::new(1).unwrap();
        let start_id = ValueId::new(2).unwrap();
        let cap_id = ValueId::new(3).unwrap();
        let rem_id = ValueId::new(4).unwrap();
        let pos = ScalarTerm::value(pos_id, ScalarType::Integer(u64_ty));
        let start = ScalarTerm::value(start_id, ScalarType::Integer(u64_ty));
        let cap = ScalarTerm::value(cap_id, ScalarType::Integer(u64_ty));
        let rem = ScalarTerm::value(rem_id, ScalarType::Integer(u64_ty));
        let ulit = |v: u128| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (pos_id, ScalarType::Integer(u64_ty)),
            (start_id, ScalarType::Integer(u64_ty)),
            (cap_id, ScalarType::Integer(u64_ty)),
            (rem_id, ScalarType::Integer(u64_ty)),
        ])
        .unwrap();

        let add_target = ScalarTerm::ExactIntegerAdd {
            scalar_type: u64_ty,
            left: Box::new(pos.clone()),
            right: Box::new(start.clone()),
        };
        let math_add = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: pos_id,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: start_id,
            }),
        );

        // 1. Non-carrier literal endpoint (`8184`, as in windows_filesystem_reparse_data.omg):
        //    `pos <= rem` with `rem == 8184 - start` proves `pos + start <= 8184`.
        let sub_8184 = ScalarTerm::ExactIntegerSubtract {
            scalar_type: u64_ty,
            left: Box::new(ulit(8184)),
            right: Box::new(start.clone()),
        };
        let def_rem = Proposition::Equal(rem.clone(), sub_8184);
        let prem_upper = Proposition::LessOrEqual(pos.clone(), rem.clone());
        let goal_8184 = Proposition::IntegerMathLessOrEqual(
            math_add.clone(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(8184)),
        );
        let checked = verify_bounded_certificate(
            &ctx,
            &goal_8184,
            std::slice::from_ref(&prem_upper),
            std::slice::from_ref(&def_rem),
            &ProofNode {
                conclusion: goal_8184.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with non-carrier literal endpoint 8184 derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&checked.arena, &checked.certificate).len(),
            3
        );

        // 2. Open variable endpoint (`cap`): `pos <= rem` with `rem == cap - start`
        //    proves `pos + start <= cap` (and lower orientation `cap <= pos + start`).
        let sub_cap = ScalarTerm::ExactIntegerSubtract {
            scalar_type: u64_ty,
            left: Box::new(cap.clone()),
            right: Box::new(start.clone()),
        };
        let def_cap_rem = Proposition::Equal(rem.clone(), sub_cap);
        let goal_cap = Proposition::IntegerMathLessOrEqual(
            math_add.clone(),
            IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: cap_id,
            },
        );
        verify_bounded_certificate(
            &ctx,
            &goal_cap,
            std::slice::from_ref(&prem_upper),
            std::slice::from_ref(&def_cap_rem),
            &ProofNode {
                conclusion: goal_cap.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with open variable endpoint derives cleanly");

        // 3. Landed non-carrier variable endpoint: `cap == 8184`, `rem == cap - start`, `pos <= rem`
        //    proves `pos + start <= 8184`.
        let eq_cap_8184 = Proposition::Equal(cap, ulit(8184));
        let axioms = vec![eq_cap_8184, def_cap_rem];
        verify_bounded_certificate(
            &ctx,
            &goal_8184,
            std::slice::from_ref(&prem_upper),
            &axioms,
            &ProofNode {
                conclusion: goal_8184.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_upper.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: rem.clone(),
                        target: add_target.clone(),
                        definition_axioms: vec![1],
                        literal_axioms: vec![Some(0)],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("correlated add with landed non-carrier endpoint derives cleanly");

        // Negative twin: `pos <= 8184 - start` cannot prove `pos + start <= 8183`.
        let bad_goal = Proposition::IntegerMathLessOrEqual(
            math_add,
            IntegerMathTerm::literal(IntegerValue::Unsigned(8183)),
        );
        assert!(
            verify_bounded_certificate(
                &ctx,
                &bad_goal,
                std::slice::from_ref(&prem_upper),
                std::slice::from_ref(&def_rem),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem_upper.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: rem,
                            target: add_target,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn correlated_and_direct_remainder_bounds_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_certificate;
        use mathematical_kernel::Budget;

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let r_id = ValueId::new(3).unwrap();

        // 1. CorrelatedUnsignedRemainder: direct `a % b < b` from `0 < b` and defined `r = a % b` from `1 <= b`.
        let au = ScalarTerm::value(a_id, ScalarType::Integer(u32_ty));
        let bu = ScalarTerm::value(b_id, ScalarType::Integer(u32_ty));
        let ru = ScalarTerm::value(r_id, ScalarType::Integer(u32_ty));
        let ulit = |v: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(v)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(u32_ty)),
            (b_id, ScalarType::Integer(u32_ty)),
            (r_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();
        let urem = ScalarTerm::ExactIntegerRemainder {
            scalar_type: u32_ty,
            left: Box::new(au.clone()),
            right: Box::new(bu.clone()),
        };
        let p_pos = Proposition::LessThan(ulit(0), bu.clone());
        let g_direct = Proposition::LessThan(urem.clone(), bu.clone());
        let d_direct = verify_bounded_certificate(
            &uctx,
            &g_direct,
            std::slice::from_ref(&p_pos),
            &[],
            &ProofNode {
                conclusion: g_direct.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_pos.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bu.clone(),
                        target: urem.clone(),
                        definition_axioms: vec![],
                        literal_axioms: vec![],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("direct unsigned correlated remainder derives cleanly");
        assert!(
            d_direct
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound)
        );
        assert_eq!(
            certificate_assumption_closure(&d_direct.arena, &d_direct.certificate).len(),
            2
        );

        let udef = Proposition::Equal(ru.clone(), urem);
        let p_ge1 = Proposition::LessOrEqual(ulit(1), bu.clone());
        let g_def = Proposition::LessThan(ru.clone(), bu.clone());
        let d_def = verify_bounded_certificate(
            &uctx,
            &g_def,
            std::slice::from_ref(&p_ge1),
            std::slice::from_ref(&udef),
            &ProofNode {
                conclusion: g_def.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_ge1.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bu.clone(),
                        target: ru.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("defined unsigned correlated remainder derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_def.arena, &d_def.certificate).len(),
            3
        );

        // 2. CorrelatedSignedRemainder: `r = a % b`, `0 <= a && 1 <= b` => `r < b`.
        let ai = ScalarTerm::value(a_id, ScalarType::Integer(i32_ty));
        let bi = ScalarTerm::value(b_id, ScalarType::Integer(i32_ty));
        let ri = ScalarTerm::value(r_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ictx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i32_ty)),
            (b_id, ScalarType::Integer(i32_ty)),
            (r_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();
        let irem = ScalarTerm::ExactIntegerRemainder {
            scalar_type: i32_ty,
            left: Box::new(ai.clone()),
            right: Box::new(bi.clone()),
        };
        let idef = Proposition::Equal(ri.clone(), irem.clone());
        let p_signed = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ilit(0), ai.clone()),
            Proposition::LessOrEqual(ilit(1), bi.clone()),
        ]);
        let g_signed = Proposition::LessThan(ri.clone(), bi.clone());
        let d_signed = verify_bounded_certificate(
            &ictx,
            &g_signed,
            std::slice::from_ref(&p_signed),
            std::slice::from_ref(&idef),
            &ProofNode {
                conclusion: g_signed.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: p_signed.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: bi.clone(),
                        target: ri,
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("signed correlated remainder derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_signed.arena, &d_signed.certificate).len(),
            3
        );

        // 3. DirectDivision (ExactIntegerRemainder): all 6 positive/negative divisor corners + negative twin.
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in [
            (0i128, 100, 3, 7, true, 0i128),
            (-4, 100, 3, 7, true, -4),
            (-20, 100, 3, 7, true, -6),
            (-20, 100, 1, 1, true, 0),
            (-20, 0, 3, 7, false, 0),
            (-20, 4, 3, 7, false, 4),
            (-20, 100, 3, 7, false, 6),
            (-20, 100, -7, -3, true, -6),
            (-20, 100, -7, -3, false, 6),
        ] {
            let p_a_lo = Proposition::LessOrEqual(ilit(a_lo), ai.clone());
            let p_a_hi = Proposition::LessOrEqual(ai.clone(), ilit(a_hi));
            let p_b_lo = Proposition::LessOrEqual(ilit(b_lo), bi.clone());
            let p_b_hi = Proposition::LessOrEqual(bi.clone(), ilit(b_hi));
            let parts = if lower {
                vec![p_a_lo, p_a_hi, p_b_lo, p_b_hi]
            } else {
                vec![p_a_hi, p_a_lo, p_b_hi, p_b_lo]
            };
            let prem = Proposition::Conjunction(parts);
            let goal = if lower {
                Proposition::LessOrEqual(ilit(expected), irem.clone())
            } else {
                Proposition::LessOrEqual(irem.clone(), ilit(expected))
            };
            let d = verify_bounded_certificate(
                &ictx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ai.clone(),
                            target: irem.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!("direct remainder ({a_lo}..={a_hi}) % ({b_lo}..={b_hi}) lower={lower} failed: {e:?}")
            });
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // Negative twin: tighter than `right_hi - 1` (`a % b <= 5` for `b in 3..=7`) is refused.
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ai.clone(), ilit(100)),
            Proposition::LessOrEqual(ilit(-20), ai.clone()),
            Proposition::LessOrEqual(bi.clone(), ilit(7)),
            Proposition::LessOrEqual(ilit(3), bi),
        ]);
        let bad_goal = Proposition::LessOrEqual(irem.clone(), ilit(5));
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ai,
                            target: irem,
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_multiply_and_quotient_bounds_derive_without_rule_axioms() {
        use crate::bounded_denotation::{BigInt, IntegerMathTerm, verify_bounded_certificate};
        use mathematical_kernel::Budget;

        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let a = ScalarTerm::value(a_id, ScalarType::Integer(i32_ty));
        let b = ScalarTerm::value(b_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (a_id, ScalarType::Integer(i32_ty)),
            (b_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();

        // 1. DirectMultiply (ExactIntegerMultiply): all sign combinations (lower + upper).
        let mul_target = ScalarTerm::ExactIntegerMultiply {
            scalar_type: i32_ty,
            left: Box::new(a.clone()),
            right: Box::new(b.clone()),
        };
        let mul_math = IntegerMathTerm::Multiply(
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: a_id,
            }),
            Box::new(IntegerMathTerm::MathValue {
                source_type: i32_ty,
                value: b_id,
            }),
        );
        let mul_cases = [
            // (a_lo, a_hi, b_lo, b_hi, lower, expected)
            (2, 5, 3, 7, true, 6i64),
            (2, 5, 3, 7, false, 35),
            (-5, 4, -3, 7, true, -35),
            (-5, 4, -3, 7, false, 28),
            (-8, -2, -6, -1, true, 2),
            (-8, -2, -6, -1, false, 48),
            (-4, -1, 3, 9, true, -36),
            (-4, -1, 3, 9, false, -3),
            (0, 0, -5, 5, true, 0),
            (0, 0, -5, 5, false, 0),
        ];
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in mul_cases {
            let parts = if lower {
                vec![
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                ]
            } else {
                vec![
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                ]
            };
            let prem = Proposition::Conjunction(parts);
            let lit = IntegerMathTerm::big_literal(&BigInt::from_i64(expected));
            let goal = if lower {
                Proposition::IntegerMathLessOrEqual(lit, mul_math.clone())
            } else {
                Proposition::IntegerMathLessOrEqual(mul_math.clone(), lit)
            };
            let d = verify_bounded_certificate(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a.clone(),
                            target: mul_target.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!(
                    "direct multiply ({a_lo}..={a_hi}) * ({b_lo}..={b_hi}) lower={lower} failed: {e:?}"
                )
            });
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // 2. DirectDivision (ExactIntegerDivide): all 8 sign/direction quadrants including non-divisible corners.
        let quot_target = ScalarTerm::ExactIntegerDivide {
            scalar_type: i32_ty,
            left: Box::new(a.clone()),
            right: Box::new(b.clone()),
        };
        let quot_cases = [
            // Positive divisor:
            (7, 20, 3, 5, true, 1i128), // c > 0 lower
            (7, 20, 3, 5, false, 6),    // c >= 0 upper (strict, 20 < 7*3)
            (-20, -7, 3, 5, true, -6),  // c <= 0 lower (strict, -7*3 < -20)
            (-20, -7, 3, 5, false, -1), // c < 0 upper (non-strict, -7 <= -1*5)
            (-8, 8, 3, 5, true, -2),    // 0-spanning lower (strict, -3*3 < -8)
            (-8, 8, 3, 5, false, 2),    // 0-spanning upper (strict, 8 < 3*3)
            (-2, 2, 3, 5, true, 0),     // c == 0 lower (strict, -1*3 < -2)
            (-2, 2, 3, 5, false, 0),    // c == 0 upper (strict, 2 < 1*3)
            // Negative divisor:
            (-20, -7, -5, -3, true, 1), // c > 0 lower (non-strict, -7 <= 1*(-5))
            (-20, -7, -5, -3, false, 6), // c >= 0 upper (strict, 7*(-3) < -20)
            (7, 20, -5, -3, true, -6),  // c <= 0 lower (strict, 20 < -7*(-3))
            (7, 20, -5, -3, false, -1), // c < 0 upper (non-strict, (-1)*(-5) <= 7)
            (-8, 8, -5, -3, true, -2),  // 0-spanning neg-div lower
            (-8, 8, -5, -3, false, 2),  // 0-spanning neg-div upper
            (-2, 2, -5, -3, true, 0),   // c == 0 neg-div lower
            (-2, 2, -5, -3, false, 0),  // c == 0 neg-div upper
        ];
        for (a_lo, a_hi, b_lo, b_hi, lower, expected) in quot_cases {
            let parts = if lower {
                vec![
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                ]
            } else {
                vec![
                    Proposition::LessOrEqual(a.clone(), ilit(a_hi)),
                    Proposition::LessOrEqual(ilit(a_lo), a.clone()),
                    Proposition::LessOrEqual(b.clone(), ilit(b_hi)),
                    Proposition::LessOrEqual(ilit(b_lo), b.clone()),
                ]
            };
            let prem = Proposition::Conjunction(parts);
            let goal = if lower {
                Proposition::LessOrEqual(ilit(expected), quot_target.clone())
            } else {
                Proposition::LessOrEqual(quot_target.clone(), ilit(expected))
            };
            let d = verify_bounded_certificate(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a.clone(),
                            target: quot_target.clone(),
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|e| {
                panic!(
                    "direct quotient ({a_lo}..={a_hi}) / ({b_lo}..={b_hi}) lower={lower} failed: {e:?}"
                )
            });
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2,
                "only a and b appear in the assumption closure"
            );
        }

        // Negative twin: `a / b <= 5` when `a in 7..=20, b in 3..=5` (20 / 3 = 6 > 5) is refused.
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(a.clone(), ilit(20)),
            Proposition::LessOrEqual(ilit(7), a.clone()),
            Proposition::LessOrEqual(b.clone(), ilit(5)),
            Proposition::LessOrEqual(ilit(3), b),
        ]);
        let bad_goal = Proposition::LessOrEqual(quot_target.clone(), ilit(5));
        assert!(
            verify_bounded_certificate(
                &ctx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: a,
                            target: quot_target,
                            definition_axioms: vec![],
                            literal_axioms: vec![],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn chain_exact_arithmetic_bitwise_and_relative_translation_derive_without_rule_axioms() {
        use crate::bounded_denotation::verify_bounded_certificate;
        use mathematical_kernel::Budget;

        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let x_id = ValueId::new(1).unwrap();
        let v1_id = ValueId::new(2).unwrap();
        let v2_id = ValueId::new(3).unwrap();
        let v3_id = ValueId::new(4).unwrap();
        let lit_id = ValueId::new(5).unwrap();

        let xi = ScalarTerm::value(x_id, ScalarType::Integer(i32_ty));
        let v1i = ScalarTerm::value(v1_id, ScalarType::Integer(i32_ty));
        let v2i = ScalarTerm::value(v2_id, ScalarType::Integer(i32_ty));
        let v3i = ScalarTerm::value(v3_id, ScalarType::Integer(i32_ty));
        let liti = ScalarTerm::value(lit_id, ScalarType::Integer(i32_ty));
        let ilit = |v: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(v)).unwrap();
        let ictx = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(i32_ty)),
            (v1_id, ScalarType::Integer(i32_ty)),
            (v2_id, ScalarType::Integer(i32_ty)),
            (v3_id, ScalarType::Integer(i32_ty)),
            (lit_id, ScalarType::Integer(i32_ty)),
        ])
        .unwrap();

        let xu = ScalarTerm::value(x_id, ScalarType::Integer(u32_ty));
        let v1u = ScalarTerm::value(v1_id, ScalarType::Integer(u32_ty));
        let ulit = |v: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(v)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(u32_ty)),
            (v1_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // 1. Multi-step exact chain with landed literal + negative multiply + divide:
        //    x <= 10, lit = 3, v1 = x + lit (<= 13), v2 = v1 * -2 (>= -26), v3 = v2 / 5 (>= -5).
        let axioms_chain = vec![
            Proposition::Equal(liti.clone(), ilit(3)),
            Proposition::Equal(
                v1i.clone(),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: i32_ty,
                    left: Box::new(xi.clone()),
                    right: Box::new(liti.clone()),
                },
            ),
            Proposition::Equal(
                v2i.clone(),
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: i32_ty,
                    left: Box::new(v1i.clone()),
                    right: Box::new(ilit(-2)),
                },
            ),
            Proposition::Equal(
                v3i.clone(),
                ScalarTerm::ExactIntegerDivide {
                    scalar_type: i32_ty,
                    left: Box::new(v2i.clone()),
                    right: Box::new(ilit(5)),
                },
            ),
        ];
        let prem_chain = Proposition::LessOrEqual(xi.clone(), ilit(10));
        let goal_chain = Proposition::LessOrEqual(ilit(-5), v3i.clone());
        let d_chain = verify_bounded_certificate(
            &ictx,
            &goal_chain,
            std::slice::from_ref(&prem_chain),
            &axioms_chain,
            &ProofNode {
                conclusion: goal_chain.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_chain.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v3i.clone(),
                        definition_axioms: vec![1, 2, 3],
                        literal_axioms: vec![Some(0), None, None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("multi-step exact arithmetic chain derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_chain.arena, &d_chain.certificate).len(),
            5,
            "only x, v1, v2, v3, lit appear in the assumption closure"
        );

        // 2. Strict translation + inverse exact add: `x < 10`, `x = v1 + 3` => `v1 < 7`.
        let inv_ax = vec![Proposition::Equal(
            xi.clone(),
            ScalarTerm::ExactIntegerAdd {
                scalar_type: i32_ty,
                left: Box::new(v1i.clone()),
                right: Box::new(ilit(3)),
            },
        )];
        let prem_lt = Proposition::LessThan(xi.clone(), ilit(10));
        let goal_lt = Proposition::LessThan(v1i.clone(), ilit(7));
        let d_inv = verify_bounded_certificate(
            &ictx,
            &goal_lt,
            std::slice::from_ref(&prem_lt),
            &inv_ax,
            &ProofNode {
                conclusion: goal_lt.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_lt.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v1i.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("strict inverse add chain derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_inv.arena, &d_inv.certificate).len(),
            2
        );

        // 3. Relative translation (positive & negative net displacement):
        //    `x <= x`, `v1 = x + 5`, `v2 = v1 - 2` => `x < v2`.
        let rel_pos_ax = vec![
            Proposition::Equal(
                v1i.clone(),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: i32_ty,
                    left: Box::new(xi.clone()),
                    right: Box::new(ilit(5)),
                },
            ),
            Proposition::Equal(
                v2i.clone(),
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: i32_ty,
                    left: Box::new(v1i.clone()),
                    right: Box::new(ilit(2)),
                },
            ),
        ];
        let prem_refl = Proposition::LessOrEqual(xi.clone(), xi.clone());
        let goal_rel_pos = Proposition::LessThan(xi.clone(), v2i.clone());
        let d_rel_pos = verify_bounded_certificate(
            &ictx,
            &goal_rel_pos,
            std::slice::from_ref(&prem_refl),
            &rel_pos_ax,
            &ProofNode {
                conclusion: goal_rel_pos.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem_refl.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: xi.clone(),
                        target: v2i.clone(),
                        definition_axioms: vec![0, 1],
                        literal_axioms: vec![None, None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("positive relative translation derives cleanly");
        assert_eq!(
            certificate_assumption_closure(&d_rel_pos.arena, &d_rel_pos.certificate).len(),
            3
        );

        // 4. Bitwise AND mask (signed Truth-rooted upper & lower) and Bitwise OR image (signed negative, signed nonneg, lower):
        let and_ax = vec![Proposition::Equal(
            v1i.clone(),
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type: i32_ty,
                left: Box::new(xi.clone()),
                right: Box::new(ilit(0x3f)),
            },
        )];
        for goal in [
            Proposition::LessOrEqual(ilit(0), v1i.clone()),
            Proposition::LessOrEqual(v1i.clone(), ilit(0x3f)),
        ] {
            let d = verify_bounded_certificate(
                &ictx,
                &goal,
                &[],
                &and_ax,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::Truth),
                        }),
                        witness: IntegerAffineWitness {
                            root: xi.clone(),
                            target: v1i.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("signed bitwise AND mask bound derives cleanly");
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2
            );
        }

        let or_ax = vec![Proposition::Equal(
            v1i.clone(),
            ScalarTerm::IntegerBitwiseOr {
                scalar_type: i32_ty,
                left: Box::new(xi.clone()),
                right: Box::new(ilit(5)),
            },
        )];
        for (prem, goal) in [
            (
                Proposition::LessOrEqual(ilit(-10), xi.clone()),
                Proposition::LessOrEqual(ilit(-10), v1i.clone()),
            ),
            (
                Proposition::LessOrEqual(xi.clone(), ilit(-2)),
                Proposition::LessOrEqual(v1i.clone(), ilit(-1)),
            ),
            (
                Proposition::LessOrEqual(xi.clone(), ilit(6)),
                Proposition::LessOrEqual(v1i.clone(), ilit(7)),
            ),
        ] {
            let d = verify_bounded_certificate(
                &ictx,
                &goal,
                std::slice::from_ref(&prem),
                &or_ax,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: xi.clone(),
                            target: v1i.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("signed bitwise OR image bound derives cleanly");
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2
            );
        }

        // 5. Unsigned remainder chain (both DividendIntersection and TotalImage upper bounds):
        let rem_ax = vec![Proposition::Equal(
            v1u.clone(),
            ScalarTerm::ExactIntegerRemainder {
                scalar_type: u32_ty,
                left: Box::new(xu.clone()),
                right: Box::new(ulit(10)),
            },
        )];
        let prem_u = Proposition::LessOrEqual(xu.clone(), ulit(4));
        for bound in [4u128, 9u128] {
            let goal_u = Proposition::LessOrEqual(v1u.clone(), ulit(bound));
            let d = verify_bounded_certificate(
                &uctx,
                &goal_u,
                std::slice::from_ref(&prem_u),
                &rem_ax,
                &ProofNode {
                    conclusion: goal_u.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem_u.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: xu.clone(),
                            target: v1u.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("unsigned remainder chain derives cleanly");
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2
            );
        }

        // Negative twin: tighter than `0x3f` for `x & 0x3f` is refused.
        let bad_goal = Proposition::LessOrEqual(v1i.clone(), ilit(0x3e));
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                &[],
                &and_ax,
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::Truth),
                        }),
                        witness: IntegerAffineWitness {
                            root: xi,
                            target: v1i,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_saturating_add_sub_and_multiply_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_certificate};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let uvar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(u8_ty));
        let ivar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(i8_ty));
        let ulit = |n: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(n)).unwrap();
        let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let (ux, uy) = (uvar(1), uvar(2));
        let (ix, iy) = (ivar(1), ivar(2));

        let check_direct = |ctx: &PropositionContext,
                            target: ScalarTerm,
                            root: ScalarTerm,
                            prem: Proposition,
                            goal: Proposition| {
            let d = verify_bounded_certificate(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root,
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("direct saturating bound derives cleanly");
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2,
                "must depend only on the 2 integer variables (zero rule/numeral axioms)"
            );
        };

        // 1. Unsigned saturating add: x <= 200 && y <= 100 |- sat_add(x, y) <= 255,
        //    and 150 <= x && 150 <= y |- 255 <= sat_add(x, y).
        let u_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(200)),
                Proposition::LessOrEqual(uy.clone(), ulit(100)),
            ]),
            Proposition::LessOrEqual(u_add.clone(), ulit(255)),
        );
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(150), ux.clone()),
                Proposition::LessOrEqual(ulit(150), uy.clone()),
            ]),
            Proposition::LessOrEqual(ulit(255), u_add),
        );

        // 2. Signed saturating add: x <= -80 && y <= -80 |- sat_add(x, y) <= -128.
        let i_add = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_add.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(-80)),
                Proposition::LessOrEqual(iy.clone(), ilit(-80)),
            ]),
            Proposition::LessOrEqual(i_add, ilit(-128)),
        );

        // 3. Unsigned saturating sub: x <= 10 && 20 <= y |- sat_sub(x, y) <= 0,
        //    and 50 <= x && y <= 20 |- 30 <= sat_sub(x, y).
        let u_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_sub.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(10)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
            ]),
            Proposition::LessOrEqual(u_sub.clone(), ulit(0)),
        );
        check_direct(
            &uctx,
            u_sub.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(50), ux.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(20)),
            ]),
            Proposition::LessOrEqual(ulit(30), u_sub),
        );

        // 4. Signed saturating sub: 100 <= x && y <= -50 |- 127 <= sat_sub(x, y).
        let i_sub = ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(100), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(-50)),
            ]),
            Proposition::LessOrEqual(ilit(127), i_sub),
        );

        // 5. Signed saturating multiply: -20 <= x <= 10 && -10 <= y <= 20 |- -128 <= sat_mul(x, y) <= 127.
        let i_mul = ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-20), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-10), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(20)),
            ]),
            Proposition::LessOrEqual(ilit(-128), i_mul.clone()),
        );
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-20), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(20)),
                Proposition::LessOrEqual(ilit(-10), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_mul.clone(), ilit(127)),
        );

        // 6. Negative twin: claiming tighter upper bound 126 when product reaches 200 -> 127 fails.
        let bad_goal = Proposition::LessOrEqual(i_mul.clone(), ilit(126));
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ix.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-20), ix.clone()),
            Proposition::LessOrEqual(iy.clone(), ilit(20)),
            Proposition::LessOrEqual(ilit(-10), iy),
        ]);
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_mul,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_wrapping_add_sub_and_multiply_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_certificate};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let uvar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(u8_ty));
        let ivar = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(i8_ty));
        let ulit = |n: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(n)).unwrap();
        let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let (ux, uy) = (uvar(1), uvar(2));
        let (ix, iy) = (ivar(1), ivar(2));

        let check_direct = |ctx: &PropositionContext,
                            target: ScalarTerm,
                            root: ScalarTerm,
                            prem: Proposition,
                            goal: Proposition| {
            let d = verify_bounded_certificate(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root,
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("direct wrapping bound derives cleanly");
            assert_eq!(
                certificate_assumption_closure(&d.arena, &d.certificate).len(),
                2,
                "must depend only on the 2 integer variables (zero rule/numeral axioms)"
            );
        };

        // 1. Unsigned wrapping add: 10 <= x <= 100 && 20 <= y <= 150 |- 30 <= wrap_add(x, y) <= 250.
        let u_add = ScalarTerm::WrappingIntegerAdd {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(uy.clone()),
        };
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ulit(10), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), ulit(100)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(150)),
            ]),
            Proposition::LessOrEqual(ulit(30), u_add.clone()),
        );
        check_direct(
            &uctx,
            u_add.clone(),
            ux.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ulit(100)),
                Proposition::LessOrEqual(ulit(10), ux.clone()),
                Proposition::LessOrEqual(uy.clone(), ulit(150)),
                Proposition::LessOrEqual(ulit(20), uy.clone()),
            ]),
            Proposition::LessOrEqual(u_add, ulit(250)),
        );

        // 2. Signed wrapping subtract: -50 <= x <= 50 && -40 <= y <= 60 |- -110 <= wrap_sub(x, y) <= 90.
        let i_sub = ScalarTerm::WrappingIntegerSubtract {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-50), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(50)),
                Proposition::LessOrEqual(ilit(-40), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(60)),
            ]),
            Proposition::LessOrEqual(ilit(-110), i_sub.clone()),
        );
        check_direct(
            &ictx,
            i_sub.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(50)),
                Proposition::LessOrEqual(ilit(-50), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(60)),
                Proposition::LessOrEqual(ilit(-40), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_sub, ilit(90)),
        );

        // 3. Signed wrapping multiply: -10 <= x <= 10 && -12 <= y <= 12 |- -120 <= wrap_mul(x, y) <= 120.
        let i_mul = ScalarTerm::WrappingIntegerMultiply {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(iy.clone()),
        };
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ilit(-10), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-12), iy.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(12)),
            ]),
            Proposition::LessOrEqual(ilit(-120), i_mul.clone()),
        );
        check_direct(
            &ictx,
            i_mul.clone(),
            ix.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), ilit(10)),
                Proposition::LessOrEqual(ilit(-10), ix.clone()),
                Proposition::LessOrEqual(iy.clone(), ilit(12)),
                Proposition::LessOrEqual(ilit(-12), iy.clone()),
            ]),
            Proposition::LessOrEqual(i_mul.clone(), ilit(120)),
        );

        // 4. Negative twin: interval that wraps (-20 * 10 = -200 < -128) is refused.
        let bad_goal = Proposition::LessOrEqual(i_mul.clone(), ilit(120));
        let bad_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(ix.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-20), ix.clone()),
            Proposition::LessOrEqual(iy.clone(), ilit(10)),
            Proposition::LessOrEqual(ilit(-10), iy),
        ]);
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                &[],
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_mul,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn chain_saturating_and_wrapping_bounds_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_certificate};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let iy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();

        let assert_chain_clean = |label: &str,
                                  ctx: &PropositionContext,
                                  root: &ScalarTerm,
                                  target: &ScalarTerm,
                                  def: Proposition,
                                  prem: Proposition,
                                  goal: Proposition,
                                  expected_carrier_bounds: usize| {
            let assumptions = [prem.clone()];
            let semantic_axioms = [def];
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: prem,
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    witness: IntegerAffineWitness {
                        root: root.clone(),
                        target: target.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            };
            let checked = verify_bounded_certificate(
                ctx,
                &goal,
                &assumptions,
                &semantic_axioms,
                &proof,
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label} failed: {err:?}"));
            assert!(
                checked
                    .rules
                    .contains(&AcceptedProofRule::IntegerAffineBound),
                "{label}: expected IntegerAffineBound in rules"
            );
            let closure = certificate_assumption_closure(&checked.arena, &checked.certificate);
            assert_eq!(
                closure.len(),
                2 + expected_carrier_bounds,
                "{label}: expected 2 variables + {expected_carrier_bounds} carrier bound(s) in assumption closure (zero rule/numeral axioms), got {closure:?}",
            );
            for &decl_idx in &closure {
                let decl = &checked.certificate.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Unsigned SaturatingIntegerAdd chain (clamped upper & unclamped lower).
        let u_sat_add_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(50)),
            },
        );
        assert_chain_clean(
            "u8 sat_add clamped upper",
            &uctx,
            &ux,
            &uy,
            u_sat_add_def.clone(),
            Proposition::LessOrEqual(ux.clone(), u(220)),
            Proposition::LessOrEqual(uy.clone(), u(255)),
            0,
        );
        assert_chain_clean(
            "u8 sat_add unclamped lower",
            &uctx,
            &ux,
            &uy,
            u_sat_add_def,
            Proposition::LessOrEqual(u(10), ux.clone()),
            Proposition::LessOrEqual(u(60), uy.clone()),
            0,
        );

        // 2. Unsigned SaturatingIntegerSubtract chain (clamped lower & unclamped upper).
        let u_sat_sub_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(20)),
            },
        );
        assert_chain_clean(
            "u8 sat_sub clamped lower",
            &uctx,
            &ux,
            &uy,
            u_sat_sub_def.clone(),
            Proposition::LessOrEqual(u(10), ux.clone()),
            Proposition::LessOrEqual(u(0), uy.clone()),
            0,
        );
        assert_chain_clean(
            "u8 sat_sub unclamped upper",
            &uctx,
            &ux,
            &uy,
            u_sat_sub_def,
            Proposition::LessOrEqual(ux.clone(), u(100)),
            Proposition::LessOrEqual(uy.clone(), u(80)),
            0,
        );

        // 3. Signed SaturatingIntegerSubtract chain (clamped lower).
        let i_sat_sub_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(50)),
            },
        );
        assert_chain_clean(
            "i8 sat_sub clamped lower",
            &ictx,
            &ix,
            &iy,
            i_sat_sub_def,
            Proposition::LessOrEqual(s(-100), ix.clone()),
            Proposition::LessOrEqual(s(-128), iy.clone()),
            0,
        );

        // 4. Forward WrappingIntegerAdd chain (safe upper, and lower with headroom).
        let u_wrap_add_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::WrappingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_add safe upper",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def.clone(),
            Proposition::LessOrEqual(ux.clone(), u(200)),
            Proposition::LessOrEqual(uy.clone(), u(210)),
            1,
        );
        assert_chain_clean(
            "u8 wrap_add lower with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def.clone(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(u(10), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(245)),
            ]),
            Proposition::LessOrEqual(u(20), uy.clone()),
            1,
        );

        // 5. Forward WrappingIntegerSubtract chain (safe lower, and upper with headroom).
        let u_wrap_sub_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type: u8_ty,
                left: Box::new(ux.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_sub safe lower",
            &uctx,
            &ux,
            &uy,
            u_wrap_sub_def.clone(),
            Proposition::LessOrEqual(u(20), ux.clone()),
            Proposition::LessOrEqual(u(10), uy.clone()),
            1,
        );
        assert_chain_clean(
            "u8 wrap_sub upper with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_sub_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(u(10), ux.clone()),
            ]),
            Proposition::LessOrEqual(uy.clone(), u(190)),
            1,
        );

        // 6. Backward WrappingAddBackward chain: `ux = uy.wrapping_add(10)`.
        let u_wrap_back_def = Proposition::Equal(
            ux.clone(),
            ScalarTerm::WrappingIntegerAdd {
                scalar_type: u8_ty,
                left: Box::new(uy.clone()),
                right: Box::new(u(10)),
            },
        );
        assert_chain_clean(
            "u8 wrap_add_backward safe lower via case split",
            &uctx,
            &ux,
            &uy,
            u_wrap_back_def.clone(),
            Proposition::LessOrEqual(u(30), ux.clone()),
            Proposition::LessOrEqual(u(20), uy.clone()),
            1,
        );
        assert_chain_clean(
            "u8 wrap_add_backward upper with headroom",
            &uctx,
            &ux,
            &uy,
            u_wrap_back_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(uy.clone(), u(245)),
            ]),
            Proposition::LessOrEqual(uy.clone(), u(190)),
            1,
        );

        // 7. Relative translation (`Branch R`) with WrappingIntegerAdd + headroom.
        assert_chain_clean(
            "u8 wrap_add relative translation",
            &uctx,
            &ux,
            &uy,
            u_wrap_add_def,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ux.clone(), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(245)),
            ]),
            Proposition::LessThan(ux.clone(), uy.clone()),
            1,
        );
    }

    #[test]
    fn shift_bounds_derive_without_rule_axioms() {
        use crate::{Budget, verify_bounded_certificate};
        use bignum::BigInt;
        use semantic_vocabulary::IntegerMathTerm;
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let uc = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty));
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let ic = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let iy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();

        let assert_no_pi = |label: &str,
                            ctx: &PropositionContext,
                            prem: Proposition,
                            axioms: &[Proposition],
                            witness: IntegerAffineWitness,
                            goal: Proposition| {
            let checked = verify_bounded_certificate(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                axioms,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness,
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label} failed: {err:?}"));
            let closure = certificate_assumption_closure(&checked.arena, &checked.certificate);
            for &decl_idx in &closure {
                let decl = &checked.certificate.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Direct left shift (signed negative lower & positive upper with bounded count).
        let ishl = ScalarTerm::ExactIntegerShiftLeft {
            value_type: i8_ty,
            count_type: u8_ty,
            value: Box::new(ix.clone()),
            count: Box::new(ic.clone()),
        };
        let math_ishl = IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::MathValue {
                source_type: i8_ty,
                value: ValueId::new(1).unwrap(),
            }),
            count: Box::new(IntegerMathTerm::MathValue {
                source_type: u8_ty,
                value: ValueId::new(2).unwrap(),
            }),
        };
        assert_no_pi(
            "i8 direct shl negative lower",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-5), ix.clone()),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishl.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::big_literal(&BigInt::from_i64(-40)),
                math_ishl.clone(),
            ),
        );
        assert_no_pi(
            "i8 direct shl positive upper",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), s(7)),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishl,
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::IntegerMathLessOrEqual(
                math_ishl,
                IntegerMathTerm::big_literal(&BigInt::from_i64(56)),
            ),
        );

        // 2. Direct right shift (signed negative floor division & unsigned bounded count).
        let ishr = ScalarTerm::ExactIntegerShiftRight {
            value_type: i8_ty,
            count_type: u8_ty,
            value: Box::new(ix.clone()),
            count: Box::new(ic.clone()),
        };
        assert_no_pi(
            "i8 direct shr negative lower (-3 >> 1 == -2)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-3), ix.clone()),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(3)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishr.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(-2), ishr.clone()),
        );
        assert_no_pi(
            "i8 direct shr negative upper (-9 >> 2 == -3)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(ix.clone(), s(-9)),
                Proposition::LessOrEqual(u(1), ic.clone()),
                Proposition::LessOrEqual(ic.clone(), u(2)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: ishr.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(ishr.clone(), s(-3)),
        );

        // 3. Chain ShiftLeft and ShiftRight (unsigned & signed).
        let u_shl_def = Proposition::Equal(
            uy.clone(),
            ScalarTerm::ExactIntegerShiftLeft {
                value_type: u8_ty,
                count_type: u8_ty,
                value: Box::new(ux.clone()),
                count: Box::new(u(2)),
            },
        );
        assert_no_pi(
            "u8 chain shl upper",
            &uctx,
            Proposition::LessOrEqual(ux.clone(), u(30)),
            std::slice::from_ref(&u_shl_def),
            IntegerAffineWitness {
                root: ux.clone(),
                target: uy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(uy.clone(), u(120)),
        );
        let i_shr_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::ExactIntegerShiftRight {
                value_type: i8_ty,
                count_type: u8_ty,
                value: Box::new(ix.clone()),
                count: Box::new(u(1)),
            },
        );
        assert_no_pi(
            "i8 chain shr negative upper (-3 >> 1 == -2)",
            &ictx,
            Proposition::LessOrEqual(ix.clone(), s(-3)),
            std::slice::from_ref(&i_shr_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(iy.clone(), s(-2)),
        );

        // 4. Negative twin: tighter shift bound (-3 >> 1 <= -3) is refused.
        let bad_goal = Proposition::LessOrEqual(iy.clone(), s(-3));
        let bad_prem = Proposition::LessOrEqual(ix.clone(), s(-3));
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                std::slice::from_ref(&i_shr_def),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: iy,
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
        let _ = (uc, ishr);
    }

    #[test]
    fn wrapping_and_saturating_division_bounds_derive_without_rule_axioms() {
        use crate::{Budget, PrimitiveJudgment, verify_bounded_certificate};
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let u = |v: u128| ScalarTerm::integer(u8_ty, IntegerValue::Unsigned(v)).unwrap();
        let s = |v: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(v)).unwrap();
        let ux = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty));
        let ud = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty));
        let uy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty));
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let id = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
        let iy = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty));
        let uctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(u8_ty)),
        ])
        .unwrap();
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();

        let assert_no_pi = |label: &str,
                            ctx: &PropositionContext,
                            prem: Proposition,
                            axioms: &[Proposition],
                            witness: IntegerAffineWitness,
                            goal: Proposition| {
            let checked = verify_bounded_certificate(
                ctx,
                &goal,
                std::slice::from_ref(&prem),
                axioms,
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness,
                    },
                },
                &mut Budget::default(),
            )
            .unwrap_or_else(|err| panic!("{label}: {err:?}"));
            let closure = certificate_assumption_closure(&checked.arena, &checked.certificate);
            for &decl_idx in &closure {
                let decl = &checked.certificate.signature[decl_idx as usize];
                assert!(
                    !matches!(
                        checked.arena.get(decl.ty),
                        mathematical_kernel::Term::Pi { .. }
                    ),
                    "{label}: unexpected rule_instance Pi assumption at decl {decl_idx}"
                );
            }
        };

        // 1. Direct 4-corner unsigned WrappingIntegerDivide.
        let u_wrap_div = ScalarTerm::WrappingIntegerDivide {
            scalar_type: u8_ty,
            left: Box::new(ux.clone()),
            right: Box::new(ud.clone()),
        };
        assert_no_pi(
            "u8 direct wrapping div lower",
            &uctx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(u(20), ux.clone()),
                Proposition::LessOrEqual(ux.clone(), u(200)),
                Proposition::LessOrEqual(u(2), ud.clone()),
                Proposition::LessOrEqual(ud.clone(), u(5)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ux.clone(),
                target: u_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(u(4), u_wrap_div.clone()),
        );

        // 2. Direct 4-corner signed WrappingIntegerDivide (positive and negative divisors).
        let i_wrap_div = ScalarTerm::WrappingIntegerDivide {
            scalar_type: i8_ty,
            left: Box::new(ix.clone()),
            right: Box::new(id.clone()),
        };
        assert_no_pi(
            "i8 direct wrapping div positive divisor",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(10), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), s(127)),
                Proposition::LessOrEqual(s(2), id.clone()),
                Proposition::LessOrEqual(id.clone(), s(5)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: i_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(2), i_wrap_div.clone()),
        );
        assert_no_pi(
            "i8 direct wrapping div negative divisor (avoiding MIN / -1)",
            &ictx,
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(s(-100), ix.clone()),
                Proposition::LessOrEqual(ix.clone(), s(-20)),
                Proposition::LessOrEqual(s(-5), id.clone()),
                Proposition::LessOrEqual(id.clone(), s(-2)),
            ]),
            &[],
            IntegerAffineWitness {
                root: ix.clone(),
                target: i_wrap_div.clone(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
            Proposition::LessOrEqual(s(4), i_wrap_div.clone()),
        );

        // 3. Chained signed SaturatingIntegerDivide with negative divisor.
        let i_sat_neg_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(-2)),
            },
        );
        assert_no_pi(
            "i8 chain saturating div negative divisor",
            &ictx,
            Proposition::LessOrEqual(ix.clone(), s(-20)),
            std::slice::from_ref(&i_sat_neg_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(s(10), iy.clone()),
        );

        // 4. Chained signed WrappingIntegerDivide (positive + negative divisor).
        let i_wrap_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(10)),
            },
        );
        assert_no_pi(
            "i8 chain wrapping div positive divisor",
            &ictx,
            Proposition::LessOrEqual(s(20), ix.clone()),
            std::slice::from_ref(&i_wrap_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(s(2), iy.clone()),
        );
        let i_wrap_neg_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(-2)),
            },
        );
        assert_no_pi(
            "i8 chain wrapping div negative divisor",
            &ictx,
            Proposition::LessOrEqual(s(20), ix.clone()),
            std::slice::from_ref(&i_wrap_neg_def),
            IntegerAffineWitness {
                root: ix.clone(),
                target: iy.clone(),
                definition_axioms: vec![0],
                literal_axioms: vec![None],
            },
            Proposition::LessOrEqual(iy.clone(), s(-10)),
        );

        // 5. Chained signed SaturatingIntegerDivide with Truth-rooted upper bound.
        let i_sat_def = Proposition::Equal(
            iy.clone(),
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type: i8_ty,
                left: Box::new(ix.clone()),
                right: Box::new(s(10)),
            },
        );
        let truth_goal = Proposition::LessOrEqual(iy.clone(), s(12));
        let checked_truth = verify_bounded_certificate(
            &ictx,
            &truth_goal,
            &[],
            std::slice::from_ref(&i_sat_def),
            &ProofNode {
                conclusion: truth_goal.clone(),
                rule: ProofRule::IntegerAffineBound {
                    root_bound: std::sync::Arc::new(ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    }),
                    witness: IntegerAffineWitness {
                        root: ix.clone(),
                        target: iy.clone(),
                        definition_axioms: vec![0],
                        literal_axioms: vec![None],
                    },
                },
            },
            &mut Budget::default(),
        )
        .expect("i8 chain saturating div truth-rooted strict upper");
        for &decl_idx in
            &certificate_assumption_closure(&checked_truth.arena, &checked_truth.certificate)
        {
            let decl = &checked_truth.certificate.signature[decl_idx as usize];
            assert!(
                !matches!(
                    checked_truth.arena.get(decl.ty),
                    mathematical_kernel::Term::Pi { .. }
                ),
                "i8 chain saturating div truth-rooted strict upper: unexpected Pi assumption"
            );
        }

        // 6. Negative twins: tighter bound and signed wrapping MIN / -1 overflow are refused.
        let bad_goal = Proposition::LessOrEqual(s(3), iy.clone());
        let bad_prem = Proposition::LessOrEqual(s(20), ix.clone());
        assert!(
            verify_bounded_certificate(
                &ictx,
                &bad_goal,
                std::slice::from_ref(&bad_prem),
                std::slice::from_ref(&i_wrap_def),
                &ProofNode {
                    conclusion: bad_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: bad_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix.clone(),
                            target: iy.clone(),
                            definition_axioms: vec![0],
                            literal_axioms: vec![None],
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );

        let overflow_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(s(-128), ix.clone()),
            Proposition::LessOrEqual(ix.clone(), s(-20)),
            Proposition::LessOrEqual(s(-4), id.clone()),
            Proposition::LessOrEqual(id.clone(), s(-1)),
        ]);
        let overflow_goal = Proposition::LessOrEqual(s(5), i_wrap_div.clone());
        assert!(
            verify_bounded_certificate(
                &ictx,
                &overflow_goal,
                std::slice::from_ref(&overflow_prem),
                &[],
                &ProofNode {
                    conclusion: overflow_goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: overflow_prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: ix,
                            target: i_wrap_div,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .is_err()
        );
        let _ = uy;
    }

    #[test]
    fn direct_wrapping_wide_carriers_stay_within_default_budget() {
        use crate::{Budget, verify_bounded_certificate};
        for ty in [
            IntegerType::new(IntegerSign::Signed, 16).unwrap(),
            IntegerType::new(IntegerSign::Signed, 32).unwrap(),
            IntegerType::new(IntegerSign::Signed, 64).unwrap(),
        ] {
            let var = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(ty));
            let lit = |n: i128| ScalarTerm::integer(ty, IntegerValue::Signed(n)).unwrap();
            let ctx = PropositionContext::from_value_types([
                (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
                (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
            ])
            .unwrap();
            let (x, y) = (var(1), var(2));
            let add = ScalarTerm::WrappingIntegerAdd {
                scalar_type: ty,
                left: Box::new(x.clone()),
                right: Box::new(y.clone()),
            };
            let prem = Proposition::Conjunction(vec![
                Proposition::LessOrEqual(x.clone(), lit(10)),
                Proposition::LessOrEqual(lit(-10), x.clone()),
                Proposition::LessOrEqual(y.clone(), lit(1)),
                Proposition::LessOrEqual(lit(1), y.clone()),
            ]);
            let goal = Proposition::LessOrEqual(add.clone(), lit(11));
            verify_bounded_certificate(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: x.clone(),
                            target: add.clone(),
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
            .expect("wide wrapping add bound verifies within default conversion budget");

            let bad_goal = Proposition::LessOrEqual(add.clone(), lit(10));
            assert!(
                verify_bounded_certificate(
                    &ctx,
                    &bad_goal,
                    std::slice::from_ref(&prem),
                    &[],
                    &ProofNode {
                        conclusion: bad_goal.clone(),
                        rule: ProofRule::IntegerAffineBound {
                            root_bound: std::sync::Arc::new(ProofNode {
                                conclusion: prem.clone(),
                                rule: ProofRule::Assumption { index: 0 },
                            }),
                            witness: IntegerAffineWitness {
                                root: x,
                                target: add,
                                definition_axioms: Vec::new(),
                                literal_axioms: Vec::new(),
                            },
                        },
                    },
                    &mut Budget::default(),
                )
                .is_err()
            );
        }
    }

    #[test]
    fn wide_carrier_multiply_bounds_verify_with_naf_reduction() {
        use crate::{Budget, verify_bounded_certificate};
        let ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let var = |n: u64| ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(ty));
        let lit = |n: i128| ScalarTerm::integer(ty, IntegerValue::Signed(n)).unwrap();
        let ctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
        ])
        .unwrap();
        let (x, y) = (var(1), var(2));
        let check = |target: ScalarTerm, prem: Proposition, goal: Proposition| {
            verify_bounded_certificate(
                &ctx,
                &goal,
                std::slice::from_ref(&prem),
                &[],
                &ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: prem.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        witness: IntegerAffineWitness {
                            root: x.clone(),
                            target,
                            definition_axioms: Vec::new(),
                            literal_axioms: Vec::new(),
                        },
                    },
                },
                &mut Budget::default(),
            )
        };

        // Saturating i64::MIN..=i64::MAX * i64::MIN..=i64::MAX exercises
        // `(2^63 - 1) * (2^63 - 1)` through the NAF trailing-ones collapse.
        let sat_mul = ScalarTerm::SaturatingIntegerMultiply {
            scalar_type: ty,
            left: Box::new(x.clone()),
            right: Box::new(y.clone()),
        };
        let full_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(i64::MAX as i128)),
            Proposition::LessOrEqual(lit(i64::MIN as i128), x.clone()),
            Proposition::LessOrEqual(y.clone(), lit(i64::MAX as i128)),
            Proposition::LessOrEqual(lit(i64::MIN as i128), y.clone()),
        ]);
        check(
            sat_mul.clone(),
            full_prem.clone(),
            Proposition::LessOrEqual(sat_mul.clone(), lit(i64::MAX as i128)),
        )
        .expect("full-range saturating i64 multiply upper bound must verify");
        assert!(
            check(
                sat_mul.clone(),
                full_prem.clone(),
                Proposition::LessOrEqual(sat_mul, lit((i64::MAX - 1) as i128)),
            )
            .is_err(),
            "tighter saturating upper bound must be refused"
        );

        // Wrapping multiply with a non-trivial run-of-ones bound fits in i64
        // when paired with a small constant factor; out-of-range wrapping is refused.
        let wrap_mul = ScalarTerm::WrappingIntegerMultiply {
            scalar_type: ty,
            left: Box::new(x.clone()),
            right: Box::new(y.clone()),
        };
        let mixed_prem = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(0x7fff_0000_ffff)),
            Proposition::LessOrEqual(lit(-7), x.clone()),
            Proposition::LessOrEqual(y.clone(), lit(15)),
            Proposition::LessOrEqual(lit(15), y.clone()),
        ]);
        check(
            wrap_mul.clone(),
            mixed_prem.clone(),
            Proposition::LessOrEqual(wrap_mul.clone(), lit(0x7fff_0000_ffff_i128 * 15)),
        )
        .expect("in-range wrapping multiply with repeated constant corners must verify");
        assert!(
            check(
                wrap_mul.clone(),
                mixed_prem,
                Proposition::LessOrEqual(wrap_mul.clone(), lit(0x7fff_0000_ffff_i128 * 15 - 1)),
            )
            .is_err(),
            "tighter wrapping multiply upper bound must be refused"
        );
        assert!(
            check(
                wrap_mul.clone(),
                full_prem,
                Proposition::LessOrEqual(wrap_mul, lit(i64::MAX as i128)),
            )
            .is_err(),
            "out-of-range wrapping multiply over full i64 carrier must be refused"
        );
    }
}
