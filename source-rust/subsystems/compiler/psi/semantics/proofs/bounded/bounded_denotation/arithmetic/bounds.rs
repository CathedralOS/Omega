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

impl Denotation {
    pub(super) fn bound_endpoint(
        &mut self,
        op: &ScalarTerm,
        prop: &Proposition,
        ev: TermHandle,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<(ScalarTerm, TermHandle)>, BoundedDenotationError> {
        if op.integer_value().is_some() {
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
                if !matches!(lit.integer_value(), Some((t, _)) if t == *ity) {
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
                if !matches!(bd.integer_value(), Some((t, _)) if t == *ity) {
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
        let IntegerMathTerm::IntegerLiteral(blit) = bd else {
            return Ok(None);
        };
        let Some(bv) = math_literal_value(*blit) else {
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
        let (Some((_, lv)), Some((_, rv))) =
            (c.left_ep.integer_value(), c.right_ep.integer_value())
        else {
            return Ok(None);
        };
        let bt = self.math_term(bd)?;
        let Some(eq) =
            self.numeral_binary_equation(spec.op, lv, rv, bv, c.left_ep_t, c.right_ep_t, bt)?
        else {
            return Ok(None);
        };
        self.ord_subst(false, lower, c.bound_op, bt, c.operand_op, eq, ord)
            .map(Some)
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
        let (lit, out, lower) = if cl.integer_value().is_some() {
            (cl, cr, true)
        } else if cr.integer_value().is_some() {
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
                (l.integer_value(), r.integer_value(), expr.integer_value())
            else {
                return Ok(None);
            };
            let Some(br) =
                self.numeral_binary_equation(spec.op, lv, rv, ev, c.left_t, c.right_t, et)?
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
            c.left_ep.integer_value(),
            c.right_ep.integer_value(),
            lit.integer_value(),
        ) else {
            return Ok(None);
        };
        let lt = self.fixed_scalar_term(lit)?;
        let Some(eq) =
            self.numeral_binary_equation(spec.op, lv, rv, bv, c.left_ep_t, c.right_ep_t, lt)?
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
                    let (Some((_, plv)), Some((_, prv))) = (pl.integer_value(), pr.integer_value())
                    else {
                        return Ok(None);
                    };
                    if unbounded_integer(plv) <= unbounded_integer(prv) {
                        return Ok(None);
                    }
                    let (plt, prt, s) = (
                        self.fixed_scalar_term(pl)?,
                        self.fixed_scalar_term(pr)?,
                        self.literal_order(prv, plv)?,
                    );
                    let loop_ev = self.ord_trans(true, false, prt, plt, prt, s, ev)?;
                    let absurd = self.irreflexive(prt, loop_ev)?;
                    let ty = self.denote(concl)?;
                    Ok(Some(self.empty_elim(ty, absurd)))
                }
            };
        }
        if ev_v.is_some() {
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
        let Some((epeq, eplit)) = affine_carrier_endpoint_equality(*ty, lower, ep, defs) else {
            return Ok(None);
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
            let eq = if rexpr.integer_value().is_some() {
                let (Some((_, dv)), Some((_, rv)), Some((_, evv))) = (
                    rexpr.integer_value(),
                    sib.integer_value(),
                    ep.integer_value(),
                ) else {
                    return Ok(None);
                };
                let Some(e) =
                    self.numeral_binary_equation(BinaryOp::Add, dv, rv, evv, rext, rt, ept)?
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
                    (ep.integer_value(), r.integer_value(), rexpr.integer_value())
                else {
                    return Ok(None);
                };
                let Some(eq) =
                    self.numeral_binary_equation(BinaryOp::Add, evv, av, tv, ept, rt, rext)?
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
        self.substitute_endpoint_order(lower, epeq, ept, litt, swapped, ord)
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
                let Some((_, lv)) = lower.integer_value() else {
                    return Ok(None);
                };
                let zero_val = IntegerValue::Unsigned(0);
                let z = self.fixed_scalar_term(zero_term)?;
                let h_0_le_a = if lower == zero_term {
                    ev1
                } else {
                    let lt_term = self.fixed_scalar_term(lower)?;
                    let Some(z_le_l) = self.integer_le_numeral(zero_val, lv)? else {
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
        let ScalarTerm::ExactIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        } = expr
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
        let zero_val = IntegerValue::Unsigned(0);
        if bl == dividend.as_ref() && gl == result {
            // Upper bound: dividend <= U  ==>  result <= U' where U' = max(U, 0).
            let (Some((_, uv)), Some((_, gv))) = (br.integer_value(), gr.integer_value()) else {
                return Ok(None);
            };
            let (u_term, g_term) = (self.fixed_scalar_term(br)?, self.fixed_scalar_term(gr)?);
            let h_a_g = if br == gr {
                ev_div
            } else {
                let Some(u_le_g) = self.integer_le_numeral(uv, gv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, a, u_term, g_term, ev_div, u_le_g)?
            };
            let Some(h_0_g) = self.integer_le_numeral(zero_val, gv)? else {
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
            let (Some((_, lv)), Some((_, gv))) = (bl.integer_value(), gl.integer_value()) else {
                return Ok(None);
            };
            let (l_term, g_term) = (self.fixed_scalar_term(bl)?, self.fixed_scalar_term(gl)?);
            let h_g_a = if bl == gl {
                ev_div
            } else {
                let Some(g_le_l) = self.integer_le_numeral(gv, lv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, g_term, l_term, a, g_le_l, ev_div)?
            };
            let Some(h_g_0) = self.integer_le_numeral(gv, zero_val)? else {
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
                root_bound: Box::new(ProofNode {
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
                root_bound: Box::new(ProofNode {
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
                root_bound: Box::new(ProofNode {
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
                    root_bound: Box::new(ProofNode {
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
}
