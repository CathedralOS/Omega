// Derives `IntegerCorrelatedForbiddenRoots` by splitting on the divisor
// (`<= -2`, `-1`, `0`, `>= 1`), inverting the divisor's affine chain at `0` and
// `-1`, and refuting or bounding the correlated dividend.

use super::*;

// ============================================================================
// Correlated forbidden-root chains
// ============================================================================

#[derive(Clone)]
pub(super) struct ChainStep {
    pub(super) definition: TermHandle, // Equality `current = next op sibling`.
    pub(super) literal: Option<TermHandle>, // Optional equality `sibling = literal_term` when the literal is landed in a local.
    pub(super) op: BinaryOp,
    pub(super) next: TermHandle,
    pub(super) sibling: TermHandle,
    pub(super) literal_term: TermHandle,
    pub(super) literal_value: i128,
    pub(super) expression: TermHandle,
    pub(super) current: TermHandle,
}
pub(super) enum SolveOutcome {
    Refuted(TermHandle),
    Root {
        equality: TermHandle,
        quotient: i128,
        quotient_term: TermHandle,
    },
}

impl Denotation {
    pub(super) fn chain_congruence(
        &mut self,
        int: TermHandle,
        op: BinaryOp,
        fixed: TermHandle,
        fixed_left: bool,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
        source_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let bound_variable = self.var(1);
        let rewritten_term = if fixed_left {
            self.binary_terms(op, fixed, bound_variable)?
        } else {
            self.binary_terms(op, bound_variable, fixed)?
        };
        let (body, base) = (
            self.id(int, source_term, rewritten_term),
            self.refl(int, source_term),
        );
        Ok(self.id_elim(int, from, to, proof, base, body))
    }

    pub(super) fn chain_steps(
        &mut self,
        branch: &CorrelatedAffineBranchWitness,
        integer_type: IntegerType,
        evidence: &[(Proposition, TermHandle)],
        evidence_index: &mut usize,
    ) -> Result<Option<Vec<ChainStep>>, BoundedDenotationError> {
        let mut steps = Vec::with_capacity(branch.steps.len());
        for step in &branch.steps {
            let literal_evidence = if step.literal_axiom.is_some() {
                let Some(literal_entry) = evidence.get(*evidence_index) else {
                    return Ok(None);
                };
                *evidence_index += 1;
                Some(literal_entry)
            } else {
                None
            };
            let Some((definition_proposition, definition_witness)) = evidence.get(*evidence_index)
            else {
                return Ok(None);
            };
            *evidence_index += 1;
            let Some((current, expr)) = definition_proposition.as_equal() else {
                return Ok(None);
            };
            let (op, next, sibling) = match expr {
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: t,
                    left: l,
                    right: r,
                } if *t == integer_type => (BinaryOp::Add, l.as_ref(), r.as_ref()),
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: t,
                    left: l,
                    right: r,
                } if *t == integer_type => (BinaryOp::Sub, l.as_ref(), r.as_ref()),
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: t,
                    left: l,
                    right: r,
                } if *t == integer_type => (BinaryOp::Mul, l.as_ref(), r.as_ref()),
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
            };
            let (current_term, next_term, sibling_term) = (
                self.fixed_scalar_term(current)?,
                self.fixed_scalar_term(next)?,
                self.fixed_scalar_term(sibling)?,
            );
            let expression_term = self.binary_terms(op, next_term, sibling_term)?;
            let Some(definition) = self.directed_prop_eq(
                definition_proposition,
                *definition_witness,
                current_term,
                expression_term,
            )?
            else {
                return Ok(None);
            };
            let (literal_value, literal_term, literal_proof) = match literal_evidence {
                None => {
                    let Some(value) = signed_literal(sibling, integer_type) else {
                        return Ok(None);
                    };
                    (value, sibling_term, None)
                }
                Some((prop, ev)) => {
                    let Proposition::Equal(l, r) = prop else {
                        return Ok(None);
                    };
                    if l != sibling {
                        return Ok(None);
                    }
                    let Some(value) = signed_literal(r, integer_type) else {
                        return Ok(None);
                    };
                    let literal_term = self.integer_numeral(value)?;
                    let Some(ev) = self.directed_prop_eq(prop, *ev, sibling_term, literal_term)?
                    else {
                        return Ok(None);
                    };
                    (value, literal_term, Some(ev))
                }
            };
            steps.push(ChainStep {
                definition,
                literal: literal_proof,
                op,
                next: next_term,
                sibling: sibling_term,
                literal_term,
                literal_value,
                expression: expression_term,
                current: current_term,
            });
        }
        Ok(Some(steps))
    }

    fn lift_step_in_place(&mut self, s: &mut ChainStep, amt: u32) {
        let mut sh = |h| shift(&mut self.arena, h, 0, amt);
        s.definition = sh(s.definition);
        s.literal = s.literal.map(&mut sh);
        s.next = sh(s.next);
        s.sibling = sh(s.sibling);
        s.literal_term = sh(s.literal_term);
        s.expression = sh(s.expression);
        s.current = sh(s.current);
    }

    pub(super) fn solve_divisor(
        &mut self,
        ity: IntegerType,
        steps: &[ChainStep],
        target: TermHandle,
        hyp: TermHandle,
        mut val: i128,
        root: TermHandle,
    ) -> Result<Option<SolveOutcome>, BoundedDenotationError> {
        let (int, mut cur, mut eq, mut vt) = (
            self.integer_constant()?,
            target,
            hyp,
            self.integer_numeral(val)?,
        );
        for s in steps {
            let fl = self.symmetry(int, cur, s.expression, s.definition);
            let mut bd = self.transitivity(int, s.expression, cur, vt, fl, eq);
            let mut expr = s.expression;
            if let Some(lit) = s.literal {
                let rw = self.binary_terms(s.op, s.next, s.literal_term)?;
                let cg = self.chain_congruence(
                    int,
                    s.op,
                    s.next,
                    true,
                    s.sibling,
                    s.literal_term,
                    lit,
                    s.expression,
                )?;
                let cg = self.symmetry(int, s.expression, rw, cg);
                bd = self.transitivity(int, rw, s.expression, vt, cg, bd);
                expr = rw;
            }
            match s.op {
                BinaryOp::Add | BinaryOp::Sub => {
                    let (iop, ilaw, nv) = if s.op == BinaryOp::Add {
                        let Some(v) = val.checked_sub(s.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Sub, CoreLaw::AddRightInv, v)
                    } else {
                        let Some(v) = val.checked_add(s.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Add, CoreLaw::SubRightInv, v)
                    };
                    let (nt, res) = (
                        self.integer_numeral(nv)?,
                        self.binary_terms(iop, vt, s.literal_term)?,
                    );
                    let inv = self.law(ilaw, &[s.next, s.literal_term, vt, bd])?;
                    let Some(es) = self.numeral_binary_equation(
                        iop,
                        IntegerValue::Signed(val),
                        IntegerValue::Signed(s.literal_value),
                        IntegerValue::Signed(nv),
                        vt,
                        s.literal_term,
                        nt,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq = self.transitivity(int, s.next, res, nt, inv, es);
                    val = nv;
                    vt = nt;
                }
                BinaryOp::Mul => {
                    if s.literal_value == 0 {
                        return Ok(None);
                    }
                    let Some(q) = val.checked_div(s.literal_value) else {
                        return Ok(None);
                    };
                    let (qt, le_pv) = (self.integer_numeral(q)?, self.le_of_eq(expr, vt, bd)?);
                    let fl = self.symmetry(int, expr, vt, bd);
                    let le_vp = self.le_of_eq(vt, expr, fl)?;
                    let literal_is_positive = s.literal_value > 0;
                    let Some(literal_sign_evidence) = (if literal_is_positive {
                        self.integer_le_numeral(
                            IntegerValue::Signed(1),
                            IntegerValue::Signed(s.literal_value),
                        )?
                    } else {
                        self.integer_le_numeral(
                            IntegerValue::Signed(s.literal_value),
                            IntegerValue::Signed(-1),
                        )?
                    }) else {
                        return Ok(None);
                    };
                    let quotient_application = self.int_quot_terms(vt, s.literal_term)?;
                    let (upper_bound_input, lower_bound_input) = if literal_is_positive {
                        (le_pv, le_vp)
                    } else {
                        (le_vp, le_pv)
                    };
                    let upper = self.law(
                        CoreLaw::QuotBound {
                            ty: ity,
                            upper: true,
                            positive: literal_is_positive,
                        },
                        &[
                            s.literal_term,
                            vt,
                            s.next,
                            literal_sign_evidence,
                            upper_bound_input,
                        ],
                    )?;
                    let lower = self.law(
                        CoreLaw::QuotBound {
                            ty: ity,
                            upper: false,
                            positive: literal_is_positive,
                        },
                        &[
                            s.literal_term,
                            vt,
                            s.next,
                            literal_sign_evidence,
                            lower_bound_input,
                        ],
                    )?;
                    let quotient_bound_equality = self.law(
                        CoreLaw::LeAntisym,
                        &[s.next, quotient_application, upper, lower],
                    )?;
                    let Some(numeral_quotient_evidence) = self.numeral_quotient(
                        ity,
                        IntegerValue::Signed(val),
                        IntegerValue::Signed(s.literal_value),
                        IntegerValue::Signed(q),
                        vt,
                        s.literal_term,
                        qt,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq = self.transitivity(
                        int,
                        s.next,
                        quotient_application,
                        qt,
                        quotient_bound_equality,
                        numeral_quotient_evidence,
                    );
                    if q.checked_mul(s.literal_value) != Some(val) {
                        let Some(pv) = q.checked_mul(s.literal_value) else {
                            return Ok(None);
                        };
                        let bv = self.var(1);
                        let pb = self.binary_terms(BinaryOp::Mul, bv, s.literal_term)?;
                        let body = self.id(int, pb, vt);
                        let rw = self.id_elim(int, s.next, qt, eq, bd, body);
                        let pt = self.integer_numeral(pv)?;
                        let Some(peq) = self.numeral_binary_equation(
                            BinaryOp::Mul,
                            IntegerValue::Signed(q),
                            IntegerValue::Signed(s.literal_value),
                            IntegerValue::Signed(pv),
                            qt,
                            s.literal_term,
                            pt,
                        )?
                        else {
                            return Ok(None);
                        };
                        let pa = self.binary_terms(BinaryOp::Mul, qt, s.literal_term)?;
                        let fl = self.symmetry(int, pa, vt, rw);
                        let to_p = self.transitivity(int, vt, pa, pt, fl, peq);
                        let fl2 = self.symmetry(int, vt, pt, to_p);
                        let (lo, hi, ls) = if pv < val {
                            (pv, val, true)
                        } else {
                            (val, pv, false)
                        };
                        let st =
                            self.literal_order(IntegerValue::Signed(lo), IntegerValue::Signed(hi))?;
                        let diag = self.ord_subst(true, ls, pt, vt, vt, fl2, st)?;
                        return Ok(Some(SolveOutcome::Refuted(self.irreflexive(vt, diag)?)));
                    }
                    val = q;
                    vt = qt;
                }
            }
            cur = s.next;
        }
        Ok(self
            .arena
            .structurally_equal(cur, root)
            .then_some(SolveOutcome::Root {
                equality: eq,
                quotient: val,
                quotient_term: vt,
            }))
    }

    pub(super) fn eval_dividend(
        &mut self,
        steps: &[ChainStep],
        mut eq: TermHandle,
        root: TermHandle,
        mut val: i128,
        divd: TermHandle,
    ) -> Result<Option<(i128, TermHandle)>, BoundedDenotationError> {
        let (int, mut inner, mut vt) = (self.integer_constant()?, root, self.integer_numeral(val)?);
        for s in steps {
            let src = self.binary_terms(s.op, inner, s.sibling)?;
            let cg = self.chain_congruence(int, s.op, s.sibling, false, inner, vt, eq, src)?;
            let esib = self.binary_terms(s.op, vt, s.sibling)?;
            let mut bd = self.transitivity(int, s.current, s.expression, esib, s.definition, cg);
            let mut expr = esib;
            if let Some(lit) = s.literal {
                let cg = self.chain_congruence(
                    int,
                    s.op,
                    vt,
                    true,
                    s.sibling,
                    s.literal_term,
                    lit,
                    esib,
                )?;
                let elit = self.binary_terms(s.op, vt, s.literal_term)?;
                bd = self.transitivity(int, s.current, esib, elit, bd, cg);
                expr = elit;
            }
            let Some(ev) = s.op.eval_i128(val, s.literal_value) else {
                return Ok(None);
            };
            let evt = self.integer_numeral(ev)?;
            let Some(es) = self.numeral_binary_equation(
                s.op,
                IntegerValue::Signed(val),
                IntegerValue::Signed(s.literal_value),
                IntegerValue::Signed(ev),
                vt,
                s.literal_term,
                evt,
            )?
            else {
                return Ok(None);
            };
            eq = self.transitivity(int, s.current, expr, evt, bd, es);
            inner = s.current;
            val = ev;
            vt = evt;
        }
        Ok(self
            .arena
            .structurally_equal(inner, divd)
            .then_some((val, eq)))
    }

    pub(super) fn endpoint_contradiction(
        &mut self,
        below: bool,
        subj: TermHandle,
        v: i128,
        vt: TermHandle,
        bv: i128,
        bt: TermHandle,
        bev: TermHandle,
        veq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let tr = self.ord_subst(false, !below, subj, vt, bt, veq, bev)?;
        let (lo, hi) = if below { (v, bv) } else { (bv, v) };
        let st = self.literal_order(IntegerValue::Signed(lo), IntegerValue::Signed(hi))?;
        let c = if below {
            self.ord_trans(false, true, bt, vt, bt, tr, st)?
        } else {
            self.ord_trans(true, false, bt, vt, bt, st, tr)?
        };
        self.irreflexive(bt, c)
    }

    pub(super) fn disjunct_3(&mut self, disjunct_index: usize, payload: TermHandle) -> TermHandle {
        match disjunct_index {
            0 => self.pair(self.two_zero, payload),
            1 => {
                let inner_pair = self.pair(self.two_zero, payload);
                self.pair(self.two_one, inner_pair)
            }
            _ => {
                let inner_pair = self.pair(self.two_one, payload);
                self.pair(self.two_one, inner_pair)
            }
        }
    }

    pub(super) fn correlated_forbidden_roots_evidence(
        &mut self,
        w: &IntegerCorrelatedForbiddenRootWitness,
        chk: &CheckedIntegerCorrelatedForbiddenRoots,
        ax_ev: &[(Proposition, TermHandle)],
        bd_ev: &[(Proposition, TermHandle)],
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ity = chk.integer_type();
        if ity.carrier() != IntegerCarrier::Fixed || ity.sign() != IntegerSign::Signed {
            return Ok(None);
        }
        let (Some(IntegerValue::Signed(min)), Some(IntegerValue::Signed(max))) =
            (ity.minimum_value(), ity.maximum_value())
        else {
            return Ok(None);
        };
        let Some(min_p1) = min.checked_add(1) else {
            return Ok(None);
        };
        let [lo_b, hi_b] = bd_ev else {
            return Ok(None);
        };
        let expected_ax_len: usize = [&w.dividend, &w.divisor]
            .into_iter()
            .map(|branch| {
                branch.steps.len()
                    + branch
                        .steps
                        .iter()
                        .filter(|step| step.literal_axiom.is_some())
                        .count()
            })
            .sum();
        if ax_ev.len() != expected_ax_len {
            return Ok(None);
        }
        let (int, root_t, divd_t, divr_t, (lo, hi)) = (
            self.integer_constant()?,
            self.fixed_scalar_term(chk.root())?,
            self.fixed_scalar_term(chk.dividend())?,
            self.fixed_scalar_term(chk.divisor())?,
            chk.interval(),
        );
        let mut cur = 0;
        let (Some(mut d_steps), Some(mut r_steps)) = (
            self.chain_steps(&w.dividend, ity, ax_ev, &mut cur)?,
            self.chain_steps(&w.divisor, ity, ax_ev, &mut cur)?,
        ) else {
            return Ok(None);
        };
        let ok = |s: &Self, xs: &[ChainStep], t: TermHandle| {
            !xs.is_empty()
                && s.arena.structurally_equal(xs[0].next, root_t)
                && xs
                    .windows(2)
                    .all(|p| s.arena.structurally_equal(p[0].current, p[1].next))
                && s.arena
                    .structurally_equal(xs.last().expect("nonempty").current, t)
        };
        if cur != ax_ev.len() || !ok(self, &d_steps, divd_t) || !ok(self, &r_steps, divr_t) {
            return Ok(None);
        }
        let mut bside =
            |p: &Proposition,
             v: i128,
             rr: bool|
             -> Result<Option<TermHandle>, BoundedDenotationError> {
                let d = self.denote(p)?;
                let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(d)
                else {
                    return Ok(None);
                };
                let bt = self.integer_numeral(v)?;
                let (ep, op) = if rr { (left, right) } else { (right, left) };
                Ok((self.arena.structurally_equal(ep, bt)
                    && self.arena.structurally_equal(op, root_t))
                .then_some(bt))
            };
        let (Some(lo_t), Some(hi_t)) = (bside(&lo_b.0, lo, true)?, bside(&hi_b.0, hi, false)?)
        else {
            return Ok(None);
        };
        let (z_t, one_t, m1_t, m2_t, mp1_t) = (
            self.integer_numeral(0)?,
            self.integer_numeral(1)?,
            self.integer_numeral(-1)?,
            self.integer_numeral(-2)?,
            self.integer_numeral(min_p1)?,
        );
        let (d0, d1, cb, dlm1) = (
            self.order_term(false, divr_t, m2_t)?,
            self.order_term(false, one_t, divr_t)?,
            self.order_term(false, mp1_t, divd_t)?,
            self.order_term(false, divr_t, m1_t)?,
        );
        let conj = self.sigma(dlm1, cb);
        let rest = self.tagged_sum(d1, conj);
        let expected = self.tagged_sum(d0, rest);
        let goal = self.denote(concl)?;
        if !self.arena.structurally_equal(expected, goal) {
            return Ok(None);
        }
        let (cm1, c0) = (self.id(int, divr_t, m1_t), self.id(int, divr_t, z_t));
        r_steps.reverse();
        for s in &mut r_steps {
            self.lift_step_in_place(s, 1);
        }
        let (lo_ev, hi_ev, hyp) = (
            shift(&mut self.arena, lo_b.1, 0, 1),
            shift(&mut self.arena, hi_b.1, 0, 1),
            self.var(0),
        );

        let Some(outcome) = self.solve_divisor(ity, &r_steps, divr_t, hyp, 0, root_t)? else {
            return Ok(None);
        };
        let zbody = match outcome {
            SolveOutcome::Refuted(e) => self.empty_elim(goal, e),
            SolveOutcome::Root {
                equality,
                quotient: q,
                quotient_term: qt,
            } => {
                if q >= lo && q <= hi {
                    return Ok(None);
                }
                let below = q < lo;
                let (bv, bt, be) = if below {
                    (lo, lo_t, lo_ev)
                } else {
                    (hi, hi_t, hi_ev)
                };
                let e = self.endpoint_contradiction(below, root_t, q, qt, bv, bt, be, equality)?;
                self.empty_elim(goal, e)
            }
        };
        let zbr = self.lam(c0, zbody);
        let Some(m1_out) = self.solve_divisor(ity, &r_steps, divr_t, hyp, -1, root_t)? else {
            return Ok(None);
        };
        let bproof = match m1_out {
            SolveOutcome::Refuted(e) => self.empty_elim(cb, e),
            SolveOutcome::Root {
                equality,
                quotient: q,
                quotient_term: qt,
            } => {
                if q < lo || q > hi {
                    let below = q < lo;
                    let (bv, bt, be) = if below {
                        (lo, lo_t, lo_ev)
                    } else {
                        (hi, hi_t, hi_ev)
                    };
                    let e =
                        self.endpoint_contradiction(below, root_t, q, qt, bv, bt, be, equality)?;
                    self.empty_elim(cb, e)
                } else {
                    for s in &mut d_steps {
                        self.lift_step_in_place(s, 1);
                    }
                    let Some((ev, eeq)) =
                        self.eval_dividend(&d_steps, equality, root_t, q, divd_t)?
                    else {
                        return Ok(None);
                    };
                    if ev == min {
                        return Ok(None);
                    }
                    let evt = self.integer_numeral(ev)?;
                    if ev > min && ev <= max {
                        let Some(ord) = self.integer_le_numeral(
                            IntegerValue::Signed(min_p1),
                            IntegerValue::Signed(ev),
                        )?
                        else {
                            return Ok(None);
                        };
                        let fl = self.symmetry(int, divd_t, evt, eeq);
                        self.ord_subst(false, false, evt, divd_t, mp1_t, fl, ord)?
                    } else {
                        let below = ev < min;
                        let (ep, mem) = self.carrier_bound(chk.dividend(), below, &ity)?;
                        let ept = self.fixed_scalar_term(&ep)?;
                        let e = self.endpoint_contradiction(
                            below,
                            divd_t,
                            ev,
                            evt,
                            if below { min } else { max },
                            ept,
                            mem,
                            eeq,
                        )?;
                        self.empty_elim(cb, e)
                    }
                }
            }
        };
        let dlm1_ev = self.le_of_eq(divr_t, m1_t, hyp)?;
        let cpay = self.pair(dlm1_ev, bproof);
        let (m1b, nb, pb) = (
            self.disjunct_3(2, cpay),
            self.disjunct_3(0, hyp),
            self.disjunct_3(1, hyp),
        );
        let (m1br, nbr, pbr) = (self.lam(cm1, m1b), self.lam(d0, nb), self.lam(d1, pb));
        let split = self.law(CoreLaw::DivisorCaseSplit, &[divr_t])?;
        let inner = self.tagged_sum(c0, d1);
        let mid = self.tagged_sum(cm1, inner);
        let s0 = self.var(0);
        let (zb2, pb2) = (
            shift(&mut self.arena, zbr, 0, 2),
            shift(&mut self.arena, pbr, 0, 2),
        );
        let l3 = self.tagged_sum_elim(c0, d1, s0, zb2, pb2, goal);
        let m1_one = self.lam(inner, l3);
        let m1l = shift(&mut self.arena, m1br, 0, 1);
        let l2 = self.tagged_sum_elim(cm1, inner, s0, m1l, m1_one, goal);
        let top_one = self.lam(mid, l2);
        Ok(Some(
            self.tagged_sum_elim(d0, mid, split, nbr, top_one, goal),
        ))
    }
}
