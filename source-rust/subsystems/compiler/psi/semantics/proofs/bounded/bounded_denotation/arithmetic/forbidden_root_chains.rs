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
        operation: BinaryOp,
        fixed: TermHandle,
        fixed_left: bool,
        from: TermHandle,
        to: TermHandle,
        proof: TermHandle,
        source_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let bound_variable = self.var(1);
        let rewritten_term = if fixed_left {
            self.binary_terms(operation, fixed, bound_variable)?
        } else {
            self.binary_terms(operation, bound_variable, fixed)?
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
            let (binary_op, next, sibling) = match expr {
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: term_type,
                    left: left_term,
                    right: right_term,
                } if *term_type == integer_type => {
                    (BinaryOp::Add, left_term.as_ref(), right_term.as_ref())
                }
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: term_type,
                    left: left_term,
                    right: right_term,
                } if *term_type == integer_type => {
                    (BinaryOp::Sub, left_term.as_ref(), right_term.as_ref())
                }
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type: term_type,
                    left: left_term,
                    right: right_term,
                } if *term_type == integer_type => {
                    (BinaryOp::Mul, left_term.as_ref(), right_term.as_ref())
                }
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
            let expression_term = self.binary_terms(binary_op, next_term, sibling_term)?;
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
                    let Proposition::Equal(left_term, right_term) = prop else {
                        return Ok(None);
                    };
                    if left_term != sibling {
                        return Ok(None);
                    }
                    let Some(value) = signed_literal(right_term, integer_type) else {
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
                op: binary_op,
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

    fn lift_step_in_place(&mut self, step: &mut ChainStep, amt: u32) {
        let mut sh = |handle| shift(&mut self.arena, handle, 0, amt);
        step.definition = sh(step.definition);
        step.literal = step.literal.map(&mut sh);
        step.next = sh(step.next);
        step.sibling = sh(step.sibling);
        step.literal_term = sh(step.literal_term);
        step.expression = sh(step.expression);
        step.current = sh(step.current);
    }

    pub(super) fn solve_divisor(
        &mut self,
        ity: IntegerType,
        steps: &[ChainStep],
        target: TermHandle,
        hyp: TermHandle,
        mut current_value: i128,
        root: TermHandle,
    ) -> Result<Option<SolveOutcome>, BoundedDenotationError> {
        let (int, mut current_term, mut eq, mut vt) = (
            self.integer_constant()?,
            target,
            hyp,
            self.integer_numeral(current_value)?,
        );
        for step in steps {
            let fl = self.symmetry(int, current_term, step.expression, step.definition);
            let mut bd = self.transitivity(int, step.expression, current_term, vt, fl, eq);
            let mut expression = step.expression;
            if let Some(lit) = step.literal {
                let rw = self.binary_terms(step.op, step.next, step.literal_term)?;
                let cg = self.chain_congruence(
                    int,
                    step.op,
                    step.next,
                    true,
                    step.sibling,
                    step.literal_term,
                    lit,
                    step.expression,
                )?;
                let cg = self.symmetry(int, step.expression, rw, cg);
                bd = self.transitivity(int, rw, step.expression, vt, cg, bd);
                expression = rw;
            }
            match step.op {
                BinaryOp::Add | BinaryOp::Sub => {
                    let (iop, ilaw, nv) = if step.op == BinaryOp::Add {
                        let Some(next_value) = current_value.checked_sub(step.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Sub, CoreLaw::AddRightInv, next_value)
                    } else {
                        let Some(next_value) = current_value.checked_add(step.literal_value) else {
                            return Ok(None);
                        };
                        (BinaryOp::Add, CoreLaw::SubRightInv, next_value)
                    };
                    let (nt, result_term) = (
                        self.integer_numeral(nv)?,
                        self.binary_terms(iop, vt, step.literal_term)?,
                    );
                    let inv = self.law(ilaw, &[step.next, step.literal_term, vt, bd])?;
                    let Some(es) = self.numeral_binary_equation(
                        iop,
                        IntegerValue::Signed(current_value),
                        IntegerValue::Signed(step.literal_value),
                        IntegerValue::Signed(nv),
                        vt,
                        step.literal_term,
                        nt,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq = self.transitivity(int, step.next, result_term, nt, inv, es);
                    current_value = nv;
                    vt = nt;
                }
                BinaryOp::Mul => {
                    if step.literal_value == 0 {
                        return Ok(None);
                    }
                    let Some(quotient_value) = current_value.checked_div(step.literal_value) else {
                        return Ok(None);
                    };
                    let (qt, le_pv) = (
                        self.integer_numeral(quotient_value)?,
                        self.le_of_eq(expression, vt, bd)?,
                    );
                    let fl = self.symmetry(int, expression, vt, bd);
                    let le_vp = self.le_of_eq(vt, expression, fl)?;
                    let literal_is_positive = step.literal_value > 0;
                    let Some(literal_sign_evidence) = (if literal_is_positive {
                        self.integer_le_numeral(
                            IntegerValue::Signed(1),
                            IntegerValue::Signed(step.literal_value),
                        )?
                    } else {
                        self.integer_le_numeral(
                            IntegerValue::Signed(step.literal_value),
                            IntegerValue::Signed(-1),
                        )?
                    }) else {
                        return Ok(None);
                    };
                    let quotient_application = self.int_quot_terms(vt, step.literal_term)?;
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
                            step.literal_term,
                            vt,
                            step.next,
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
                            step.literal_term,
                            vt,
                            step.next,
                            literal_sign_evidence,
                            lower_bound_input,
                        ],
                    )?;
                    let quotient_bound_equality = self.law(
                        CoreLaw::LeAntisym,
                        &[step.next, quotient_application, upper, lower],
                    )?;
                    let Some(numeral_quotient_evidence) = self.numeral_quotient(
                        ity,
                        IntegerValue::Signed(current_value),
                        IntegerValue::Signed(step.literal_value),
                        IntegerValue::Signed(quotient_value),
                        vt,
                        step.literal_term,
                        qt,
                    )?
                    else {
                        return Ok(None);
                    };
                    eq = self.transitivity(
                        int,
                        step.next,
                        quotient_application,
                        qt,
                        quotient_bound_equality,
                        numeral_quotient_evidence,
                    );
                    if quotient_value.checked_mul(step.literal_value) != Some(current_value) {
                        let Some(pv) = quotient_value.checked_mul(step.literal_value) else {
                            return Ok(None);
                        };
                        let bv = self.var(1);
                        let pb = self.binary_terms(BinaryOp::Mul, bv, step.literal_term)?;
                        let body = self.id(int, pb, vt);
                        let rw = self.id_elim(int, step.next, qt, eq, bd, body);
                        let pt = self.integer_numeral(pv)?;
                        let Some(peq) = self.numeral_binary_equation(
                            BinaryOp::Mul,
                            IntegerValue::Signed(quotient_value),
                            IntegerValue::Signed(step.literal_value),
                            IntegerValue::Signed(pv),
                            qt,
                            step.literal_term,
                            pt,
                        )?
                        else {
                            return Ok(None);
                        };
                        let pa = self.binary_terms(BinaryOp::Mul, qt, step.literal_term)?;
                        let fl = self.symmetry(int, pa, vt, rw);
                        let to_p = self.transitivity(int, vt, pa, pt, fl, peq);
                        let fl2 = self.symmetry(int, vt, pt, to_p);
                        let (low_val, high_val, ls) = if pv < current_value {
                            (pv, current_value, true)
                        } else {
                            (current_value, pv, false)
                        };
                        let st = self.literal_order(
                            IntegerValue::Signed(low_val),
                            IntegerValue::Signed(high_val),
                        )?;
                        let diag = self.ord_subst(true, ls, pt, vt, vt, fl2, st)?;
                        return Ok(Some(SolveOutcome::Refuted(self.irreflexive(vt, diag)?)));
                    }
                    current_value = quotient_value;
                    vt = qt;
                }
            }
            current_term = step.next;
        }
        Ok(self
            .arena
            .structurally_equal(current_term, root)
            .then_some(SolveOutcome::Root {
                equality: eq,
                quotient: current_value,
                quotient_term: vt,
            }))
    }

    pub(super) fn eval_dividend(
        &mut self,
        steps: &[ChainStep],
        mut eq: TermHandle,
        root: TermHandle,
        mut current_value: i128,
        divd: TermHandle,
    ) -> Result<Option<(i128, TermHandle)>, BoundedDenotationError> {
        let (int, mut inner, mut vt) = (
            self.integer_constant()?,
            root,
            self.integer_numeral(current_value)?,
        );
        for step in steps {
            let source_term = self.binary_terms(step.op, inner, step.sibling)?;
            let cg = self.chain_congruence(
                int,
                step.op,
                step.sibling,
                false,
                inner,
                vt,
                eq,
                source_term,
            )?;
            let esib = self.binary_terms(step.op, vt, step.sibling)?;
            let mut bd = self.transitivity(
                int,
                step.current,
                step.expression,
                esib,
                step.definition,
                cg,
            );
            let mut expression = esib;
            if let Some(lit) = step.literal {
                let cg = self.chain_congruence(
                    int,
                    step.op,
                    vt,
                    true,
                    step.sibling,
                    step.literal_term,
                    lit,
                    esib,
                )?;
                let elit = self.binary_terms(step.op, vt, step.literal_term)?;
                bd = self.transitivity(int, step.current, esib, elit, bd, cg);
                expression = elit;
            }
            let Some(ev) = step.op.eval_i128(current_value, step.literal_value) else {
                return Ok(None);
            };
            let evt = self.integer_numeral(ev)?;
            let Some(es) = self.numeral_binary_equation(
                step.op,
                IntegerValue::Signed(current_value),
                IntegerValue::Signed(step.literal_value),
                IntegerValue::Signed(ev),
                vt,
                step.literal_term,
                evt,
            )?
            else {
                return Ok(None);
            };
            eq = self.transitivity(int, step.current, expression, evt, bd, es);
            inner = step.current;
            current_value = ev;
            vt = evt;
        }
        Ok(self
            .arena
            .structurally_equal(inner, divd)
            .then_some((current_value, eq)))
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
        let (low_val, high_val) = if below { (v, bv) } else { (bv, v) };
        let st = self.literal_order(
            IntegerValue::Signed(low_val),
            IntegerValue::Signed(high_val),
        )?;
        let contradiction = if below {
            self.ord_trans(false, true, bt, vt, bt, tr, st)?
        } else {
            self.ord_trans(true, false, bt, vt, bt, st, tr)?
        };
        self.irreflexive(bt, contradiction)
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
        integer_correlated_forbidden_root_witness: &IntegerCorrelatedForbiddenRootWitness,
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
        let expected_ax_len: usize = [
            &integer_correlated_forbidden_root_witness.dividend,
            &integer_correlated_forbidden_root_witness.divisor,
        ]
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
        let (int, root_t, divd_t, divr_t, (low_val, high_val)) = (
            self.integer_constant()?,
            self.fixed_scalar_term(chk.root())?,
            self.fixed_scalar_term(chk.dividend())?,
            self.fixed_scalar_term(chk.divisor())?,
            chk.interval(),
        );
        let mut cursor = 0;
        let (Some(mut d_steps), Some(mut r_steps)) = (
            self.chain_steps(
                &integer_correlated_forbidden_root_witness.dividend,
                ity,
                ax_ev,
                &mut cursor,
            )?,
            self.chain_steps(
                &integer_correlated_forbidden_root_witness.divisor,
                ity,
                ax_ev,
                &mut cursor,
            )?,
        ) else {
            return Ok(None);
        };
        let ok = |step: &Self, xs: &[ChainStep], target_term: TermHandle| {
            !xs.is_empty()
                && step.arena.structurally_equal(xs[0].next, root_t)
                && xs
                    .windows(2)
                    .all(|pair| step.arena.structurally_equal(pair[0].current, pair[1].next))
                && step
                    .arena
                    .structurally_equal(xs.last().expect("nonempty").current, target_term)
        };
        if cursor != ax_ev.len() || !ok(self, &d_steps, divd_t) || !ok(self, &r_steps, divr_t) {
            return Ok(None);
        }
        let mut bside = |pair: &Proposition,
                         bound_value: i128,
                         rr: bool|
         -> Result<Option<TermHandle>, BoundedDenotationError> {
            let denoted = self.denote(pair)?;
            let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(denoted)
            else {
                return Ok(None);
            };
            let bt = self.integer_numeral(bound_value)?;
            let (ep, operand_term) = if rr { (left, right) } else { (right, left) };
            Ok((self.arena.structurally_equal(ep, bt)
                && self.arena.structurally_equal(operand_term, root_t))
            .then_some(bt))
        };
        let (Some(lo_t), Some(hi_t)) = (
            bside(&lo_b.0, low_val, true)?,
            bside(&hi_b.0, high_val, false)?,
        ) else {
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
        for step in &mut r_steps {
            self.lift_step_in_place(step, 1);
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
            SolveOutcome::Refuted(empty_proof) => self.empty_elim(goal, empty_proof),
            SolveOutcome::Root {
                equality,
                quotient: quotient_val,
                quotient_term: qt,
            } => {
                if quotient_val >= low_val && quotient_val <= high_val {
                    return Ok(None);
                }
                let below = quotient_val < low_val;
                let (bv, bt, be) = if below {
                    (low_val, lo_t, lo_ev)
                } else {
                    (high_val, hi_t, hi_ev)
                };
                let empty_proof = self.endpoint_contradiction(
                    below,
                    root_t,
                    quotient_val,
                    qt,
                    bv,
                    bt,
                    be,
                    equality,
                )?;
                self.empty_elim(goal, empty_proof)
            }
        };
        let zbr = self.lam(c0, zbody);
        let Some(m1_out) = self.solve_divisor(ity, &r_steps, divr_t, hyp, -1, root_t)? else {
            return Ok(None);
        };
        let bproof = match m1_out {
            SolveOutcome::Refuted(empty_proof) => self.empty_elim(cb, empty_proof),
            SolveOutcome::Root {
                equality,
                quotient: quotient_val,
                quotient_term: qt,
            } => {
                if quotient_val < low_val || quotient_val > high_val {
                    let below = quotient_val < low_val;
                    let (bv, bt, be) = if below {
                        (low_val, lo_t, lo_ev)
                    } else {
                        (high_val, hi_t, hi_ev)
                    };
                    let empty_proof = self.endpoint_contradiction(
                        below,
                        root_t,
                        quotient_val,
                        qt,
                        bv,
                        bt,
                        be,
                        equality,
                    )?;
                    self.empty_elim(cb, empty_proof)
                } else {
                    for step in &mut d_steps {
                        self.lift_step_in_place(step, 1);
                    }
                    let Some((ev, eeq)) =
                        self.eval_dividend(&d_steps, equality, root_t, quotient_val, divd_t)?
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
                        let (ep, memory) = self.carrier_bound(chk.dividend(), below, &ity)?;
                        let ept = self.fixed_scalar_term(&ep)?;
                        let empty_proof = self.endpoint_contradiction(
                            below,
                            divd_t,
                            ev,
                            evt,
                            if below { min } else { max },
                            ept,
                            memory,
                            eeq,
                        )?;
                        self.empty_elim(cb, empty_proof)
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
