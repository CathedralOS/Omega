use super::booleans::AtomRewrite;
use super::*;

// ============================================================================
// Equality transport, iterative coercion, closed inhabitants & refutations
// ============================================================================

#[derive(Clone, Copy)]
pub(super) struct Equation {
    pub(super) carrier: TermHandle,
    pub(super) from: TermHandle,
    pub(super) to: TermHandle,
    pub(super) evidence: TermHandle,
}
pub(super) struct Replacement {
    pub(super) equation: Equation,
    pub(super) context: TermHandle,
}

impl Denotation {
    pub(super) fn symmetry_evidence(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Option<TermHandle> {
        if self.arena.structurally_equal(prem, goal) {
            return Some(ev);
        }
        let ((c, l, r), (gc, gl, gr)) = (self.identity_parts(prem)?, self.identity_parts(goal)?);
        (self.arena.structurally_equal(c, gc)
            && self.arena.structurally_equal(gl, r)
            && self.arena.structurally_equal(gr, l))
        .then(|| self.symmetry(c, l, r, ev))
    }

    fn equality_starting_at(&mut self, equality: Equation, start: TermHandle) -> Option<Equation> {
        if self.arena.structurally_equal(start, equality.from) {
            return Some(equality);
        }
        self.arena
            .structurally_equal(start, equality.to)
            .then(|| Equation {
                from: equality.to,
                to: equality.from,
                evidence: self.symmetry(
                    equality.carrier,
                    equality.from,
                    equality.to,
                    equality.evidence,
                ),
                ..equality
            })
    }

    pub(super) fn transitivity_evidence(
        &mut self,
        first_type: TermHandle,
        first_proof: TermHandle,
        second_type: TermHandle,
        second_proof: TermHandle,
        goal: TermHandle,
    ) -> Option<TermHandle> {
        let equation = |ty, evidence| {
            self.identity_parts(ty).map(|(carrier, from, to)| Equation {
                carrier,
                from,
                to,
                evidence,
            })
        };
        let first = equation(first_type, first_proof)?;
        let second = equation(second_type, second_proof)?;
        let (carrier, start, end) = self.identity_parts(goal)?;
        if !self.arena.structurally_equal(carrier, first.carrier)
            || !self.arena.structurally_equal(carrier, second.carrier)
        {
            return None;
        }

        // Canonicalized equalities can share both endpoints. Start at the goal
        // so either value can be the middle of an equality followed by its reverse.
        for (first, second) in [(first, second), (second, first)] {
            if let Some(first) = self.equality_starting_at(first, start)
                && let Some(second) = self.equality_starting_at(second, first.to)
                && self.arena.structurally_equal(second.to, end)
            {
                return Some(self.transitivity(
                    carrier,
                    start,
                    first.to,
                    end,
                    first.evidence,
                    second.evidence,
                ));
            }
        }
        None
    }

    pub(super) fn weakening_evidence(
        &mut self,
        pt: TermHandle,
        ev: TermHandle,
        gt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(gt) else {
            return Ok(None);
        };
        match self.integer_relation(pt) {
            Some(IntegerRelation::LessThan { left: a, right: b })
                if self.arena.structurally_equal(a, left)
                    && self.arena.structurally_equal(b, right) =>
            {
                self.le_of_lt(a, b, ev).map(Some)
            }
            Some(IntegerRelation::Equality { left: a, right: b }) => {
                let Some(eq) = self.directed_equality(a, b, left, right, ev) else {
                    return Ok(None);
                };
                self.le_of_eq(left, right, eq).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn order_transitivity_evidence(
        &mut self,
        ft: TermHandle,
        f: TermHandle,
        st: TermHandle,
        s: TermHandle,
        gt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let unpack = |r| match r {
            IntegerRelation::LessThan { left, right } => Some((true, left, right)),
            IntegerRelation::LessOrEqual { left, right } => Some((false, left, right)),
            IntegerRelation::Equality { .. } => None,
        };
        let (Some((s1, a, b)), Some((s2, mid, c)), Some((sg, gl, gr))) = (
            self.integer_relation(ft).and_then(unpack),
            self.integer_relation(st).and_then(unpack),
            self.integer_relation(gt).and_then(unpack),
        ) else {
            return Ok(None);
        };
        if sg != (s1 || s2)
            || !self.arena.structurally_equal(b, mid)
            || !self.arena.structurally_equal(a, gl)
            || !self.arena.structurally_equal(c, gr)
        {
            return Ok(None);
        }
        self.ord_trans(s1, s2, a, b, c, f, s).map(Some)
    }

    pub(super) fn order_substitution_evidence(
        &mut self,
        rt: TermHandle,
        rev: TermHandle,
        et: TermHandle,
        eev: TermHandle,
        ep: usize,
        gt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (strict, rl, rr) = match self.integer_relation(rt) {
            Some(IntegerRelation::LessThan { left, right }) => (true, left, right),
            Some(IntegerRelation::LessOrEqual { left, right }) => (false, left, right),
            _ => return Ok(None),
        };
        let (gl, gr) = match self.integer_relation(gt) {
            Some(IntegerRelation::LessThan { left, right }) if strict => (left, right),
            Some(IntegerRelation::LessOrEqual { left, right }) if !strict => (left, right),
            _ => return Ok(None),
        };
        let Some(IntegerRelation::Equality { left: s, right: t }) = self.integer_relation(et)
        else {
            return Ok(None);
        };
        let (left_side, old, new, other) = match ep {
            0 if self.arena.structurally_equal(rr, gr) => (true, rl, gl, rr),
            1 if self.arena.structurally_equal(rl, gl) => (false, rr, gr, rl),
            _ => return Ok(None),
        };
        let eq = if let Some(eq) = self.directed_equality(s, t, old, new, eev) {
            eq
        } else {
            let (Some((op, a, b)), Some((next_op, c, d))) =
                (self.source_binary(old)?, self.source_binary(new)?)
            else {
                return Ok(None);
            };
            if op != next_op || op != self.binary_op_position(BinaryOp::Mul)? {
                return Ok(None);
            }
            let int = self.integer_constant()?;
            let head = self.constant(op);
            let (left, right) = if self.arena.structurally_equal(a, c) {
                let Some(right) = self.directed_equality(s, t, b, d, eev) else {
                    return Ok(None);
                };
                (self.refl(int, a), right)
            } else if self.arena.structurally_equal(b, d) {
                let Some(left) = self.directed_equality(s, t, a, c, eev) else {
                    return Ok(None);
                };
                (left, self.refl(int, b))
            } else {
                return Ok(None);
            };
            self.source_binary_congruence(int, head, old, a, b, c, left, d, right)?
                .1
        };
        self.ord_subst(strict, left_side, old, new, other, eq, rev)
            .map(Some)
    }

    pub(super) fn exact_scalar_correspondence(
        &mut self,
        scalar: &ScalarTerm,
        math: &IntegerMathTerm,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let (st, mt) = (self.fixed_scalar_term(scalar)?, self.math_term(math)?);
        if self.arena.structurally_equal(st, mt) {
            return Ok(Some(self.refl(int, st)));
        }
        match (scalar, math) {
            (
                ScalarTerm::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                },
                _,
            ) => {
                let op = IntegerOperation::Unary(UnaryOp::Widen(*target_type), *source_type);
                let s_op = self.fixed_scalar_term(operand)?;
                let cast_eq = self.law(CoreLaw::CastId(op), &[s_op])?;
                let Some(inner_eq) = self.exact_scalar_correspondence(operand, math)? else {
                    return Ok(None);
                };
                Ok(Some(
                    self.transitivity(int, st, s_op, mt, cast_eq, inner_eq),
                ))
            }
            (
                ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                },
                _,
            ) => {
                let op = IntegerOperation::Unary(UnaryOp::ExactCast(*target_type), *source_type);
                let s_op = self.fixed_scalar_term(operand)?;
                let cast_eq = self.law(CoreLaw::CastId(op), &[s_op])?;
                let Some(inner_eq) = self.exact_scalar_correspondence(operand, math)? else {
                    return Ok(None);
                };
                Ok(Some(
                    self.transitivity(int, st, s_op, mt, cast_eq, inner_eq),
                ))
            }
            (ScalarTerm::ExactIntegerAdd { left, right, .. }, IntegerMathTerm::Add(ml, mr))
            | (
                ScalarTerm::ExactIntegerSubtract { left, right, .. },
                IntegerMathTerm::Subtract(ml, mr),
            )
            | (
                ScalarTerm::ExactIntegerMultiply { left, right, .. },
                IntegerMathTerm::Multiply(ml, mr),
            ) => {
                let bin_op = match scalar {
                    ScalarTerm::ExactIntegerAdd { .. } => BinaryOp::Add,
                    ScalarTerm::ExactIntegerSubtract { .. } => BinaryOp::Sub,
                    _ => BinaryOp::Mul,
                };
                let (s_l, s_r, m_l, m_r) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                    self.math_term(ml)?,
                    self.math_term(mr)?,
                );
                let (Some(eq_l), Some(eq_r)) = (
                    self.exact_scalar_correspondence(left, ml)?,
                    self.exact_scalar_correspondence(right, mr)?,
                ) else {
                    return Ok(None);
                };
                let head_pos = self.binary_op_position(bin_op)?;
                let head = self.constant(head_pos);
                let (mid, cong) =
                    self.source_binary_congruence(int, head, st, s_l, s_r, m_l, eq_l, m_r, eq_r)?;
                if self.arena.structurally_equal(mid, mt)
                    || eval_closed_math(math)?.is_some_and(|v| {
                        closed_predicates::PredicateBudget::admits_literal_bits(v.bit_length())
                    })
                {
                    return Ok(Some(cong));
                }
                Ok(None)
            }
            (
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
                },
                IntegerMathTerm::Quotient(ml, mr),
            ) if matches!(scalar, ScalarTerm::ExactIntegerDivide { .. })
                || scalar_type.sign() == IntegerSign::Unsigned =>
            {
                let (s_l, s_r, m_l, m_r) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                    self.math_term(ml)?,
                    self.math_term(mr)?,
                );
                let (Some(eq_l), Some(eq_r)) = (
                    self.exact_scalar_correspondence(left, ml)?,
                    self.exact_scalar_correspondence(right, mr)?,
                ) else {
                    return Ok(None);
                };
                let (_, ops) = self.integer_div_ops()?;
                let head = self.constant(ops.int_quot);
                let (mid, cong) =
                    self.source_binary_congruence(int, head, st, s_l, s_r, m_l, eq_l, m_r, eq_r)?;
                if self.arena.structurally_equal(mid, mt) {
                    return Ok(Some(cong));
                }
                Ok(None)
            }
            (
                ScalarTerm::ExactIntegerRemainder { left, right, .. }
                | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                | ScalarTerm::SaturatingIntegerRemainder { left, right, .. },
                IntegerMathTerm::Remainder(ml, mr),
            ) => {
                let (s_l, s_r, m_l, m_r) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                    self.math_term(ml)?,
                    self.math_term(mr)?,
                );
                let (Some(eq_l), Some(eq_r)) = (
                    self.exact_scalar_correspondence(left, ml)?,
                    self.exact_scalar_correspondence(right, mr)?,
                ) else {
                    return Ok(None);
                };
                let (_, ops) = self.integer_div_ops()?;
                let head = self.constant(ops.int_rem);
                let (mid, cong) =
                    self.source_binary_congruence(int, head, st, s_l, s_r, m_l, eq_l, m_r, eq_r)?;
                if self.arena.structurally_equal(mid, mt) {
                    return Ok(Some(cong));
                }
                Ok(None)
            }
            (
                ScalarTerm::WrappingIntegerDivide { left, right, .. }
                | ScalarTerm::SaturatingIntegerDivide { left, right, .. },
                IntegerMathTerm::Quotient(ml, mr),
            ) => {
                let Some((op, _, _)) = IntegerOperation::from_scalar_term(scalar) else {
                    return Ok(None);
                };
                let (s_l, s_r, m_l, m_r) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                    self.math_term(ml)?,
                    self.math_term(mr)?,
                );
                let (Some(eq_l), Some(eq_r)) = (
                    self.exact_scalar_correspondence(left, ml)?,
                    self.exact_scalar_correspondence(right, mr)?,
                ) else {
                    return Ok(None);
                };
                let op_pos = self.integer_operation(op)?;
                let op_head = self.constant(op_pos);
                let (op_m, cong) = self
                    .source_binary_congruence(int, op_head, st, s_l, s_r, m_l, eq_l, m_r, eq_r)?;
                let law_eq = self.law(CoreLaw::ExactOperationId(op), &[m_l, m_r])?;
                let math_app = if matches!(math, IntegerMathTerm::Quotient(..)) {
                    self.int_quot_terms(m_l, m_r)?
                } else {
                    self.int_rem_terms(m_l, m_r)?
                };
                if self.arena.structurally_equal(math_app, mt) {
                    return Ok(Some(self.transitivity(int, st, op_m, mt, cong, law_eq)));
                }
                Ok(None)
            }
            (
                ScalarTerm::ExactIntegerShiftLeft { value, count, .. },
                IntegerMathTerm::ShiftLeft {
                    value: mv,
                    count: mc,
                },
            ) => {
                let (s_v, s_c, m_v, m_c) = (
                    self.fixed_scalar_term(value)?,
                    self.fixed_scalar_term(count)?,
                    self.math_term(mv)?,
                    self.math_term(mc)?,
                );
                let (Some(eq_v), Some(eq_c)) = (
                    self.exact_scalar_correspondence(value, mv)?,
                    self.exact_scalar_correspondence(count, mc)?,
                ) else {
                    return Ok(None);
                };
                let (core, _, _, pow2) = self.ensure_integer_pow2_laws()?;
                let pow2_head = self.constant(pow2.int_pow2);
                let mul_head = self.constant(core.int_mul);
                let pow_s = self.pow2_term(s_c)?;
                let pow = self.pow2_term(m_c)?;
                let eq_pow = if self.arena.structurally_equal(s_c, m_c) {
                    self.refl(int, pow_s)
                } else {
                    let shifted_l = shift(&mut self.arena, pow_s, 0, 2);
                    let v1 = self.var(1);
                    let rhs = self.app(pow2_head, v1);
                    let body = self.id(int, shifted_l, rhs);
                    let base = self.refl(int, pow_s);
                    self.id_elim(int, s_c, m_c, eq_c, base, body)
                };
                let (mul_pow, eq) = self.source_binary_congruence(
                    int, mul_head, st, s_v, pow_s, m_v, eq_v, pow, eq_pow,
                )?;
                if self.arena.structurally_equal(mul_pow, mt) {
                    return Ok(Some(eq));
                }
                if self.arena.structurally_equal(pow, mt)
                    && eval_closed_math(mv)? == Some(BigInt::from_u64(1))
                {
                    let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
                    let one_left_head = self.constant(mul_laws.int_mul_one_left);
                    let one_left = self.app(one_left_head, pow);
                    return Ok(Some(self.transitivity(int, st, mul_pow, pow, eq, one_left)));
                }
                if let Some(cv) = eval_closed_math(math)?
                    && closed_predicates::PredicateBudget::admits_literal_bits(cv.bit_length())
                {
                    if let (Some((av, av_t, eq_v_norm)), Some((kv, exp_t, eq_c_norm))) = (
                        self.source_integer_value(m_v, 0)?,
                        self.source_integer_value(m_c, 0)?,
                    ) && !kv.is_negative()
                        && let Some(exp) = kv.to_u64()
                        && exp <= 128
                        && closed_predicates::PredicateBudget::admits_literal_bits(exp as usize + 1)
                    {
                        let (_, _, pow2_eq_exp) = self.pow2_binary_literal_eq(exp)?;
                        let p2_val = BigInt::from_u64(1).shl_bits(exp as usize);
                        let p2_t = self.math_literal(p2_val.clone())?;
                        let pow2_eq = if self.arena.structurally_equal(m_c, exp_t) {
                            pow2_eq_exp
                        } else {
                            let (_, _, _, pow2_laws) = self.ensure_integer_pow2_laws()?;
                            let pow2_head = self.constant(pow2_laws.int_pow2);
                            let pow2_exp = self.app(pow2_head, exp_t);
                            let eq_mc = self.source_congruence(pow2_head, m_c, exp_t, eq_c_norm)?;
                            self.transitivity(int, pow, pow2_exp, p2_t, eq_mc, pow2_eq_exp)
                        };
                        let mul_pos = self.binary_op_position(BinaryOp::Mul)?;
                        let mul_head = self.constant(mul_pos);
                        let (mul_p2, eq_p2) = self.source_binary_congruence(
                            int, mul_head, mul_pow, m_v, pow, av_t, eq_v_norm, p2_t, pow2_eq,
                        )?;
                        let eq_to_p2 = self.transitivity(int, st, mul_pow, mul_p2, eq, eq_p2);
                        if self.arena.structurally_equal(p2_t, mt) && av == BigInt::from_u64(1) {
                            let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
                            let one_left_head = self.constant(mul_laws.int_mul_one_left);
                            let one_left = self.app(one_left_head, p2_t);
                            return Ok(Some(
                                self.transitivity(int, st, mul_p2, mt, eq_to_p2, one_left),
                            ));
                        }
                        if let Some(eq_mul) = self.numeral_binary_equation_big(
                            BinaryOp::Mul,
                            av,
                            p2_val,
                            cv,
                            av_t,
                            p2_t,
                            mt,
                        )? {
                            return Ok(Some(
                                self.transitivity(int, st, mul_p2, mt, eq_to_p2, eq_mul),
                            ));
                        }
                    }
                    return Ok(Some(eq));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn exact_order_correspondence(
        &mut self,
        lifted: &Proposition,
        evidence: TermHandle,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (strict, ml, mr) = match lifted {
            Proposition::IntegerMathLessThan(l, r) => (true, l, r),
            Proposition::IntegerMathLessOrEqual(l, r) => (false, l, r),
            _ => return Ok(None),
        };
        let (sl, sr) = match goal {
            Proposition::LessThan(l, r) if strict => (l, r),
            Proposition::LessOrEqual(l, r) if !strict => (l, r),
            _ => return Ok(None),
        };
        let int = self.integer_constant()?;
        let (ml_t, mr_t, sl_t, sr_t) = (
            self.math_term(ml)?,
            self.math_term(mr)?,
            self.fixed_scalar_term(sl)?,
            self.fixed_scalar_term(sr)?,
        );
        let mut cur = evidence;
        if !self.arena.structurally_equal(ml_t, sl_t) {
            let Some(eq_l) = self.exact_scalar_correspondence(sl, ml)? else {
                return Ok(None);
            };
            let eq_l_rev = self.symmetry(int, sl_t, ml_t, eq_l);
            cur = self.ord_subst(strict, true, ml_t, sl_t, mr_t, eq_l_rev, cur)?;
        }
        if !self.arena.structurally_equal(mr_t, sr_t) {
            let Some(eq_r) = self.exact_scalar_correspondence(sr, mr)? else {
                return Ok(None);
            };
            let eq_r_rev = self.symmetry(int, sr_t, mr_t, eq_r);
            cur = self.ord_subst(strict, false, mr_t, sr_t, sl_t, eq_r_rev, cur)?;
        }
        Ok(Some(cur))
    }

    pub(super) fn tagged_sum_parts(
        &self,
        term: TermHandle,
    ) -> Option<(TermHandle, TermHandle, TermHandle)> {
        let Term::Sigma { domain, codomain } = self.arena.get(term) else {
            return None;
        };
        if !self.arena.structurally_equal(domain, self.two) {
            return None;
        }
        let Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        } = self.arena.get(codomain)
        else {
            return None;
        };
        if !matches!(self.arena.get(scrutinee), Term::Variable(0))
            || [motive, zero_branch, one_branch]
                .into_iter()
                .any(|p| self.occurs_free(p, 0))
        {
            return None;
        }
        Some((motive, zero_branch, one_branch))
    }

    pub(super) fn closed_inhabitant(
        &mut self,
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        enum P {
            First(TermHandle),
            Second(TermHandle),
            Zero(TermHandle),
            One,
            Body(TermHandle),
        }
        let (mut pending, mut cur) = (Vec::new(), goal);
        'descend: loop {
            let mut val = if let Some((ty, l, r)) = self.identity_parts(cur) {
                self.arena
                    .structurally_equal(l, r)
                    .then(|| self.refl(ty, l))
            } else if let Some(rel) = self.integer_relation(cur) {
                let (strict, l, r) = match rel {
                    IntegerRelation::LessThan { left, right } => (true, left, right),
                    IntegerRelation::LessOrEqual { left, right } => (false, left, right),
                    IntegerRelation::Equality { .. } => {
                        (false, TermHandle::invalid(), TermHandle::invalid())
                    }
                };
                if !l.is_valid() {
                    None
                } else if let (Some(lv), Some(rv)) =
                    (self.closed_math_value(l), self.closed_math_value(r))
                {
                    if !strict && lv == rv {
                        Some(self.le_refl(l)?)
                    } else if lv < rv
                        && let (Some(li), Some(ri)) = (integer_value_of(&lv), integer_value_of(&rv))
                    {
                        let s = self.literal_order(li, ri)?;
                        Some(if strict { s } else { self.le_of_lt(l, r, s)? })
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                match self.arena.get(cur) {
                    Term::Sigma { domain, codomain } if !self.occurs_free(codomain, 0) => {
                        pending.push(P::First(codomain));
                        cur = domain;
                        continue 'descend;
                    }
                    Term::Sigma { domain, codomain }
                        if self.arena.structurally_equal(domain, self.two) =>
                    {
                        if let Term::CaseTwo {
                            zero_branch: z,
                            one_branch: o,
                            scrutinee: s,
                            ..
                        } = self.arena.get(codomain)
                            && matches!(self.arena.get(s), Term::Variable(0))
                        {
                            if !self.occurs_free(z, 0) {
                                pending.push(P::Zero(o));
                                cur = z;
                                continue 'descend;
                            }
                            if !self.occurs_free(o, 0) {
                                pending.push(P::One);
                                cur = o;
                                continue 'descend;
                            }
                        }
                        None
                    }
                    Term::Pi { domain, codomain } if !self.occurs_free(codomain, 0) => {
                        let shifted_domain = shift(&mut self.arena, domain, 0, 1);
                        let bound = self.var(0);
                        if self.arena.structurally_equal(shifted_domain, codomain) {
                            Some(self.lam(domain, bound))
                        } else if let Some(refuted) =
                            self.closed_relation_refutation(shifted_domain, bound, codomain)?
                        {
                            Some(self.lam(domain, refuted))
                        } else {
                            pending.push(P::Body(domain));
                            cur = codomain;
                            continue 'descend;
                        }
                    }
                    _ => None,
                }
            };
            loop {
                match pending.pop() {
                    Some(P::First(s)) => {
                        if let Some(f) = val {
                            pending.push(P::Second(f));
                            cur = s;
                            continue 'descend;
                        }
                    }
                    Some(P::Second(f)) => val = val.map(|s| self.pair(f, s)),
                    Some(P::Zero(o)) => {
                        if let Some(p) = val {
                            val = Some(self.pair(self.two_zero, p));
                        } else if !self.occurs_free(o, 0) {
                            pending.push(P::One);
                            cur = o;
                            continue 'descend;
                        }
                    }
                    Some(P::One) => val = val.map(|p| self.pair(self.two_one, p)),
                    Some(P::Body(d)) => val = val.map(|b| self.lam(d, b)),
                    None => return Ok(val),
                }
            }
        }
    }

    pub(super) fn order_contradiction(
        &mut self,
        strict: bool,
        l: TermHandle,
        r: TermHandle,
        lv: IntegerValue,
        rv: IntegerValue,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if strict && lv == rv {
            return self.irreflexive(l, ev);
        }
        let back = self.literal_order(rv, lv)?;
        let looped = self.ord_trans(strict, true, l, r, l, ev, back)?;
        self.irreflexive(l, looped)
    }

    pub(super) fn closed_relation_refutation(
        &mut self,
        prem: TermHandle,
        ev: TermHandle,
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if matches!(self.arena.get(prem), Term::Empty) {
            return Ok(Some(self.empty_elim(goal, ev)));
        }
        if let Term::Pi { domain, codomain } = self.arena.get(prem)
            && matches!(self.arena.get(codomain), Term::Empty)
            && let Some(inh) = self.closed_inhabitant(domain)?
        {
            let absurd = self.app(ev, inh);
            return Ok(Some(self.empty_elim(goal, absurd)));
        }
        if let Some((ty, l, r)) = self.identity_parts(prem) {
            if self.arena.structurally_equal(ty, self.two) {
                let left_lit = if self.arena.structurally_equal(l, self.two_one) {
                    true
                } else if self.arena.structurally_equal(l, self.two_zero) {
                    false
                } else {
                    return Ok(None);
                };
                if !self.arena.structurally_equal(
                    r,
                    if left_lit {
                        self.two_zero
                    } else {
                        self.two_one
                    },
                ) {
                    return Ok(None);
                }
                return Ok(Some(
                    self.two_identity_discriminant(l, r, goal, left_lit, ev),
                ));
            }
            let (Some(lv), Some(rv)) = (self.closed_math_value(l), self.closed_math_value(r))
            else {
                return Ok(None);
            };
            if lv == rv {
                return Ok(None);
            }
            let (lo, hi, lov, hiv, eq) = if lv < rv {
                (l, r, lv, rv, ev)
            } else {
                (r, l, rv, lv, self.symmetry(ty, l, r, ev))
            };
            let (Some(lov), Some(hiv)) = (integer_value_of(&lov), integer_value_of(&hiv)) else {
                return Ok(None);
            };
            let strict = self.literal_order(lov, hiv)?;
            let looped = self.ord_subst(true, true, lo, hi, hi, eq, strict)?;
            let absurd = self.irreflexive(hi, looped)?;
            return Ok(Some(self.empty_elim(goal, absurd)));
        }
        let (strict, l, r) = match self.integer_relation(prem) {
            Some(IntegerRelation::LessThan { left, right }) => (true, left, right),
            Some(IntegerRelation::LessOrEqual { left, right }) => (false, left, right),
            _ => return Ok(None),
        };
        if strict && self.arena.structurally_equal(l, r) {
            let absurd = self.irreflexive(l, ev)?;
            return Ok(Some(self.empty_elim(goal, absurd)));
        }
        let (Some(lv), Some(rv)) = (self.closed_math_value(l), self.closed_math_value(r)) else {
            return Ok(None);
        };
        if (strict && lv < rv) || (!strict && lv <= rv) {
            return Ok(None);
        }
        let absurd = if strict && lv == rv {
            self.irreflexive(l, ev)?
        } else {
            let (Some(lv), Some(rv)) = (integer_value_of(&lv), integer_value_of(&rv)) else {
                return Ok(None);
            };
            self.order_contradiction(strict, l, r, lv, rv, ev)?
        };
        Ok(Some(self.empty_elim(goal, absurd)))
    }

    pub(super) fn oriented_evidence(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if self.arena.structurally_equal(prem, goal) {
            return Ok(Some(ev));
        }
        let mut rem = MAX_ELABORATION_NODES;
        self.oriented_coercion(prem, goal, ev, &mut rem)
    }

    pub(super) fn oriented_coercion(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        #[derive(Clone, Copy)]
        struct R {
            p: TermHandle,
            g: TermHandle,
            e: TermHandle,
        }
        #[derive(Clone, Copy)]
        struct C {
            m: TermHandle,
            z: TermHandle,
            o: TermHandle,
            gz: TermHandle,
            go: TermHandle,
            e: TermHandle,
        }
        enum W {
            Coerce(R),
            Shape(R),
            Refute(R),
            Shuffle(R),
            ShuffleRest(R),
            ShuffleGoal(R),
            Cases(C),
        }
        enum P {
            MemoFail((u32, u32)),
            Fallback(R),
            Refutation(R),
            RefuteFirst(R, TermHandle),
            FnArg(TermHandle, TermHandle, TermHandle, TermHandle),
            FnBody(TermHandle),
            ProdFirst(R, TermHandle, TermHandle, TermHandle, TermHandle),
            PairSecond(TermHandle),
            CaseZero(C),
            CaseOne(C, TermHandle),
            ShuffleFirst(R, TermHandle),
            ShuffleSecond(R),
            GoalFirst(R, TermHandle),
            TagZero(R, TermHandle),
            TagOne,
        }
        let r = |p, g, e| R { p, g, e };
        let mut failed_pairs: BTreeSet<(u32, u32)> = BTreeSet::new();
        let (mut pending, mut work) = (Vec::new(), W::Coerce(r(prem, goal, ev)));
        'drive: loop {
            let mut val = match work {
                W::Coerce(x) => {
                    let key = (x.p.arena_index(), x.g.arena_index());
                    if failed_pairs.contains(&key) {
                        None
                    } else if let Some(n) = rem.checked_sub(1) {
                        *rem = n;
                        pending.push(P::MemoFail(key));
                        pending.push(P::Fallback(x));
                        if self.arena.structurally_equal(x.p, x.g) {
                            Some(x.e)
                        } else if let Some(inh) = self.closed_inhabitant(x.g)? {
                            Some(inh)
                        } else {
                            pending.push(P::Refutation(x));
                            work = W::Refute(x);
                            continue 'drive;
                        }
                    } else {
                        None
                    }
                }
                W::Refute(x) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(x.p)
                        && !self.occurs_free(codomain, 0)
                    {
                        let f = self.fst(x.e);
                        pending.push(P::RefuteFirst(x, codomain));
                        work = W::Refute(r(domain, x.g, f));
                        continue 'drive;
                    }
                    self.closed_relation_refutation(x.p, x.e, x.g)?
                }
                W::Shape(x) => match (self.arena.get(x.p), self.arena.get(x.g)) {
                    (
                        Term::Id { ty, left, right },
                        Term::Id {
                            ty: gty,
                            left: gl,
                            right: gr,
                        },
                    ) => {
                        if self.arena.structurally_equal(ty, gty)
                            && self.arena.structurally_equal(gl, right)
                            && self.arena.structurally_equal(gr, left)
                        {
                            Some(self.symmetry(ty, left, right, x.e))
                        } else if let Some(ev) = self.boolean_goal_transport(x.p, x.g, x.e, true)? {
                            Some(ev)
                        } else if self.arena.structurally_equal(ty, self.two) {
                            self.integer_comparison_from_two(x.p, x.g, x.e)?
                        } else if self.arena.structurally_equal(gty, self.two) {
                            self.integer_comparison_to_two(x.p, x.g, x.e)?
                        } else {
                            None
                        }
                    }
                    (Term::Id { ty, .. }, _) if self.arena.structurally_equal(ty, self.two) => {
                        if let Some(ev) = self.boolean_goal_transport(x.p, x.g, x.e, false)? {
                            Some(ev)
                        } else {
                            self.integer_comparison_from_two(x.p, x.g, x.e)?
                        }
                    }
                    (
                        Term::Pi { domain, codomain },
                        Term::Pi {
                            domain: gd,
                            codomain: gc,
                        },
                    ) if !self.occurs_free(codomain, 0) && !self.occurs_free(gc, 0) => {
                        let h = self.var(0);
                        pending.push(P::FnArg(x.e, codomain, gd, gc));
                        work = W::Coerce(r(gd, domain, h));
                        continue 'drive;
                    }
                    (
                        Term::Sigma { domain, codomain },
                        Term::Sigma {
                            domain: gd,
                            codomain: gc,
                        },
                    ) => {
                        let f = self.fst(x.e);
                        pending.push(P::ProdFirst(x, domain, codomain, gd, gc));
                        work = W::Coerce(r(domain, gd, f));
                        continue 'drive;
                    }
                    (Term::Pi { .. }, Term::Id { ty, .. })
                        if self.arena.structurally_equal(ty, self.two) =>
                    {
                        self.boolean_negation_to_complement(x.p, x.g, x.e)
                    }
                    (_, Term::Id { ty, .. }) if self.arena.structurally_equal(ty, self.two) => {
                        self.integer_comparison_to_two(x.p, x.g, x.e)?
                    }
                    _ => None,
                },
                W::Shuffle(x) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(x.p)
                        && !self.occurs_free(codomain, 0)
                    {
                        let proj = self.fst(x.e);
                        pending.push(P::ShuffleFirst(x, codomain));
                        work = W::Coerce(r(domain, x.g, proj));
                    } else {
                        work = W::ShuffleRest(x);
                    }
                    continue 'drive;
                }
                W::ShuffleRest(x) => {
                    if let Some((m, z, o)) = self.tagged_sum_parts(x.p) {
                        let (tag, sg, g) = (
                            self.var(0),
                            shift(&mut self.arena, x.g, 0, 2),
                            shift(&mut self.arena, x.g, 0, 1),
                        );
                        let pf = self.case_two(m, z, o, tag);
                        let body = self.pi(pf, sg);
                        let cm = self.lam(self.two, body);
                        work = W::Cases(C {
                            m: cm,
                            z,
                            o,
                            gz: g,
                            go: g,
                            e: x.e,
                        });
                    } else {
                        work = W::ShuffleGoal(x);
                    }
                    continue 'drive;
                }
                W::ShuffleGoal(x) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(x.g)
                        && !self.occurs_free(codomain, 0)
                    {
                        pending.push(P::GoalFirst(x, codomain));
                        work = W::Coerce(r(x.p, domain, x.e));
                        continue 'drive;
                    }
                    if let Some((_, z, o)) = self.tagged_sum_parts(x.g) {
                        pending.push(P::TagZero(x, o));
                        work = W::Coerce(r(x.p, z, x.e));
                        continue 'drive;
                    }
                    None
                }
                W::Cases(c) => {
                    let h = self.var(0);
                    pending.push(P::CaseZero(c));
                    work = W::Coerce(r(c.z, c.gz, h));
                    continue 'drive;
                }
            };
            loop {
                match pending.pop() {
                    Some(P::MemoFail(key)) => {
                        if val.is_none() && *rem > 0 {
                            failed_pairs.insert(key);
                        }
                    }
                    Some(P::Fallback(x)) => {
                        if val.is_none() {
                            work = W::Shuffle(x);
                            continue 'drive;
                        }
                    }
                    Some(P::Refutation(x)) => {
                        if val.is_none() {
                            work = W::Shape(x);
                            continue 'drive;
                        }
                    }
                    Some(P::RefuteFirst(x, cod)) => {
                        if val.is_none() {
                            let s = self.snd(x.e);
                            work = W::Refute(r(cod, x.g, s));
                            continue 'drive;
                        }
                    }
                    Some(P::FnArg(e, cod, gd, gc)) => {
                        if let Some(arg) = val {
                            let f = shift(&mut self.arena, e, 0, 1);
                            let app = self.app(f, arg);
                            pending.push(P::FnBody(gd));
                            work = W::Coerce(r(cod, gc, app));
                            continue 'drive;
                        }
                    }
                    Some(P::FnBody(d)) => val = val.map(|b| self.lam(d, b)),
                    Some(P::ProdFirst(x, dom, cod, gd, gc)) => {
                        if let Some(first) = val {
                            let cases = match (self.arena.get(cod), self.arena.get(gc)) {
                                (
                                    Term::CaseTwo {
                                        motive: m,
                                        zero_branch: z,
                                        one_branch: o,
                                        scrutinee: s,
                                    },
                                    Term::CaseTwo {
                                        motive: gm,
                                        zero_branch: gz,
                                        one_branch: go,
                                        scrutinee: gs,
                                    },
                                ) if self.arena.structurally_equal(m, gm)
                                    && self.arena.structurally_equal(dom, gd)
                                    && matches!(self.arena.get(s), Term::Variable(0))
                                    && matches!(self.arena.get(gs), Term::Variable(0))
                                    && [m, z, o, gz, go]
                                        .into_iter()
                                        .all(|p| !self.occurs_free(p, 0)) =>
                                {
                                    let (t0, t1) = (self.var(0), self.var(1));
                                    let pf = self.case_two(m, z, o, t0);
                                    let (sm, sgz, sgo) = (
                                        shift(&mut self.arena, m, 0, 1),
                                        shift(&mut self.arena, gz, 0, 1),
                                        shift(&mut self.arena, go, 0, 1),
                                    );
                                    let gf = self.case_two(sm, sgz, sgo, t1);
                                    let body = self.pi(pf, gf);
                                    let cm = self.lam(self.two, body);
                                    Some(C {
                                        m: cm,
                                        z,
                                        o,
                                        gz,
                                        go,
                                        e: x.e,
                                    })
                                }
                                _ => None,
                            };
                            if let Some(c) = cases {
                                pending.push(P::PairSecond(first));
                                work = W::Cases(c);
                                continue 'drive;
                            }
                            if !self.occurs_free(cod, 0) && !self.occurs_free(gc, 0) {
                                let s = self.snd(x.e);
                                pending.push(P::PairSecond(first));
                                work = W::Coerce(r(cod, gc, s));
                                continue 'drive;
                            }
                            val = None;
                        }
                    }
                    Some(P::PairSecond(f)) => val = val.map(|s| self.pair(f, s)),
                    Some(P::CaseZero(c)) => {
                        if let Some(co) = val {
                            let zb = self.lam(c.z, co);
                            let h = self.var(0);
                            pending.push(P::CaseOne(c, zb));
                            work = W::Coerce(r(c.o, c.go, h));
                            continue 'drive;
                        }
                    }
                    Some(P::CaseOne(c, zb)) => {
                        if let Some(co) = val {
                            let ob = self.lam(c.o, co);
                            let (tag, arg) = (self.fst(c.e), self.snd(c.e));
                            let elim = self.case_two(c.m, zb, ob, tag);
                            val = Some(self.app(elim, arg));
                        }
                    }
                    Some(P::ShuffleFirst(x, cod)) => {
                        if val.is_none() {
                            let p = self.snd(x.e);
                            pending.push(P::ShuffleSecond(x));
                            work = W::Coerce(r(cod, x.g, p));
                            continue 'drive;
                        }
                    }
                    Some(P::ShuffleSecond(x)) => {
                        if val.is_none() {
                            work = W::ShuffleRest(x);
                            continue 'drive;
                        }
                    }
                    Some(P::GoalFirst(x, cod)) => {
                        if let Some(f) = val {
                            pending.push(P::PairSecond(f));
                            work = W::Coerce(r(x.p, cod, x.e));
                            continue 'drive;
                        }
                    }
                    Some(P::TagZero(x, o)) => {
                        if let Some(p) = val {
                            val = Some(self.pair(self.two_zero, p));
                        } else {
                            pending.push(P::TagOne);
                            work = W::Coerce(r(x.p, o, x.e));
                            continue 'drive;
                        }
                    }
                    Some(P::TagOne) => val = val.map(|p| self.pair(self.two_one, p)),
                    None => return Ok(val),
                }
            }
        }
    }

    pub(super) fn source_rewrite_proof(
        &mut self,
        goal: TermHandle,
        ids: &[(TermHandle, TermHandle)],
        solve: impl FnOnce(&mut Self, TermHandle) -> Result<Option<TermHandle>, BoundedDenotationError>,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let int = self.integer_constant()?;
        let mut eqs = Vec::new();
        for &(stmt, ev) in ids {
            let Some((c, l, r)) = self.identity_parts(stmt) else {
                continue;
            };
            if !self.arena.structurally_equal(c, int) {
                continue;
            }
            let is_unk = |t| {
                matches!(self.arena.get(t), Term::Constant { declaration: d, .. }
                if self.tables.closed_math_values.get(d as usize).and_then(Option::as_ref).is_none()
                    && self.declarations.get(d as usize).is_some_and(|x| x.body.is_none()))
            };
            let (from, to, ev) = if is_unk(l) {
                (l, r, ev)
            } else if is_unk(r) {
                (r, l, self.symmetry(c, l, r, ev))
            } else {
                continue;
            };
            if from != to && !eqs.iter().any(|e: &Equation| e.from == from) {
                eqs.push(Equation {
                    carrier: c,
                    from,
                    to,
                    evidence: ev,
                });
            }
        }
        let mut rem = MAX_ELABORATION_NODES;
        let Some((normal, reps)) = self.expand_equations(goal, &eqs, &mut rem)? else {
            return Ok(None);
        };
        let Some(mut ev) = solve(self, normal)? else {
            return Ok(None);
        };
        for rep in reps.into_iter().rev() {
            ev = self.replace_evidence(rep, ev, true);
        }
        Ok(Some(ev))
    }

    pub(super) fn compositional_transport(
        &mut self,
        prem: &Proposition,
        mut ev: TermHandle,
        eq_nodes: &[std::sync::Arc<ProofNode>],
        eq_evs: &[TermHandle],
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let truth_prem = matches!(prem, Proposition::Truth);
        let (pt, gt) = (self.denote(prem)?, self.denote(concl)?);
        if self.arena.structurally_equal(pt, gt) {
            return Ok(Some(ev));
        }
        let mut eqs = Vec::new();
        for (node, &proof) in eq_nodes.iter().zip(eq_evs) {
            let projection = matches!(node.conclusion, Proposition::DeclarationIdentity(_));
            let from = match &node.conclusion {
                Proposition::Equal(left, _) => {
                    let refl = self.denote(&Proposition::Equal(left.clone(), left.clone()))?;
                    let Some((_, from, _)) = self.identity_parts(refl) else {
                        return Ok(None);
                    };
                    from
                }
                Proposition::DeclarationIdentity(clause)
                    if let Some((left, right)) = clause.float_projection_pair() =>
                {
                    let subject = if matches!(left, ScalarTerm::IeeeFloatLiteral(_)) {
                        right
                    } else {
                        left
                    };
                    self.projected_float(subject)?
                }
                _ => return Ok(None),
            };
            let id = self.denote(&node.conclusion)?;
            let Some((c, a, b)) = self.identity_parts(id) else {
                return Ok(None);
            };
            let (to, proof) = if self.arena.structurally_equal(a, from) {
                (b, proof)
            } else if self.arena.structurally_equal(b, from) {
                (a, self.symmetry(c, a, b, proof))
            } else {
                return Ok(None);
            };
            if self.arena.structurally_equal(from, to)
                || eqs.iter().any(|p: &Equation| p.from == from)
            {
                continue;
            }
            if !projection
                && !matches!(
                    self.arena.get(from),
                    Term::Constant { .. } | Term::Apply { .. }
                )
            {
                return Ok(None);
            }
            eqs.push(Equation {
                carrier: c,
                from,
                to,
                evidence: proof,
            });
        }
        let mut rem = MAX_ELABORATION_NODES;
        let Some((mut np, mut fwd)) = self.expand_equations(pt, &eqs, &mut rem)? else {
            return Ok(None);
        };
        let Some((mut ng, mut bwd)) = self.expand_equations(gt, &eqs, &mut rem)? else {
            return Ok(None);
        };
        let Some((norm_p, norm_fwd)) = self.normalize_transport_term(np, &mut rem)? else {
            return Ok(None);
        };
        np = norm_p;
        fwd.extend(norm_fwd);
        let Some((norm_g, norm_bwd)) = self.normalize_transport_term(ng, &mut rem)? else {
            return Ok(None);
        };
        ng = norm_g;
        bwd.extend(norm_bwd);
        if truth_prem
            && eq_nodes
                .iter()
                .any(|eq| matches!(eq.conclusion, Proposition::DeclarationIdentity(_)))
        {
            let Some(closed) = equality_rules::closed_projection_comparison(
                concl,
                eq_nodes.iter().map(|eq| &eq.conclusion),
            ) else {
                return Ok(None);
            };
            let checked = self.denote(&closed)?;
            let Some((norm_checked, checked_fwd)) =
                self.normalize_transport_term(checked, &mut rem)?
            else {
                return Ok(None);
            };
            if !self.arena.structurally_equal(ng, norm_checked) {
                return Ok(None);
            }
            // This is the existing closed IEEE decision. The replacements below
            // carry it back to the actual operands by identity elimination.
            ev = self.decision(checked)?;
            for rep in checked_fwd {
                ev = self.replace_evidence(rep, ev, false);
            }
        } else if truth_prem
            && let Some((ty, v, _)) = self
                .identity_parts(ng)
                .filter(|(_, l, r)| self.arena.structurally_equal(*l, *r))
        {
            ev = self.refl(ty, v);
        } else {
            for rep in fwd {
                ev = self.replace_evidence(rep, ev, false);
            }
            if !self.arena.structurally_equal(np, ng) {
                let Some(o) = self.oriented_evidence(np, ng, ev)? else {
                    return Ok(None);
                };
                ev = o;
            }
        }
        for rep in bwd.into_iter().rev() {
            ev = self.replace_evidence(rep, ev, true);
        }
        Ok(Some(ev))
    }

    pub(super) fn expand_equations(
        &mut self,
        mut stmt: TermHandle,
        eqs: &[Equation],
        rem: &mut u64,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        let mut reps = Vec::new();
        for _ in 0..=eqs.len() {
            let mut changed = false;
            for &eq in eqs {
                let Some((next, ctx)) = self.replacement_context(stmt, eq, 0, rem)? else {
                    return Ok(None);
                };
                if next != stmt {
                    reps.push(Replacement {
                        equation: eq,
                        context: ctx,
                    });
                    stmt = next;
                    changed = true;
                }
            }
            if !changed {
                return Ok(Some((stmt, reps)));
            }
        }
        Ok(None)
    }

    pub(super) fn replace_evidence(
        &mut self,
        rep: Replacement,
        ev: TermHandle,
        reverse: bool,
    ) -> TermHandle {
        let Equation {
            carrier,
            from,
            to,
            evidence: eq,
        } = rep.equation;
        let (from, to, eq) = if reverse {
            (to, from, self.symmetry(carrier, from, to, eq))
        } else {
            (from, to, eq)
        };
        let body = shift(&mut self.arena, rep.context, 0, 1);
        self.id_elim(carrier, from, to, eq, ev, body)
    }

    pub(super) fn replacement_context(
        &mut self,
        orig: TermHandle,
        eq: Equation,
        depth: u32,
        rem: &mut u64,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some(r) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = r;
        if orig == eq.from {
            return Ok(Some((eq.to, self.var(depth))));
        }
        let term = self.arena.get(orig);
        match term {
            Term::Variable(p) => {
                let s = if p >= depth {
                    p.checked_add(1)
                        .ok_or(BoundedDenotationError::DepthLimitExceeded)?
                } else {
                    p
                };
                return Ok(Some((orig, if s == p { orig } else { self.var(s) })));
            }
            Term::Constant { .. } | Term::Sort(_) | Term::Two | Term::TwoZero | Term::TwoOne => {
                return Ok(Some((orig, orig)));
            }
            _ => {}
        }
        let Some((cs, len, binds)) = Self::term_children(&term) else {
            return Ok(None);
        };
        let (mut rws, mut ctxs) = (cs, cs);
        for i in 0..len {
            let d = if binds && i == 1 {
                depth
                    .checked_add(1)
                    .ok_or(BoundedDenotationError::DepthLimitExceeded)?
            } else {
                depth
            };
            let Some((rw, ctx)) = self.replacement_context(cs[i], eq, d, rem)? else {
                return Ok(None);
            };
            rws[i] = rw;
            ctxs[i] = ctx;
        }
        let (rw_h, ctx_h) = (
            self.rebuild_term(&term, orig, rws),
            self.rebuild_term(&term, orig, ctxs),
        );
        Ok(Some((rw_h, ctx_h)))
    }

    fn swap_tagged_sum(&mut self, z: TermHandle, o: TermHandle, ev: TermHandle) -> TermHandle {
        let swapped = self.tagged_sum(o, z);
        let (tag, payload) = (self.fst(ev), self.snd(ev));
        let h0 = self.var(0);
        let zb = self.pair(self.two_one, h0);
        let zb = self.lam(z, zb);
        let ob = self.pair(self.two_zero, h0);
        let ob = self.lam(o, ob);
        let fam_motive = self.lam(self.two, self.type_zero);
        let t0 = self.var(0);
        let fam = self.case_two(fam_motive, z, o, t0);
        let sswapped = shift(&mut self.arena, swapped, 0, 1);
        let body = self.pi(fam, sswapped);
        let cm = self.lam(self.two, body);
        let elim = self.case_two(cm, zb, ob, tag);
        self.app(elim, payload)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_bridge_from_two(
        &mut self,
        prem: TermHandle,
        ev: TermHandle,
        decl: u32,
        a: TermHandle,
        b: TermHandle,
        expected: TermHandle,
        lemma: u32,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let head = self.constant(decl);
        let app = self.arena.apply_binary(head, a, b);
        let target = self.id(self.two, app, expected);
        let Some(bool_ev) = self.boolean_goal_transport(prem, target, ev, true)? else {
            return Ok(None);
        };
        let lemma_c = self.constant(lemma);
        Ok(Some(self.arena.apply_arguments(lemma_c, &[a, b, bool_ev])))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_bridge_to_two(
        &mut self,
        goal: TermHandle,
        decl: u32,
        a: TermHandle,
        b: TermHandle,
        expected: TermHandle,
        lemma: u32,
        src_ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let head = self.constant(decl);
        let app = self.arena.apply_binary(head, a, b);
        let mid_ty = self.id(self.two, app, expected);
        let lemma_c = self.constant(lemma);
        let mid_ev = self.arena.apply_arguments(lemma_c, &[a, b, src_ev]);
        if self.arena.structurally_equal(mid_ty, goal) {
            return Ok(Some(mid_ev));
        }
        self.boolean_goal_transport(mid_ty, goal, mid_ev, true)
    }

    fn integer_comparison_from_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(ops) = self.tables.integer_theory.compare_ops() else {
            return Ok(None);
        };
        if let Some(rel) = self.integer_relation(goal) {
            return match rel {
                IntegerRelation::Equality { left, right } => {
                    if let Some(res) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_eq_bool,
                        left,
                        right,
                        self.two_one,
                        ops.int_eq_bool_true_to_eq,
                    )? {
                        Ok(Some(res))
                    } else if let Some(res) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_eq_bool,
                        right,
                        left,
                        self.two_one,
                        ops.int_eq_bool_true_to_eq,
                    )? {
                        let int = self.integer_constant()?;
                        Ok(Some(self.symmetry(int, right, left, res)))
                    } else {
                        Ok(None)
                    }
                }
                IntegerRelation::LessThan { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(res) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_lt_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_lt_bool_true_to_lt,
                    )? {
                        Ok(Some(res))
                    } else {
                        self.try_bridge_from_two(
                            prem,
                            ev,
                            ops.int_le_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_le_bool_false_to_lt,
                        )
                    }
                }
                IntegerRelation::LessOrEqual { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(res) = self.try_bridge_from_two(
                        prem,
                        ev,
                        ops.int_le_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_le_bool_true_to_le,
                    )? {
                        Ok(Some(res))
                    } else {
                        self.try_bridge_from_two(
                            prem,
                            ev,
                            ops.int_lt_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_lt_bool_false_to_le,
                        )
                    }
                }
            };
        }
        if let Some((_, z, o)) = self.tagged_sum_parts(goal) {
            if let (
                Some(IntegerRelation::LessThan {
                    left: zl,
                    right: zr,
                }),
                Some(IntegerRelation::LessThan {
                    left: ol,
                    right: or,
                }),
            ) = (self.integer_relation(z), self.integer_relation(o))
                && self.arena.structurally_equal(zl, or)
                && self.arena.structurally_equal(zr, ol)
            {
                let (_, _, ops, cmp) = self.integer_compare_laws()?;
                if let Some(res) = self.try_bridge_from_two(
                    prem,
                    ev,
                    ops.int_eq_bool,
                    zl,
                    zr,
                    self.two_zero,
                    cmp.int_eq_bool_false_to_ne,
                )? {
                    return Ok(Some(res));
                }
                if let Some(res) = self.try_bridge_from_two(
                    prem,
                    ev,
                    ops.int_eq_bool,
                    zr,
                    zl,
                    self.two_zero,
                    cmp.int_eq_bool_false_to_ne,
                )? {
                    return Ok(Some(self.swap_tagged_sum(o, z, res)));
                }
            }
            if let Some(res) = self.boolean_comparison_biconditional(prem, goal, z, o, ev)? {
                return Ok(Some(res));
            }
        }
        Ok(None)
    }

    /// Prove `(b = cmp(x, y)) -> ((b = 0 /\ neg_rel) \/ (b = 1 /\ pos_rel))` by
    /// case-splitting `b : Two` and converting each branch with `IntegerCompareLaws`.
    fn boolean_comparison_biconditional(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        z: TermHandle,
        o: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ty, pl, pr)) = self.identity_parts(prem) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(ty, self.two) {
            return Ok(None);
        }
        let is_cmp_app = |s: &Self, t: TermHandle| {
            matches!(
                s.arena.get(t),
                Term::Apply { function, .. }
                    if matches!(
                        s.arena.get(function),
                        Term::Apply { function: head, .. }
                            if matches!(
                                s.arena.get(head),
                                Term::Constant { declaration, .. } if s.is_integer_compare_bool(declaration)
                            )
                    )
            )
        };
        let (atom, cmp_app, ev) = if self.neutral_atom_is_two(pl) && is_cmp_app(self, pr) {
            (pl, pr, ev)
        } else if self.neutral_atom_is_two(pr) && is_cmp_app(self, pl) {
            (pr, pl, self.symmetry(self.two, pl, pr, ev))
        } else {
            return Ok(None);
        };
        let mut rem = MAX_ELABORATION_NODES;
        let (Some(ag), Some(az), Some(ao)) = (
            self.rewrite_atom(goal, atom, 1, AtomRewrite::Binder, &mut rem),
            self.rewrite_atom(z, atom, 0, AtomRewrite::Literal(self.two_zero), &mut rem),
            self.rewrite_atom(o, atom, 0, AtomRewrite::Literal(self.two_one), &mut rem),
        ) else {
            return Ok(None);
        };
        // Check that `z` at `atom = 0` is `(0 = 0 /\ rel_z)` (or `(rel_z /\ 0 = 0)`)
        // and `o` at `atom = 1` is `(1 = 1 /\ rel_o)` (or `(rel_o /\ 1 = 1)`).
        let build_branch = |s: &mut Self,
                            lit: TermHandle,
                            branch_ty: TermHandle,
                            tag: TermHandle|
         -> Result<Option<TermHandle>, BoundedDenotationError> {
            let Term::Sigma { domain, codomain } = s.arena.get(branch_ty) else {
                return Ok(None);
            };
            if s.occurs_free(codomain, 0) {
                return Ok(None);
            }
            let eq_ty = s.id(s.two, lit, cmp_app);
            let eq_var = s.var(0);
            let cmp_eq = s.symmetry(s.two, lit, cmp_app, eq_var);
            let cmp_eq_ty = s.id(s.two, cmp_app, lit);
            let id_self = s.id(s.two, lit, lit);
            let pair_val = if s.arena.structurally_equal(domain, id_self) {
                let Some(rel_ev) = s.integer_comparison_from_two(cmp_eq_ty, codomain, cmp_eq)?
                else {
                    return Ok(None);
                };
                let r = s.refl(s.two, lit);
                s.pair(r, rel_ev)
            } else if s.arena.structurally_equal(codomain, id_self) {
                let Some(rel_ev) = s.integer_comparison_from_two(cmp_eq_ty, domain, cmp_eq)? else {
                    return Ok(None);
                };
                let r = s.refl(s.two, lit);
                s.pair(rel_ev, r)
            } else {
                return Ok(None);
            };
            let tagged = s.pair(tag, pair_val);
            Ok(Some(s.lam(eq_ty, tagged)))
        };
        let Some(zb) = build_branch(self, self.two_zero, az, self.two_zero)? else {
            return Ok(None);
        };
        let Some(ob) = build_branch(self, self.two_one, ao, self.two_one)? else {
            return Ok(None);
        };
        let bvar = self.var(0);
        let scmp = shift(&mut self.arena, cmp_app, 0, 1);
        let pty = self.id(self.two, bvar, scmp);
        let body = self.pi(pty, ag);
        let motive = self.lam(self.two, body);
        let elim = self.case_two(motive, zb, ob, atom);
        Ok(Some(self.app(elim, ev)))
    }

    fn integer_comparison_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(ops) = self.tables.integer_theory.compare_ops() else {
            return Ok(None);
        };
        if let Some(rel) = self.integer_relation(prem) {
            return match rel {
                IntegerRelation::Equality { left, right } => {
                    if let Some(res) = self.try_bridge_to_two(
                        goal,
                        ops.int_eq_bool,
                        left,
                        right,
                        self.two_one,
                        ops.int_eq_to_eq_bool_true,
                        ev,
                    )? {
                        Ok(Some(res))
                    } else {
                        let int = self.integer_constant()?;
                        let rev = self.symmetry(int, left, right, ev);
                        self.try_bridge_to_two(
                            goal,
                            ops.int_eq_bool,
                            right,
                            left,
                            self.two_one,
                            ops.int_eq_to_eq_bool_true,
                            rev,
                        )
                    }
                }
                IntegerRelation::LessThan { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(res) = self.try_bridge_to_two(
                        goal,
                        ops.int_lt_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_lt_to_lt_bool_true,
                        ev,
                    )? {
                        Ok(Some(res))
                    } else {
                        self.try_bridge_to_two(
                            goal,
                            ops.int_le_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_lt_to_le_bool_false,
                            ev,
                        )
                    }
                }
                IntegerRelation::LessOrEqual { left, right } => {
                    let (_, _, ops, cmp) = self.integer_compare_laws()?;
                    if let Some(res) = self.try_bridge_to_two(
                        goal,
                        ops.int_le_bool,
                        left,
                        right,
                        self.two_one,
                        cmp.int_le_to_le_bool_true,
                        ev,
                    )? {
                        Ok(Some(res))
                    } else {
                        self.try_bridge_to_two(
                            goal,
                            ops.int_lt_bool,
                            right,
                            left,
                            self.two_zero,
                            cmp.int_le_to_lt_bool_false,
                            ev,
                        )
                    }
                }
            };
        }
        if let Some((_, z, o)) = self.tagged_sum_parts(prem)
            && let (
                Some(IntegerRelation::LessThan {
                    left: zl,
                    right: zr,
                }),
                Some(IntegerRelation::LessThan {
                    left: ol,
                    right: or,
                }),
            ) = (self.integer_relation(z), self.integer_relation(o))
            && self.arena.structurally_equal(zl, or)
            && self.arena.structurally_equal(zr, ol)
        {
            let (_, _, ops, cmp) = self.integer_compare_laws()?;
            if let Some(res) = self.try_bridge_to_two(
                goal,
                ops.int_eq_bool,
                zl,
                zr,
                self.two_zero,
                cmp.int_ne_to_eq_bool_false,
                ev,
            )? {
                return Ok(Some(res));
            }
            let swapped = self.swap_tagged_sum(z, o, ev);
            return self.try_bridge_to_two(
                goal,
                ops.int_eq_bool,
                zr,
                zl,
                self.two_zero,
                cmp.int_ne_to_eq_bool_false,
                swapped,
            );
        }
        Ok(None)
    }

    fn normalize_transport_term(
        &mut self,
        mut stmt: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        let mut reps = Vec::new();
        while let Some(eq) = self.find_transport_rewrite(stmt, rem)? {
            let Some((next, ctx)) = self.replacement_context(stmt, eq, 0, rem)? else {
                return Ok(None);
            };
            if next == stmt {
                break;
            }
            reps.push(Replacement {
                equation: eq,
                context: ctx,
            });
            stmt = next;
        }
        Ok(Some((stmt, reps)))
    }

    fn find_transport_rewrite(
        &mut self,
        term: TermHandle,
        rem: &mut u64,
    ) -> Result<Option<Equation>, BoundedDenotationError> {
        let Some(r) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = r;
        let orig = self.arena.get(term);
        if let Some((cs, len, _)) = Self::term_children(&orig) {
            for &child in &cs[..len] {
                if let Some(eq) = self.find_transport_rewrite(child, rem)? {
                    return Ok(Some(eq));
                }
            }
        }
        let Term::Apply { function, argument } = orig else {
            return Ok(None);
        };
        // Unary exact/widening cast identity: `cast(x) = x`, and closed `int_pow2(k) = 2^k`.
        if let Term::Constant { declaration, .. } = self.arena.get(function) {
            if let Some(
                &op @ IntegerOperation::Unary(UnaryOp::Widen(_) | UnaryOp::ExactCast(_), _),
            ) = self.tables.integer_operation_by_decl.get(&declaration)
            {
                let int = self.integer_constant()?;
                let evidence = self.law(CoreLaw::CastId(op), &[argument])?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: argument,
                    evidence,
                }));
            }
            if self
                .tables
                .integer_theory
                .pow2_laws()
                .is_some_and(|p| p.int_pow2 == declaration)
                && let Some(k) = self.closed_math_value(argument)
                && !k.is_negative()
                && let Some(exp) = k.to_u64()
                && exp <= 128
                && closed_predicates::PredicateBudget::admits_literal_bits(exp as usize + 1)
            {
                let int = self.integer_constant()?;
                let (_, _, evidence) = self.pow2_binary_literal_eq(exp)?;
                let target = self.math_literal(BigInt::from_u64(1).shl_bits(exp as usize))?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        let Term::Apply {
            function: head,
            argument: left,
        } = self.arena.get(function)
        else {
            return Ok(None);
        };
        let Term::Constant { declaration, .. } = self.arena.get(head) else {
            return Ok(None);
        };
        let right = argument;
        // Symmetric IEEE-754 equality (`eq(a, b) = eq(b, a)`): orient operands
        // by arena index so comparisons whose operands swapped under
        // value-equality canonicalization meet at the same term.
        if let Some(format) = self.ieee_equal_comparison_format(declaration)
            && left.arena_index() > right.arena_index()
        {
            let swapped = self.arena.apply_arguments(head, &[right, left]);
            let evidence = self.ieee_equal_symmetry(format, left, right)?;
            return Ok(Some(Equation {
                carrier: self.two,
                from: term,
                to: swapped,
                evidence,
            }));
        }
        // Binary arithmetic operations (`+`, `-`, `*`): closed numeral folding and zero/one identities.
        if let Some(bin_op) = self
            .tables
            .binary_ops
            .iter()
            .enumerate()
            .find_map(|(i, slot)| {
                (*slot == Some(declaration)).then_some(match i {
                    0 => BinaryOp::Add,
                    1 => BinaryOp::Sub,
                    _ => BinaryOp::Mul,
                })
            })
        {
            let int = self.integer_constant()?;
            if let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
            {
                let res = bin_op.eval_big(&lv, &rv);
                let res_t = self.math_literal(res.clone())?;
                if let Some(evidence) =
                    self.numeral_binary_equation_big(bin_op, lv, rv, res, left, right, res_t)?
                {
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: res_t,
                        evidence,
                    }));
                }
            }
            if bin_op == BinaryOp::Add && self.closed_math_value(right).is_some_and(|v| v.is_zero())
            {
                let (_, order) = self.ensure_integer_order_laws()?;
                let f = self.constant(order.int_add_zero_right);
                let evidence = self.app(f, left);
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: left,
                    evidence,
                }));
            }
            if bin_op == BinaryOp::Add && self.closed_math_value(left).is_some_and(|v| v.is_zero())
            {
                let (_, order) = self.ensure_integer_order_laws()?;
                let f = self.constant(order.int_add_zero_left);
                let evidence = self.app(f, right);
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: right,
                    evidence,
                }));
            }
            if bin_op == BinaryOp::Sub && self.closed_math_value(right).is_some_and(|v| v.is_zero())
            {
                let (_, order) = self.ensure_integer_order_laws()?;
                let f = self.constant(order.int_sub_zero);
                let evidence = self.app(f, left);
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: left,
                    evidence,
                }));
            }
            if bin_op == BinaryOp::Mul
                && self.closed_math_value(left) == Some(BigInt::from_u64(1))
                && self.tables.integer_theory.pow2_laws().is_some_and(|p| {
                    matches!(
                        self.arena.get(right),
                        Term::Apply { function: f, .. }
                            if matches!(self.arena.get(f), Term::Constant { declaration: d, .. } if d == p.int_pow2)
                    )
                })
            {
                let (_, _, mul) = self.ensure_integer_mul_laws()?;
                let f = self.constant(mul.int_mul_one_left);
                let evidence = self.app(f, right);
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: right,
                    evidence,
                }));
            }
            return Ok(None);
        }
        // Exact integer div/rem/shl correspondence to mathematical operations.
        if let Some(&op) = self.tables.integer_operation_by_decl.get(&declaration) {
            let int = self.integer_constant()?;
            let target = match op {
                IntegerOperation::Arith(ArithPolicy::Exact, ArithKind::Div, _) => {
                    Some(self.int_quot_terms(left, right)?)
                }
                IntegerOperation::Arith(
                    ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Div,
                    ty,
                ) if ty.sign() == semantic_vocabulary::IntegerSign::Unsigned => {
                    Some(self.int_quot_terms(left, right)?)
                }
                IntegerOperation::Arith(
                    ArithPolicy::Exact | ArithPolicy::Wrapping | ArithPolicy::Saturating,
                    ArithKind::Rem,
                    _,
                ) => Some(self.int_rem_terms(left, right)?),
                IntegerOperation::Shift(ShiftOp::ExactShl, _, _) => {
                    let pow = self.pow2_term(right)?;
                    Some(self.binary_terms(BinaryOp::Mul, left, pow)?)
                }
                _ => None,
            };
            if let Some(target) = target {
                let evidence = self.law(CoreLaw::ExactOperationId(op), &[left, right])?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        // Reflexive and closed decidable integer comparisons (`int_le_bool`, `int_lt_bool`, `int_eq_bool`).
        if let Some(ops) = self.tables.integer_theory.compare_ops()
            && (declaration == ops.int_le_bool
                || declaration == ops.int_lt_bool
                || declaration == ops.int_eq_bool)
        {
            if self.arena.structurally_equal(left, right) {
                let (expected, evidence) = if declaration == ops.int_eq_bool {
                    let lemma = self.constant(ops.int_eq_bool_refl);
                    (self.two_one, self.app(lemma, left))
                } else if declaration == ops.int_le_bool {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    let le = self.le_refl(left)?;
                    let lemma = self.constant(cmp.int_le_to_le_bool_true);
                    (
                        self.two_one,
                        self.arena.apply_arguments(lemma, &[left, right, le]),
                    )
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    let le = self.le_refl(left)?;
                    let lemma = self.constant(cmp.int_le_to_lt_bool_false);
                    (
                        self.two_zero,
                        self.arena.apply_arguments(lemma, &[left, right, le]),
                    )
                };
                return Ok(Some(Equation {
                    carrier: self.two,
                    from: term,
                    to: expected,
                    evidence,
                }));
            }
            if let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
            {
                let int = self.integer_constant()?;
                let (expected, evidence) = if declaration == ops.int_eq_bool {
                    if lv == rv {
                        let eq = self.refl(int, left);
                        let lemma = self.constant(ops.int_eq_to_eq_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, eq]),
                        )
                    } else if let (Some(li), Some(ri)) =
                        (integer_value_of(&lv), integer_value_of(&rv))
                    {
                        let (_, _, _, cmp) = self.integer_compare_laws()?;
                        let ne = if lv < rv {
                            let lt = self.literal_order(li, ri)?;
                            self.pair(self.two_zero, lt)
                        } else {
                            let gt = self.literal_order(ri, li)?;
                            self.pair(self.two_one, gt)
                        };
                        let lemma = self.constant(cmp.int_ne_to_eq_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, ne]),
                        )
                    } else {
                        return Ok(None);
                    }
                } else if declaration == ops.int_lt_bool {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if lv < rv {
                        let (Some(li), Some(ri)) = (integer_value_of(&lv), integer_value_of(&rv))
                        else {
                            return Ok(None);
                        };
                        let lt = self.literal_order(li, ri)?;
                        let lemma = self.constant(cmp.int_lt_to_lt_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, lt]),
                        )
                    } else {
                        let le = if lv == rv {
                            self.le_refl(right)?
                        } else {
                            let (Some(li), Some(ri)) =
                                (integer_value_of(&lv), integer_value_of(&rv))
                            else {
                                return Ok(None);
                            };
                            let gt = self.literal_order(ri, li)?;
                            self.le_of_lt(right, left, gt)?
                        };
                        let lemma = self.constant(cmp.int_le_to_lt_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, le]),
                        )
                    }
                } else {
                    let (_, _, _, cmp) = self.integer_compare_laws()?;
                    if lv <= rv {
                        let le = if lv == rv {
                            self.le_refl(left)?
                        } else {
                            let (Some(li), Some(ri)) =
                                (integer_value_of(&lv), integer_value_of(&rv))
                            else {
                                return Ok(None);
                            };
                            let lt = self.literal_order(li, ri)?;
                            self.le_of_lt(left, right, lt)?
                        };
                        let lemma = self.constant(cmp.int_le_to_le_bool_true);
                        (
                            self.two_one,
                            self.arena.apply_arguments(lemma, &[left, right, le]),
                        )
                    } else {
                        let (Some(li), Some(ri)) = (integer_value_of(&lv), integer_value_of(&rv))
                        else {
                            return Ok(None);
                        };
                        let gt = self.literal_order(ri, li)?;
                        let lemma = self.constant(cmp.int_lt_to_le_bool_false);
                        (
                            self.two_zero,
                            self.arena.apply_arguments(lemma, &[left, right, gt]),
                        )
                    }
                };
                return Ok(Some(Equation {
                    carrier: self.two,
                    from: term,
                    to: expected,
                    evidence,
                }));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use crate::bounded_denotation::denote_bounded_certificate;
    use mathematical_kernel::certificate_assumption_closure;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{ProofNode, ProofRule};

    #[test]
    fn value_equality_transport_bridges_integer_comparisons_and_reflexive_contradictions() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap();
        let x = ScalarTerm::value(v1, ScalarType::Integer(u64_ty));
        let y = ScalarTerm::value(v2, ScalarType::Integer(u64_ty));
        let b = ScalarTerm::value(v3, ScalarType::Boolean);
        let context = PropositionContext::from_value_types([
            (v1, ScalarType::Integer(u64_ty)),
            (v2, ScalarType::Integer(u64_ty)),
            (v3, ScalarType::Boolean),
        ])
        .unwrap();

        // 1. `v3 == true` with `v3 == (v1 < v2)` proves `v1 < v2` with zero arithmetic law assumptions.
        let lt_eq = Proposition::Equal(
            b.clone(),
            ScalarTerm::integer_less_than(u64_ty, x.clone(), y.clone()).unwrap(),
        );
        let prem_true = Proposition::Equal(b.clone(), ScalarTerm::boolean(true));
        let goal_lt = Proposition::LessThan(x.clone(), y.clone());
        let proof_lt = ProofNode {
            conclusion: goal_lt.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem_true.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: lt_eq.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let checked = denote_bounded_certificate(
            &context,
            &goal_lt,
            std::slice::from_ref(&prem_true),
            std::slice::from_ref(&lt_eq),
            &proof_lt,
        )
        .expect("v3 == true with v3 == (v1 < v2) proves v1 < v2");
        assert_eq!(
            certificate_assumption_closure(&checked.arena, &checked.certificate).len(),
            3,
            "only the two integer inputs and boolean input belong in the assumption closure"
        );

        // 2. `v3 == false` with `v3 == (v1 == v2)` proves `(v1 < v2) || (v2 < v1)`.
        let eq_def = Proposition::Equal(
            b.clone(),
            ScalarTerm::integer_equal(u64_ty, x.clone(), y.clone()).unwrap(),
        );
        let prem_false = Proposition::Equal(b.clone(), ScalarTerm::boolean(false));
        let goal_ne = Proposition::Disjunction(vec![
            Proposition::LessThan(x.clone(), y.clone()),
            Proposition::LessThan(y.clone(), x.clone()),
        ]);
        let proof_ne = ProofNode {
            conclusion: goal_ne.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem_false.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: eq_def.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let checked_ne = denote_bounded_certificate(
            &context,
            &goal_ne,
            std::slice::from_ref(&prem_false),
            std::slice::from_ref(&eq_def),
            &proof_ne,
        )
        .expect("v3 == false with v3 == (v1 == v2) proves v1 < v2 || v2 < v1");
        assert_eq!(
            certificate_assumption_closure(&checked_ne.arena, &checked_ne.certificate).len(),
            3,
            "disjunctive inequality transport uses zero extra assumptions"
        );

        // 3. `v1 < v1` refutes an arbitrary impossible equality `v3 == true` with `v3 == (v1 == v1 == false)`.
        let refl_lt = Proposition::LessThan(x.clone(), x.clone());
        let eq_refl_def = Proposition::Equal(
            b.clone(),
            ScalarTerm::integer_equal(u64_ty, x.clone(), x.clone()).unwrap(),
        );
        let proof_contra = ProofNode {
            conclusion: prem_false.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: refl_lt.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: eq_refl_def.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let checked_contra = denote_bounded_certificate(
            &context,
            &prem_false,
            std::slice::from_ref(&refl_lt),
            std::slice::from_ref(&eq_refl_def),
            &proof_contra,
        )
        .expect("open irreflexive v1 < v1 refutes impossible goal");
        assert_eq!(
            certificate_assumption_closure(&checked_contra.arena, &checked_contra.certificate)
                .len(),
            2,
            "irreflexive contradiction uses only v1 and v3"
        );

        // 4. Negative twin: `v3 == false` with `v3 == (v1 < v2)` cannot prove `v1 < v2`.
        let bad = ProofNode {
            conclusion: goal_lt.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem_false.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: lt_eq.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        assert!(
            denote_bounded_certificate(
                &context,
                &goal_lt,
                std::slice::from_ref(&prem_false),
                std::slice::from_ref(&lt_eq),
                &bad,
            )
            .is_err()
        );
        let _ = IntegerValue::Unsigned(0);
    }

    #[test]
    fn value_equality_transport_refutes_inhabited_negation() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let x = ScalarTerm::value(v1, ScalarType::Integer(u64_ty));
        let zero = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(0)).unwrap();
        let one = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(1)).unwrap();
        let context =
            PropositionContext::from_value_types([(v1, ScalarType::Integer(u64_ty))]).unwrap();

        let not_x_zero = Proposition::Implication {
            premise: Box::new(Proposition::Equal(x.clone(), zero.clone())),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let refuted = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let x_eq_zero = Proposition::Equal(x.clone(), zero);
        let proof = ProofNode {
            conclusion: refuted.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: not_x_zero.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: x_eq_zero.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let checked = denote_bounded_certificate(
            &context,
            &refuted,
            std::slice::from_ref(&not_x_zero),
            std::slice::from_ref(&x_eq_zero),
            &proof,
        )
        .expect("!(x == 0) with x == 0 transports to Truth -> Falsehood");
        assert_eq!(
            certificate_assumption_closure(&checked.arena, &checked.certificate).len(),
            1,
            "only the single integer input belongs in the assumption closure"
        );

        // Negative twin: `x == 1` does not inhabit `x == 0`, so `!(x == 0)` cannot become `Truth -> Falsehood`.
        let x_eq_one = Proposition::Equal(x, one);
        let bad = ProofNode {
            conclusion: refuted.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: not_x_zero.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: x_eq_one.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        assert!(
            denote_bounded_certificate(
                &context,
                &refuted,
                std::slice::from_ref(&not_x_zero),
                std::slice::from_ref(&x_eq_one),
                &bad,
            )
            .is_err()
        );
    }
}
