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
                ScalarTerm::ExactIntegerDivide { left, right, .. }
                | ScalarTerm::WrappingIntegerDivide { left, right, .. }
                | ScalarTerm::SaturatingIntegerDivide { left, right, .. },
                IntegerMathTerm::Quotient(ml, mr),
            )
            | (
                ScalarTerm::ExactIntegerRemainder { left, right, .. }
                | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                | ScalarTerm::SaturatingIntegerRemainder { left, right, .. },
                IntegerMathTerm::Remainder(ml, mr),
            ) => {
                let Some((op, _, _)) = IntegerOperation::from_scalar_term(scalar) else {
                    return Ok(None);
                };
                let math_op = if matches!(math, IntegerMathTerm::Quotient(..)) {
                    IntegerOperation::MathQuot
                } else {
                    IntegerOperation::MathRem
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
                let math_app = self.apply_integer_operation(math_op, m_l, Some(m_r))?;
                if self.arena.structurally_equal(math_app, mt) {
                    return Ok(Some(self.transitivity(int, st, op_m, mt, cong, law_eq)));
                }
                Ok(None)
            }
            (
                ScalarTerm::ExactIntegerShiftLeft {
                    value_type,
                    count_type,
                    value,
                    count,
                },
                IntegerMathTerm::ShiftLeft {
                    value: mv,
                    count: mc,
                },
            ) => {
                let op = IntegerOperation::Shift(ShiftOp::ExactShl, *value_type, *count_type);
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
                let op_pos = self.integer_operation(op)?;
                let op_head = self.constant(op_pos);
                let (op_m, cong) = self
                    .source_binary_congruence(int, op_head, st, s_v, s_c, m_v, eq_v, m_c, eq_c)?;
                let law_eq = self.law(CoreLaw::ExactOperationId(op), &[m_v, m_c])?;
                let pow = self.pow2_term(m_c)?;
                let mul_pow = self.binary_terms(BinaryOp::Mul, m_v, pow)?;
                let eq = self.transitivity(int, st, op_m, mul_pow, cong, law_eq);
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
                if eval_closed_math(math)?.is_some_and(|v| {
                    closed_predicates::PredicateBudget::admits_literal_bits(v.bit_length())
                }) {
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
                        } else {
                            self.boolean_goal_transport(x.p, x.g, x.e, true)?
                        }
                    }
                    (Term::Id { ty, .. }, _) if self.arena.structurally_equal(ty, self.two) => {
                        self.boolean_goal_transport(x.p, x.g, x.e, false)?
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
            if !projection && !matches!(self.arena.get(from), Term::Constant { .. }) {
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
        let Some((np, fwd)) = self.expand_equations(pt, &eqs, &mut rem)? else {
            return Ok(None);
        };
        let Some((ng, bwd)) = self.expand_equations(gt, &eqs, &mut rem)? else {
            return Ok(None);
        };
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
            if !self.arena.structurally_equal(ng, checked) {
                return Ok(None);
            }
            // This is the existing closed IEEE decision. The replacements below
            // carry it back to the actual operands by identity elimination.
            ev = self.decision(checked)?;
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
}
