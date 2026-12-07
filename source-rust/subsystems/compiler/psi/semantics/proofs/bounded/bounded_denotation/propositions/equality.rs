use super::booleans::{AtomRewrite, BooleanEval};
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

struct IdentityGraph {
    terms: Vec<TermHandle>,
    neighbors: Vec<Vec<(usize, Equation)>>,
}

impl IdentityGraph {
    fn new(edges: &[Equation]) -> Self {
        // Only cited endpoints need graph rows, even in a large term arena.
        let mut terms: Vec<_> = edges.iter().flat_map(|e| [e.from, e.to]).collect();
        terms.sort_unstable_by_key(|t| t.arena_index());
        terms.dedup();
        let mut graph = Self {
            neighbors: vec![Vec::new(); terms.len()],
            terms,
        };
        for &edge in edges {
            let from = graph.index(edge.from).unwrap();
            let to = graph.index(edge.to).unwrap();
            graph.neighbors[from].push((to, edge));
            graph.neighbors[to].push((from, edge));
        }
        graph
    }

    fn index(&self, term: TermHandle) -> Option<usize> {
        self.terms
            .binary_search_by_key(&term.arena_index(), |t| t.arena_index())
            .ok()
    }

    // Search from the end so each predecessor leads toward the desired endpoint.
    fn paths_to(
        &self,
        end: usize,
        stop: Option<usize>,
        paths: &mut [Option<(usize, Equation)>],
    ) -> Vec<usize> {
        let mut visited = vec![end];
        let mut cursor = 0;
        while let Some(&at) = visited.get(cursor) {
            if Some(at) == stop {
                break;
            }
            cursor += 1;
            for &(next, edge) in &self.neighbors[at] {
                if next != end && paths[next].is_none() {
                    paths[next] = Some((at, edge));
                    visited.push(next);
                }
            }
        }
        visited
    }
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

    /// Join cited identities in either direction, using only the edges of a
    /// shortest path. All edges must have the carrier of the goal.
    pub(super) fn identity_chain_evidence(
        &mut self,
        goal: TermHandle,
        identities: &[(TermHandle, TermHandle)],
    ) -> Option<TermHandle> {
        let (carrier, start, end) = self.identity_parts(goal)?;
        if start == end {
            return Some(self.refl(carrier, start));
        }
        let mut edges = Vec::new();
        for &(ty, evidence) in identities {
            if let Some((c, from, to)) = self.identity_parts(ty)
                && c == carrier
                && from != to
            {
                edges.push(Equation {
                    carrier,
                    from,
                    to,
                    evidence,
                });
            }
        }
        let graph = IdentityGraph::new(&edges);
        let start = graph.index(start)?;
        let end = graph.index(end)?;
        let mut paths = vec![None; graph.terms.len()];
        graph.paths_to(end, Some(start), &mut paths);
        let mut remaining = MAX_ELABORATION_NODES;
        Some(
            self.joined_identity(&graph, start, end, &paths, &mut remaining)?
                .evidence,
        )
    }

    fn joined_identity(
        &mut self,
        graph: &IdentityGraph,
        start: usize,
        end: usize,
        paths: &[Option<(usize, Equation)>],
        remaining: &mut u64,
    ) -> Option<Equation> {
        let mut path = Vec::new();
        let mut at = start;
        while at != end {
            *remaining = remaining.checked_sub(1)?;
            let (next, edge) = paths[at]?;
            path.push(self.equality_starting_at(edge, graph.terms[at])?);
            at = next;
        }
        Some(self.join_identity_path(&path))
    }

    /// Balanced composition keeps kernel term depth logarithmic in path length.
    fn join_identity_path(&mut self, path: &[Equation]) -> Equation {
        if let [only] = path {
            return *only;
        }
        let (first, second) = path.split_at(path.len() / 2);
        let left = self.join_identity_path(first);
        let right = self.join_identity_path(second);
        Equation {
            to: right.to,
            evidence: self.transitivity(
                left.carrier,
                left.from,
                left.to,
                right.to,
                left.evidence,
                right.evidence,
            ),
            ..left
        }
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

    fn closed_atomic_inhabitant(
        &mut self,
        cur: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((ty, l, r)) = self.identity_parts(cur) {
            return Ok(self
                .arena
                .structurally_equal(l, r)
                .then(|| self.refl(ty, l)));
        }
        let Some(rel) = self.integer_relation(cur) else {
            return Ok(None);
        };
        let (strict, l, r) = match rel {
            IntegerRelation::LessThan { left, right } => (true, left, right),
            IntegerRelation::LessOrEqual { left, right } => (false, left, right),
            IntegerRelation::Equality { .. } => return Ok(None),
        };
        if let (Some(lv), Some(rv)) = (self.closed_math_value(l), self.closed_math_value(r)) {
            if !strict && lv == rv {
                return self.le_refl(l).map(Some);
            }
            if lv < rv
                && let (Some(li), Some(ri)) = (integer_value_of(&lv), integer_value_of(&rv))
            {
                let s = self.literal_order(li, ri)?;
                return Ok(Some(if strict { s } else { self.le_of_lt(l, r, s)? }));
            }
            return Ok(None);
        }
        self.bitwise_and_closed_bound_inhabitant(strict, l, r)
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
        let mut pending = Vec::new();
        let mut cur = goal;
        'descend: loop {
            let mut val = if let Some(inh) = self.closed_atomic_inhabitant(cur)? {
                Some(inh)
            } else if self.identity_parts(cur).is_some() || self.integer_relation(cur).is_some() {
                let mut rem = MAX_ELABORATION_NODES;
                if let Some((norm, reps)) = self.normalize_transport_term(cur, &mut rem)?
                    && !reps.is_empty()
                    && let Some(mut inh) = self.closed_atomic_inhabitant(norm)?
                {
                    for rep in reps.into_iter().rev() {
                        inh = self.replace_evidence(rep, inh, true);
                    }
                    Some(inh)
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
        if let Some(res) = self.oriented_coercion(prem, goal, ev, &mut rem)? {
            return Ok(Some(res));
        }
        let mut ctx_rem = MAX_ELABORATION_NODES;
        self.prove_in_context(&[(prem, ev)], goal, 3, &mut ctx_rem)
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
                        if let Some(ev) = self.boolean_negation_to_complement(x.p, x.g, x.e) {
                            Some(ev)
                        } else {
                            self.negated_proposition_to_two(x.p, x.g, x.e)?
                        }
                    }
                    (_, Term::Id { ty, .. }) if self.arena.structurally_equal(ty, self.two) => {
                        if let Some(ev) = self.integer_comparison_to_two(x.p, x.g, x.e)? {
                            Some(ev)
                        } else {
                            self.conjunction_to_two(x.p, x.g, x.e)?
                        }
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

    fn simplify_two_expr(&mut self, mut term: TermHandle) -> TermHandle {
        for _ in 0..8 {
            let next = match self.arena.get(term) {
                Term::CaseTwo {
                    zero_branch,
                    one_branch,
                    scrutinee,
                    ..
                } => {
                    if self.arena.structurally_equal(scrutinee, self.two_zero) {
                        zero_branch
                    } else if self.arena.structurally_equal(scrutinee, self.two_one) {
                        one_branch
                    } else {
                        term
                    }
                }
                Term::Apply {
                    function,
                    argument: right,
                } if self.boolean_equality.is_valid() => {
                    if let Term::Apply {
                        function: head,
                        argument: left,
                    } = self.arena.get(function)
                        && self.arena.structurally_equal(head, self.boolean_equality)
                    {
                        if self.arena.structurally_equal(left, self.two_zero) {
                            let m = self.lam(self.two, self.two);
                            self.case_two(m, self.two_one, self.two_zero, right)
                        } else if self.arena.structurally_equal(left, self.two_one) {
                            right
                        } else {
                            term
                        }
                    } else {
                        term
                    }
                }
                _ => term,
            };
            if next == term {
                break;
            }
            term = next;
        }
        term
    }

    fn two_not_inner(&self, term: TermHandle) -> Option<TermHandle> {
        let Term::CaseTwo {
            zero_branch,
            one_branch,
            scrutinee,
            ..
        } = self.arena.get(term)
        else {
            return None;
        };
        (self.arena.structurally_equal(zero_branch, self.two_one)
            && self.arena.structurally_equal(one_branch, self.two_zero))
        .then_some(scrutinee)
    }

    fn two_literal_bool(&self, term: TermHandle) -> Option<bool> {
        if self.arena.structurally_equal(term, self.two_zero) {
            Some(false)
        } else if self.arena.structurally_equal(term, self.two_one) {
            Some(true)
        } else {
            None
        }
    }

    fn two_literal(&self, value: bool) -> TermHandle {
        if value { self.two_one } else { self.two_zero }
    }

    fn ctx_has_type(&self, ctx: &[(TermHandle, TermHandle)], ty: TermHandle) -> bool {
        ctx.iter()
            .any(|&(h_ty, _)| self.arena.structurally_equal(h_ty, ty))
    }

    fn ctx_has_two_lit(&self, ctx: &[(TermHandle, TermHandle)], atom: TermHandle) -> bool {
        ctx.iter().any(|&(h_ty, _)| {
            self.identity_parts(h_ty).is_some_and(|(c, l, r)| {
                self.arena.structurally_equal(c, self.two)
                    && ((self.arena.structurally_equal(l, atom)
                        && self.two_literal_bool(r).is_some())
                        || (self.arena.structurally_equal(r, atom)
                            && self.two_literal_bool(l).is_some()))
            })
        })
    }

    fn is_cmp_app(&self, term: TermHandle) -> bool {
        matches!(
            self.arena.get(term),
            Term::Apply { function, .. }
                if matches!(
                    self.arena.get(function),
                    Term::Apply { function: head, .. }
                        if matches!(
                            self.arena.get(head),
                            Term::Constant { declaration, .. } if self.is_integer_compare_bool(declaration)
                        )
                )
        )
    }

    fn transport_term_eq(
        &mut self,
        prop: TermHandle,
        ev: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
        rem: &mut u64,
    ) -> Option<(TermHandle, TermHandle)> {
        let next = self.rewrite_atom(prop, from, 0, AtomRewrite::Literal(to), rem)?;
        if self.arena.structurally_equal(next, prop) {
            return None;
        }
        let ctx = self.rewrite_atom(prop, from, 0, AtomRewrite::Binder, rem)?;
        let body = shift(&mut self.arena, ctx, 0, 1);
        let transported = self.id_elim(self.two, from, to, eq, ev, body);
        Some((next, transported))
    }

    fn collect_goal_subterms(
        &self,
        term: TermHandle,
        out: &mut Vec<TermHandle>,
        budget: &mut usize,
    ) {
        if *budget == 0 || out.len() >= 16 {
            return;
        }
        *budget -= 1;
        if self.is_cmp_app(term) && !out.iter().any(|&t| self.arena.structurally_equal(t, term)) {
            out.push(term);
        }
        let node = self.arena.get(term);
        if let Some((cs, len, _)) = Self::term_children(&node) {
            for &c in &cs[..len] {
                self.collect_goal_subterms(c, out, budget);
            }
        }
    }

    fn pick_two_split_atom(
        &mut self,
        ctx: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        rem: &mut u64,
    ) -> Option<TermHandle> {
        let mut candidates = Vec::new();
        let mut add = |s: &Self, term: TermHandle| {
            if !s.ctx_has_two_lit(ctx, term)
                && !candidates
                    .iter()
                    .any(|&c| s.arena.structurally_equal(c, term))
            {
                candidates.push(term);
            }
        };
        for &(h_ty, _) in ctx {
            let Some((c, l, r)) = self.identity_parts(h_ty) else {
                continue;
            };
            if !self.arena.structurally_equal(c, self.two) {
                continue;
            }
            if self.two_literal_bool(l).is_some() || self.two_literal_bool(r).is_some() {
                let expr = if self.two_literal_bool(l).is_some() {
                    r
                } else {
                    l
                };
                if let Some(atom) = self.first_boolean_atom(expr, rem) {
                    add(self, atom);
                }
                continue;
            }
            if let Some(atom) = self.first_boolean_atom(l, rem) {
                add(self, atom);
            }
            if let Some(atom) = self.first_boolean_atom(r, rem) {
                add(self, atom);
            }
        }
        if let Some(atom) = candidates.into_iter().next() {
            return Some(atom);
        }
        if let Some(atom) = self.first_boolean_atom(goal, rem)
            && !self.ctx_has_two_lit(ctx, atom)
        {
            return Some(atom);
        }
        None
    }

    fn saturate_ctx(
        &mut self,
        hyps: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        rem: &mut u64,
    ) -> Result<(Vec<(TermHandle, TermHandle)>, Option<TermHandle>), BoundedDenotationError> {
        const MAX_CTX: usize = 64;
        let mut ctx: Vec<(TermHandle, TermHandle)> = Vec::with_capacity(hyps.len() * 2);
        let mut queue: Vec<(TermHandle, TermHandle)> = hyps.to_vec();
        queue.reverse();
        while let Some((ty, ev)) = queue.pop() {
            if matches!(self.arena.get(ty), Term::Empty) {
                return Ok((ctx, Some(self.empty_elim(goal, ev))));
            }
            if let Term::Sigma { domain, codomain } = self.arena.get(ty)
                && !self.occurs_free(codomain, 0)
            {
                let second = self.snd(ev);
                let first = self.fst(ev);
                queue.push((codomain, second));
                queue.push((domain, first));
                continue;
            }
            if !self.ctx_has_type(&ctx, ty) {
                ctx.push((ty, ev));
            }
            if let Some((c, l, r)) = self.identity_parts(ty)
                && self.arena.structurally_equal(c, self.two)
            {
                let (sl, sr) = (self.simplify_two_expr(l), self.simplify_two_expr(r));
                if sl != l || sr != r {
                    let simp = self.id(self.two, sl, sr);
                    if !self.ctx_has_type(&ctx, simp) {
                        ctx.push((simp, ev));
                    }
                }
            }
        }

        // Transport compound `Id Two` hypotheses along known `Id Two x lit` equalities
        // (e.g. `boolean_equality(x, y) = 1` with `x = 0` -> `boolean_equality(0, y) = 1`).
        let mut i = 0;
        while i < ctx.len() && ctx.len() < MAX_CTX {
            let (ty, eq_ev) = ctx[i];
            i += 1;
            let Some((c, l, r)) = self.identity_parts(ty) else {
                continue;
            };
            if !self.arena.structurally_equal(c, self.two) {
                continue;
            }
            let (from, to, eq) =
                if self.two_literal_bool(r).is_some() && self.two_literal_bool(l).is_none() {
                    (l, r, eq_ev)
                } else if self.two_literal_bool(l).is_some() && self.two_literal_bool(r).is_none() {
                    (r, l, self.symmetry(self.two, l, r, eq_ev))
                } else {
                    continue;
                };
            let cur_len = ctx.len();
            for j in 0..cur_len {
                if ctx.len() >= MAX_CTX {
                    break;
                }
                let (oty, oev) = ctx[j];
                let Some((oc, ol, or)) = self.identity_parts(oty) else {
                    continue;
                };
                if !self.arena.structurally_equal(oc, self.two) {
                    continue;
                }
                if (self.arena.structurally_equal(ol, from) && self.two_literal_bool(or).is_some())
                    || (self.arena.structurally_equal(or, from)
                        && self.two_literal_bool(ol).is_some())
                {
                    continue;
                }
                if let Some((next_ty, next_ev)) =
                    self.transport_term_eq(oty, oev, from, to, eq, rem)
                {
                    if !self.ctx_has_type(&ctx, next_ty) {
                        ctx.push((next_ty, next_ev));
                    }
                    if let Some((_, nl, nr)) = self.identity_parts(next_ty) {
                        let (sl, sr) = (self.simplify_two_expr(nl), self.simplify_two_expr(nr));
                        if sl != nl || sr != nr {
                            let simp = self.id(self.two, sl, sr);
                            if !self.ctx_has_type(&ctx, simp) {
                                ctx.push((simp, next_ev));
                            }
                        }
                    }
                }
            }
        }

        // Unwrap `BooleanNot` equalities and run bounded `Id Two` transitivity.
        let mut goal_id_endpoints = None;
        if let Some((c, gl, gr)) = self.identity_parts(goal)
            && self.arena.structurally_equal(c, self.two)
        {
            goal_id_endpoints = Some((gl, gr));
        }
        for _ in 0..4 {
            let mut changed = false;
            let len = ctx.len();
            for idx in 0..len {
                if ctx.len() >= MAX_CTX {
                    break;
                }
                let (h_ty, h_ev) = ctx[idx];
                let Some((c, l, r)) = self.identity_parts(h_ty) else {
                    continue;
                };
                if !self.arena.structurally_equal(c, self.two) {
                    continue;
                }
                let (expr, lit_val) = if let Some(v) = self.two_literal_bool(l) {
                    (r, v)
                } else if let Some(v) = self.two_literal_bool(r) {
                    (l, v)
                } else {
                    continue;
                };
                if let Some(inner) = self.two_not_inner(expr) {
                    let target = self.id(self.two, inner, self.two_literal(!lit_val));
                    if !self.ctx_has_type(&ctx, target)
                        && let Some(nev) = self.boolean_goal_transport(h_ty, target, h_ev, true)?
                    {
                        ctx.push((target, nev));
                        changed = true;
                    }
                }
            }
            let len = ctx.len();
            'trans: for a in 0..len {
                let (at, aev) = ctx[a];
                let Some((ac, al, ar)) = self.identity_parts(at) else {
                    continue;
                };
                if !self.arena.structurally_equal(ac, self.two)
                    || self.arena.structurally_equal(al, ar)
                {
                    continue;
                }
                for b in (a + 1)..len {
                    if ctx.len() >= MAX_CTX {
                        break 'trans;
                    }
                    let (bt, bev) = ctx[b];
                    let Some((bc, bl, br)) = self.identity_parts(bt) else {
                        continue;
                    };
                    if !self.arena.structurally_equal(bc, self.two)
                        || self.arena.structurally_equal(bl, br)
                    {
                        continue;
                    }
                    let candidate = if self.arena.structurally_equal(al, bl) {
                        Some((ar, br))
                    } else if self.arena.structurally_equal(al, br) {
                        Some((ar, bl))
                    } else if self.arena.structurally_equal(ar, bl) {
                        Some((al, br))
                    } else if self.arena.structurally_equal(ar, br) {
                        Some((al, bl))
                    } else {
                        None
                    };
                    let Some((cl, cr)) = candidate else {
                        continue;
                    };
                    if self.arena.structurally_equal(cl, cr) {
                        continue;
                    }
                    let relevant = self.two_literal_bool(cl).is_some()
                        || self.two_literal_bool(cr).is_some()
                        || goal_id_endpoints.is_some_and(|(gl, gr)| {
                            (self.arena.structurally_equal(cl, gl)
                                && self.arena.structurally_equal(cr, gr))
                                || (self.arena.structurally_equal(cl, gr)
                                    && self.arena.structurally_equal(cr, gl))
                        });
                    if !relevant {
                        continue;
                    }
                    let target = self.id(self.two, cl, cr);
                    let rev_target = self.id(self.two, cr, cl);
                    if !self.ctx_has_type(&ctx, target)
                        && !self.ctx_has_type(&ctx, rev_target)
                        && let Some(tev) = self.transitivity_evidence(at, aev, bt, bev, target)
                    {
                        ctx.push((target, tev));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Refute any closed/reflexive contradiction immediately present in `ctx`.
        for &(h_ty, h_ev) in &ctx {
            if let Some(absurd) = self.closed_relation_refutation(h_ty, h_ev, goal)? {
                return Ok((ctx, Some(absurd)));
            }
        }

        // Promote `Id Two cmp_app lit` into integer relations (with cycle-free guard for `!=`).
        if let Some(ops) = self.tables.integer_theory.compare_ops() {
            let len = ctx.len();
            for idx in 0..len {
                if ctx.len() >= MAX_CTX {
                    break;
                }
                let (h_ty, h_ev) = ctx[idx];
                let Some((c, l, r)) = self.identity_parts(h_ty) else {
                    continue;
                };
                if !self.arena.structurally_equal(c, self.two) {
                    continue;
                }
                let (expr, lit_val) = if let Some(v) = self.two_literal_bool(l) {
                    (r, v)
                } else if let Some(v) = self.two_literal_bool(r) {
                    (l, v)
                } else {
                    continue;
                };
                let Term::Apply {
                    function,
                    argument: b,
                } = self.arena.get(expr)
                else {
                    continue;
                };
                let Term::Apply {
                    function: head,
                    argument: a,
                } = self.arena.get(function)
                else {
                    continue;
                };
                let Term::Constant { declaration, .. } = self.arena.get(head) else {
                    continue;
                };
                let target = if declaration == ops.int_eq_bool {
                    if lit_val {
                        let int = self.integer_constant()?;
                        Some(self.id(int, a, b))
                    } else {
                        let lt1 = self.order_term(true, a, b)?;
                        let lt2 = self.order_term(true, b, a)?;
                        let sum1 = self.tagged_sum(lt1, lt2);
                        let sum2 = self.tagged_sum(lt2, lt1);
                        if self.ctx_has_type(&ctx, lt1)
                            || self.ctx_has_type(&ctx, lt2)
                            || self.ctx_has_type(&ctx, sum1)
                            || self.ctx_has_type(&ctx, sum2)
                        {
                            None
                        } else {
                            Some(sum1)
                        }
                    }
                } else if declaration == ops.int_lt_bool {
                    Some(if lit_val {
                        self.order_term(true, a, b)?
                    } else {
                        self.order_term(false, b, a)?
                    })
                } else if declaration == ops.int_le_bool {
                    Some(if lit_val {
                        self.order_term(false, a, b)?
                    } else {
                        self.order_term(true, b, a)?
                    })
                } else {
                    None
                };
                let Some(target) = target else {
                    continue;
                };
                if !self.ctx_has_type(&ctx, target)
                    && let Some(nev) = self.integer_comparison_from_two(h_ty, target, h_ev)?
                {
                    ctx.push((target, nev));
                }
            }
        }

        // Check pairwise integer order / equality contradictions in `ctx`.
        let mut ord_rels = Vec::new();
        let mut int_eqs = Vec::new();
        for &(h_ty, h_ev) in &ctx {
            match self.integer_relation(h_ty) {
                Some(IntegerRelation::LessThan { left, right }) => {
                    ord_rels.push((true, left, right, h_ty, h_ev));
                }
                Some(IntegerRelation::LessOrEqual { left, right }) => {
                    ord_rels.push((false, left, right, h_ty, h_ev));
                }
                Some(IntegerRelation::Equality { left, right }) => {
                    int_eqs.push((left, right, h_ty, h_ev));
                }
                None => {}
            }
        }
        for &(s1, a, b, _, e1) in &ord_rels {
            for &(s2, c, d, _, e2) in &ord_rels {
                if !self.arena.structurally_equal(b, c) {
                    continue;
                }
                let strict = s1 || s2;
                if strict && self.arena.structurally_equal(a, d) {
                    let looped = self.ord_trans(s1, s2, a, b, d, e1, e2)?;
                    let absurd = self.irreflexive(a, looped)?;
                    return Ok((ctx, Some(self.empty_elim(goal, absurd))));
                }
                if let (Some(av), Some(dv)) = (self.closed_math_value(a), self.closed_math_value(d))
                    && ((strict && av >= dv) || (!strict && av > dv))
                    && let (Some(avi), Some(dvi)) = (integer_value_of(&av), integer_value_of(&dv))
                {
                    let combined = self.ord_trans(s1, s2, a, b, d, e1, e2)?;
                    let absurd = self.order_contradiction(strict, a, d, avi, dvi, combined)?;
                    return Ok((ctx, Some(self.empty_elim(goal, absurd))));
                }
            }
        }
        for &(s, x, y, rt, rev) in &ord_rels {
            for &(el, er, et, eev) in &int_eqs {
                let int = self.integer_constant()?;
                let subst_target = if self.arena.structurally_equal(x, el) {
                    Some((0, self.order_term(s, er, y)?))
                } else if self.arena.structurally_equal(x, er) {
                    Some((0, self.order_term(s, el, y)?))
                } else if self.arena.structurally_equal(y, el) {
                    Some((1, self.order_term(s, x, er)?))
                } else if self.arena.structurally_equal(y, er) {
                    Some((1, self.order_term(s, x, el)?))
                } else {
                    None
                };
                let _ = int;
                if let Some((ep, gt)) = subst_target
                    && let Some(sev) = self.order_substitution_evidence(rt, rev, et, eev, ep, gt)?
                    && let Some(absurd) = self.closed_relation_refutation(gt, sev, goal)?
                {
                    return Ok((ctx, Some(absurd)));
                }
            }
        }

        Ok((ctx, None))
    }

    fn integer_goal_from_ctx(
        &mut self,
        ctx: &[(TermHandle, TermHandle)],
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(goal_rel) = self.integer_relation(goal) else {
            return Ok(None);
        };
        for &(h_ty, h_ev) in ctx {
            if let Some(ev) = self.symmetry_evidence(h_ty, goal, h_ev) {
                return Ok(Some(ev));
            }
            if let Some(ev) = self.weakening_evidence(h_ty, h_ev, goal)? {
                return Ok(Some(ev));
            }
            if let Some((c, ..)) = self.identity_parts(h_ty)
                && self.arena.structurally_equal(c, self.two)
                && let Some(ev) = self.integer_comparison_from_two(h_ty, goal, h_ev)?
            {
                return Ok(Some(ev));
            }
        }
        for &(f_ty, f_ev) in ctx {
            for &(s_ty, s_ev) in ctx {
                if let Some(ev) = self.order_transitivity_evidence(f_ty, f_ev, s_ty, s_ev, goal)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) =
                    self.order_substitution_evidence(f_ty, f_ev, s_ty, s_ev, 0, goal)?
                {
                    return Ok(Some(ev));
                }
                if let Some(ev) =
                    self.order_substitution_evidence(f_ty, f_ev, s_ty, s_ev, 1, goal)?
                {
                    return Ok(Some(ev));
                }
            }
        }
        let _ = goal_rel;
        Ok(None)
    }

    fn prove_goal_structural(
        &mut self,
        ctx: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        allow_splits: bool,
        splits_left: u8,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        for &(h_ty, h_ev) in ctx {
            if self.arena.structurally_equal(h_ty, goal) {
                return Ok(Some(h_ev));
            }
        }
        if let Some(inh) = self.closed_inhabitant(goal)? {
            return Ok(Some(inh));
        }
        if let Some((ty, gl, gr)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
            && let (BooleanEval::Literal(lv), BooleanEval::Literal(rv)) =
                (self.boolean_eval(gl, rem), self.boolean_eval(gr, rem))
            && lv == rv
        {
            return Ok(Some(self.refl(self.two, gl)));
        }
        if let Some(ev) = self.integer_goal_from_ctx(ctx, goal)? {
            return Ok(Some(ev));
        }
        if let Some(IntegerRelation::LessOrEqual { left, right }) = self.integer_relation(goal)
            && self.arena.structurally_equal(left, right)
        {
            return Ok(Some(self.le_refl(left)?));
        }
        if let Some((ty, _, _)) = self.identity_parts(goal)
            && self.arena.structurally_equal(ty, self.two)
        {
            for &(h_ty, h_ev) in ctx {
                if let Some(ev) = self.boolean_goal_transport(h_ty, goal, h_ev, true)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) = self.integer_comparison_to_two(h_ty, goal, h_ev)? {
                    return Ok(Some(ev));
                }
                if let Some(ev) = self.boolean_negation_to_complement(h_ty, goal, h_ev) {
                    return Ok(Some(ev));
                }
            }
        }
        if let Term::Sigma { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let first = if allow_splits {
                self.prove_in_context(ctx, domain, splits_left, rem)?
            } else {
                self.prove_goal_structural(ctx, domain, false, 0, rem)?
            };
            if let Some(f_ev) = first {
                let second = if allow_splits {
                    self.prove_in_context(ctx, codomain, splits_left, rem)?
                } else {
                    self.prove_goal_structural(ctx, codomain, false, 0, rem)?
                };
                if let Some(s_ev) = second {
                    return Ok(Some(self.pair(f_ev, s_ev)));
                }
            }
            return Ok(None);
        }
        if let Some((_, z, o)) = self.tagged_sum_parts(goal) {
            let zero = if allow_splits {
                self.prove_in_context(ctx, z, splits_left, rem)?
            } else {
                self.prove_goal_structural(ctx, z, false, 0, rem)?
            };
            if let Some(zev) = zero {
                return Ok(Some(self.pair(self.two_zero, zev)));
            }
            let one = if allow_splits {
                self.prove_in_context(ctx, o, splits_left, rem)?
            } else {
                self.prove_goal_structural(ctx, o, false, 0, rem)?
            };
            if let Some(oev) = one {
                return Ok(Some(self.pair(self.two_one, oev)));
            }
            return Ok(None);
        }
        if let Term::Pi { domain, codomain } = self.arena.get(goal)
            && !self.occurs_free(codomain, 0)
        {
            let mut shifted_ctx: Vec<(TermHandle, TermHandle)> = ctx
                .iter()
                .map(|&(t, e)| {
                    (
                        shift(&mut self.arena, t, 0, 1),
                        shift(&mut self.arena, e, 0, 1),
                    )
                })
                .collect();
            let sdom = shift(&mut self.arena, domain, 0, 1);
            let scod = shift(&mut self.arena, codomain, 0, 1);
            let v0 = self.var(0);
            shifted_ctx.push((sdom, v0));
            let body = if allow_splits {
                self.prove_in_context(&shifted_ctx, scod, splits_left, rem)?
            } else {
                self.prove_goal_structural(&shifted_ctx, scod, false, 0, rem)?
            };
            return Ok(body.map(|b| self.lam(domain, b)));
        }
        Ok(None)
    }

    fn prove_in_context(
        &mut self,
        hyps: &[(TermHandle, TermHandle)],
        goal: TermHandle,
        splits_left: u8,
        rem: &mut u64,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some(n) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = n;
        let (ctx, immediate) = self.saturate_ctx(hyps, goal, rem)?;
        if let Some(ev) = immediate {
            return Ok(Some(ev));
        }

        // Fast structural proof without splitting any disjunctions or booleans.
        if let Some(ev) = self.prove_goal_structural(&ctx, goal, false, 0, rem)? {
            return Ok(Some(ev));
        }

        // Eliminate the first `Either` (`tagged_sum`) hypothesis in `ctx`.
        if let Some(idx) = ctx.iter().position(|&(t, _)| {
            self.tagged_sum_parts(t)
                .is_some_and(|(_, z, o)| !self.occurs_free(z, 0) && !self.occurs_free(o, 0))
        }) {
            let (sum_ty, sum_ev) = ctx[idx];
            let (m, z, o) = self.tagged_sum_parts(sum_ty).expect("tagged_sum checked");
            let mut base_rest = Vec::with_capacity(ctx.len() - 1);
            for (i, &(t, e)) in ctx.iter().enumerate() {
                if i != idx {
                    base_rest.push((
                        shift(&mut self.arena, t, 0, 1),
                        shift(&mut self.arena, e, 0, 1),
                    ));
                }
            }
            let sgoal = shift(&mut self.arena, goal, 0, 1);
            let sz = shift(&mut self.arena, z, 0, 1);
            let so = shift(&mut self.arena, o, 0, 1);
            let v0 = self.var(0);
            let mut z_hyps = base_rest.clone();
            z_hyps.push((sz, v0));
            let Some(z_body) = self.prove_in_context(&z_hyps, sgoal, splits_left, rem)? else {
                return Ok(None);
            };
            let mut o_hyps = base_rest;
            o_hyps.push((so, v0));
            let Some(o_body) = self.prove_in_context(&o_hyps, sgoal, splits_left, rem)? else {
                return Ok(None);
            };
            let zb = self.lam(z, z_body);
            let ob = self.lam(o, o_body);
            let (sm, sz_m, so_m) = (
                shift(&mut self.arena, m, 0, 1),
                shift(&mut self.arena, z, 0, 1),
                shift(&mut self.arena, o, 0, 1),
            );
            let pf = self.case_two(sm, sz_m, so_m, v0);
            let sg = shift(&mut self.arena, goal, 0, 2);
            let mbody = self.pi(pf, sg);
            let cm = self.lam(self.two, mbody);
            let (tag, payload) = (self.fst(sum_ev), self.snd(sum_ev));
            let elim = self.case_two(cm, zb, ob, tag);
            return Ok(Some(self.app(elim, payload)));
        }

        // Rewrite `atom := lit` inside `goal` via `IdElim` from any `Id Two atom lit` in `ctx`.
        for &(h_ty, h_ev) in &ctx {
            let Some((c, l, r)) = self.identity_parts(h_ty) else {
                continue;
            };
            if !self.arena.structurally_equal(c, self.two) {
                continue;
            }
            let (atom, lit, eq_lit_to_atom) =
                if self.two_literal_bool(r).is_some() && self.two_literal_bool(l).is_none() {
                    (l, r, self.symmetry(self.two, l, r, h_ev))
                } else if self.two_literal_bool(l).is_some() && self.two_literal_bool(r).is_none() {
                    (r, l, h_ev)
                } else {
                    continue;
                };
            if let Some(goal_lit) = self.rewrite_atom(goal, atom, 0, AtomRewrite::Literal(lit), rem)
                && goal_lit != goal
                && let Some(ctx_term) = self.rewrite_atom(goal, atom, 0, AtomRewrite::Binder, rem)
                && let Some(base_ev) = self.prove_in_context(&ctx, goal_lit, splits_left, rem)?
            {
                let body = shift(&mut self.arena, ctx_term, 0, 1);
                return Ok(Some(self.id_elim(
                    self.two,
                    lit,
                    atom,
                    eq_lit_to_atom,
                    base_ev,
                    body,
                )));
            }
        }

        // Bridge any `cmp_app` occurring in `goal` to `TwoZero`/`TwoOne` from integer relations in `ctx`.
        let mut goal_cmps = Vec::new();
        let mut scan_budget = 128usize;
        self.collect_goal_subterms(goal, &mut goal_cmps, &mut scan_budget);
        for cmp_app in goal_cmps {
            for &lit in &[self.two_one, self.two_zero] {
                let target = self.id(self.two, cmp_app, lit);
                let mut found_eq = None;
                for &(h_ty, h_ev) in &ctx {
                    if let Some(ev) = self.integer_comparison_to_two(h_ty, target, h_ev)? {
                        found_eq = Some(ev);
                        break;
                    }
                    if let Some(IntegerRelation::LessThan { left, right }) =
                        self.integer_relation(h_ty)
                    {
                        let le_ty = self.order_term(false, left, right)?;
                        let le_ev = self.le_of_lt(left, right, h_ev)?;
                        if let Some(ev) = self.integer_comparison_to_two(le_ty, target, le_ev)? {
                            found_eq = Some(ev);
                            break;
                        }
                    } else if let Some(IntegerRelation::Equality { left, right }) =
                        self.integer_relation(h_ty)
                    {
                        let le_ty = self.order_term(false, left, right)?;
                        let le_ev = self.le_of_eq(left, right, h_ev)?;
                        if let Some(ev) = self.integer_comparison_to_two(le_ty, target, le_ev)? {
                            found_eq = Some(ev);
                            break;
                        }
                        let int = self.integer_constant()?;
                        let rev_eq = self.symmetry(int, left, right, h_ev);
                        let le_rev_ty = self.order_term(false, right, left)?;
                        let le_rev_ev = self.le_of_eq(right, left, rev_eq)?;
                        if let Some(ev) =
                            self.integer_comparison_to_two(le_rev_ty, target, le_rev_ev)?
                        {
                            found_eq = Some(ev);
                            break;
                        }
                    }
                }
                if let Some(cmp_eq) = found_eq
                    && let Some(goal_lit) =
                        self.rewrite_atom(goal, cmp_app, 0, AtomRewrite::Literal(lit), rem)
                    && goal_lit != goal
                    && let Some(ctx_term) =
                        self.rewrite_atom(goal, cmp_app, 0, AtomRewrite::Binder, rem)
                    && let Some(base_ev) =
                        self.prove_in_context(&ctx, goal_lit, splits_left, rem)?
                {
                    let eq_lit_to_cmp = self.symmetry(self.two, cmp_app, lit, cmp_eq);
                    let body = shift(&mut self.arena, ctx_term, 0, 1);
                    return Ok(Some(self.id_elim(
                        self.two,
                        lit,
                        cmp_app,
                        eq_lit_to_cmp,
                        base_ev,
                        body,
                    )));
                }
            }
        }

        // Decompose `goal` (`Sigma`, `tagged_sum`, `Pi`) allowing splits on children.
        if let Some(ev) = self.prove_goal_structural(&ctx, goal, true, splits_left, rem)? {
            return Ok(Some(ev));
        }

        // Case-split an unresolved `Two` expression with dependent `Refl` equality witness.
        if splits_left > 0
            && let Some(atom) = self.pick_two_split_atom(&ctx, goal, rem)
        {
            let shifted_base: Vec<(TermHandle, TermHandle)> = ctx
                .iter()
                .map(|&(t, e)| {
                    (
                        shift(&mut self.arena, t, 0, 1),
                        shift(&mut self.arena, e, 0, 1),
                    )
                })
                .collect();
            let satom = shift(&mut self.arena, atom, 0, 1);
            let sgoal = shift(&mut self.arena, goal, 0, 1);
            let v0 = self.var(0);
            let mut z_hyps = shifted_base.clone();
            z_hyps.push((self.id(self.two, satom, self.two_zero), v0));
            let Some(z_body) = self.prove_in_context(&z_hyps, sgoal, splits_left - 1, rem)? else {
                return Ok(None);
            };
            let mut o_hyps = shifted_base;
            o_hyps.push((self.id(self.two, satom, self.two_one), v0));
            let Some(o_body) = self.prove_in_context(&o_hyps, sgoal, splits_left - 1, rem)? else {
                return Ok(None);
            };
            let z_ty = self.id(self.two, atom, self.two_zero);
            let zb = self.lam(z_ty, z_body);
            let o_ty = self.id(self.two, atom, self.two_one);
            let ob = self.lam(o_ty, o_body);
            let m_eq = self.id(self.two, satom, v0);
            let m_goal = shift(&mut self.arena, goal, 0, 2);
            let m_pi = self.pi(m_eq, m_goal);
            let motive = self.lam(self.two, m_pi);
            let r = self.refl(self.two, atom);
            let elim = self.case_two(motive, zb, ob, atom);
            return Ok(Some(self.app(elim, r)));
        }

        Ok(None)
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
        self.simplify_closed_equations(&mut eqs, &mut rem)?;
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

    fn collect_reachable_handles(&self, root: TermHandle, seen: &mut BTreeSet<u32>) {
        let mut stack = vec![root];
        while let Some(h) = stack.pop() {
            if !seen.insert(h.arena_index()) {
                continue;
            }
            let term = self.arena.get(h);
            if let Some((cs, len, _)) = Self::term_children(&term) {
                for &c in &cs[..len] {
                    stack.push(c);
                }
            }
        }
    }

    fn is_closed_literal(&self, term: TermHandle) -> bool {
        self.closed_math_value(term).is_some()
            || self.arena.structurally_equal(term, self.two_zero)
            || self.arena.structurally_equal(term, self.two_one)
    }

    /// Collapse equations whose right-hand sides fold to closed literals once, so
    /// chained definitions (such as multi-step LCG/arithmetic chains) substitute
    /// directly in O(N) instead of re-expanding and re-folding at every use site.
    fn simplify_closed_equations(
        &mut self,
        eqs: &mut [Equation],
        rem: &mut u64,
    ) -> Result<(), BoundedDenotationError> {
        if eqs.len() < 2 {
            return Ok(());
        }
        let mut closed = vec![false; eqs.len()];
        let mut closed_eqs = Vec::new();
        for (i, eq) in eqs.iter().enumerate() {
            if self.is_closed_literal(eq.to) {
                closed[i] = true;
                closed_eqs.push(*eq);
            }
        }
        for _ in 0..eqs.len() {
            let mut progressed = false;
            for i in 0..eqs.len() {
                if closed[i] {
                    continue;
                }
                let mut local_rem = (*rem).min(MAX_ELABORATION_NODES / 4);
                let Some((expanded, mut reps)) =
                    self.expand_equations(eqs[i].to, &closed_eqs, &mut local_rem)?
                else {
                    continue;
                };
                let Some((norm, norm_reps)) =
                    self.normalize_transport_term(expanded, &mut local_rem)?
                else {
                    continue;
                };
                if !self.is_closed_literal(norm) {
                    continue;
                }
                reps.extend(norm_reps);
                let mut ev = eqs[i].evidence;
                let id_c = shift(&mut self.arena, eqs[i].carrier, 0, 1);
                let id_from = shift(&mut self.arena, eqs[i].from, 0, 1);
                for rep in reps {
                    let id_ctx = self.id(id_c, id_from, rep.context);
                    ev = self.replace_evidence(
                        Replacement {
                            equation: rep.equation,
                            context: id_ctx,
                        },
                        ev,
                        false,
                    );
                }
                eqs[i].to = norm;
                eqs[i].evidence = ev;
                closed[i] = true;
                closed_eqs.push(eqs[i]);
                progressed = true;
            }
            if !progressed {
                break;
            }
        }
        Ok(())
    }

    pub(super) fn expand_equations(
        &mut self,
        mut stmt: TermHandle,
        eqs: &[Equation],
        rem: &mut u64,
    ) -> Result<Option<(TermHandle, Vec<Replacement>)>, BoundedDenotationError> {
        let mut reps = Vec::new();
        let mut reachable = BTreeSet::new();
        self.collect_reachable_handles(stmt, &mut reachable);
        for _ in 0..=eqs.len() {
            let mut changed = false;
            for &eq in eqs.iter().rev() {
                if !reachable.contains(&eq.from.arena_index()) {
                    continue;
                }
                let Some((next, ctx)) = self.replacement_context(stmt, eq, 0, rem)? else {
                    return Ok(None);
                };
                if next != stmt {
                    reps.push(Replacement {
                        equation: eq,
                        context: ctx,
                    });
                    stmt = next;
                    self.collect_reachable_handles(eq.to, &mut reachable);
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
        let mut memo = BTreeMap::new();
        self.replacement_context_memo(orig, eq, depth, rem, &mut memo)
    }

    fn replacement_context_memo(
        &mut self,
        orig: TermHandle,
        eq: Equation,
        depth: u32,
        rem: &mut u64,
        memo: &mut BTreeMap<(u32, u32), (TermHandle, TermHandle)>,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let key = (orig.arena_index(), depth);
        if let Some(&cached) = memo.get(&key) {
            return Ok(Some(cached));
        }
        let Some(r) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = r;
        if orig == eq.from {
            let res = (eq.to, self.var(depth));
            memo.insert(key, res);
            return Ok(Some(res));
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
                let res = (orig, if s == p { orig } else { self.var(s) });
                memo.insert(key, res);
                return Ok(Some(res));
            }
            Term::Constant { .. } | Term::Sort(_) | Term::Two | Term::TwoZero | Term::TwoOne => {
                let res = (orig, orig);
                memo.insert(key, res);
                return Ok(Some(res));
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
            let Some((rw, ctx)) = self.replacement_context_memo(cs[i], eq, d, rem, memo)? else {
                return Ok(None);
            };
            rws[i] = rw;
            ctxs[i] = ctx;
        }
        let res = (
            self.rebuild_term(&term, orig, rws),
            self.rebuild_term(&term, orig, ctxs),
        );
        memo.insert(key, res);
        Ok(Some(res))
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
        loop {
            let mut visited = BTreeSet::new();
            let Some(eq) = self.find_transport_rewrite(stmt, rem, &mut visited)? else {
                break;
            };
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
        visited: &mut BTreeSet<u32>,
    ) -> Result<Option<Equation>, BoundedDenotationError> {
        if !visited.insert(term.arena_index()) {
            return Ok(None);
        }
        let Some(r) = rem.checked_sub(1) else {
            return Ok(None);
        };
        *rem = r;
        let orig = self.arena.get(term);
        if let Some((cs, len, _)) = Self::term_children(&orig) {
            for &child in &cs[..len] {
                if let Some(eq) = self.find_transport_rewrite(child, rem, visited)? {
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
            if self
                .tables
                .integer_theory
                .clamp_laws()
                .is_some_and(|c| c.int_clamp_nonneg == declaration)
                && let Some(v) = self.closed_math_value(argument)
                && self.math_literal(v.clone())? == argument
                && let Some((_, target, evidence)) = self.clamp_nonneg_numeral_eq(&v)?
            {
                let int = self.integer_constant()?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        // Ternary `int_clamp_range` and `int_wrap_range` on closed numerals.
        if let Term::Apply {
            function: f1,
            argument: a1,
        } = self.arena.get(function)
            && let Term::Apply {
                function: head3,
                argument: a0,
            } = self.arena.get(f1)
            && let Term::Constant { declaration, .. } = self.arena.get(head3)
        {
            if self
                .tables
                .integer_theory
                .clamp_laws()
                .is_some_and(|c| c.int_clamp_range == declaration)
                && let (Some(lo), Some(hi), Some(x)) = (
                    self.closed_math_value(a0),
                    self.closed_math_value(a1),
                    self.closed_math_value(argument),
                )
                && self.math_literal(lo.clone())? == a0
                && self.math_literal(hi.clone())? == a1
                && self.math_literal(x.clone())? == argument
                && let Some((_, target, evidence)) = self.clamp_range_numeral_eq(&lo, &hi, &x)?
            {
                let int = self.integer_constant()?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
            if self
                .tables
                .integer_theory
                .div_ops()
                .is_some_and(|d| d.int_wrap_range == declaration)
                && let (Some(lo), Some(mv), Some(x)) = (
                    self.closed_math_value(a0),
                    self.closed_math_value(a1),
                    self.closed_math_value(argument),
                )
                && self.math_literal(lo.clone())? == a0
                && self.math_literal(mv.clone())? == a1
                && self.math_literal(x.clone())? == argument
                && let Some((_, target, evidence)) = self.wrap_range_numeral_eq(&lo, &mv, &x)?
            {
                let int = self.integer_constant()?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: target,
                    evidence,
                }));
            }
        }
        // Closed `int_wrap_range lo modulus x = x` when `lo <= x < lo + modulus`.
        if let Term::Apply {
            function: inner_fn,
            argument: mid_arg,
        } = self.arena.get(function)
            && let Term::Apply {
                function: head3,
                argument: first_arg,
            } = self.arena.get(inner_fn)
            && let Term::Constant {
                declaration: decl3, ..
            } = self.arena.get(head3)
            && self
                .tables
                .integer_theory
                .div_ops()
                .is_some_and(|ops| decl3 == ops.int_wrap_range)
            && let (Some(lo_v), Some(mod_v), Some(x_v)) = (
                self.closed_math_value(first_arg),
                self.closed_math_value(mid_arg),
                self.closed_math_value(argument),
            )
            && !mod_v.is_negative()
            && !mod_v.is_zero()
            && lo_v <= x_v
        {
            let hi_v = lo_v.add(&mod_v);
            if x_v < hi_v
                && let Some(evidence) = self.prove_closed_int_wrap_range_id(
                    &lo_v, &mod_v, &x_v, first_arg, mid_arg, argument,
                )?
            {
                let int = self.integer_constant()?;
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: argument,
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
                    self.derive_closed_binary_eq(bin_op, &lv, &rv, &res, left, right, res_t)?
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
            // Reassociate `(x + c1) + c2` to `x + (c1 + c2)` when both offsets
            // are closed numerals, so the next rewrite step folds `c1 + c2`
            // (and drops `+ 0` if they cancel) without falling back to an
            // unbound primitive decision assumption on `x`.
            if bin_op == BinaryOp::Add
                && self.closed_math_value(right).is_some()
                && let Term::Apply {
                    function: inner_fn,
                    argument: inner_right,
                } = self.arena.get(left)
                && let Term::Apply {
                    function: inner_head,
                    argument: inner_left,
                } = self.arena.get(inner_fn)
                && matches!(
                    self.arena.get(inner_head),
                    Term::Constant { declaration: d, .. } if d == declaration
                )
                && self.closed_math_value(inner_right).is_some()
            {
                let (_, order) = self.ensure_integer_order_laws()?;
                let assoc = self.constant(order.int_add_assoc);
                let evidence = self
                    .arena
                    .apply_arguments(assoc, &[inner_left, inner_right, right]);
                let rhs_sum = self.arena.apply_binary(head, inner_right, right);
                let to = self.arena.apply_binary(head, inner_left, rhs_sum);
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to,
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
        // Closed mathematical division, remainder, and floor division (`int_quot`, `int_rem`, `int_floor_div`).
        if let Some(div_ops) = self.tables.integer_theory.div_ops()
            && (declaration == div_ops.int_quot
                || declaration == div_ops.int_rem
                || declaration == div_ops.int_floor_div)
            && let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
            && !rv.is_zero()
        {
            let int = self.integer_constant()?;
            if declaration == div_ops.int_quot {
                if let Some((_, res_t, evidence)) =
                    self.prove_closed_int_quot(&lv, &rv, left, right)?
                {
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: res_t,
                        evidence,
                    }));
                }
            } else if declaration == div_ops.int_rem {
                if let Some((_, res_t, evidence)) =
                    self.prove_closed_int_rem(&lv, &rv, left, right)?
                {
                    return Ok(Some(Equation {
                        carrier: int,
                        from: term,
                        to: res_t,
                        evidence,
                    }));
                }
            } else if !rv.is_negative()
                && let Some((_, res_t, evidence)) =
                    self.prove_closed_int_floor_div(&lv, &rv, left, right)?
            {
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: res_t,
                    evidence,
                }));
            }
        }
        // Closed nonnegative bitwise AND and OR (`int_and`, `int_or`).
        if let Some(bw_ops) = self.tables.integer_theory.bitwise_ops()
            && (declaration == bw_ops.int_and || declaration == bw_ops.int_or)
            && let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
            && !lv.is_negative()
            && !rv.is_negative()
            && let (Some(lu), Some(ru)) = (lv.to_u128(), rv.to_u128())
        {
            let is_and = declaration == bw_ops.int_and;
            let int = self.integer_constant()?;
            if let Some((res_t, evidence)) =
                self.prove_closed_nonneg_bitwise(is_and, lu, ru, left, right)?
            {
                return Ok(Some(Equation {
                    carrier: int,
                    from: term,
                    to: res_t,
                    evidence,
                }));
            }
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
            if let (Some(lv), Some(rv)) =
                (self.closed_math_value(left), self.closed_math_value(right))
                && let Some(res) = closed_opaque_binary_op_value(op, lv, rv)
            {
                let target = self.math_literal(res)?;
                let eq = self.id(int, term, target);
                let evidence = self.decision(eq)?;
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

    fn closed_literal_order(
        &mut self,
        strict: bool,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !strict && a == b {
            return Ok(Some(self.le_refl(a_t)?));
        }
        if a >= b {
            return Ok(None);
        }
        let (Some(ai), Some(bi)) = (integer_value_of(a), integer_value_of(b)) else {
            return Ok(None);
        };
        let lt = self.literal_order(ai, bi)?;
        Ok(Some(if strict {
            lt
        } else {
            self.le_of_lt(a_t, b_t, lt)?
        }))
    }

    fn int_and_parts(&self, term: TermHandle) -> Option<(TermHandle, TermHandle)> {
        let bw_ops = self.tables.integer_theory.bitwise_ops()?;
        let Term::Apply {
            function,
            argument: right,
        } = self.arena.get(term)
        else {
            return None;
        };
        let Term::Apply {
            function: head,
            argument: left,
        } = self.arena.get(function)
        else {
            return None;
        };
        let Term::Constant { declaration, .. } = self.arena.get(head) else {
            return None;
        };
        (declaration == bw_ops.int_and).then_some((left, right))
    }

    /// Discharge `int_and(x, c) <= r` (or `< r`) when `0 <= c <= r` (`c < r`) and
    /// `l <= int_and(x, c)` (or `<`) when `l <= 0` (`l < 0`) and `0 <= c`,
    /// commuting `int_and(c, x)` via `int_and_comm` when the nonnegative mask is on the left.
    fn bitwise_and_closed_bound_inhabitant(
        &mut self,
        strict: bool,
        l: TermHandle,
        r: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let zero_big = BigInt::from_u64(0);
        if let (Some((al, ar)), Some(rv)) = (self.int_and_parts(l), self.closed_math_value(r)) {
            let mask_side = if let Some(cv) = self.closed_math_value(ar)
                && !cv.is_negative()
            {
                Some((false, al, ar, cv))
            } else if let Some(cv) = self.closed_math_value(al)
                && !cv.is_negative()
            {
                Some((true, ar, al, cv))
            } else {
                None
            };
            if let Some((commuted, other, mask_t, mask_v)) = mask_side
                && let Some(mask_rel_r) =
                    self.closed_literal_order(strict, &mask_v, &rv, mask_t, r)?
            {
                let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                let zero_t = self.math_literal(zero_big.clone())?;
                let Some(zero_le_mask) =
                    self.closed_literal_order(false, &zero_big, &mask_v, zero_t, mask_t)?
                else {
                    return Ok(None);
                };
                let le_head = self.constant(bw_laws.int_and_le_right_any_left);
                let mut and_le_mask = self
                    .arena
                    .apply_arguments(le_head, &[other, mask_t, zero_le_mask]);
                if commuted {
                    let int = self.constant(core.int);
                    let comm_head = self.constant(bw_laws.int_and_comm);
                    let comm_eq = self.arena.apply_binary(comm_head, mask_t, other);
                    let swapped = self.int_and_terms(other, mask_t)?;
                    let sym_eq = self.symmetry(int, l, swapped, comm_eq);
                    and_le_mask =
                        self.ord_subst(false, true, swapped, l, mask_t, sym_eq, and_le_mask)?;
                }
                return self
                    .ord_trans(false, strict, l, mask_t, r, and_le_mask, mask_rel_r)
                    .map(Some);
            }
        }
        if let (Some(lv), Some((al, ar))) = (self.closed_math_value(l), self.int_and_parts(r)) {
            let mask_side = if let Some(cv) = self.closed_math_value(ar)
                && !cv.is_negative()
            {
                Some((false, al, ar, cv))
            } else if let Some(cv) = self.closed_math_value(al)
                && !cv.is_negative()
            {
                Some((true, ar, al, cv))
            } else {
                None
            };
            if let Some((commuted, other, mask_t, mask_v)) = mask_side {
                let zero_t = self.math_literal(zero_big.clone())?;
                if let Some(l_rel_zero) =
                    self.closed_literal_order(strict, &lv, &zero_big, l, zero_t)?
                {
                    let (core, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                    let Some(zero_le_mask) =
                        self.closed_literal_order(false, &zero_big, &mask_v, zero_t, mask_t)?
                    else {
                        return Ok(None);
                    };
                    let nn_head = self.constant(bw_laws.int_and_nonneg_any_left);
                    let mut zero_le_and = self
                        .arena
                        .apply_arguments(nn_head, &[other, mask_t, zero_le_mask]);
                    if commuted {
                        let int = self.constant(core.int);
                        let comm_head = self.constant(bw_laws.int_and_comm);
                        let comm_eq = self.arena.apply_binary(comm_head, mask_t, other);
                        let swapped = self.int_and_terms(other, mask_t)?;
                        let sym_eq = self.symmetry(int, r, swapped, comm_eq);
                        zero_le_and =
                            self.ord_subst(false, false, swapped, r, zero_t, sym_eq, zero_le_and)?;
                    }
                    return self
                        .ord_trans(strict, false, l, zero_t, r, l_rel_zero, zero_le_and)
                        .map(Some);
                }
            }
        }
        Ok(None)
    }

    /// Derive `Id Int (op a_t b_t) res_t` in the kernel via `rem_eval_*_big`
    /// whenever all three values fit within literal-bit budget and match their
    /// canonical `math_literal` definitions, falling back to
    /// `numeral_binary_equation_big` only for opaque oversized closed values.
    fn derive_closed_binary_eq(
        &mut self,
        op: BinaryOp,
        l: &BigInt,
        r: &BigInt,
        res: &BigInt,
        lt: TermHandle,
        rt: TermHandle,
        rest: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if op.eval_big(l, r) != *res {
            return Ok(None);
        }
        if closed_predicates::PredicateBudget::admits_literal_bits(l.bit_length())
            && closed_predicates::PredicateBudget::admits_literal_bits(r.bit_length())
            && closed_predicates::PredicateBudget::admits_literal_bits(res.bit_length())
            && self.math_literal(l.clone())? == lt
            && self.math_literal(r.clone())? == rt
            && self.math_literal(res.clone())? == rest
        {
            let ev = match op {
                BinaryOp::Add => self.rem_eval_add_big(l, r)?,
                BinaryOp::Sub => self.rem_eval_sub_big(l, r)?,
                BinaryOp::Mul => self.rem_eval_mul_big(l, r)?,
            };
            return Ok(Some(ev));
        }
        self.numeral_binary_equation_big(op, l.clone(), r.clone(), res.clone(), lt, rt, rest)
    }

    fn prove_closed_mul_term_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle, TermHandle)>, BoundedDenotationError> {
        let prod = a.mul(b);
        if !closed_predicates::PredicateBudget::admits_literal_bits(prod.bit_length()) {
            return Ok(None);
        }
        let prod_t = self.math_literal(prod.clone())?;
        let mul_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
        let Some(eq) =
            self.derive_closed_binary_eq(BinaryOp::Mul, a, b, &prod, a_t, b_t, prod_t)?
        else {
            return Ok(None);
        };
        Ok(Some((prod, prod_t, mul_t, eq)))
    }

    fn prove_closed_step_mul_eq(
        &mut self,
        add: bool,
        q: &BigInt,
        b: &BigInt,
        q_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle, TermHandle)>, BoundedDenotationError> {
        let one_big = BigInt::from_u64(1);
        let one_t = self.math_literal(one_big.clone())?;
        let step_v = if add {
            q.add(&one_big)
        } else {
            q.sub(&one_big)
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(step_v.bit_length()) {
            return Ok(None);
        }
        let step_t = self.math_literal(step_v.clone())?;
        let step_op = if add { BinaryOp::Add } else { BinaryOp::Sub };
        let step_expr = self.binary_terms(step_op, q_t, one_t)?;
        let Some(eq_step) =
            self.derive_closed_binary_eq(step_op, q, &one_big, &step_v, q_t, one_t, step_t)?
        else {
            return Ok(None);
        };
        let Some((prod, prod_t, step_b_t, eq_mul)) =
            self.prove_closed_mul_term_eq(&step_v, b, step_t, b_t)?
        else {
            return Ok(None);
        };
        let int = self.integer_constant()?;
        let mul_pos = self.binary_op_position(BinaryOp::Mul)?;
        let mul_head = self.constant(mul_pos);
        let expr_b_t = self.binary_terms(BinaryOp::Mul, step_expr, b_t)?;
        let eq_b_refl = self.refl(int, b_t);
        let (_, eq_cong) = self.source_binary_congruence(
            int, mul_head, expr_b_t, step_expr, b_t, step_t, eq_step, b_t, eq_b_refl,
        )?;
        let full_eq = self.transitivity(int, expr_b_t, step_b_t, prod_t, eq_cong, eq_mul);
        Ok(Some((prod, prod_t, expr_b_t, full_eq)))
    }

    /// Derive `Id Int (int_quot a_t b_t) q_t` from checked `IntegerDivLaws` bounds and `int_le_antisym`.
    fn prove_closed_int_quot(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((q, _)) = a.div_rem(b) else {
            return Ok(None);
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(q.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let zero_big = BigInt::from_u64(0);
        let one_big = BigInt::from_u64(1);
        let neg_one_big = BigInt::from_i64(-1);
        let zero_t = self.math_literal(zero_big.clone())?;
        let one_t = self.math_literal(one_big.clone())?;
        let neg_one_t = self.math_literal(neg_one_big.clone())?;
        let q_t = self.math_literal(q.clone())?;
        let quot_t = self.int_quot_terms(a_t, b_t)?;

        let (le_upper, le_lower) = if !b.is_negative() {
            let Some(one_le_b) = self.closed_literal_order(false, &one_big, b, one_t, b_t)? else {
                return Ok(None);
            };
            let le_upper = if !a.is_negative() && !a.is_zero() {
                let Some(zero_le_q) =
                    self.closed_literal_order(false, &zero_big, &q, zero_t, q_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(true, &q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_lt_prod) = self.closed_literal_order(true, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, expr_t, prod_t, eq_expr);
                let a_lt_expr = self.ord_subst(true, false, prod_t, expr_t, a_t, sym, a_lt_prod)?;
                let head = self.constant(div_laws.int_quot_bound_pos_upper_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, zero_le_q, one_le_b, a_lt_expr])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_le_prod) = self.closed_literal_order(false, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, mul_t, prod_t, eq_mul);
                let a_le_mul = self.ord_subst(false, false, prod_t, mul_t, a_t, sym, a_le_prod)?;
                let head = self.constant(div_laws.int_quot_bound_pos_upper);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, one_le_b, a_le_mul])
            };
            let le_lower = if a.is_negative() {
                let Some(q_le_zero) =
                    self.closed_literal_order(false, &q, &zero_big, q_t, zero_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(false, &q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_lt_a) = self.closed_literal_order(true, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, expr_t, prod_t, eq_expr);
                let expr_lt_a = self.ord_subst(true, true, prod_t, expr_t, a_t, sym, prod_lt_a)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, q_le_zero, one_le_b, expr_lt_a])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_le_a) = self.closed_literal_order(false, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, mul_t, prod_t, eq_mul);
                let mul_le_a = self.ord_subst(false, true, prod_t, mul_t, a_t, sym, prod_le_a)?;
                let head = self.constant(div_laws.int_quot_bound_pos_lower);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, one_le_b, mul_le_a])
            };
            (le_upper, le_lower)
        } else {
            let Some(b_le_neg1) =
                self.closed_literal_order(false, b, &neg_one_big, b_t, neg_one_t)?
            else {
                return Ok(None);
            };
            let le_upper = if a.is_negative() {
                let Some(zero_le_q) =
                    self.closed_literal_order(false, &zero_big, &q, zero_t, q_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(true, &q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_lt_a) = self.closed_literal_order(true, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, expr_t, prod_t, eq_expr);
                let expr_lt_a = self.ord_subst(true, true, prod_t, expr_t, a_t, sym, prod_lt_a)?;
                let head = self.constant(div_laws.int_quot_bound_neg_upper_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, zero_le_q, b_le_neg1, expr_lt_a])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(prod_le_a) = self.closed_literal_order(false, &prod, a, prod_t, a_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, mul_t, prod_t, eq_mul);
                let mul_le_a = self.ord_subst(false, true, prod_t, mul_t, a_t, sym, prod_le_a)?;
                let head = self.constant(div_laws.int_quot_bound_neg_upper);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, b_le_neg1, mul_le_a])
            };
            let le_lower = if !a.is_negative() && !a.is_zero() {
                let Some(q_le_zero) =
                    self.closed_literal_order(false, &q, &zero_big, q_t, zero_t)?
                else {
                    return Ok(None);
                };
                let Some((prod, prod_t, expr_t, eq_expr)) =
                    self.prove_closed_step_mul_eq(false, &q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_lt_prod) = self.closed_literal_order(true, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, expr_t, prod_t, eq_expr);
                let a_lt_expr = self.ord_subst(true, false, prod_t, expr_t, a_t, sym, a_lt_prod)?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower_strict);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, q_le_zero, b_le_neg1, a_lt_expr])
            } else {
                let Some((prod, prod_t, mul_t, eq_mul)) =
                    self.prove_closed_mul_term_eq(&q, b, q_t, b_t)?
                else {
                    return Ok(None);
                };
                let Some(a_le_prod) = self.closed_literal_order(false, a, &prod, a_t, prod_t)?
                else {
                    return Ok(None);
                };
                let sym = self.symmetry(int, mul_t, prod_t, eq_mul);
                let a_le_mul = self.ord_subst(false, false, prod_t, mul_t, a_t, sym, a_le_prod)?;
                let head = self.constant(div_laws.int_quot_bound_neg_lower);
                self.arena
                    .apply_arguments(head, &[b_t, a_t, q_t, b_le_neg1, a_le_mul])
            };
            (le_upper, le_lower)
        };
        let antisym = self.constant(order.int_le_antisym);
        let eq = self
            .arena
            .apply_arguments(antisym, &[quot_t, q_t, le_upper, le_lower]);
        Ok(Some((q, q_t, eq)))
    }

    /// Derive `Id Int (int_rem a_t b_t) r_t` from `int_quot_rem_eq`, `prove_closed_int_quot`,
    /// `int_add_comm`, and `int_sub_add_cancel_right`.
    pub(super) fn prove_closed_int_rem(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((q, r)) = a.div_rem(b) else {
            return Ok(None);
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(r.bit_length()) {
            return Ok(None);
        }
        let Some((_, q_t, eq_quot)) = self.prove_closed_int_quot(a, b, a_t, b_t)? else {
            return Ok(None);
        };
        let Some((qb, qb_t, q_mul_b, eq_qb)) = self.prove_closed_mul_term_eq(&q, b, q_t, b_t)?
        else {
            return Ok(None);
        };
        let r_t = self.math_literal(r.clone())?;
        let Some(eq_sub_r) =
            self.derive_closed_binary_eq(BinaryOp::Sub, a, &qb, &r, a_t, qb_t, r_t)?
        else {
            return Ok(None);
        };
        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let (_, _, bin_add) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let add_head = self.constant(core.int_add);
        let mul_head = self.constant(core.int_mul);
        let sub_head = self.constant(core.int_sub);
        let quot_t = self.int_quot_terms(a_t, b_t)?;
        let rem_t = self.int_rem_terms(a_t, b_t)?;
        let quot_mul_b = self.binary_terms(BinaryOp::Mul, quot_t, b_t)?;
        let refl_b = self.refl(int, b_t);
        let (_, eq_mul_cong) = self.source_binary_congruence(
            int, mul_head, quot_mul_b, quot_t, b_t, q_t, eq_quot, b_t, refl_b,
        )?;
        let eq_quot_mul_qb = self.transitivity(int, quot_mul_b, q_mul_b, qb_t, eq_mul_cong, eq_qb);

        let sum_orig = self.binary_terms(BinaryOp::Add, quot_mul_b, rem_t)?;
        let sum_qb_rem = self.binary_terms(BinaryOp::Add, qb_t, rem_t)?;
        let sum_rem_qb = self.binary_terms(BinaryOp::Add, rem_t, qb_t)?;
        let refl_rem = self.refl(int, rem_t);
        let (_, eq_sum_cong) = self.source_binary_congruence(
            int,
            add_head,
            sum_orig,
            quot_mul_b,
            rem_t,
            qb_t,
            eq_quot_mul_qb,
            rem_t,
            refl_rem,
        )?;
        let qr_head = self.constant(div_laws.int_quot_rem_eq);
        let eq_qr = self.arena.apply_binary(qr_head, a_t, b_t);
        let eq_sum_sym = self.symmetry(int, sum_orig, sum_qb_rem, eq_sum_cong);
        let eq_qb_rem_a = self.transitivity(int, sum_qb_rem, sum_orig, a_t, eq_sum_sym, eq_qr);
        let comm_head = self.constant(order.int_add_comm);
        let eq_comm = self.arena.apply_binary(comm_head, rem_t, qb_t);
        let eq_rem_qb_a = self.transitivity(int, sum_rem_qb, sum_qb_rem, a_t, eq_comm, eq_qb_rem_a);

        let sub_lhs = self.binary_terms(BinaryOp::Sub, sum_rem_qb, qb_t)?;
        let sub_rhs = self.binary_terms(BinaryOp::Sub, a_t, qb_t)?;
        let refl_qb = self.refl(int, qb_t);
        let (_, eq_sub_cong) = self.source_binary_congruence(
            int,
            sub_head,
            sub_lhs,
            sum_rem_qb,
            qb_t,
            a_t,
            eq_rem_qb_a,
            qb_t,
            refl_qb,
        )?;
        let cancel_head = self.constant(bin_add.int_sub_add_cancel_right);
        let eq_cancel = self.arena.apply_binary(cancel_head, rem_t, qb_t);
        let eq_cancel_sym = self.symmetry(int, sub_lhs, rem_t, eq_cancel);
        let eq_rem_sub_rhs =
            self.transitivity(int, rem_t, sub_lhs, sub_rhs, eq_cancel_sym, eq_sub_cong);
        let eq_final = self.transitivity(int, rem_t, sub_rhs, r_t, eq_rem_sub_rhs, eq_sub_r);
        Ok(Some((r, r_t, eq_final)))
    }

    /// Derive `Id Int (int_floor_div a_t b_t) k_t` for `b > 0` from `IntegerFloorDivLaws` + `int_le_antisym`.
    fn prove_closed_int_floor_div(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        a_t: TermHandle,
        b_t: TermHandle,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let Some((q_trunc, r_trunc)) = a.div_rem(b) else {
            return Ok(None);
        };
        let one_big = BigInt::from_u64(1);
        let k = if r_trunc.is_negative() {
            q_trunc.sub(&one_big)
        } else {
            q_trunc
        };
        if !closed_predicates::PredicateBudget::admits_literal_bits(k.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, floor_laws) = self.integer_floor_div_laws()?;
        let int = self.constant(core.int);
        let zero_big = BigInt::from_u64(0);
        let zero_t = self.math_literal(zero_big.clone())?;
        let Some(zero_lt_b) = self.closed_literal_order(true, &zero_big, b, zero_t, b_t)? else {
            return Ok(None);
        };
        let k_t = self.math_literal(k.clone())?;
        let fd_t = self.floor_div_term(a_t, b_t)?;

        let Some((kb, kb_t, kb_mul, eq_kb)) = self.prove_closed_mul_term_eq(&k, b, k_t, b_t)?
        else {
            return Ok(None);
        };
        let Some(kb_le_a) = self.closed_literal_order(false, &kb, a, kb_t, a_t)? else {
            return Ok(None);
        };
        let sym_kb = self.symmetry(int, kb_mul, kb_t, eq_kb);
        let mul_le_a = self.ord_subst(false, true, kb_t, kb_mul, a_t, sym_kb, kb_le_a)?;
        let low_head = self.constant(floor_laws.int_floor_div_lower);
        let k_le_fd = self
            .arena
            .apply_arguments(low_head, &[a_t, b_t, k_t, zero_lt_b, mul_le_a]);

        let Some((k1b, k1b_t, k1b_expr, eq_k1b)) =
            self.prove_closed_step_mul_eq(true, &k, b, k_t, b_t)?
        else {
            return Ok(None);
        };
        let Some(a_lt_k1b) = self.closed_literal_order(true, a, &k1b, a_t, k1b_t)? else {
            return Ok(None);
        };
        let sym_k1b = self.symmetry(int, k1b_expr, k1b_t, eq_k1b);
        let a_lt_expr = self.ord_subst(true, false, k1b_t, k1b_expr, a_t, sym_k1b, a_lt_k1b)?;
        let up_head = self.constant(floor_laws.int_floor_div_upper);
        let fd_le_k = self
            .arena
            .apply_arguments(up_head, &[a_t, b_t, k_t, zero_lt_b, a_lt_expr]);

        let antisym = self.constant(order.int_le_antisym);
        let eq = self
            .arena
            .apply_arguments(antisym, &[fd_t, k_t, fd_le_k, k_le_fd]);
        Ok(Some((k, k_t, eq)))
    }

    fn prove_closed_int_wrap_range_id(
        &mut self,
        lo: &BigInt,
        modulus: &BigInt,
        x: &BigInt,
        lo_t: TermHandle,
        mod_t: TermHandle,
        x_t: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let hi = lo.add(modulus);
        if !closed_predicates::PredicateBudget::admits_literal_bits(hi.bit_length()) {
            return Ok(None);
        }
        let hi_t = self.math_literal(hi.clone())?;
        let Some(lo_le_x) = self.closed_literal_order(false, lo, x, lo_t, x_t)? else {
            return Ok(None);
        };
        let Some(x_lt_hi) = self.closed_literal_order(true, x, &hi, x_t, hi_t)? else {
            return Ok(None);
        };
        let Some(eq_add) = self.numeral_binary_equation_big(
            BinaryOp::Add,
            lo.clone(),
            modulus.clone(),
            hi,
            lo_t,
            mod_t,
            hi_t,
        )?
        else {
            return Ok(None);
        };
        let (core, _, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);
        let sum_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let sym_add = self.symmetry(int, sum_t, hi_t, eq_add);
        let x_lt_sum = self.ord_subst(true, false, hi_t, sum_t, x_t, sym_add, x_lt_hi)?;
        let head = self.constant(wrap_laws.int_wrap_range_id);
        Ok(Some(self.arena.apply_arguments(
            head,
            &[lo_t, mod_t, x_t, lo_le_x, x_lt_sum],
        )))
    }

    /// Derive `Id Int (int_{and,or} left right) res_t` for nonnegative `u128` literals
    /// using checked `IntegerBitwiseLaws` step lemmas with zero assumptions.
    fn prove_closed_nonneg_bitwise(
        &mut self,
        is_and: bool,
        a: u128,
        b: u128,
        left_t: TermHandle,
        right_t: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let res = if is_and { a & b } else { a | b };
        let res_big = BigInt::from_u128(res);
        if !closed_predicates::PredicateBudget::admits_literal_bits(res_big.bit_length()) {
            return Ok(None);
        }
        let (core, order, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        let zero = self.binary_term(false, 0)?;
        let res_t = self.math_literal(res_big)?;

        let applied_u128 = |s: &mut Self, v: u128| -> Result<TermHandle, BoundedDenotationError> {
            let mut cur = zero;
            if v == 0 {
                return Ok(cur);
            }
            let bits = 128 - v.leading_zeros();
            for shift_idx in (0..bits).rev() {
                let bit = ((v >> shift_idx) & 1) != 0;
                cur = s.app(if bit { odd } else { dbl }, cur);
            }
            Ok(cur)
        };
        let nonneg_u128 = |s: &mut Self, v: u128| -> Result<TermHandle, BoundedDenotationError> {
            let mut cur_t = zero;
            let mut cur_h = s.le_refl(zero)?;
            if v == 0 {
                return Ok(cur_h);
            }
            let bits = 128 - v.leading_zeros();
            for shift_idx in (0..bits).rev() {
                let bit = ((v >> shift_idx) & 1) != 0;
                let next_t = s.app(if bit { odd } else { dbl }, cur_t);
                let eq_next = s.refl(int, next_t);
                let decl = if bit {
                    bw_laws.int_odd_nonneg
                } else {
                    bw_laws.int_double_nonneg
                };
                let head = s.constant(decl);
                cur_h = s
                    .arena
                    .apply_arguments(head, &[cur_t, next_t, eq_next, cur_h]);
                cur_t = next_t;
            }
            Ok(cur_h)
        };

        let eq = if a == 0 {
            let head = self.constant(if is_and {
                bw_laws.int_and_zero_left
            } else {
                bw_laws.int_or_zero_left
            });
            self.app(head, right_t)
        } else if b == 0 {
            let head = self.constant(if is_and {
                bw_laws.int_and_zero_right
            } else {
                bw_laws.int_or_zero_right
            });
            self.app(head, left_t)
        } else {
            let mut a_bits = Vec::new();
            let mut b_bits = Vec::new();
            let (mut ta, mut tb) = (a, b);
            while ta > 0 && tb > 0 {
                a_bits.push((ta & 1) != 0);
                b_bits.push((tb & 1) != 0);
                ta >>= 1;
                tb >>= 1;
            }
            let mut cur_res = if is_and { ta & tb } else { ta | tb };
            let mut a_hi_t = applied_u128(self, ta)?;
            let mut b_hi_t = applied_u128(self, tb)?;
            let mut res_hi_t = applied_u128(self, cur_res)?;
            let mut cur_ha = nonneg_u128(self, ta)?;
            let mut cur_hb = nonneg_u128(self, tb)?;
            let mut cur_eq = if ta == 0 {
                let head = self.constant(if is_and {
                    bw_laws.int_and_zero_left
                } else {
                    bw_laws.int_or_zero_left
                });
                self.app(head, b_hi_t)
            } else {
                let head = self.constant(if is_and {
                    bw_laws.int_and_zero_right
                } else {
                    bw_laws.int_or_zero_right
                });
                self.app(head, a_hi_t)
            };
            for (a_odd, b_odd) in a_bits.into_iter().rev().zip(b_bits.into_iter().rev()) {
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
                let step_decl = match (is_and, a_odd, b_odd) {
                    (true, false, false) => bw_laws.int_and_double_double,
                    (true, false, true) => bw_laws.int_and_double_odd,
                    (true, true, false) => bw_laws.int_and_odd_double,
                    (true, true, true) => bw_laws.int_and_odd_odd,
                    (false, false, false) => bw_laws.int_or_double_double,
                    (false, false, true) => bw_laws.int_or_double_odd,
                    (false, true, false) => bw_laws.int_or_odd_double,
                    (false, true, true) => bw_laws.int_or_odd_odd,
                };
                let step_head = self.constant(step_decl);
                cur_eq = self.arena.apply_arguments(
                    step_head,
                    &[
                        next_a_t, next_b_t, next_res_t, a_hi_t, b_hi_t, res_hi_t, eq_a, eq_b, eq_r,
                        cur_ha, cur_hb, cur_eq,
                    ],
                );
                let na_head = self.constant(if a_odd {
                    bw_laws.int_odd_nonneg
                } else {
                    bw_laws.int_double_nonneg
                });
                let nb_head = self.constant(if b_odd {
                    bw_laws.int_odd_nonneg
                } else {
                    bw_laws.int_double_nonneg
                });
                cur_ha = self
                    .arena
                    .apply_arguments(na_head, &[a_hi_t, next_a_t, eq_a, cur_ha]);
                cur_hb = self
                    .arena
                    .apply_arguments(nb_head, &[b_hi_t, next_b_t, eq_b, cur_hb]);
                a_hi_t = next_a_t;
                b_hi_t = next_b_t;
                res_hi_t = next_res_t;
                cur_res = next_res;
            }
            cur_eq
        };
        Ok(Some((res_t, eq)))
    }

    /// Discharge a `Two` equality goal from a conjunction (`Sigma`) of integer relations
    /// and/or `Two` equalities by converting each conjunct into `Id Two` rewrite equations
    /// and reducing the rewritten boolean goal.
    fn conjunction_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let mut leaves = Vec::new();
        let mut stack = vec![(prem, ev)];
        while let Some((ty, term)) = stack.pop() {
            if let Term::Sigma { domain, codomain } = self.arena.get(ty)
                && !self.occurs_free(codomain, 0)
            {
                let f = self.fst(term);
                let s = self.snd(term);
                stack.push((codomain, s));
                stack.push((domain, f));
            } else {
                leaves.push((ty, term));
            }
        }
        if leaves.len() < 2 {
            return Ok(None);
        }
        let two = self.two;
        let mut eqs: Vec<Equation> = Vec::new();
        let mut push_eq = |from: TermHandle, to: TermHandle, evidence: TermHandle| {
            if from != to && !eqs.iter().any(|e| e.from == from) {
                eqs.push(Equation {
                    carrier: two,
                    from,
                    to,
                    evidence,
                });
            }
        };
        let is_two_lit = |s: &Self, t: TermHandle| {
            s.arena.structurally_equal(t, s.two_zero) || s.arena.structurally_equal(t, s.two_one)
        };
        for &(lty, lev) in &leaves {
            if let Some((c, a, b)) = self.identity_parts(lty)
                && self.arena.structurally_equal(c, self.two)
            {
                if is_two_lit(self, b) && !is_two_lit(self, a) {
                    push_eq(a, b, lev);
                } else if is_two_lit(self, a) && !is_two_lit(self, b) {
                    let rev = self.symmetry(self.two, a, b, lev);
                    push_eq(b, a, rev);
                } else {
                    push_eq(a, b, lev);
                }
                continue;
            }
            if let Some(rel) = self.integer_relation(lty) {
                let Some(ops) = self.tables.integer_theory.compare_ops() else {
                    continue;
                };
                match rel {
                    IntegerRelation::Equality { left, right } => {
                        let (_, _, _, cmp) = self.integer_compare_laws()?;
                        let eq_head = self.constant(ops.int_eq_bool);
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let to_eq = self.constant(ops.int_eq_to_eq_bool_true);
                        let to_le = self.constant(cmp.int_le_to_le_bool_true);
                        let to_nlt = self.constant(cmp.int_le_to_lt_bool_false);
                        let int = self.integer_constant()?;
                        let rev = self.symmetry(int, left, right, lev);
                        let le_lr = self.le_of_eq(left, right, lev)?;
                        let le_rl = self.le_of_eq(right, left, rev)?;
                        let e_eq_lr = self.arena.apply_arguments(to_eq, &[left, right, lev]);
                        let e_eq_rl = self.arena.apply_arguments(to_eq, &[right, left, rev]);
                        let e_le_lr = self.arena.apply_arguments(to_le, &[left, right, le_lr]);
                        let e_le_rl = self.arena.apply_arguments(to_le, &[right, left, le_rl]);
                        let e_lt_lr = self.arena.apply_arguments(to_nlt, &[left, right, le_rl]);
                        let e_lt_rl = self.arena.apply_arguments(to_nlt, &[right, left, le_lr]);
                        let eq_lr = self.arena.apply_binary(eq_head, left, right);
                        let eq_rl = self.arena.apply_binary(eq_head, right, left);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let le_rl_t = self.arena.apply_binary(le_head, right, left);
                        let lt_lr_t = self.arena.apply_binary(lt_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        push_eq(eq_lr, self.two_one, e_eq_lr);
                        push_eq(eq_rl, self.two_one, e_eq_rl);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(le_rl_t, self.two_one, e_le_rl);
                        push_eq(lt_lr_t, self.two_zero, e_lt_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                    }
                    IntegerRelation::LessThan { left, right } => {
                        let (_, _, ops, cmp) = self.integer_compare_laws()?;
                        let eq_head = self.constant(ops.int_eq_bool);
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let lt_true = self.constant(cmp.int_lt_to_lt_bool_true);
                        let le_false = self.constant(cmp.int_lt_to_le_bool_false);
                        let le_true = self.constant(cmp.int_le_to_le_bool_true);
                        let lt_false = self.constant(cmp.int_le_to_lt_bool_false);
                        let ne_false = self.constant(cmp.int_ne_to_eq_bool_false);
                        let le_lr = self.le_of_lt(left, right, lev)?;
                        let ne_lr = self.pair(self.two_zero, lev);
                        let ne_rl = self.pair(self.two_one, lev);
                        let e_lt_lr = self.arena.apply_arguments(lt_true, &[left, right, lev]);
                        let e_le_rl = self.arena.apply_arguments(le_false, &[right, left, lev]);
                        let e_le_lr = self.arena.apply_arguments(le_true, &[left, right, le_lr]);
                        let e_lt_rl = self.arena.apply_arguments(lt_false, &[right, left, le_lr]);
                        let e_eq_lr = self.arena.apply_arguments(ne_false, &[left, right, ne_lr]);
                        let e_eq_rl = self.arena.apply_arguments(ne_false, &[right, left, ne_rl]);
                        let lt_lr_t = self.arena.apply_binary(lt_head, left, right);
                        let le_rl_t = self.arena.apply_binary(le_head, right, left);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        let eq_lr_t = self.arena.apply_binary(eq_head, left, right);
                        let eq_rl_t = self.arena.apply_binary(eq_head, right, left);
                        push_eq(lt_lr_t, self.two_one, e_lt_lr);
                        push_eq(le_rl_t, self.two_zero, e_le_rl);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                        push_eq(eq_lr_t, self.two_zero, e_eq_lr);
                        push_eq(eq_rl_t, self.two_zero, e_eq_rl);
                    }
                    IntegerRelation::LessOrEqual { left, right } => {
                        let (_, _, ops, cmp) = self.integer_compare_laws()?;
                        let le_head = self.constant(ops.int_le_bool);
                        let lt_head = self.constant(ops.int_lt_bool);
                        let le_true = self.constant(cmp.int_le_to_le_bool_true);
                        let lt_false = self.constant(cmp.int_le_to_lt_bool_false);
                        let e_le_lr = self.arena.apply_arguments(le_true, &[left, right, lev]);
                        let e_lt_rl = self.arena.apply_arguments(lt_false, &[right, left, lev]);
                        let le_lr_t = self.arena.apply_binary(le_head, left, right);
                        let lt_rl_t = self.arena.apply_binary(lt_head, right, left);
                        push_eq(le_lr_t, self.two_one, e_le_lr);
                        push_eq(lt_rl_t, self.two_zero, e_lt_rl);
                    }
                }
                continue;
            }
            if let Some((_, z, o)) = self.tagged_sum_parts(lty)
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
                let eq_head = self.constant(ops.int_eq_bool);
                let ne_false = self.constant(cmp.int_ne_to_eq_bool_false);
                let swapped = self.swap_tagged_sum(z, o, lev);
                let e_eq_lr = self.arena.apply_arguments(ne_false, &[zl, zr, lev]);
                let e_eq_rl = self.arena.apply_arguments(ne_false, &[zr, zl, swapped]);
                let eq_lr_t = self.arena.apply_binary(eq_head, zl, zr);
                let eq_rl_t = self.arena.apply_binary(eq_head, zr, zl);
                push_eq(eq_lr_t, self.two_zero, e_eq_lr);
                push_eq(eq_rl_t, self.two_zero, e_eq_rl);
            }
        }
        if eqs.is_empty() {
            return Ok(None);
        }
        let mut rem = MAX_ELABORATION_NODES;
        let Some((rewritten, reps)) = self.expand_equations(goal, &eqs, &mut rem)? else {
            return Ok(None);
        };
        let Some(mut res) = (if let Some(inh) = self.boolean_leaf_inhabitant(rewritten, &mut rem)? {
            Some(inh)
        } else {
            let triv = self.id(self.two, self.two_one, self.two_one);
            let triv_ev = self.refl(self.two, self.two_one);
            self.boolean_goal_transport(triv, rewritten, triv_ev, true)?
        }) else {
            return Ok(None);
        };
        for rep in reps.into_iter().rev() {
            res = self.replace_evidence(rep, res, true);
        }
        Ok(Some(res))
    }

    /// Constructively convert `(domain -> Empty | Id Two 0 1)` into `Id Two expr lit`
    /// by case-splitting `expr : Two` with a convoy equality and discharging `domain`
    /// from `Id Two expr (!lit)` in the refuted branch.
    fn negated_proposition_to_two(
        &mut self,
        prem: TermHandle,
        goal: TermHandle,
        ev: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Term::Pi { domain, codomain } = self.arena.get(prem) else {
            return Ok(None);
        };
        if self.occurs_free(codomain, 0) {
            return Ok(None);
        }
        let cod_is_empty = matches!(self.arena.get(codomain), Term::Empty);
        let cod_is_zero_eq_one = self.identity_parts(codomain).is_some_and(|(fc, fl, fr)| {
            self.arena.structurally_equal(fc, self.two)
                && self.arena.structurally_equal(fl, self.two_zero)
                && self.arena.structurally_equal(fr, self.two_one)
        });
        if !cod_is_empty && !cod_is_zero_eq_one {
            return Ok(None);
        }
        let Some((gc, gl, gr)) = self.identity_parts(goal) else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(gc, self.two) {
            return Ok(None);
        }
        let (expr, want_one, lit_on_left) = if self.arena.structurally_equal(gr, self.two_zero) {
            (gl, false, false)
        } else if self.arena.structurally_equal(gr, self.two_one) {
            (gl, true, false)
        } else if self.arena.structurally_equal(gl, self.two_zero) {
            (gr, false, true)
        } else if self.arena.structurally_equal(gl, self.two_one) {
            (gr, true, true)
        } else {
            return Ok(None);
        };
        let want_lit = if want_one {
            self.two_one
        } else {
            self.two_zero
        };
        let other_lit = if want_one {
            self.two_zero
        } else {
            self.two_one
        };
        let hyp_ty = self.id(self.two, expr, other_lit);
        let hyp_ty_shifted = shift(&mut self.arena, hyp_ty, 0, 1);
        let domain_shifted = shift(&mut self.arena, domain, 0, 1);
        let h_var = self.var(0);
        let Some(dom_ev) =
            self.boolean_goal_transport(hyp_ty_shifted, domain_shifted, h_var, false)?
        else {
            return Ok(None);
        };
        let ev_shifted = shift(&mut self.arena, ev, 0, 1);
        let absurd = self.app(ev_shifted, dom_ev);
        let refuted_goal = if lit_on_left {
            self.id(self.two, want_lit, other_lit)
        } else {
            self.id(self.two, other_lit, want_lit)
        };
        let refuted_body = if cod_is_empty {
            self.empty_elim(refuted_goal, absurd)
        } else {
            self.two_identity_discriminant(self.two_zero, self.two_one, refuted_goal, false, absurd)
        };
        let refuted_branch = self.lam(hyp_ty, refuted_body);
        let ok_hyp_ty = self.id(self.two, expr, want_lit);
        let ok_body = self.refl(self.two, want_lit);
        let ok_branch = self.lam(ok_hyp_ty, ok_body);
        let (zb, ob) = if want_one {
            (refuted_branch, ok_branch)
        } else {
            (ok_branch, refuted_branch)
        };
        let t0 = self.var(0);
        let t1 = self.var(1);
        let s_expr = shift(&mut self.arena, expr, 0, 1);
        let h_motive_ty = self.id(self.two, s_expr, t0);
        let g_motive_ty = if lit_on_left {
            self.id(self.two, want_lit, t1)
        } else {
            self.id(self.two, t1, want_lit)
        };
        let m_body = self.pi(h_motive_ty, g_motive_ty);
        let motive = self.lam(self.two, m_body);
        let elim = self.case_two(motive, zb, ob, expr);
        let refl_expr = self.refl(self.two, expr);
        Ok(Some(self.app(elim, refl_expr)))
    }
}

fn closed_opaque_binary_op_value(op: IntegerOperation, lv: BigInt, rv: BigInt) -> Option<BigInt> {
    let scalar = match op {
        IntegerOperation::Arith(
            policy @ (ArithPolicy::Wrapping | ArithPolicy::Saturating),
            kind @ (ArithKind::Add | ArithKind::Sub | ArithKind::Mul),
            ty,
        ) => {
            let l = Box::new(ScalarTerm::integer_literal(ty, lv).ok()?);
            let r = Box::new(ScalarTerm::integer_literal(ty, rv).ok()?);
            match (policy, kind) {
                (ArithPolicy::Wrapping, ArithKind::Add) => ScalarTerm::WrappingIntegerAdd {
                    scalar_type: ty,
                    left: l,
                    right: r,
                },
                (ArithPolicy::Wrapping, ArithKind::Sub) => ScalarTerm::WrappingIntegerSubtract {
                    scalar_type: ty,
                    left: l,
                    right: r,
                },
                (ArithPolicy::Wrapping, ArithKind::Mul) => ScalarTerm::WrappingIntegerMultiply {
                    scalar_type: ty,
                    left: l,
                    right: r,
                },
                (ArithPolicy::Saturating, ArithKind::Add) => ScalarTerm::SaturatingIntegerAdd {
                    scalar_type: ty,
                    left: l,
                    right: r,
                },
                (ArithPolicy::Saturating, ArithKind::Sub) => {
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type: ty,
                        left: l,
                        right: r,
                    }
                }
                (ArithPolicy::Saturating, ArithKind::Mul) => {
                    ScalarTerm::SaturatingIntegerMultiply {
                        scalar_type: ty,
                        left: l,
                        right: r,
                    }
                }
                _ => return None,
            }
        }
        IntegerOperation::Shift(
            shift @ (ShiftOp::WrapShl | ShiftOp::WrapShr | ShiftOp::ExactShr),
            vt,
            ct,
        ) => {
            let v = Box::new(ScalarTerm::integer_literal(vt, lv).ok()?);
            let c = Box::new(ScalarTerm::integer_literal(ct, rv).ok()?);
            match shift {
                ShiftOp::WrapShl => ScalarTerm::WrappingIntegerShiftLeft {
                    value_type: vt,
                    count_type: ct,
                    value: v,
                    count: c,
                },
                ShiftOp::WrapShr => ScalarTerm::WrappingIntegerShiftRight {
                    value_type: vt,
                    count_type: ct,
                    value: v,
                    count: c,
                },
                ShiftOp::ExactShr => ScalarTerm::ExactIntegerShiftRight {
                    value_type: vt,
                    count_type: ct,
                    value: v,
                    count: c,
                },
                ShiftOp::ExactShl => return None,
            }
        }
        _ => return None,
    };
    scalar.integer_big().map(|(_, v)| v)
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
    use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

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

    #[test]
    fn value_equality_transport_folds_closed_quot_rem_and_bitwise_bounds() {
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap();
        let s0 = ScalarTerm::value(v1, ScalarType::Integer(i32_ty));
        let s1 = ScalarTerm::value(v2, ScalarType::Integer(i32_ty));
        let x_u32 = ScalarTerm::value(v3, ScalarType::Integer(u32_ty));
        let context = PropositionContext::from_value_types([
            (v1, ScalarType::Integer(i32_ty)),
            (v2, ScalarType::Integer(i32_ty)),
            (v3, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // 1. Closed `int_rem` (and `int_quot` inside it): `s0 = 42`, `s1 = (s0 * 1103 + 12345) % 65536`
        //    proves `s1 == 58671` (and refuses `s1 == 58670`).
        let lit_i32 = |n: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(n)).unwrap();
        let eq_s0 = Proposition::Equal(s0.clone(), lit_i32(42));
        let lcg_rem = |seed: ScalarTerm| ScalarTerm::ExactIntegerRemainder {
            scalar_type: i32_ty,
            left: Box::new(ScalarTerm::ExactIntegerAdd {
                scalar_type: i32_ty,
                left: Box::new(ScalarTerm::ExactIntegerMultiply {
                    scalar_type: i32_ty,
                    left: Box::new(seed),
                    right: Box::new(lit_i32(1103)),
                }),
                right: Box::new(lit_i32(12345)),
            }),
            right: Box::new(lit_i32(65536)),
        };
        let eq_s1 = Proposition::Equal(s1.clone(), lcg_rem(s0.clone()));
        let closed_rem_prop = Proposition::Equal(lcg_rem(lit_i32(42)), lit_i32(58671));
        let goal_rem = Proposition::Equal(s1.clone(), lit_i32(58671));
        let axioms = vec![eq_s0.clone(), eq_s1.clone()];
        let proof_rem = ProofNode {
            conclusion: goal_rem.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: closed_rem_prop,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: eq_s0.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: eq_s1.clone(),
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        denote_bounded_certificate(&context, &goal_rem, &[], &axioms, &proof_rem)
            .expect("closed LCG remainder folds to 58671");

        // Negative twin for closed remainder.
        let bad_rem = Proposition::Equal(s1.clone(), lit_i32(58670));
        let bad_closed_prop = Proposition::Equal(lcg_rem(lit_i32(42)), lit_i32(58670));
        let bad_proof_rem = ProofNode {
            conclusion: bad_rem.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: bad_closed_prop,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: eq_s0,
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: eq_s1,
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        assert!(
            denote_bounded_certificate(&context, &bad_rem, &[], &axioms, &bad_proof_rem).is_err()
        );

        // 2. Signed negative dividend & negative divisor quotient/remainder: `(-17) % (-5) == -2`.
        let eq_neg_s0 = Proposition::Equal(s0.clone(), lit_i32(-17));
        let neg_rem = |seed: ScalarTerm| ScalarTerm::ExactIntegerRemainder {
            scalar_type: i32_ty,
            left: Box::new(seed),
            right: Box::new(lit_i32(-5)),
        };
        let eq_neg_s1 = Proposition::Equal(s1.clone(), neg_rem(s0));
        let closed_neg_prop = Proposition::Equal(neg_rem(lit_i32(-17)), lit_i32(-2));
        let goal_neg = Proposition::Equal(s1, lit_i32(-2));
        let neg_axioms = vec![eq_neg_s0.clone(), eq_neg_s1.clone()];
        let proof_neg = ProofNode {
            conclusion: goal_neg.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: closed_neg_prop,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: eq_neg_s0,
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: eq_neg_s1,
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        denote_bounded_certificate(&context, &goal_neg, &[], &neg_axioms, &proof_neg)
            .expect("closed signed (-17) % (-5) folds to -2");

        // 3. Open-left bitwise AND mask bound: `(x ^ (x << 13)) & 255 <= 2147483647` with zero extra axioms.
        let lit_u32 = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
        let shifted = ScalarTerm::WrappingIntegerShiftLeft {
            value_type: u32_ty,
            count_type: u32_ty,
            value: Box::new(lit_u32(2463534242)),
            count: Box::new(lit_u32(13)),
        };
        let xored = ScalarTerm::IntegerBitwiseXor {
            scalar_type: u32_ty,
            left: Box::new(lit_u32(2463534242)),
            right: Box::new(shifted),
        };
        let masked = ScalarTerm::IntegerBitwiseAnd {
            scalar_type: u32_ty,
            left: Box::new(xored),
            right: Box::new(lit_u32(255)),
        };
        let eq_mask = Proposition::Equal(x_u32.clone(), masked.clone());
        let closed_mask_le = Proposition::LessOrEqual(masked, lit_u32(2147483647));
        let goal_le = Proposition::LessOrEqual(x_u32.clone(), lit_u32(2147483647));
        let proof_mask = ProofNode {
            conclusion: goal_le.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: closed_mask_le,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: eq_mask.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        denote_bounded_certificate(
            &context,
            &goal_le,
            &[],
            std::slice::from_ref(&eq_mask),
            &proof_mask,
        )
        .expect("(closed xor & 255) <= 2147483647 checks via int_and_le_right_any_left");

        // 4. Closed nonnegative bitwise AND/OR folding (`12 & 10 == 8`, `12 | 10 == 14`).
        let and_term = ScalarTerm::IntegerBitwiseAnd {
            scalar_type: u32_ty,
            left: Box::new(lit_u32(12)),
            right: Box::new(lit_u32(10)),
        };
        let eq_and = Proposition::Equal(x_u32.clone(), and_term.clone());
        let closed_and = Proposition::Equal(and_term, lit_u32(8));
        let goal_and = Proposition::Equal(x_u32.clone(), lit_u32(8));
        let proof_and = ProofNode {
            conclusion: goal_and.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: closed_and,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: eq_and.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        denote_bounded_certificate(
            &context,
            &goal_and,
            &[],
            std::slice::from_ref(&eq_and),
            &proof_and,
        )
        .expect("closed 12 & 10 folds to 8");

        let or_term = ScalarTerm::IntegerBitwiseOr {
            scalar_type: u32_ty,
            left: Box::new(lit_u32(12)),
            right: Box::new(lit_u32(10)),
        };
        let eq_or = Proposition::Equal(x_u32.clone(), or_term.clone());
        let closed_or = Proposition::Equal(or_term, lit_u32(14));
        let goal_or = Proposition::Equal(x_u32, lit_u32(14));
        let proof_or = ProofNode {
            conclusion: goal_or.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: closed_or,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: eq_or.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        denote_bounded_certificate(
            &context,
            &goal_or,
            &[],
            std::slice::from_ref(&eq_or),
            &proof_or,
        )
        .expect("closed 12 | 10 folds to 14");
    }

    #[test]
    fn value_equality_transport_bridges_conjunction_and_negated_boolean_inequality() {
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap();
        let v4 = ValueId::new(4).unwrap();
        let a = ScalarTerm::value(v1, ScalarType::Integer(i32_ty));
        let b = ScalarTerm::value(v2, ScalarType::Integer(i32_ty));
        let level = ScalarTerm::value(v3, ScalarType::Integer(i32_ty));
        let flag = ScalarTerm::value(v4, ScalarType::Boolean);
        let context = PropositionContext::from_value_types([
            (v1, ScalarType::Integer(i32_ty)),
            (v2, ScalarType::Integer(i32_ty)),
            (v3, ScalarType::Integer(i32_ty)),
            (v4, ScalarType::Boolean),
        ])
        .unwrap();

        let cmp_a = ScalarTerm::integer_less_than(i32_ty, level.clone(), a.clone()).unwrap();
        let cmp_b = ScalarTerm::integer_less_than(i32_ty, level.clone(), b.clone()).unwrap();
        let neq_bool = ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::BooleanEqual {
                left: Box::new(cmp_a.clone()),
                right: Box::new(cmp_b.clone()),
            }),
        };
        let flag_def = Proposition::Equal(flag.clone(), neq_bool);

        // `((level < a /\ level < b) \/ (a <= level /\ b <= level))` proves `flag == false`.
        let prem = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::LessThan(level.clone(), a.clone()),
                Proposition::LessThan(level.clone(), b.clone()),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(a.clone(), level.clone()),
                Proposition::LessOrEqual(b.clone(), level.clone()),
            ]),
        ]);
        let goal = Proposition::Equal(flag.clone(), ScalarTerm::boolean(false));
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: flag_def.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let checked = denote_bounded_certificate(
            &context,
            &goal,
            std::slice::from_ref(&prem),
            std::slice::from_ref(&flag_def),
            &proof,
        )
        .expect("same-side comparison disjunction proves ((a > level) != (b > level)) == false");
        assert_eq!(
            certificate_assumption_closure(&checked.arena, &checked.certificate).len(),
            4,
            "conjunction-to-Two transport uses zero extra assumptions"
        );

        // Negative twin: same premise cannot prove `flag == true`.
        let bad_goal = Proposition::Equal(flag.clone(), ScalarTerm::boolean(true));
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: prem.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: flag_def.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        assert!(
            denote_bounded_certificate(
                &context,
                &bad_goal,
                std::slice::from_ref(&prem),
                std::slice::from_ref(&flag_def),
                &bad_proof,
            )
            .is_err()
        );

        // Boolean-value + integer-equality/disequality conjunction (logic_hazard_timing pattern):
        // `((val == true /\ a == 2) \/ (val == false /\ (a < 2 \/ 2 < a)))` proves
        // `flag == false` when `flag == !(val == (a == 2))`.
        let v5 = ValueId::new(5).unwrap();
        let val = ScalarTerm::value(v5, ScalarType::Boolean);
        let ctx2 = PropositionContext::from_value_types([
            (v1, ScalarType::Integer(i32_ty)),
            (v4, ScalarType::Boolean),
            (v5, ScalarType::Boolean),
        ])
        .unwrap();
        let two_lit = ScalarTerm::integer(i32_ty, IntegerValue::Signed(2)).unwrap();
        let a_eq_2 = ScalarTerm::integer_equal(i32_ty, a.clone(), two_lit.clone()).unwrap();
        let hazard_def = Proposition::Equal(
            flag.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(ScalarTerm::BooleanEqual {
                    left: Box::new(val.clone()),
                    right: Box::new(a_eq_2),
                }),
            },
        );
        let hazard_prem = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(val.clone(), ScalarTerm::boolean(true)),
                Proposition::Equal(a.clone(), two_lit.clone()),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(val, ScalarTerm::boolean(false)),
                Proposition::Disjunction(vec![
                    Proposition::LessThan(a.clone(), two_lit.clone()),
                    Proposition::LessThan(two_lit, a),
                ]),
            ]),
        ]);
        let hazard_goal = Proposition::Equal(flag, ScalarTerm::boolean(false));
        let hazard_proof = ProofNode {
            conclusion: hazard_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: hazard_prem.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                equalities: vec![Arc::new(ProofNode {
                    conclusion: hazard_def.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                })],
            },
        };
        let hazard_checked = denote_bounded_certificate(
            &ctx2,
            &hazard_goal,
            std::slice::from_ref(&hazard_prem),
            std::slice::from_ref(&hazard_def),
            &hazard_proof,
        )
        .expect("mixed boolean/equality/disequality disjunction proves (val != (a == 2)) == false");
        assert_eq!(
            certificate_assumption_closure(&hazard_checked.arena, &hazard_checked.certificate)
                .len(),
            3,
            "mixed conjunction-to-Two transport uses zero extra assumptions"
        );
    }

    #[test]
    fn value_equality_transport_derives_wrapping_shifts_without_decisions() {
        use crate::{Budget, certificate_assumption_closure, verify_bounded_certificate};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
            ScalarType, ValueId,
        };
        use std::sync::Arc;
        use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let lit = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
        let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
        let var =
            |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty));
        let (s0, t1, s1, t2, s2, t3, s3, out) = (
            var(1),
            var(2),
            var(3),
            var(4),
            var(5),
            var(6),
            var(7),
            var(8),
        );
        let ctx = PropositionContext::from_value_types(
            (1..=8).map(|id| (ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty))),
        )
        .unwrap();

        let shl = |v: ScalarTerm, c: u128| ScalarTerm::WrappingIntegerShiftLeft {
            value_type: u32_ty,
            count_type: u32_ty,
            value: Box::new(v),
            count: Box::new(lit(c)),
        };
        let shr = |v: ScalarTerm, c: u128| ScalarTerm::WrappingIntegerShiftRight {
            value_type: u32_ty,
            count_type: u32_ty,
            value: Box::new(v),
            count: Box::new(lit(c)),
        };
        let xor = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseXor {
            scalar_type: u32_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let and = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseAnd {
            scalar_type: u32_ty,
            left: Box::new(l),
            right: Box::new(r),
        };

        // 1. Full 3-round xorshift32: wrapping shifts denote directly via kernel
        //    int_wrap_range / int_mul / int_pow2 / int_floor_div, leaving only
        //    the 8 variables and BitXor (9 total) in the assumption closure.
        let eqs = vec![
            Proposition::Equal(s0.clone(), lit(2463534242)),
            Proposition::Equal(t1.clone(), shl(s0.clone(), 13)),
            Proposition::Equal(s1.clone(), xor(s0.clone(), t1.clone())),
            Proposition::Equal(t2.clone(), shr(s1.clone(), 17)),
            Proposition::Equal(s2.clone(), xor(s1.clone(), t2.clone())),
            Proposition::Equal(t3.clone(), shl(s2.clone(), 5)),
            Proposition::Equal(s3.clone(), xor(s2.clone(), t3.clone())),
            Proposition::Equal(out.clone(), and(s3.clone(), lit(255))),
        ];
        let closed_s1 = xor(lit(2463534242), shl(lit(2463534242), 13));
        let closed_s2 = xor(closed_s1.clone(), shr(closed_s1, 17));
        let closed_s3 = xor(closed_s2.clone(), shl(closed_s2, 5));
        let closed_out = and(closed_s3, lit(255));
        let premise = Proposition::LessOrEqual(closed_out.clone(), lit(2147483647));
        let goal = Proposition::LessOrEqual(out.clone(), lit(2147483647));
        let eq_nodes: Vec<Arc<ProofNode>> = eqs
            .iter()
            .enumerate()
            .map(|(index, eq)| {
                Arc::new(ProofNode {
                    conclusion: eq.clone(),
                    rule: ProofRule::SemanticAxiom { index },
                })
            })
            .collect();
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: premise,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: eq_nodes.clone(),
            },
        };
        let checked =
            verify_bounded_certificate(&ctx, &goal, &[], &eqs, &proof, &mut Budget::default())
                .expect("chained wrapping shifts and xor verify cleanly within default budget");
        let closure = certificate_assumption_closure(&checked.arena, &checked.certificate);
        assert_eq!(
            closure.len(),
            9,
            "chained wrapping-shift/xor transport must depend only on its 8 variables and BitXor"
        );

        // 2. Direct closed wrapping left shift (`2463534242u32 << 13 == 3516153856u32`)
        //    derives purely in the kernel with zero decision or operator axioms.
        let shl_eqs = vec![
            Proposition::Equal(s0.clone(), lit(2463534242)),
            Proposition::Equal(t1.clone(), shl(s0.clone(), 13)),
        ];
        let shl_goal = Proposition::Equal(t1.clone(), lit(3516153856));
        let shl_prem = Proposition::Equal(shl(lit(2463534242), 13), lit(3516153856));
        let shl_proof = ProofNode {
            conclusion: shl_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: shl_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: shl_eqs[0].clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: shl_eqs[1].clone(),
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        let shl_ctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(u32_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(u32_ty)),
        ])
        .unwrap();
        let checked_shl = verify_bounded_certificate(
            &shl_ctx,
            &shl_goal,
            &[],
            &shl_eqs,
            &shl_proof,
            &mut Budget::default(),
        )
        .expect("u32 wrapping shift left verifies cleanly without decisions");
        assert_eq!(
            certificate_assumption_closure(&checked_shl.arena, &checked_shl.certificate).len(),
            2,
            "closed wrapping shift left must depend only on its 2 variables"
        );

        // 3. Signed wrapping shifts with wrapped counts (`-65i8 << 9 == 126i8`,
        //    `-3i8 >> 9 == -2i8`) also derive purely in the kernel.
        let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
        let iy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
        let ictx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
        ])
        .unwrap();
        let ishl_eqs = vec![
            Proposition::Equal(ix.clone(), ilit(-65)),
            Proposition::Equal(
                iy.clone(),
                ScalarTerm::WrappingIntegerShiftLeft {
                    value_type: i8_ty,
                    count_type: i8_ty,
                    value: Box::new(ix.clone()),
                    count: Box::new(ilit(9)),
                },
            ),
        ];
        let ishl_goal = Proposition::Equal(iy.clone(), ilit(126));
        let ishl_prem = Proposition::Equal(
            ScalarTerm::WrappingIntegerShiftLeft {
                value_type: i8_ty,
                count_type: i8_ty,
                value: Box::new(ilit(-65)),
                count: Box::new(ilit(9)),
            },
            ilit(126),
        );
        let ishl_proof = ProofNode {
            conclusion: ishl_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: ishl_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: ishl_eqs[0].clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: ishl_eqs[1].clone(),
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        let checked_ishl = verify_bounded_certificate(
            &ictx,
            &ishl_goal,
            &[],
            &ishl_eqs,
            &ishl_proof,
            &mut Budget::default(),
        )
        .expect("signed i8 wrapping shl with wrapped count verifies cleanly");
        assert_eq!(
            certificate_assumption_closure(&checked_ishl.arena, &checked_ishl.certificate).len(),
            2
        );

        let ishr_eqs = vec![
            Proposition::Equal(ix.clone(), ilit(-3)),
            Proposition::Equal(
                iy.clone(),
                ScalarTerm::WrappingIntegerShiftRight {
                    value_type: i8_ty,
                    count_type: i8_ty,
                    value: Box::new(ix),
                    count: Box::new(ilit(9)),
                },
            ),
        ];
        let ishr_goal = Proposition::Equal(iy, ilit(-2));
        let ishr_prem = Proposition::Equal(
            ScalarTerm::WrappingIntegerShiftRight {
                value_type: i8_ty,
                count_type: i8_ty,
                value: Box::new(ilit(-3)),
                count: Box::new(ilit(9)),
            },
            ilit(-2),
        );
        let ishr_proof = ProofNode {
            conclusion: ishr_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: ishr_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: vec![
                    Arc::new(ProofNode {
                        conclusion: ishr_eqs[0].clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: ishr_eqs[1].clone(),
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ],
            },
        };
        let checked_ishr = verify_bounded_certificate(
            &ictx,
            &ishr_goal,
            &[],
            &ishr_eqs,
            &ishr_proof,
            &mut Budget::default(),
        )
        .expect("signed i8 wrapping shr with wrapped count verifies cleanly");
        assert_eq!(
            certificate_assumption_closure(&checked_ishr.arena, &checked_ishr.certificate).len(),
            2
        );

        // 4. Negative twin: after three xorshift32 rounds, the masked value is 99, so
        //    claiming `out <= 98` is false and must be refused.
        let bad_prem = Proposition::LessOrEqual(closed_out, lit(98));
        let bad_goal = Proposition::LessOrEqual(out, lit(98));
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: bad_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: eq_nodes,
            },
        };
        assert!(
            verify_bounded_certificate(
                &ctx,
                &bad_goal,
                &[],
                &eqs,
                &bad_proof,
                &mut Budget::default()
            )
            .is_err()
        );
    }

    #[test]
    fn shift_left_with_opaque_unit_value_preserves_compositional_transport() {
        use crate::Budget;
        use crate::bounded_denotation::verify_bounded_certificate;
        use semantic_vocabulary::IntegerMathTerm;

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let v_a = ValueId::new(1).unwrap();
        let v_b = ValueId::new(2).unwrap();
        let v_bit = ValueId::new(3).unwrap();
        let v_cnt = ValueId::new(4).unwrap();
        let val = |id| ScalarTerm::value(id, ScalarType::Integer(u32_ty));
        let lit = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
        let mlit = |n: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(n));
        let a = val(v_a);
        let b = val(v_b);
        let bit = val(v_bit);
        let cnt = val(v_cnt);
        let ctx = PropositionContext::from_value_types([
            (v_a, ScalarType::Integer(u32_ty)),
            (v_b, ScalarType::Integer(u32_ty)),
            (v_bit, ScalarType::Integer(u32_ty)),
            (v_cnt, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // `bit = a ^ b` where `a = 3`, `b = 2` so `bit` evaluates to `1`, yet
        // contains an opaque `IntegerBitwiseXor`. `ShiftLeft { value: Embed(3 ^ 2), count: 2 }`
        // must keep the compositional `int_mul(3 ^ 2, pow2(2))` form instead of
        // collapsing to `pow2(2)` so transport from `bit << cnt` meets it cleanly.
        let xor = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseXor {
            scalar_type: u32_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let eqs = vec![
            Proposition::Equal(a.clone(), lit(3)),
            Proposition::Equal(b.clone(), lit(2)),
            Proposition::Equal(bit.clone(), xor(a, b)),
            Proposition::Equal(cnt.clone(), lit(2)),
        ];
        let eq_nodes: Vec<Arc<ProofNode>> = eqs
            .iter()
            .enumerate()
            .map(|(index, eq)| {
                Arc::new(ProofNode {
                    conclusion: eq.clone(),
                    rule: ProofRule::SemanticAxiom { index },
                })
            })
            .collect();

        let closed_shift = IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::Embed(Box::new(xor(lit(3), lit(2))))),
            count: Box::new(mlit(2)),
        };
        let open_shift = IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::MathValue {
                source_type: u32_ty,
                value: v_bit,
            }),
            count: Box::new(IntegerMathTerm::MathValue {
                source_type: u32_ty,
                value: v_cnt,
            }),
        };
        let ok_bound = mlit(4);
        let ok_prem = Proposition::IntegerMathLessOrEqual(closed_shift.clone(), ok_bound.clone());
        let ok_goal = Proposition::IntegerMathLessOrEqual(open_shift.clone(), ok_bound);
        let ok_proof = ProofNode {
            conclusion: ok_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: ok_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: eq_nodes.clone(),
            },
        };
        verify_bounded_certificate(&ctx, &ok_goal, &[], &eqs, &ok_proof, &mut Budget::default())
            .expect("ShiftLeft over opaque closed expression evaluating to 1 must transport");

        // Negative twin: `(3 ^ 2) << 2 = 4`, so `<= 3` must be refused.
        let bad_bound = mlit(3);
        let bad_prem = Proposition::IntegerMathLessOrEqual(closed_shift, bad_bound.clone());
        let bad_goal = Proposition::IntegerMathLessOrEqual(open_shift, bad_bound);
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: Arc::new(ProofNode {
                    conclusion: bad_prem,
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }),
                equalities: eq_nodes,
            },
        };
        assert!(
            verify_bounded_certificate(
                &ctx,
                &bad_goal,
                &[],
                &eqs,
                &bad_proof,
                &mut Budget::default()
            )
            .is_err()
        );
    }

    #[test]
    fn wrapping_shift_boolean_match_exhaustiveness_step_budget() {
        use crate::{Budget, verify_bounded_certificate};
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
            ScalarType, ValueId,
        };
        use std::sync::Arc;
        use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

        let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let lit = |n: i128| ScalarTerm::integer(i64_ty, IntegerValue::Signed(n)).unwrap();
        let ulit = |n: u128| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(n)).unwrap();
        let ivar =
            |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(i64_ty));
        let uvar =
            |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u64_ty));
        let bvar = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Boolean);
        let ctx = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(i64_ty)), // sum
            (ValueId::new(2).unwrap(), ScalarType::Integer(u64_ty)), // extra
            (ValueId::new(4).unwrap(), ScalarType::Integer(u64_ty)), // 20u64
            (ValueId::new(5).unwrap(), ScalarType::Integer(u64_ty)), // 20 + extra
            (ValueId::new(6).unwrap(), ScalarType::Integer(i64_ty)), // shift
            (ValueId::new(7).unwrap(), ScalarType::Integer(i64_ty)), // 1
            (ValueId::new(8).unwrap(), ScalarType::Integer(i64_ty)), // shift -% 1
            (ValueId::new(9).unwrap(), ScalarType::Integer(i64_ty)), // 1 <<% (shift -% 1)
            (ValueId::new(10).unwrap(), ScalarType::Integer(i64_ty)), // sum +% half
            (ValueId::new(11).unwrap(), ScalarType::Integer(i64_ty)), // rounded
            (ValueId::new(12).unwrap(), ScalarType::Integer(i64_ty)), // 0
            (ValueId::new(14).unwrap(), ScalarType::Boolean),        // rounded <= 0
            (ValueId::new(15).unwrap(), ScalarType::Boolean),        // true
            (ValueId::new(16).unwrap(), ScalarType::Boolean),        // (rounded <= 0) == true
            (ValueId::new(18).unwrap(), ScalarType::Boolean),        // false
            (ValueId::new(19).unwrap(), ScalarType::Boolean),        // (rounded <= 0) == false
        ])
        .unwrap();

        let (extra, v4, v5) = (uvar(2), uvar(4), uvar(5));
        let (sum, shift, v7, v8, v9, v10, v11, v12) = (
            ivar(1),
            ivar(6),
            ivar(7),
            ivar(8),
            ivar(9),
            ivar(10),
            ivar(11),
            ivar(12),
        );
        let (v14, v15, v16, v18, v19) = (bvar(14), bvar(15), bvar(16), bvar(18), bvar(19));

        let wsub = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::WrappingIntegerSubtract {
            scalar_type: i64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let wadd = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::WrappingIntegerAdd {
            scalar_type: i64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let wshl = |v: ScalarTerm, c: ScalarTerm| ScalarTerm::WrappingIntegerShiftLeft {
            value_type: i64_ty,
            count_type: i64_ty,
            value: Box::new(v),
            count: Box::new(c),
        };
        let wshr = |v: ScalarTerm, c: ScalarTerm| ScalarTerm::WrappingIntegerShiftRight {
            value_type: i64_ty,
            count_type: i64_ty,
            value: Box::new(v),
            count: Box::new(c),
        };

        let expanded_shift = ScalarTerm::IntegerExactCast {
            source_type: u64_ty,
            target_type: i64_ty,
            operand: Box::new(ScalarTerm::ExactIntegerAdd {
                scalar_type: u64_ty,
                left: Box::new(ulit(20)),
                right: Box::new(extra.clone()),
            }),
        };
        let expanded_rounded = wshr(
            wadd(
                sum.clone(),
                wshl(lit(1), wsub(expanded_shift.clone(), lit(1))),
            ),
            expanded_shift,
        );
        let axioms = vec![
            Proposition::Equal(v4.clone(), ulit(20)),
            Proposition::Equal(
                v5.clone(),
                ScalarTerm::ExactIntegerAdd {
                    scalar_type: u64_ty,
                    left: Box::new(v4.clone()),
                    right: Box::new(extra.clone()),
                },
            ),
            Proposition::Equal(
                shift.clone(),
                ScalarTerm::IntegerExactCast {
                    source_type: u64_ty,
                    target_type: i64_ty,
                    operand: Box::new(v5.clone()),
                },
            ),
            Proposition::Equal(v7.clone(), lit(1)),
            Proposition::Equal(v8.clone(), wsub(shift.clone(), v7.clone())),
            Proposition::Equal(v9.clone(), wshl(v7.clone(), v8.clone())),
            Proposition::Equal(v10.clone(), wadd(sum.clone(), v9.clone())),
            Proposition::Equal(v11.clone(), wshr(v10.clone(), shift.clone())),
            Proposition::Equal(v12.clone(), lit(0)),
            Proposition::Equal(
                v14.clone(),
                ScalarTerm::IntegerLessOrEqual {
                    scalar_type: i64_ty,
                    left: Box::new(v11.clone()),
                    right: Box::new(v12.clone()),
                },
            ),
            Proposition::Equal(v15.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(
                v16.clone(),
                ScalarTerm::BooleanEqual {
                    left: Box::new(v14.clone()),
                    right: Box::new(v15.clone()),
                },
            ),
            Proposition::Equal(v18.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(
                v19.clone(),
                ScalarTerm::BooleanEqual {
                    left: Box::new(v14.clone()),
                    right: Box::new(v18.clone()),
                },
            ),
        ];
        let eq_nodes: Vec<_> = axioms
            .iter()
            .enumerate()
            .map(|(i, ax)| {
                Arc::new(ProofNode {
                    conclusion: ax.clone(),
                    rule: ProofRule::SemanticAxiom { index: i },
                })
            })
            .collect();
        let assms = vec![Proposition::Equal(v16.clone(), ScalarTerm::Boolean(false))];
        let mid = Proposition::LessThan(lit(0), expanded_rounded.clone());
        let conj1 = Proposition::Equal(v19.clone(), ScalarTerm::Boolean(true));
        let conj2 = Proposition::Equal(
            v19.clone(),
            ScalarTerm::BooleanEqual {
                left: Box::new(ScalarTerm::IntegerLessOrEqual {
                    scalar_type: i64_ty,
                    left: Box::new(expanded_rounded.clone()),
                    right: Box::new(lit(0)),
                }),
                right: Box::new(ScalarTerm::Boolean(false)),
            },
        );
        let goal = Proposition::Conjunction(vec![conj1.clone(), conj2.clone()]);
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ConjunctionIntroduction(vec![
                Arc::new(ProofNode {
                    conclusion: conj1,
                    rule: ProofRule::ValueEqualityTransport {
                        premise: Arc::new(ProofNode {
                            conclusion: mid,
                            rule: ProofRule::ValueEqualityTransport {
                                premise: Arc::new(ProofNode {
                                    conclusion: assms[0].clone(),
                                    rule: ProofRule::Assumption { index: 0 },
                                }),
                                equalities: eq_nodes.clone(),
                            },
                        }),
                        equalities: eq_nodes.clone(),
                    },
                }),
                Arc::new(ProofNode {
                    conclusion: conj2,
                    rule: ProofRule::ValueEqualityTransport {
                        premise: Arc::new(ProofNode {
                            conclusion: Proposition::Truth,
                            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                        }),
                        equalities: eq_nodes,
                    },
                }),
            ]),
        };
        verify_bounded_certificate(&ctx, &goal, &assms, &axioms, &proof, &mut Budget::default())
            .expect("boolean equality over wrapping-shift comparison must verify within default step budget");
    }
}
