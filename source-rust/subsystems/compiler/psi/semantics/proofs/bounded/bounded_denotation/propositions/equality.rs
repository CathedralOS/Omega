// This module owns equality transport, iterative proposition coercion, and closed inhabitants
// and refutations inside `Denotation`, delegating closed evaluation rewrites to `closed_eval`
// and proof-term transport planning to `transport`.
//
// `IdentityGraph` compresses the cited equality edges into a compact CSR adjacency list over
// only the endpoints mentioned in the step, finds shortest paths by BFS, and folds each path
// into a balanced transitivity tree so deep chains do not blow kernel reduction depth. On top
// of that, `oriented_coercion` runs an explicit worklist with failure memoization (`failed_pairs`)
// to coerce premise evidence into a goal across symmetry, boolean `case_two` transport, integer
// comparison/conjunction bridges, Sigma/Pi structural shuffles, and closed refutations without
// Rust recursion.
//
// Only propositions already denoted into kernel `TermHandle`s are handled here; integer bound
// arithmetic lives under `arithmetic/`, and surface `Proposition` elaboration lives in
// `elaboration.rs`.

use super::booleans::{AtomRewrite, BooleanEval};
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Equation {
    pub(super) carrier: TermHandle,  // carrier type `T` of `Id T from to`
    pub(super) from: TermHandle,     // left endpoint to rewrite away
    pub(super) to: TermHandle,       // right endpoint to rewrite toward
    pub(super) evidence: TermHandle, // proof term of `Id carrier from to`
}
pub(super) struct Replacement {
    pub(super) equation: Equation,
    pub(super) context: TermHandle, // motive `lam x : carrier. P[x]` abstracting rewritten slots
}

// Compact CSR adjacency list over only the `TermHandle`s cited as equality endpoints.
struct IdentityGraph {
    terms: Vec<TermHandle>, // sorted, deduplicated arena handles of cited endpoints
    neighbor_offsets: Vec<usize>, // CSR row offsets (`terms.len() + 1` entries)
    neighbors: Vec<(usize, Equation)>, // `(target_slot, oriented_edge)` pairs per endpoint
}

impl IdentityGraph {
    fn new(edges: &[Equation]) -> Self {
        // Only cited endpoints need graph rows, even in a large term arena.
        let mut terms = Vec::with_capacity(edges.len() * 2);
        for edge in edges {
            terms.push(edge.from);
            terms.push(edge.to);
        }
        if terms.len() > 1 && !terms.is_sorted_by_key(|term| term.arena_index()) {
            terms.sort_unstable_by_key(|term| term.arena_index());
        }
        terms.dedup();
        let term_count = terms.len();
        let mut resolved_edges = Vec::with_capacity(edges.len());
        let mut degrees = vec![0usize; term_count];
        let lookup_term = |term: TermHandle| -> usize {
            let key = term.arena_index();
            let first = terms[0].arena_index();
            if key == first {
                return 0;
            }
            let last_slot = term_count - 1;
            if key == terms[last_slot].arena_index() {
                return last_slot;
            }
            1 + terms[1..last_slot]
                .binary_search_by_key(&key, |term| term.arena_index())
                .expect("edge endpoint was collected into terms")
        };
        for &edge in edges {
            let from = lookup_term(edge.from);
            let to = lookup_term(edge.to);
            degrees[from] += 1;
            degrees[to] += 1;
            resolved_edges.push((from, to, edge));
        }
        let mut neighbor_offsets = Vec::with_capacity(term_count + 1);
        let mut cursor = 0usize;
        for &degree in &degrees {
            neighbor_offsets.push(cursor);
            cursor += degree;
        }
        neighbor_offsets.push(cursor);
        let mut neighbors = Vec::with_capacity(cursor);
        if let Some(&(_, _, first_edge)) = resolved_edges.first() {
            neighbors.resize(cursor, (0usize, first_edge));
            let mut write_cursors = neighbor_offsets[..term_count].to_vec();
            for (from, to, edge) in resolved_edges {
                let destination_from = write_cursors[from];
                neighbors[destination_from] = (to, edge);
                write_cursors[from] = destination_from + 1;
                let dst_to = write_cursors[to];
                neighbors[dst_to] = (from, edge);
                write_cursors[to] = dst_to + 1;
            }
        }
        Self {
            terms,
            neighbor_offsets,
            neighbors,
        }
    }

    fn index(&self, term: TermHandle) -> Option<usize> {
        let key = term.arena_index();
        let first = self.terms.first()?.arena_index();
        if key <= first {
            return (key == first).then_some(0);
        }
        let last_slot = self.terms.len() - 1;
        let last = self.terms[last_slot].arena_index();
        if key >= last {
            return (key == last).then_some(last_slot);
        }
        if last_slot <= 1 {
            return None;
        }
        self.terms[1..last_slot]
            .binary_search_by_key(&key, |term| term.arena_index())
            .ok()
            .map(|offset| 1 + offset)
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
            let row_start = self.neighbor_offsets[at];
            let row_end = self.neighbor_offsets[at + 1];
            for &(next, edge) in &self.neighbors[row_start..row_end] {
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
        let ((carrier, left_term, right_term), (gc, gl, gr)) =
            (self.identity_parts(prem)?, self.identity_parts(goal)?);
        (self.arena.structurally_equal(carrier, gc)
            && self.arena.structurally_equal(gl, right_term)
            && self.arena.structurally_equal(gr, left_term))
        .then(|| self.symmetry(carrier, left_term, right_term, ev))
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
        let mut edges = Vec::with_capacity(identities.len());
        let mut has_start = false;
        let mut has_end = false;
        for &(ty, evidence) in identities {
            if let Some((entry_carrier, from, to)) = self.identity_parts(ty)
                && entry_carrier == carrier
                && from != to
            {
                if from == start && to == end {
                    return Some(evidence);
                }
                if from == end && to == start {
                    return Some(self.symmetry(carrier, from, to, evidence));
                }
                has_start |= from == start || to == start;
                has_end |= from == end || to == end;
                edges.push(Equation {
                    carrier,
                    from,
                    to,
                    evidence,
                });
            }
        }
        if !has_start || !has_end {
            return None;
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
        Ok(match self.integer_relation(pt) {
            Some(IntegerRelation::LessThan {
                left: left_term,
                right: right_term,
            }) if self.arena.structurally_equal(left_term, left)
                && self.arena.structurally_equal(right_term, right) =>
            {
                Some(self.le_of_lt(left_term, right_term, ev)?)
            }
            Some(IntegerRelation::Equality {
                left: left_term,
                right: right_term,
            }) => {
                let Some(eq) = self.directed_equality(left_term, right_term, left, right, ev)
                else {
                    return Ok(None);
                };
                Some(self.le_of_eq(left, right, eq)?)
            }
            _ => None,
        })
    }

    pub(super) fn order_transitivity_evidence(
        &mut self,
        ft: TermHandle,
        f: TermHandle,
        st: TermHandle,
        s: TermHandle,
        gt: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let unpack = |relation| match relation {
            IntegerRelation::LessThan { left, right } => Some((true, left, right)),
            IntegerRelation::LessOrEqual { left, right } => Some((false, left, right)),
            IntegerRelation::Equality { .. } => None,
        };
        let (Some((s1, first_left, first_right)), Some((s2, mid, third_term)), Some((sg, gl, gr))) = (
            self.integer_relation(ft).and_then(unpack),
            self.integer_relation(st).and_then(unpack),
            self.integer_relation(gt).and_then(unpack),
        ) else {
            return Ok(None);
        };
        if sg != (s1 || s2)
            || !self.arena.structurally_equal(first_right, mid)
            || !self.arena.structurally_equal(first_left, gl)
            || !self.arena.structurally_equal(third_term, gr)
        {
            return Ok(None);
        }
        self.ord_trans(s1, s2, first_left, first_right, third_term, f, s)
            .map(Some)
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
        let Some((strict, rl, rr)) = (match self.integer_relation(rt) {
            Some(IntegerRelation::LessThan { left, right }) => Some((true, left, right)),
            Some(IntegerRelation::LessOrEqual { left, right }) => Some((false, left, right)),
            _ => None,
        }) else {
            return Ok(None);
        };
        let Some((gl, gr)) = (match self.integer_relation(gt) {
            Some(IntegerRelation::LessThan { left, right }) if strict => Some((left, right)),
            Some(IntegerRelation::LessOrEqual { left, right }) if !strict => Some((left, right)),
            _ => None,
        }) else {
            return Ok(None);
        };
        let Some(IntegerRelation::Equality {
            left: source_term,
            right: target_term,
        }) = self.integer_relation(et)
        else {
            return Ok(None);
        };
        let Some((left_side, old, new, other)) = (match ep {
            0 if self.arena.structurally_equal(rr, gr) => Some((true, rl, gl, rr)),
            1 if self.arena.structurally_equal(rl, gl) => Some((false, rr, gr, rl)),
            _ => None,
        }) else {
            return Ok(None);
        };
        let eq = if let Some(eq) = self.directed_equality(source_term, target_term, old, new, eev) {
            eq
        } else {
            let (
                Some((first_op, first_left, first_right)),
                Some((next_op, second_left, second_right)),
            ) = (self.source_binary(old)?, self.source_binary(new)?)
            else {
                return Ok(None);
            };
            if first_op != next_op || first_op != self.binary_op_position(BinaryOp::Mul)? {
                return Ok(None);
            }
            let int = self.integer_constant()?;
            let head = self.constant(first_op);
            let (left, right) = if self.arena.structurally_equal(first_left, second_left) {
                let Some(right) = self.directed_equality(
                    source_term,
                    target_term,
                    first_right,
                    second_right,
                    eev,
                ) else {
                    return Ok(None);
                };
                (self.refl(int, first_left), right)
            } else if self.arena.structurally_equal(first_right, second_right) {
                let Some(left) =
                    self.directed_equality(source_term, target_term, first_left, second_left, eev)
                else {
                    return Ok(None);
                };
                (left, self.refl(int, first_right))
            } else {
                return Ok(None);
            };
            self.source_binary_congruence(
                int,
                head,
                old,
                first_left,
                first_right,
                second_left,
                left,
                second_right,
                right,
            )?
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
        Ok(match (scalar, math) {
            (
                ScalarTerm::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                },
                _,
            ) => {
                let operation = IntegerOperation::Unary(UnaryOp::Widen(*target_type), *source_type);
                let s_op = self.fixed_scalar_term(operand)?;
                let cast_eq = self.law(CoreLaw::CastId(operation), &[s_op])?;
                let Some(inner_eq) = self.exact_scalar_correspondence(operand, math)? else {
                    return Ok(None);
                };
                Some(self.transitivity(int, st, s_op, mt, cast_eq, inner_eq))
            }
            (
                ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                },
                _,
            ) => {
                let operation =
                    IntegerOperation::Unary(UnaryOp::ExactCast(*target_type), *source_type);
                let s_op = self.fixed_scalar_term(operand)?;
                let cast_eq = self.law(CoreLaw::CastId(operation), &[s_op])?;
                let Some(inner_eq) = self.exact_scalar_correspondence(operand, math)? else {
                    return Ok(None);
                };
                Some(self.transitivity(int, st, s_op, mt, cast_eq, inner_eq))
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
                    | ScalarTerm::IeeeFloatBits { .. } => BinaryOp::Mul,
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
                    || eval_closed_math(math)?.is_some_and(|closed_val| {
                        closed_predicates::PredicateBudget::admits_literal_bits(
                            closed_val.bit_length(),
                        )
                    })
                {
                    return Ok(Some(cong));
                }
                None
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
                None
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
                None
            }
            (
                ScalarTerm::WrappingIntegerDivide { left, right, .. }
                | ScalarTerm::SaturatingIntegerDivide { left, right, .. },
                IntegerMathTerm::Quotient(ml, mr),
            ) => {
                let Some((operation, _, _)) = IntegerOperation::from_scalar_term(scalar) else {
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
                let op_pos = self.integer_operation(operation)?;
                let op_head = self.constant(op_pos);
                let (op_m, cong) = self
                    .source_binary_congruence(int, op_head, st, s_l, s_r, m_l, eq_l, m_r, eq_r)?;
                let law_eq = self.law(CoreLaw::ExactOperationId(operation), &[m_l, m_r])?;
                let math_app = if matches!(math, IntegerMathTerm::Quotient(..)) {
                    self.int_quot_terms(m_l, m_r)?
                } else {
                    self.int_rem_terms(m_l, m_r)?
                };
                if self.arena.structurally_equal(math_app, mt) {
                    return Ok(Some(self.transitivity(int, st, op_m, mt, cong, law_eq)));
                }
                None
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
                    let right_operand = self.app(pow2_head, v1);
                    let body = self.id(int, shifted_l, right_operand);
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
                    && eval_closed_math(mv)?
                        .is_some_and(|closed_val| closed_val.to_u64() == Some(1))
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
                        if self.arena.structurally_equal(p2_t, mt) && av.to_u64() == Some(1) {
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
                None
            }
            _ => None,
        })
    }

    pub(super) fn exact_order_correspondence(
        &mut self,
        lifted: &Proposition,
        evidence: TermHandle,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (strict, ml, mr) = match lifted {
            Proposition::IntegerMathLessThan(left_term, right_term) => {
                (true, left_term, right_term)
            }
            Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
                (false, left_term, right_term)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        let (sl, sr) = match goal {
            Proposition::LessThan(left_term, right_term) if strict => (left_term, right_term),
            Proposition::LessOrEqual(left_term, right_term) if !strict => (left_term, right_term),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        let int = self.integer_constant()?;
        let (ml_t, mr_t, sl_t, sr_t) = (
            self.math_term(ml)?,
            self.math_term(mr)?,
            self.fixed_scalar_term(sl)?,
            self.fixed_scalar_term(sr)?,
        );
        let mut current_ev = evidence;
        if !self.arena.structurally_equal(ml_t, sl_t) {
            let Some(eq_l) = self.exact_scalar_correspondence(sl, ml)? else {
                return Ok(None);
            };
            let eq_l_rev = self.symmetry(int, sl_t, ml_t, eq_l);
            current_ev = self.ord_subst(strict, true, ml_t, sl_t, mr_t, eq_l_rev, current_ev)?;
        }
        if !self.arena.structurally_equal(mr_t, sr_t) {
            let Some(eq_r) = self.exact_scalar_correspondence(sr, mr)? else {
                return Ok(None);
            };
            let eq_r_rev = self.symmetry(int, sr_t, mr_t, eq_r);
            current_ev = self.ord_subst(strict, false, mr_t, sr_t, sl_t, eq_r_rev, current_ev)?;
        }
        Ok(Some(current_ev))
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
                .any(|part| self.occurs_free(part, 0))
        {
            return None;
        }
        Some((motive, zero_branch, one_branch))
    }

    fn closed_atomic_inhabitant(
        &mut self,
        current_term_handle: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((ty, left_term, right_term)) = self.identity_parts(current_term_handle) {
            return Ok(self
                .arena
                .structurally_equal(left_term, right_term)
                .then(|| self.refl(ty, left_term)));
        }
        let Some(rel) = self.integer_relation(current_term_handle) else {
            return Ok(None);
        };
        let (strict, left_term, right_term) = match rel {
            IntegerRelation::LessThan { left, right } => (true, left, right),
            IntegerRelation::LessOrEqual { left, right } => (false, left, right),
            IntegerRelation::Equality { .. } => return Ok(None),
        };
        if let (Some(lv), Some(rv)) = (
            self.closed_math_value_ref(left_term),
            self.closed_math_value_ref(right_term),
        ) {
            if !strict && lv == rv {
                return self.le_refl(left_term).map(Some);
            }
            if lv < rv {
                let (lv, rv) = (lv.clone(), rv.clone());
                if let Some(strict_order) = self.big_lt_numeral(&lv, &rv)? {
                    return Ok(Some(if strict {
                        strict_order
                    } else {
                        self.le_of_lt(left_term, right_term, strict_order)?
                    }));
                }
            }
            return Ok(None);
        }
        self.bitwise_and_closed_bound_inhabitant(strict, left_term, right_term)
    }

    pub(super) fn closed_inhabitant(
        &mut self,
        goal: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let current_version = self.transport_no_redex_version();
        if self.no_inhabitant_version != current_version {
            self.no_inhabitant.clear();
            self.no_inhabitant_version = current_version;
        }
        if self.no_inhabitant.contains(goal.arena_index()) {
            return Ok(None);
        }
        enum P {
            First(TermHandle),
            Second(TermHandle),
            Zero(TermHandle),
            One,
            Body(TermHandle),
        }
        let mut pending = Vec::new();
        let mut current_goal = goal;
        let mut hit_budget = false;
        'descend: loop {
            let mut inhabitant = if self.no_inhabitant.contains(current_goal.arena_index()) {
                None
            } else if let Some(inh) = self.closed_atomic_inhabitant(current_goal)? {
                Some(inh)
            } else if self.identity_parts(current_goal).is_some()
                || self.integer_relation(current_goal).is_some()
            {
                if self.transport_no_redex_version == current_version
                    && self.transport_no_redex.contains(current_goal.arena_index())
                {
                    None
                } else {
                    let mut remaining = MAX_ELABORATION_NODES;
                    let mut scratch_seen = std::mem::take(&mut self.transport_seen);
                    let mut scratch_no_redex = std::mem::take(&mut self.transport_no_redex);
                    let mut scratch_replacements = std::mem::take(&mut self.transport_replacements);
                    scratch_seen.reset_for_arena(&self.arena);
                    scratch_replacements.clear();
                    let mut no_redex_version = self.transport_no_redex_version;
                    if no_redex_version != current_version {
                        scratch_no_redex.clear();
                        no_redex_version = current_version;
                    }
                    let normalized = self.normalize_transport_term_with_scratch(
                        current_goal,
                        &mut remaining,
                        &mut scratch_seen,
                        &mut scratch_no_redex,
                        &mut no_redex_version,
                        &mut scratch_replacements,
                    );
                    self.transport_seen = scratch_seen;
                    self.transport_no_redex = scratch_no_redex;
                    self.transport_no_redex_version = no_redex_version;
                    self.transport_replacements = scratch_replacements;
                    match normalized? {
                        Some((norm, reps)) => {
                            if !reps.is_empty()
                                && let Some(mut inh) = self.closed_atomic_inhabitant(norm)?
                            {
                                for rep in reps.into_iter().rev() {
                                    inh = self.replace_evidence(rep, inh, true);
                                }
                                Some(inh)
                            } else {
                                None
                            }
                        }
                        None => {
                            hit_budget = true;
                            None
                        }
                    }
                }
            } else {
                match self.arena.get(current_goal) {
                    Term::Sigma { domain, codomain } if !self.occurs_free(codomain, 0) => {
                        pending.push(P::First(codomain));
                        current_goal = domain;
                        continue 'descend;
                    }
                    Term::Sigma { domain, codomain }
                        if self.arena.structurally_equal(domain, self.two) =>
                    {
                        if let Term::CaseTwo {
                            zero_branch: zero_arm,
                            one_branch: one_arm,
                            scrutinee: scrutinee_term,
                            ..
                        } = self.arena.get(codomain)
                            && matches!(self.arena.get(scrutinee_term), Term::Variable(0))
                        {
                            if !self.occurs_free(zero_arm, 0) {
                                pending.push(P::Zero(one_arm));
                                current_goal = zero_arm;
                                continue 'descend;
                            }
                            if !self.occurs_free(one_arm, 0) {
                                pending.push(P::One);
                                current_goal = one_arm;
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
                            current_goal = codomain;
                            continue 'descend;
                        }
                    }
                    Term::Dummy
                    | Term::Variable(_)
                    | Term::Sort(_)
                    | Term::Pi { .. }
                    | Term::Lambda { .. }
                    | Term::Apply { .. }
                    | Term::Sigma { .. }
                    | Term::Pair { .. }
                    | Term::Fst { .. }
                    | Term::Snd { .. }
                    | Term::Two
                    | Term::TwoZero
                    | Term::TwoOne
                    | Term::CaseTwo { .. }
                    | Term::Id { .. }
                    | Term::Refl { .. }
                    | Term::IdElim { .. }
                    | Term::Empty
                    | Term::EmptyElim { .. }
                    | Term::Squash { .. }
                    | Term::SquashIntro { .. }
                    | Term::SquashElim { .. }
                    | Term::Box { .. }
                    | Term::BoxIntro { .. }
                    | Term::BoxElim { .. }
                    | Term::Constant { .. } => None,
                }
            };
            loop {
                match pending.pop() {
                    Some(P::First(scrutinee_term)) => {
                        if let Some(first_proof) = inhabitant {
                            pending.push(P::Second(first_proof));
                            current_goal = scrutinee_term;
                            continue 'descend;
                        }
                    }
                    Some(P::Second(first_proof)) => {
                        inhabitant =
                            inhabitant.map(|scrutinee_term| self.pair(first_proof, scrutinee_term))
                    }
                    Some(P::Zero(one_arm)) => {
                        if let Some(pair_proof) = inhabitant {
                            inhabitant = Some(self.pair(self.two_zero, pair_proof));
                        } else if !self.occurs_free(one_arm, 0) {
                            pending.push(P::One);
                            current_goal = one_arm;
                            continue 'descend;
                        }
                    }
                    Some(P::One) => {
                        inhabitant = inhabitant
                            .map(|payload_evidence| self.pair(self.two_one, payload_evidence))
                    }
                    Some(P::Body(domain_ty)) => {
                        inhabitant = inhabitant.map(|body_proof| self.lam(domain_ty, body_proof))
                    }
                    None => {
                        if inhabitant.is_none()
                            && !hit_budget
                            && self.no_inhabitant_version == self.transport_no_redex_version()
                        {
                            self.no_inhabitant.insert(goal.arena_index());
                        }
                        return Ok(inhabitant);
                    }
                }
            }
        }
    }

    pub(super) fn order_contradiction_big(
        &mut self,
        strict: bool,
        left_term: TermHandle,
        right_term: TermHandle,
        left_value: &BigInt,
        right_value: &BigInt,
        evidence: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if strict && left_value == right_value {
            return self.irreflexive(left_term, evidence).map(Some);
        }
        let Some(back) = self.big_lt_numeral(right_value, left_value)? else {
            return Ok(None);
        };
        let looped = self.ord_trans(
            strict, true, left_term, right_term, left_term, evidence, back,
        )?;
        self.irreflexive(left_term, looped).map(Some)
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
        if let Some((ty, left_term, right_term)) = self.identity_parts(prem) {
            if self.arena.structurally_equal(ty, self.two) {
                let left_lit = if self.arena.structurally_equal(left_term, self.two_one) {
                    true
                } else if self.arena.structurally_equal(left_term, self.two_zero) {
                    false
                } else {
                    return Ok(None);
                };
                if !self.arena.structurally_equal(
                    right_term,
                    if left_lit {
                        self.two_zero
                    } else {
                        self.two_one
                    },
                ) {
                    return Ok(None);
                }
                return Ok(Some(self.two_identity_discriminant(
                    left_term, right_term, goal, left_lit, ev,
                )));
            }
            let (Some(lv), Some(rv)) = (
                self.closed_math_value_ref(left_term),
                self.closed_math_value_ref(right_term),
            ) else {
                return Ok(None);
            };
            if lv == rv {
                return Ok(None);
            }
            let (lv, rv) = (lv.clone(), rv.clone());
            let (low_val, high_val, lov, hiv, eq) = if lv < rv {
                (left_term, right_term, lv, rv, ev)
            } else {
                (
                    right_term,
                    left_term,
                    rv,
                    lv,
                    self.symmetry(ty, left_term, right_term, ev),
                )
            };
            let Some(strict) = self.big_lt_numeral(&lov, &hiv)? else {
                return Ok(None);
            };
            let looped = self.ord_subst(true, true, low_val, high_val, high_val, eq, strict)?;
            let absurd = self.irreflexive(high_val, looped)?;
            return Ok(Some(self.empty_elim(goal, absurd)));
        }
        let Some((strict, left_term, right_term)) = (match self.integer_relation(prem) {
            Some(IntegerRelation::LessThan { left, right }) => Some((true, left, right)),
            Some(IntegerRelation::LessOrEqual { left, right }) => Some((false, left, right)),
            _ => None,
        }) else {
            return Ok(None);
        };
        if strict && self.arena.structurally_equal(left_term, right_term) {
            let absurd = self.irreflexive(left_term, ev)?;
            return Ok(Some(self.empty_elim(goal, absurd)));
        }
        let (Some(lv), Some(rv)) = (
            self.closed_math_value_ref(left_term),
            self.closed_math_value_ref(right_term),
        ) else {
            return Ok(None);
        };
        if (strict && lv < rv) || (!strict && lv <= rv) {
            return Ok(None);
        }
        let absurd = if strict && lv == rv {
            self.irreflexive(left_term, ev)?
        } else {
            let (lv, rv) = (lv.clone(), rv.clone());
            let Some(absurd) =
                self.order_contradiction_big(strict, left_term, right_term, &lv, &rv, ev)?
            else {
                return Ok(None);
            };
            absurd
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
        let mut remaining = MAX_ELABORATION_NODES;
        if let Some(result_proof) = self.oriented_coercion(prem, goal, ev, &mut remaining)? {
            return Ok(Some(result_proof));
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
        let make_req = |prem_term, goal_term, ev_term| R {
            p: prem_term,
            g: goal_term,
            e: ev_term,
        };
        let mut failed_pairs = crate::bounded_denotation::FlatU64Set::new();
        let (mut pending, mut work) = (Vec::new(), W::Coerce(make_req(prem, goal, ev)));
        'drive: loop {
            let mut coerced_evidence = match work {
                W::Coerce(req) => {
                    let key = (req.p.arena_index(), req.g.arena_index());
                    let packed_key = (key.0 as u64) | ((key.1 as u64) << 32);
                    if failed_pairs.contains(packed_key) {
                        None
                    } else if let Some(next_remaining) = rem.checked_sub(1) {
                        *rem = next_remaining;
                        pending.push(P::MemoFail(key));
                        pending.push(P::Fallback(req));
                        if self.arena.structurally_equal(req.p, req.g) {
                            Some(req.e)
                        } else if let Some(inh) = self.closed_inhabitant(req.g)? {
                            Some(inh)
                        } else {
                            pending.push(P::Refutation(req));
                            work = W::Refute(req);
                            continue 'drive;
                        }
                    } else {
                        None
                    }
                }
                W::Refute(req) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(req.p)
                        && !self.occurs_free(codomain, 0)
                    {
                        let first_proof = self.fst(req.e);
                        pending.push(P::RefuteFirst(req, codomain));
                        work = W::Refute(make_req(domain, req.g, first_proof));
                        continue 'drive;
                    }
                    self.closed_relation_refutation(req.p, req.e, req.g)?
                }
                W::Shape(req) => match (self.arena.get(req.p), self.arena.get(req.g)) {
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
                            Some(self.symmetry(ty, left, right, req.e))
                        } else if let Some(ev) =
                            self.boolean_goal_transport(req.p, req.g, req.e, true)?
                        {
                            Some(ev)
                        } else if self.arena.structurally_equal(ty, self.two) {
                            self.integer_comparison_from_two(req.p, req.g, req.e)?
                        } else if self.arena.structurally_equal(gty, self.two) {
                            self.integer_comparison_to_two(req.p, req.g, req.e)?
                        } else {
                            None
                        }
                    }
                    (Term::Id { ty, .. }, _) if self.arena.structurally_equal(ty, self.two) => {
                        if let Some(ev) = self.boolean_goal_transport(req.p, req.g, req.e, false)? {
                            Some(ev)
                        } else {
                            self.integer_comparison_from_two(req.p, req.g, req.e)?
                        }
                    }
                    (
                        Term::Pi { domain, codomain },
                        Term::Pi {
                            domain: gd,
                            codomain: gc,
                        },
                    ) if !self.occurs_free(codomain, 0) && !self.occurs_free(gc, 0) => {
                        let hyp_var = self.var(0);
                        pending.push(P::FnArg(req.e, codomain, gd, gc));
                        work = W::Coerce(make_req(gd, domain, hyp_var));
                        continue 'drive;
                    }
                    (
                        Term::Sigma { domain, codomain },
                        Term::Sigma {
                            domain: gd,
                            codomain: gc,
                        },
                    ) => {
                        let first_proof = self.fst(req.e);
                        pending.push(P::ProdFirst(req, domain, codomain, gd, gc));
                        work = W::Coerce(make_req(domain, gd, first_proof));
                        continue 'drive;
                    }
                    (Term::Pi { .. }, Term::Id { ty, .. })
                        if self.arena.structurally_equal(ty, self.two) =>
                    {
                        if let Some(ev) = self.boolean_negation_to_complement(req.p, req.g, req.e) {
                            Some(ev)
                        } else {
                            self.negated_proposition_to_two(req.p, req.g, req.e)?
                        }
                    }
                    (_, Term::Id { ty, .. }) if self.arena.structurally_equal(ty, self.two) => {
                        if let Some(ev) = self.integer_comparison_to_two(req.p, req.g, req.e)? {
                            Some(ev)
                        } else {
                            self.conjunction_to_two(req.p, req.g, req.e)?
                        }
                    }
                    _ => None,
                },
                W::Shuffle(req) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(req.p)
                        && !self.occurs_free(codomain, 0)
                    {
                        let proj = self.fst(req.e);
                        pending.push(P::ShuffleFirst(req, codomain));
                        work = W::Coerce(make_req(domain, req.g, proj));
                    } else {
                        work = W::ShuffleRest(req);
                    }
                    continue 'drive;
                }
                W::ShuffleRest(req) => {
                    if let Some((motive_term, zero_arm, one_arm)) = self.tagged_sum_parts(req.p) {
                        let (tag, sg, goal_term) = (
                            self.var(0),
                            shift(&mut self.arena, req.g, 0, 2),
                            shift(&mut self.arena, req.g, 0, 1),
                        );
                        let pf = self.case_two(motive_term, zero_arm, one_arm, tag);
                        let body = self.pi(pf, sg);
                        let cm = self.lam(self.two, body);
                        work = W::Cases(C {
                            m: cm,
                            z: zero_arm,
                            o: one_arm,
                            gz: goal_term,
                            go: goal_term,
                            e: req.e,
                        });
                    } else {
                        work = W::ShuffleGoal(req);
                    }
                    continue 'drive;
                }
                W::ShuffleGoal(req) => {
                    if let Term::Sigma { domain, codomain } = self.arena.get(req.g)
                        && !self.occurs_free(codomain, 0)
                    {
                        pending.push(P::GoalFirst(req, codomain));
                        work = W::Coerce(make_req(req.p, domain, req.e));
                        continue 'drive;
                    }
                    if let Some((_, zero_arm, one_arm)) = self.tagged_sum_parts(req.g) {
                        pending.push(P::TagZero(req, one_arm));
                        work = W::Coerce(make_req(req.p, zero_arm, req.e));
                        continue 'drive;
                    }
                    None
                }
                W::Cases(cases_term) => {
                    let hyp_var = self.var(0);
                    pending.push(P::CaseZero(cases_term));
                    work = W::Coerce(make_req(cases_term.z, cases_term.gz, hyp_var));
                    continue 'drive;
                }
            };
            loop {
                let Some(pending_frame) = pending.pop() else {
                    return Ok(coerced_evidence);
                };
                match pending_frame {
                    P::MemoFail(key) => {
                        if coerced_evidence.is_none() && *rem > 0 {
                            failed_pairs.insert((key.0 as u64) | ((key.1 as u64) << 32));
                        }
                    }
                    P::Fallback(req) => {
                        if coerced_evidence.is_none() {
                            work = W::Shuffle(req);
                            continue 'drive;
                        }
                    }
                    P::Refutation(req) => {
                        if coerced_evidence.is_none() {
                            work = W::Shape(req);
                            continue 'drive;
                        }
                    }
                    P::RefuteFirst(req, cod) => {
                        if coerced_evidence.is_none() {
                            let second_proof = self.snd(req.e);
                            work = W::Refute(make_req(cod, req.g, second_proof));
                            continue 'drive;
                        }
                    }
                    P::FnArg(ev_term, cod, gd, gc) => {
                        if let Some(arg) = coerced_evidence {
                            let first_proof = shift(&mut self.arena, ev_term, 0, 1);
                            let app = self.app(first_proof, arg);
                            pending.push(P::FnBody(gd));
                            work = W::Coerce(make_req(cod, gc, app));
                            continue 'drive;
                        }
                    }
                    P::FnBody(domain_ty) => {
                        coerced_evidence =
                            coerced_evidence.map(|body_proof| self.lam(domain_ty, body_proof))
                    }
                    P::ProdFirst(req, dom, cod, gd, gc) => {
                        if let Some(first) = coerced_evidence {
                            let cases = match (self.arena.get(cod), self.arena.get(gc)) {
                                (
                                    Term::CaseTwo {
                                        motive: motive_term,
                                        zero_branch: zero_arm,
                                        one_branch: one_arm,
                                        scrutinee: second_proof,
                                    },
                                    Term::CaseTwo {
                                        motive: gm,
                                        zero_branch: gz,
                                        one_branch: go,
                                        scrutinee: gs,
                                    },
                                ) if self.arena.structurally_equal(motive_term, gm)
                                    && self.arena.structurally_equal(dom, gd)
                                    && matches!(
                                        self.arena.get(second_proof),
                                        Term::Variable(0)
                                    )
                                    && matches!(self.arena.get(gs), Term::Variable(0))
                                    && [motive_term, zero_arm, one_arm, gz, go]
                                        .into_iter()
                                        .all(|prem_term| !self.occurs_free(prem_term, 0)) =>
                                {
                                    let (t0, t1) = (self.var(0), self.var(1));
                                    let pf = self.case_two(motive_term, zero_arm, one_arm, t0);
                                    let (sm, sgz, sgo) = (
                                        shift(&mut self.arena, motive_term, 0, 1),
                                        shift(&mut self.arena, gz, 0, 1),
                                        shift(&mut self.arena, go, 0, 1),
                                    );
                                    let gf = self.case_two(sm, sgz, sgo, t1);
                                    let body = self.pi(pf, gf);
                                    let cm = self.lam(self.two, body);
                                    Some(C {
                                        m: cm,
                                        z: zero_arm,
                                        o: one_arm,
                                        gz,
                                        go,
                                        e: req.e,
                                    })
                                }
                                _ => None,
                            };
                            if let Some(cases_term) = cases {
                                pending.push(P::PairSecond(first));
                                work = W::Cases(cases_term);
                                continue 'drive;
                            }
                            if !self.occurs_free(cod, 0) && !self.occurs_free(gc, 0) {
                                let second_proof = self.snd(req.e);
                                pending.push(P::PairSecond(first));
                                work = W::Coerce(make_req(cod, gc, second_proof));
                                continue 'drive;
                            }
                            coerced_evidence = None;
                        }
                    }
                    P::PairSecond(first_evidence) => {
                        coerced_evidence = coerced_evidence
                            .map(|second_evidence| self.pair(first_evidence, second_evidence))
                    }
                    P::CaseZero(cases_term) => {
                        if let Some(co) = coerced_evidence {
                            let zb = self.lam(cases_term.z, co);
                            let hyp_var = self.var(0);
                            pending.push(P::CaseOne(cases_term, zb));
                            work = W::Coerce(make_req(cases_term.o, cases_term.go, hyp_var));
                            continue 'drive;
                        }
                    }
                    P::CaseOne(cases_term, zb) => {
                        if let Some(co) = coerced_evidence {
                            let ob = self.lam(cases_term.o, co);
                            let (tag, arg) = (self.fst(cases_term.e), self.snd(cases_term.e));
                            let elim = self.case_two(cases_term.m, zb, ob, tag);
                            coerced_evidence = Some(self.app(elim, arg));
                        }
                    }
                    P::ShuffleFirst(req, cod) => {
                        if coerced_evidence.is_none() {
                            let second_evidence = self.snd(req.e);
                            pending.push(P::ShuffleSecond(req));
                            work = W::Coerce(make_req(cod, req.g, second_evidence));
                            continue 'drive;
                        }
                    }
                    P::ShuffleSecond(req) => {
                        if coerced_evidence.is_none() {
                            work = W::ShuffleRest(req);
                            continue 'drive;
                        }
                    }
                    P::GoalFirst(req, cod) => {
                        if let Some(first_proof) = coerced_evidence {
                            pending.push(P::PairSecond(first_proof));
                            work = W::Coerce(make_req(req.p, cod, req.e));
                            continue 'drive;
                        }
                    }
                    P::TagZero(req, one_arm) => {
                        if let Some(payload_evidence) = coerced_evidence {
                            coerced_evidence = Some(self.pair(self.two_zero, payload_evidence));
                        } else {
                            pending.push(P::TagOne);
                            work = W::Coerce(make_req(req.p, one_arm, req.e));
                            continue 'drive;
                        }
                    }
                    P::TagOne => {
                        coerced_evidence =
                            coerced_evidence.map(|prem_term| self.pair(self.two_one, prem_term))
                    }
                }
            }
        }
    }
}

#[path = "equality/closed_eval.rs"]
mod closed_eval;
#[cfg(test)]
#[path = "equality/tests.rs"]
mod tests;
#[path = "equality/transport.rs"]
pub(super) mod transport;
