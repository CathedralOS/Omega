// Memoized per-value integer bound search, cycle-safe slot state, and deep-chain iterative prewarming.

use super::super::*;

impl<'a> Prover<'a> {
    pub(in crate::proofs::prove) fn bound_from_arithmetic_image(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Result<Bound, Unproven> {
        let lifted =
            lift_exact_integer_order(&Proposition::LessOrEqual(term.clone(), term.clone()));
        let Some(Proposition::IntegerMathLessOrEqual(expression, _)) = &lifted else {
            return Err("comparison term outside the scalar subset");
        };
        let relation = self.arithmetic_image(expression, direction)?;
        let equality = self
            .reflexive(Proposition::IntegerMathEqual(
                expression.clone(),
                expression.clone(),
            ))
            .ok_or("the kernel refuses the expression identity")?;
        self.carrier_bound_from_image(term, relation, equality, direction)
            .ok_or("image bound is outside the comparison type")
    }

    /// Bound an OR with a literal by replaying the operation in the kernel.
    /// For AND the pointwise bitwise relation can also bound a runtime mask:
    /// - Upper: `(a & b) <= a` and `(a & b) <= b` whenever the kernel accepts
    ///   the order, chained to each operand's literal or upper bound.
    /// - Lower: `0 <= (a & b)` whenever the kernel accepts it (such as a signed
    ///   mask with a nonnegative literal).
    pub(in crate::proofs::prove) fn bitwise_bound(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        if matches!(term, ScalarTerm::IntegerBitwiseOr { .. }) {
            return self.chain_step(None, term, integer, term, direction);
        }
        let ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } = term
        else {
            return None;
        };
        if *scalar_type != integer
            || integer.carrier() != IntegerCarrier::Fixed
            || integer.is_address()
        {
            return None;
        }
        match direction {
            Direction::Upper => {
                let mut best: Option<Bound> = None;
                for operand in [left.as_ref(), right.as_ref()] {
                    let Some(le_operand) =
                        self.closed(Proposition::LessOrEqual(term.clone(), operand.clone()))
                    else {
                        continue;
                    };
                    let candidate = if let Some(literal) = BoundLiteral::from_scalar(operand) {
                        let proof =
                            self.literal_endpoint(le_operand, operand, &literal, Direction::Upper)?;
                        Some(Bound { literal, proof })
                    } else if matches!(operand, ScalarTerm::Value { .. }) {
                        self.through(le_operand, operand, Direction::Upper)
                    } else if matches!(operand, ScalarTerm::IntegerBitwiseAnd { .. }) {
                        self.bitwise_bound(operand, integer, Direction::Upper)
                            .and_then(|inner| {
                                Some(Bound {
                                    literal: inner.literal,
                                    proof: chain(le_operand, inner.proof).ok()?,
                                })
                            })
                    } else {
                        None
                    };
                    if let Some(next) = candidate {
                        best = Some(match best {
                            Some(current) => direction.tighter(integer, current, next),
                            None => next,
                        });
                    }
                }
                best
            }
            Direction::Lower => {
                let zero = ScalarTerm::integer(integer, integer.zero()).ok()?;
                let zero_le = self.closed(Proposition::LessOrEqual(zero, term.clone()))?;
                Some(Bound {
                    literal: integer.zero().into(),
                    proof: zero_le,
                })
            }
        }
    }

    /// An order fact can bound an expression directly, including a definition
    /// unfolded into a caller's contract. Use its tightest closed endpoint.
    pub(in crate::proofs::prove) fn literal_order_bound(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        let mut best: Option<Bound> = None;
        if let ScalarTerm::Value { id, .. } = term
            && self.bound_facts().tracks_value(*id)
        {
            let mut cursor = BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(*id, &mut cursor) {
                let current = best.as_ref().map(|bound| &bound.literal);
                if let Some(next) =
                    self.literal_bound_from_fact(index, term, integer, direction, current)
                    && direction.improves(integer, &next, best.as_ref())
                {
                    best = Some(next);
                }
            }
            return best;
        }
        for index in 0..self.facts.len() {
            let current = best.as_ref().map(|bound| &bound.literal);
            if let Some(next) =
                self.literal_bound_from_fact(index, term, integer, direction, current)
                && direction.improves(integer, &next, best.as_ref())
            {
                best = Some(next);
            }
        }
        best
    }

    /// A predicate can unfold an operation that already produced a scalar
    /// here. Each value with that exact definition can supply a bound on the
    /// unfolded term, so use the tightest one available in this context.
    pub(in crate::proofs::prove) fn bound_on_definition(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        let (index, bound) = self
            .axioms
            .iter()
            .enumerate()
            .filter_map(|(index, axiom)| {
                let value = match axiom {
                    Proposition::Equal(
                        ScalarTerm::Value {
                            id,
                            scalar_type: ScalarType::Integer(result_type),
                        },
                        definition,
                    ) if definition == term && *result_type == integer => *id,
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
                    | Proposition::ModelSpecificWritten { .. } => return None,
                };
                self.bound(value, direction).map(|bound| (index, bound))
            })
            .reduce(|best, next| {
                if direction.improves(integer, &next.1, Some(&best.1)) {
                    next
                } else {
                    best
                }
            })?;
        let goal = Self::oriented(term, bound.literal.scalar(integer)?, direction);
        let equality = node(
            self.axioms.get(index)?.clone(),
            ProofRule::SemanticAxiom { index },
        );
        Some(Bound {
            literal: bound.literal,
            proof: node(
                goal,
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(bound.proof),
                    equalities: vec![Arc::new(equality)],
                },
            ),
        })
    }

    /// The proof that a bound evidence part needs: `Truth` for a literal
    /// operand, the value's bound otherwise.
    pub(in crate::proofs::prove) fn evidence(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        match term {
            semantic_vocabulary::scalar_integer_literal!() => {
                Ok(primitive(Proposition::Truth, PrimitiveJudgment::Truth))
            }
            ScalarTerm::Value { id, .. } => self
                .bound(*id, direction)
                .map(|bound| bound.proof)
                .ok_or("operand has no bound"),
            semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | semantic_vocabulary::ScalarTerm::Boolean(_)
            | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
            | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
            | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
            | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                Err("operand outside the scalar subset")
            }
        }
    }

    /// The best bound on `value` in `direction`, recorded for this goal set.
    pub(in crate::proofs::prove) fn bound(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<Bound> {
        self.bound_endpoint(value, direction)?;
        self.copy_recorded_bound(value, direction)
    }

    fn bound_slot(&self, value: ValueId, direction: Direction) -> Option<&Slot> {
        if self.assumptions.scoped_depth == 0 {
            self.definitions.get(value)?;
            Some(
                self.bounds
                    .as_ref()
                    .and_then(|bounds| bounds.get(value))
                    .map_or(&Slot::Unknown, |row| &row[direction.index()]),
            )
        } else {
            self.definitions.get(value)?;
            Some(
                self.scoped_bounds
                    .get(&(
                        value,
                        direction.index() as u8,
                        self.assumptions.scoped_depth as u32,
                    ))
                    .unwrap_or(&Slot::Unknown),
            )
        }
    }

    fn set_bound_slot(&mut self, value: ValueId, direction: Direction, slot: Slot) -> Option<()> {
        if self.assumptions.scoped_depth == 0 {
            self.definitions.get(value)?;
            let bounds = self.bounds.get_or_insert_with(|| {
                let mut table = self
                    .activity
                    .scratch
                    .worker()
                    .spare_bounds
                    .take()
                    .unwrap_or_default();
                table.family = self.definitions.family().clone();
                table
                    .rows
                    .resize_with(table.family.len(), || [Slot::Unknown, Slot::Unknown]);
                #[cfg(test)]
                {
                    self.activity.value_rows =
                        self.activity.value_rows.saturating_add(table.rows.len());
                }
                table
            });
            bounds.set(value, direction, slot);
        } else {
            self.definitions.get(value)?;
            self.scoped_bounds.insert(
                (
                    value,
                    direction.index() as u8,
                    self.assumptions.scoped_depth as u32,
                ),
                slot,
            );
        }
        Some(())
    }

    pub(in crate::proofs::prove) fn copy_recorded_bound(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<Bound> {
        #[cfg(test)]
        {
            self.activity.bound_proof_evidence_copies += 1;
        }
        match self.bound_slot(value, direction)? {
            Slot::Done(bound) => bound.as_deref().cloned(),
            Slot::InProgress(bound) => {
                let in_progress_bound = bound.as_deref().cloned();
                self.bound_hit_in_progress = true;
                in_progress_bound
            }
            Slot::Unknown => None,
        }
    }

    /// Settle the same search without copying its proof evidence. A relation
    /// needs the endpoint first; evidence matters only if that endpoint
    /// tightens the best bound already retained by its caller.
    pub(in crate::proofs::prove) fn bound_literal(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<IntegerValue> {
        self.bound_endpoint(value, direction)?.compact()
    }

    pub(in crate::proofs::prove) fn bound_endpoint(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<BoundLiteral> {
        match self.bound_slot(value, direction)? {
            Slot::Done(bound) => return bound.as_ref().map(|bound| bound.literal.clone()),
            // A recursive candidate may reuse an already completed proof,
            // never the candidate currently being derived. With no such
            // proof this relation cycle contributes nothing.
            Slot::InProgress(bound) => {
                let literal = bound.as_ref().map(|bound| bound.literal.clone());
                self.bound_hit_in_progress = true;
                #[cfg(test)]
                if literal.is_some() {
                    self.activity.in_progress_bound_reuses += 1;
                }
                return literal;
            }
            Slot::Unknown => {}
        }
        if self.assumptions.scoped_depth == 0
            && self.bound_search_depth >= 8
            && !self.prewarming_bounds
        {
            self.prewarm_deep_bounds(value, direction);
            if let Slot::Done(bound) = self.bound_slot(value, direction)? {
                return bound.as_ref().map(|bound| bound.literal.clone());
            }
        }
        self.settle_bound_slot(value, direction)
    }

    pub(in crate::proofs::prove) fn landed_literal(
        &mut self,
        value: ValueId,
        integer: IntegerType,
    ) -> Option<BoundLiteral> {
        let lower_slot = self.bound_slot(value, Direction::Lower)?;
        let upper_slot = self.bound_slot(value, Direction::Upper)?;
        match (lower_slot, upper_slot) {
            (Slot::Done(None), _) | (_, Slot::Done(None)) => return None,
            (Slot::Done(Some(lower)), Slot::Done(Some(upper))) => {
                return (lower.literal.compare(integer, &upper.literal) == Some(Ordering::Equal))
                    .then(|| lower.literal.clone());
            }
            (Slot::Unknown, Slot::Unknown)
                if integer.minimum_value().is_some()
                    && integer.maximum_value().is_some()
                    && !self.bound_facts().has_any_for(value) =>
            {
                // Fixed-width values with no bound facts can only settle to
                // their distinct carrier endpoints (`min < max`).
                return None;
            }
            (Slot::Unknown, Slot::Unknown)
                if integer.minimum_value().is_some() && integer.maximum_value().is_none() =>
            {
                let upper = self.bound_endpoint(value, Direction::Upper)?;
                let lower = self.bound_endpoint(value, Direction::Lower)?;
                return (lower.compare(integer, &upper) == Some(Ordering::Equal)).then_some(lower);
            }
            (
                Slot::Unknown | Slot::InProgress(..) | Slot::Done(..),
                Slot::Unknown | Slot::InProgress(..) | Slot::Done(..),
            ) => {}
        }
        let lower = self.bound_endpoint(value, Direction::Lower)?;
        let upper = self.bound_endpoint(value, Direction::Upper)?;
        (lower.compare(integer, &upper) == Some(Ordering::Equal)).then_some(lower)
    }

    fn settle_bound_slot(&mut self, value: ValueId, direction: Direction) -> Option<BoundLiteral> {
        self.set_bound_slot(value, direction, Slot::InProgress(None))?;
        let saved_case_split = std::mem::replace(&mut self.case_split, false);
        self.bound_search_depth = self.bound_search_depth.saturating_add(1);
        let best = self.with_search_stack(|prover| prover.search(value, direction));
        self.bound_search_depth = self.bound_search_depth.saturating_sub(1);
        self.case_split = saved_case_split;
        let literal = best.as_ref().map(|bound| bound.literal.clone());
        self.set_bound_slot(value, direction, Slot::Done(best))?;
        literal
    }

    /// Iteratively pre-settle deep acyclic bound dependency chains bottom-up so
    /// long SSA expression chains (e.g. `0 + 1 + 1 + ...`) never recurse deep
    /// on ordinary thread stacks while preserving exact `Slot::InProgress`
    /// cycle semantics for cyclic relations.
    #[inline(never)]
    fn prewarm_deep_bounds(&mut self, root: ValueId, root_direction: Direction) {
        const PREWARM_DEPTH_THRESHOLD: usize = 4;

        let mut root_deps = Vec::new();
        self.direct_bound_dependencies(root, root_direction, &mut root_deps);
        if root_deps.is_empty() {
            return;
        }

        struct Frame {
            value: ValueId,
            direction: Direction,
            deps: Vec<(ValueId, Direction)>,
            next: usize,
            has_cycle: bool,
        }

        // DFS visitation states: 1 = active on stack, 2 = settled acyclic,
        // 3 = participates in a cycle (skipped so `Slot::InProgress` handles it).
        let mut state: CandidateMap<(ValueId, usize), u8> = CandidateMap::default();
        state.insert((root, root_direction.index()), 1);
        let mut stack = vec![Frame {
            value: root,
            direction: root_direction,
            deps: root_deps,
            next: 0,
            has_cycle: false,
        }];
        let mut order: Vec<(ValueId, Direction)> = Vec::new();
        let mut max_depth = 1usize;

        while let Some(frame) = stack.last_mut() {
            if frame.next < frame.deps.len() {
                let (dep_value, dep_dir) = frame.deps[frame.next];
                frame.next += 1;
                let is_unknown = matches!(self.bound_slot(dep_value, dep_dir), Some(Slot::Unknown));
                if !is_unknown {
                    continue;
                }
                match state.get(&(dep_value, dep_dir.index())).copied() {
                    Some(1) | Some(3) => {
                        frame.has_cycle = true;
                    }
                    Some(2) => {}
                    _ => {
                        state.insert((dep_value, dep_dir.index()), 1);
                        let mut deps = Vec::new();
                        self.direct_bound_dependencies(dep_value, dep_dir, &mut deps);
                        stack.push(Frame {
                            value: dep_value,
                            direction: dep_dir,
                            deps,
                            next: 0,
                            has_cycle: false,
                        });
                        if stack.len() > max_depth {
                            max_depth = stack.len();
                        }
                    }
                }
            } else {
                let finished = stack.pop().expect("active prewarm frame");
                if finished.has_cycle {
                    state.insert((finished.value, finished.direction.index()), 3);
                    if let Some(parent) = stack.last_mut() {
                        parent.has_cycle = true;
                    }
                } else {
                    state.insert((finished.value, finished.direction.index()), 2);
                    if !stack.is_empty() {
                        order.push((finished.value, finished.direction));
                    }
                }
            }
        }

        if max_depth < PREWARM_DEPTH_THRESHOLD {
            return;
        }
        self.prewarming_bounds = true;
        for (value, direction) in order {
            let is_unknown = matches!(self.bound_slot(value, direction), Some(Slot::Unknown));
            if is_unknown {
                let _ = self.settle_bound_slot(value, direction);
            }
        }
        self.prewarming_bounds = false;
    }

    #[inline(never)]
    fn direct_bound_dependencies(
        &self,
        value: ValueId,
        direction: Direction,
        out: &mut Vec<(ValueId, Direction)>,
    ) {
        let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value) else {
            return;
        };
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));

        // Direct literal equality returns before any recursive search.
        let mut cursor = BoundFactCursor::default();
        while let Some(index) = self.bound_facts().next(value, &mut cursor) {
            match self.facts[index].proposition() {
                Proposition::Equal(left, right)
                    if (left == &subject && right.integer_value().is_some())
                        || (right == &subject && left.integer_value().is_some()) =>
                {
                    return;
                }
                Proposition::IntegerMathEqual(left, right)
                    if matches!(left, IntegerMathTerm::IntegerLiteral(_))
                        || matches!(right, IntegerMathTerm::IntegerLiteral(_)) =>
                {
                    return;
                }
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }

        fn push_unique(
            out: &mut Vec<(ValueId, Direction)>,
            value: ValueId,
            dep: (ValueId, Direction),
        ) {
            if dep.0 != value && !out.contains(&dep) {
                out.push(dep);
            }
        }

        // `bound_from_definition_fact` and `landed_expression_bound` can query
        // `landed_literal` (both `Lower` and `Upper`) for every `ValueId`
        // appearing anywhere inside a compound expression, including nested
        // operands of casts, widens, adds, and subtracts.
        fn push_expression_deps(
            out: &mut Vec<(ValueId, Direction)>,
            value: ValueId,
            direction: Direction,
            expression: &ScalarTerm,
        ) {
            expression.visit_value_ids(|id| {
                push_unique(out, value, (id, direction));
                push_unique(out, value, (id, direction.opposite()));
                true
            });
        }

        let mut cursor = BoundFactCursor::default();
        while let Some(index) = self.bound_facts().next(value, &mut cursor) {
            let axiom = self.facts[index].axiom;
            match self.facts[index].proposition() {
                Proposition::Equal(output, expression)
                    if output == &subject && (axiom.is_some() || !is_bare_scalar(expression)) =>
                {
                    push_expression_deps(out, value, direction, expression);
                }
                Proposition::Equal(expression, output)
                    if output == &subject && axiom.is_none() && !is_bare_scalar(expression) =>
                {
                    push_expression_deps(out, value, direction, expression);
                }
                Proposition::LessOrEqual(near, far) | Proposition::LessThan(near, far) => {
                    if direction == Direction::Upper && near == &subject {
                        if let ScalarTerm::Value { id, .. } = far {
                            push_unique(out, value, (*id, Direction::Upper));
                        } else if !is_bare_scalar(far) {
                            push_expression_deps(out, value, direction, far);
                        }
                    } else if direction == Direction::Lower && far == &subject {
                        if let ScalarTerm::Value { id, .. } = near {
                            push_unique(out, value, (*id, Direction::Lower));
                        } else if !is_bare_scalar(near) {
                            push_expression_deps(out, value, direction, near);
                        }
                    }
                }
                Proposition::Equal(left, right)
                    if matches!(left, ScalarTerm::Value { .. })
                        && matches!(right, ScalarTerm::Value { .. })
                        && left != right =>
                {
                    if left == &subject
                        && let ScalarTerm::Value { id, .. } = right
                    {
                        push_unique(out, value, (*id, direction));
                    } else if right == &subject
                        && let ScalarTerm::Value { id, .. } = left
                    {
                        push_unique(out, value, (*id, direction));
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
    }

    pub(in crate::proofs::prove) fn search(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<Arc<Bound>> {
        let ScalarType::Integer(integer) = self.values.scalar_type(value)? else {
            return None;
        };
        #[cfg(test)]
        {
            self.activity.bound_value_searches += 1;
        }
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        let mut best = self.carrier(&subject, integer, direction);
        if !self.bound_facts().has_any_for(value)
            && best.is_some()
            && integer.maximum_value().is_some()
        {
            return best.map(Arc::new);
        }
        // Direct endpoints require no recursive search. Make their proofs
        // available before following relations or arithmetic definitions:
        // a wrapping step may need precisely this value's headroom.
        let mut candidates = BoundFactCursor::default();
        while let Some(index) = self.bound_facts().next(value, &mut candidates) {
            #[cfg(test)]
            {
                self.activity.bound_fact_visits += 1;
            }
            if let Some(next) = self.literal_bound_from_fact(
                index,
                &subject,
                integer,
                direction,
                best.as_ref().map(|bound| &bound.literal),
            ) {
                if direction.improves(integer, &next, best.as_ref()) {
                    best = Some(next);
                }
                // A direct equality supplies the exact literal. Following
                // aliases past it can store a provisional bound for a caller.
                if matches!(
                    self.facts[index].proposition(),
                    Proposition::Equal(..) | Proposition::IntegerMathEqual(..)
                ) {
                    return best.map(Arc::new);
                }
            }
        }
        if let Some(next) = self.unfolded_order_bound(
            value,
            &subject,
            integer,
            direction,
            best.as_ref().map(|bound| &bound.literal),
        ) {
            best = Some(next);
        }
        // Neighboring arm endpoints can refer back to this value. Let them
        // reuse its established direct bounds while this search is in progress.
        let disjunction_count = self.bound_facts().disjunction_count(value);
        if disjunction_count != 0 {
            self.set_bound_slot(
                value,
                direction,
                Slot::InProgress(best.clone().map(Arc::new)),
            )?;
        }
        for index in 0..disjunction_count {
            let fact_index = self.bound_facts().disjunction_at(value, index);
            if let Some(next) = self.disjunction_bound_from_fact(
                fact_index,
                &subject,
                integer,
                direction,
                best.as_ref().map(|bound| &bound.literal),
            ) && direction.improves(integer, &next, best.as_ref())
            {
                best = Some(next);
                self.set_bound_slot(
                    value,
                    direction,
                    Slot::InProgress(best.clone().map(Arc::new)),
                )?;
            }
        }
        if (best.is_none() || integer.maximum_value().is_none())
            && !self.order_neighbors_are_settled(value, &subject, direction)
            && let Some((endpoint, proof)) = self.order_endpoint(&subject, direction)
            && let Some(literal) = BoundLiteral::from_big(integer, endpoint)
        {
            let next = Bound { literal, proof };
            if direction.improves(integer, &next, best.as_ref()) {
                best = Some(next);
            }
        }
        let mut best = best.map(Arc::new);
        self.set_bound_slot(value, direction, Slot::InProgress(best.clone()))?;
        let mut candidates = BoundFactCursor::default();
        while let Some(index) = self.bound_facts().next(value, &mut candidates) {
            #[cfg(test)]
            {
                self.activity.bound_fact_visits += 1;
            }
            let current = best.as_ref().map(|bound| &bound.literal);
            if let Some(next) = self.bound_from_fact(index, &subject, integer, direction, current)
                && direction.improves(integer, &next, best.as_deref())
            {
                best = Some(Arc::new(next));
                self.set_bound_slot(value, direction, Slot::InProgress(best.clone()))?;
            }
        }
        best
    }

    /// Every path from this value starts with a carrier bound or an adjacent
    /// comparison. If those comparisons all lead to complete bounds of the
    /// same type, chaining them below already covers every such path.
    fn order_neighbors_are_settled(
        &self,
        value: ValueId,
        subject: &ScalarTerm,
        direction: Direction,
    ) -> bool {
        let mut cursor = BoundFactCursor::default();
        let mut has_bound = false;
        while let Some(index) = self.bound_facts().next(value, &mut cursor) {
            let (Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right)) =
                self.facts[index].proposition()
            else {
                return false;
            };
            let (near, far) = match direction {
                Direction::Upper => (left, right),
                Direction::Lower => (right, left),
            };
            if near != subject {
                if far == subject && matches!(near, ScalarTerm::Value { .. }) {
                    continue;
                }
                return false;
            }
            let ScalarTerm::Value { id, scalar_type } = far else {
                return false;
            };
            let Some(Slot::Done(Some(bound))) = self.bound_slot(*id, direction) else {
                return false;
            };
            if *scalar_type != subject.scalar_type()
                || (matches!(self.facts[index].proposition(), Proposition::LessThan(..))
                    && !scalar_type
                        .as_integer()
                        .is_some_and(|ty| bound.literal.stepped(ty, direction).is_some()))
            {
                return false;
            }
            has_bound = true;
        }
        has_bound
    }

    pub(in crate::proofs::prove) fn oriented(
        subject: &ScalarTerm,
        literal: ScalarTerm,
        direction: Direction,
    ) -> Proposition {
        match direction {
            Direction::Upper => Proposition::LessOrEqual(subject.clone(), literal),
            Direction::Lower => Proposition::LessOrEqual(literal, subject.clone()),
        }
    }

    pub(in crate::proofs::prove) fn carrier(
        &self,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        let literal = match direction {
            Direction::Upper => integer.maximum_value()?,
            Direction::Lower => integer.minimum_value()?,
        };
        let conclusion = Self::oriented(
            subject,
            ScalarTerm::integer(integer, literal).ok()?,
            direction,
        );
        decide_primitive(
            self.context,
            &conclusion,
            PrimitiveJudgment::IntegerCarrierBound,
        )
        .ok()?;
        Some(Bound {
            literal: literal.into(),
            proof: primitive(conclusion, PrimitiveJudgment::IntegerCarrierBound),
        })
    }

    /// `proof` of `subject R literal` (`literal R subject` for a lower bound)
    /// restated so that its literal side is the plain literal the bound names.
    /// A fact may bound a value by a closed term, such as `(20 + 11) * 3 + 1`
    /// once value-equality transport has substituted every operand, and the
    /// bound's literal is that term's value. Callers chain the proof through
    /// the literal, and the kernel's order rules match the middle endpoint
    /// exactly, so the proof must end at that literal: the closed relation
    /// between the term and its value is one more chained step.
    fn literal_endpoint(
        &self,
        proof: ProofNode,
        term: &ScalarTerm,
        literal: &BoundLiteral,
        direction: Direction,
    ) -> Option<ProofNode> {
        if matches!(term, semantic_vocabulary::scalar_integer_literal!()) {
            return Some(proof);
        }
        let plain = literal.scalar(term.scalar_type().as_integer()?)?;
        match direction {
            Direction::Upper => chain(
                proof,
                self.closed(Proposition::LessOrEqual(term.clone(), plain))?,
            ),
            Direction::Lower => chain(
                self.closed(Proposition::LessOrEqual(plain, term.clone()))?,
                proof,
            ),
        }
        .ok()
    }

    /// Compare the adjusted endpoint before building its proof. A strict
    /// comparison can tighten an existing bound even when the literals tie.
    fn literal_bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        if let Proposition::IntegerMathEqual(left, right) = self.facts[index].proposition()
            && (matches!(left, IntegerMathTerm::IntegerLiteral(_))
                || matches!(right, IntegerMathTerm::IntegerLiteral(_)))
        {
            // The closed endpoint needs no neighboring value's bound.
            return self.bound_from_fact(index, subject, integer, direction, current);
        }
        let (term, strict, equality, flip_equality) =
            direct_order_bound_match(self.facts[index].proposition(), subject, direction)?;
        let literal = BoundLiteral::from_scalar(term)?;
        let adjacent = if strict {
            Some(literal.stepped(integer, direction)?)
        } else {
            None
        };
        let endpoint = adjacent.as_ref().unwrap_or(&literal);
        if !equality
            && current.is_some_and(|current| !direction.prefers(endpoint.compare(integer, current)))
        {
            return None;
        }
        let proof = fact_proof_for_literal_bound(&self.facts, index, self.activity);
        self.build_direct_order_bound(
            proof,
            term,
            subject,
            integer,
            direction,
            literal,
            adjacent,
            equality,
            flip_equality,
        )
    }

    /// A guard may name an unfolded computation instead of the value
    /// used by later arithmetic. Look up its direct endpoints without
    /// recursively proving any goals or unfolding once per candidate.
    fn unfolded_order_bound(
        &mut self,
        value: ValueId,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        let side = direction.index();
        let orders = &self.bound_facts().expression_orders[side];
        if orders.is_empty() {
            return None;
        }
        let (_, definition) = self.value_definition(value)?;
        // Substituting operands leaves the outer operator intact. Bare
        // copies inherit the original value's bounds through the equality.
        let head = std::mem::discriminant(definition);
        let limit = orders.iter().find_map(|&index| {
            let (_, left, right) = order(self.facts[index].proposition())?;
            let (term, limit) = match direction {
                Direction::Upper => (left, right),
                Direction::Lower => (right, left),
            };
            (std::mem::discriminant(term) == head && limit.scalar_type() == subject.scalar_type())
                .then(|| limit.clone())
        })?;
        let denoted = self.transported_goal(&Self::oriented(subject, limit, direction))?;
        let (_, left, right) = order(&denoted)?;
        let expanded = match direction {
            Direction::Upper => left,
            Direction::Lower => right,
        };
        let mut best: Option<Bound> = None;
        for ordinal in 0..self.bound_facts().expression_orders[side].len() {
            let index = self.bound_facts().expression_orders[side][ordinal];
            let limit = best.as_ref().map(|bound| &bound.literal).or(current);
            if let Some(next) =
                self.literal_bound_from_fact(index, expanded, integer, direction, limit)
            {
                best = Some(next);
            }
        }
        let bound = best?;
        let goal = Self::oriented(subject, bound.literal.scalar(integer)?, direction);
        // Recheck the actual endpoint, including any strict integer step.
        if self.transported_goal(&goal)? != bound.proof.conclusion {
            return None;
        }
        Some(Bound {
            literal: bound.literal,
            proof: self.transport_selected(goal, Arc::new(bound.proof), false),
        })
    }

    fn build_direct_order_bound(
        &self,
        mut proof: ProofNode,
        term: &ScalarTerm,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        literal: BoundLiteral,
        adjacent: Option<BoundLiteral>,
        equality: bool,
        flip_equality: bool,
    ) -> Option<Bound> {
        if flip_equality {
            proof = flip(proof).ok()?;
        }
        if equality {
            proof = weaken(proof).ok()?;
        }
        let proof = self.literal_endpoint(proof, term, &literal, direction)?;
        finish_order_bound(subject, integer, direction, proof, literal, adjacent)
    }

    /// Extract a literal bound on `subject` when every arm of a disjunctive fact
    /// supplies a bound in `direction`, either on its own or by chaining to a
    /// bound established outside the arm. Disjunction elimination replays the
    /// resulting bounds without searching under branch assumptions.
    fn disjunction_bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        let Proposition::Disjunction(arms) = self.facts[index].proposition() else {
            return None;
        };
        // Settle only the value endpoints named by a usable arm relation.
        // This search uses the surrounding facts and the usual cycle guard.
        let mut neighbors = Vec::new();
        let mut pending = Vec::new();
        for arm in arms {
            let mut has_endpoint = false;
            pending.push(arm);
            while let Some(proposition) = pending.pop() {
                if let Proposition::Conjunction(parts) = proposition {
                    pending.extend(parts);
                    continue;
                }
                let Some((other, ..)) = direct_order_bound_match(proposition, subject, direction)
                else {
                    continue;
                };
                if let ScalarTerm::Value { id, .. } = other {
                    if other == subject || other.scalar_type() != subject.scalar_type() {
                        continue;
                    }
                    has_endpoint = true;
                    if !neighbors.contains(id) {
                        neighbors.push(*id);
                    }
                } else {
                    has_endpoint |= BoundLiteral::from_scalar(other).is_some();
                }
            }
            if !has_endpoint {
                return None;
            }
        }
        for neighbor in neighbors {
            self.bound_endpoint(neighbor, direction);
        }
        let Proposition::Disjunction(arms) = self.facts[index].proposition() else {
            return None;
        };
        struct ArmMatch<'b> {
            arm: &'b Proposition,
            path: Vec<(usize, &'b Proposition)>,
            term: &'b ScalarTerm,
            literal: BoundLiteral,
            other_bound: Option<&'b Bound>,
            adjacent: Option<BoundLiteral>,
            endpoint: BoundLiteral,
            equality: bool,
            flip_equality: bool,
        }
        let mut selected = Vec::with_capacity(arms.len());
        let mut worst: Option<BoundLiteral> = None;
        for arm in arms {
            let mut best_arm: Option<ArmMatch<'_>> = None;
            let mut stack: Vec<(&Proposition, Vec<(usize, &Proposition)>)> =
                vec![(arm, Vec::new())];
            while let Some((node_prop, path)) = stack.pop() {
                if let Proposition::Conjunction(parts) = node_prop {
                    for (part_index, part) in parts.iter().enumerate() {
                        let mut next_path = path.clone();
                        next_path.push((part_index, part));
                        stack.push((part, next_path));
                    }
                    continue;
                }
                let Some((term, strict, equality, flip_equality)) =
                    direct_order_bound_match(node_prop, subject, direction)
                else {
                    continue;
                };
                let other_bound = if let ScalarTerm::Value { id, .. } = term {
                    if term == subject || term.scalar_type() != subject.scalar_type() {
                        continue;
                    }
                    match self.bound_slot(*id, direction) {
                        Some(Slot::Done(bound) | Slot::InProgress(bound)) => bound.as_deref(),
                        _ => None,
                    }
                } else {
                    None
                };
                let Some(literal) = other_bound
                    .map(|bound| bound.literal.clone())
                    .or_else(|| BoundLiteral::from_scalar(term))
                else {
                    continue;
                };
                let adjacent = if strict {
                    let Some(stepped) = literal.stepped(integer, direction) else {
                        continue;
                    };
                    Some(stepped)
                } else {
                    None
                };
                let endpoint = adjacent.as_ref().unwrap_or(&literal).clone();
                if !best_arm.as_ref().is_some_and(|prev| {
                    !direction.prefers(endpoint.compare(integer, &prev.endpoint))
                }) {
                    best_arm = Some(ArmMatch {
                        arm,
                        path,
                        term,
                        literal,
                        other_bound,
                        adjacent,
                        endpoint,
                        equality,
                        flip_equality,
                    });
                }
            }
            let arm_match = best_arm?;
            if !worst.as_ref().is_some_and(|current_worst| {
                !direction.prefers(current_worst.compare(integer, &arm_match.endpoint))
            }) {
                worst = Some(arm_match.endpoint.clone());
            }
            selected.push(arm_match);
        }
        let worst = worst?;
        if current.is_some_and(|current| !direction.prefers(worst.compare(integer, current))) {
            return None;
        }
        let worst_scalar = worst.scalar(integer)?;
        let goal = Self::oriented(subject, worst_scalar.clone(), direction);
        // A neighboring bound can itself contain an assumption binder. Keep
        // its evidence outside this case split by proving a common implication
        // in each arm, then applying it to the established bounds.
        let mut premises: Vec<Arc<ProofNode>> = Vec::new();
        let premise_positions: Vec<_> = selected
            .iter()
            .map(|arm_match| {
                let evidence = &arm_match.other_bound?.proof;
                Some(
                    premises
                        .iter()
                        .position(|premise| premise.conclusion == evidence.conclusion)
                        .unwrap_or_else(|| {
                            premises.push(Arc::new(evidence.clone()));
                            premises.len() - 1
                        }),
                )
            })
            .collect();
        let premise = match premises.as_slice() {
            [] => None,
            [only] => Some(Arc::clone(only)),
            _ => Some(Arc::new(node(
                Proposition::Conjunction(
                    premises
                        .iter()
                        .map(|proof| proof.conclusion.clone())
                        .collect(),
                ),
                ProofRule::ConjunctionIntroduction(premises.clone()),
            ))),
        };
        let branch_goal = match &premise {
            Some(premise) => Proposition::Implication {
                premise: Box::new(premise.conclusion.clone()),
                conclusion: Box::new(goal.clone()),
            },
            None => goal.clone(),
        };
        let bound_assumption = premise.as_ref().map(|premise| {
            Arc::new(node(
                premise.conclusion.clone(),
                ProofRule::Assumption {
                    index: self.assumptions.len() + 1,
                },
            ))
        });
        let mut branches = Vec::with_capacity(selected.len());
        for (arm_match, premise_position) in selected.into_iter().zip(premise_positions) {
            let mut assumption = node(
                arm_match.arm.clone(),
                ProofRule::Assumption {
                    index: self.assumptions.len(),
                },
            );
            for (conjunct, sub_prop) in arm_match.path {
                assumption = node(
                    sub_prop.clone(),
                    ProofRule::ConjunctionElimination {
                        conjunction: Arc::new(assumption),
                        conjunct,
                    },
                );
            }
            let branch = if let Some(conjunct) = premise_position {
                if arm_match.flip_equality {
                    assumption = flip(assumption).ok()?;
                }
                if arm_match.equality {
                    assumption = weaken(assumption).ok()?;
                }
                let other_bound = Bound {
                    literal: arm_match.literal,
                    proof: if premises.len() == 1 {
                        bound_assumption.as_deref()?.clone()
                    } else {
                        node(
                            premises[conjunct].conclusion.clone(),
                            ProofRule::ConjunctionElimination {
                                conjunction: Arc::clone(bound_assumption.as_ref()?),
                                conjunct,
                            },
                        )
                    },
                };
                Self::through_bound(assumption, other_bound, direction)?
            } else {
                self.build_direct_order_bound(
                    assumption,
                    arm_match.term,
                    subject,
                    integer,
                    direction,
                    arm_match.literal,
                    arm_match.adjacent,
                    arm_match.equality,
                    arm_match.flip_equality,
                )?
            };
            let branch_proof = if branch.proof.conclusion == goal {
                branch.proof
            } else {
                let arm_scalar = branch.literal.scalar(integer)?;
                let bridge = match direction {
                    Direction::Upper => {
                        self.closed(Proposition::LessOrEqual(arm_scalar, worst_scalar.clone()))?
                    }
                    Direction::Lower => {
                        self.closed(Proposition::LessOrEqual(worst_scalar.clone(), arm_scalar))?
                    }
                };
                match direction {
                    Direction::Upper => chain(branch.proof, bridge).ok()?,
                    Direction::Lower => chain(bridge, branch.proof).ok()?,
                }
            };
            let branch_proof = if premise.is_some() {
                node(
                    branch_goal.clone(),
                    ProofRule::ImplicationIntroduction {
                        body: Arc::new(branch_proof),
                    },
                )
            } else {
                branch_proof
            };
            branches.push(Arc::new(branch_proof));
        }
        let mut proof = node(
            branch_goal,
            ProofRule::DisjunctionElimination {
                disjunction: self.facts[index].proof_arc(&self.facts),
                branches,
            },
        );
        if let Some(premise) = premise {
            proof = node(
                goal,
                ProofRule::ImplicationElimination {
                    implication: Arc::new(proof),
                    premise,
                },
            );
        }
        Some(Bound {
            literal: worst,
            proof,
        })
    }

    /// A bound on `subject` from one fact, or `None` when the fact says
    /// nothing in this direction.
    pub(in crate::proofs::prove) fn bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        let axiom = self.facts[index].axiom;
        match (self.facts[index].proposition(), direction) {
            // A public mathematical equality can bound a runtime value
            // without becoming an unchecked machine-operation definition.
            // First prove the expression's bound, then substitute this exact
            // equality. The kernel checks both premises and the carrier form.
            (Proposition::IntegerMathEqual(left, right), _) => {
                if !integer.is_computational() {
                    return None;
                }
                let embedded = IntegerMathTerm::embed(subject.clone())?;
                let expression = if left == &embedded {
                    right.clone()
                } else if right == &embedded {
                    left.clone()
                } else {
                    return None;
                };
                let image = self.arithmetic_image(&expression, direction).ok()?;
                self.carrier_bound_from_image(
                    subject,
                    image,
                    self.facts[index].proof(&self.facts),
                    direction,
                )
            }
            (
                Proposition::IntegerMathLessOrEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right),
                _,
            ) => {
                if !integer.is_computational() || left == right {
                    return None;
                }
                let embedded = IntegerMathTerm::embed(subject.clone())?;
                enum MathBoundBranch {
                    Upper(IntegerMathTerm),
                    Lower(IntegerMathTerm),
                    Project(Proposition),
                }
                let branch = match direction {
                    Direction::Upper if left == &embedded => MathBoundBranch::Upper(right.clone()),
                    Direction::Lower if right == &embedded => MathBoundBranch::Lower(left.clone()),
                    Direction::Upper | Direction::Lower => {
                        MathBoundBranch::Project(self.facts[index].proposition().clone())
                    }
                };
                let chained = match branch {
                    MathBoundBranch::Upper(right) => {
                        let upper = self.arithmetic_image(&right, direction).ok()?;
                        chain_math(self.facts[index].proof(&self.facts), upper)?
                    }
                    MathBoundBranch::Lower(left) => {
                        let lower = self.arithmetic_image(&left, direction).ok()?;
                        chain_math(lower, self.facts[index].proof(&self.facts))?
                    }
                    MathBoundBranch::Project(proposition) => {
                        return self.project_arithmetic_bound(
                            subject,
                            &proposition,
                            direction,
                            |prover| prover.facts[index].proof(&prover.facts),
                        );
                    }
                };
                let chained = self.mathematical_order_image(chained, &embedded, direction)?;
                let unchanged = primitive(
                    Proposition::IntegerMathEqual(embedded.clone(), embedded),
                    PrimitiveJudgment::ReflexiveEquality,
                );
                self.carrier_bound_from_image(subject, chained, unchanged, direction)
            }
            // Relations to another value: chain through its bound.
            (
                Proposition::LessOrEqual(
                    near @ ScalarTerm::Value {
                        id: near_id,
                        scalar_type: near_ty,
                    },
                    far @ ScalarTerm::Value {
                        id: far_id,
                        scalar_type: far_ty,
                    },
                )
                | Proposition::LessThan(
                    near @ ScalarTerm::Value {
                        id: near_id,
                        scalar_type: near_ty,
                    },
                    far @ ScalarTerm::Value {
                        id: far_id,
                        scalar_type: far_ty,
                    },
                ),
                _,
            ) if (direction == Direction::Upper && near == subject)
                || (direction == Direction::Lower && far == subject) =>
            {
                // A strict relation chains as it is; `through` restates a
                // strict result as `<=` with the literal stepped inward.
                let other = if near == subject {
                    ScalarTerm::Value {
                        id: *far_id,
                        scalar_type: *far_ty,
                    }
                } else {
                    ScalarTerm::Value {
                        id: *near_id,
                        scalar_type: *near_ty,
                    }
                };
                self.through_fact(index, subject, &other, integer, direction, current)
            }
            (
                Proposition::Equal(
                    left @ ScalarTerm::Value {
                        id: left_id,
                        scalar_type: left_ty,
                    },
                    right @ ScalarTerm::Value {
                        id: right_id,
                        scalar_type: right_ty,
                    },
                ),
                _,
            ) if left != right && (left == subject || right == subject) => {
                let other = if left == subject {
                    ScalarTerm::Value {
                        id: *right_id,
                        scalar_type: *right_ty,
                    }
                } else {
                    ScalarTerm::Value {
                        id: *left_id,
                        scalar_type: *left_ty,
                    }
                };
                self.through_fact(index, subject, &other, integer, direction, current)
            }
            // Transport literal bounds on a layout application or structural
            // observation (`v == size_of::<T>()` with `size_of::<T>() <= 1024`)
            // directly onto `v`.
            (
                Proposition::Equal(
                    output,
                    expression @ (ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }),
                ),
                _,
            ) if output == subject => {
                let expression = expression.clone();
                let mut best: Option<Bound> = None;
                for fact_index in 0..self.facts.len() {
                    if fact_index == index {
                        continue;
                    }
                    let Some(bound) = self.literal_bound_from_fact(
                        fact_index,
                        &expression,
                        integer,
                        direction,
                        best.as_ref().map(|bound| &bound.literal).or(current),
                    ) else {
                        continue;
                    };
                    let eq_proof = self.facts[index].proof(&self.facts);
                    let transported = match direction {
                        Direction::Upper => {
                            let step = weaken(eq_proof).ok()?;
                            chain(step, bound.proof).ok()?
                        }
                        Direction::Lower => {
                            let step = weaken(flip(eq_proof).ok()?).ok()?;
                            chain(bound.proof, step).ok()?
                        }
                    };
                    best = Some(Bound {
                        literal: bound.literal,
                        proof: transported,
                    });
                }
                // A contract may bound the observation by another term
                // instead of a literal: `xs[s].count < xs[s].records.length`
                // or `xs[s].count < limit`. The other endpoint's own bound,
                // or its carrier range when it is not a value, then bounds
                // the observation and so `v`.
                for fact_index in 0..self.facts.len() {
                    if fact_index == index {
                        continue;
                    }
                    let other = match (self.facts[fact_index].proposition(), direction) {
                        (
                            Proposition::LessOrEqual(near, far) | Proposition::LessThan(near, far),
                            Direction::Upper,
                        ) if near == &expression && far.integer_value().is_none() => far.clone(),
                        (
                            Proposition::LessOrEqual(near, far) | Proposition::LessThan(near, far),
                            Direction::Lower,
                        ) if far == &expression && near.integer_value().is_none() => near.clone(),
                        (
                            Proposition::LessThan(..)
                            | Proposition::LessOrEqual(..)
                            | Proposition::Truth
                            | Proposition::Falsehood
                            | Proposition::Atom(..)
                            | Proposition::CpuSupports(..)
                            | Proposition::Equal(..)
                            | Proposition::IntegerMathEqual(..)
                            | Proposition::IntegerMathLessThan(..)
                            | Proposition::IntegerMathLessOrEqual(..)
                            | Proposition::IeeeFloatComparison { .. }
                            | Proposition::ScalarIeeeFloatComparison { .. }
                            | Proposition::StructuralCaseMembership { .. }
                            | Proposition::Conjunction(..)
                            | Proposition::Disjunction(..)
                            | Proposition::Implication { .. }
                            | Proposition::ContentConservation(..)
                            | Proposition::FloatIntegerConversion(..)
                            | Proposition::IeeeFloatIntegerExact { .. }
                            | Proposition::IntegerIeeeFloatExact { .. }
                            | Proposition::DeclarationIdentity(..)
                            | Proposition::IsMere(..)
                            | Proposition::Squash(..)
                            | Proposition::Boxed(..)
                            | Proposition::Universal { .. }
                            | Proposition::PortWritten { .. }
                            | Proposition::ModelSpecificWritten { .. },
                            Direction::Lower | Direction::Upper,
                        ) => continue,
                    };
                    let other_bound = match &other {
                        ScalarTerm::Value { id, .. } => self.bound(*id, direction),
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(_)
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
                        | ScalarTerm::IeeeFloatBits { .. } => {
                            self.carrier(&other, integer, direction)
                        }
                    };
                    let Some(other_bound) = other_bound else {
                        continue;
                    };
                    let relation = self.facts[fact_index].proof(&self.facts);
                    let Some(bound) = Self::through_bound(relation, other_bound, direction) else {
                        continue;
                    };
                    let eq_proof = self.facts[index].proof(&self.facts);
                    let transported = match direction {
                        Direction::Upper => {
                            weaken(eq_proof).and_then(|step| chain(step, bound.proof))
                        }
                        Direction::Lower => flip(eq_proof)
                            .and_then(weaken)
                            .and_then(|step| chain(bound.proof, step)),
                    };
                    let Ok(proof) = transported else {
                        continue;
                    };
                    let candidate = Bound {
                        literal: bound.literal,
                        proof,
                    };
                    best = Some(match best.take() {
                        Some(previous) => direction.tighter(integer, previous, candidate),
                        None => candidate,
                    });
                }
                best
            }
            // Result equations: the output's bound from its operands' bounds.
            (Proposition::Equal(output, expression), _) if output == subject && axiom.is_some() => {
                let expression = expression.clone();
                self.bound_from_definition_fact(
                    index,
                    axiom?,
                    subject,
                    integer,
                    &expression,
                    direction,
                )
            }
            _ => self.compound_bound_from_fact(index, subject, integer, direction, current),
        }
    }

    #[inline(never)]
    fn bound_from_definition_fact(
        &mut self,
        index: usize,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let merge = |best: &mut Option<Bound>, candidate: Option<Bound>| {
            if let Some(next) = candidate {
                *best = Some(match best.take() {
                    Some(prev) => direction.tighter(integer, prev, next),
                    None => next,
                });
            }
        };
        let mut best = self.definition(axiom, subject, integer, expression, direction);
        // Independent operand bounds can overlap even when the operands are
        // strictly ordered. Keep 0 < result as a literal lower bound so later
        // operations can use it just like a strict comparison in the source.
        if direction == Direction::Lower
            && matches!(expression, ScalarTerm::ExactIntegerSubtract { .. })
        {
            let zero = BoundLiteral::from(integer.zero());
            if let Some(one) = zero.stepped(integer, direction)
                && !best
                    .as_ref()
                    .is_some_and(|bound| !direction.prefers(one.compare(integer, &bound.literal)))
                && let Some(origin) = zero.scalar(integer)
                && let Some(proof) =
                    self.positive_difference(&Proposition::LessThan(origin, subject.clone()))
            {
                let lower = finish_order_bound(subject, integer, direction, proof, zero, Some(one));
                merge(&mut best, lower);
            }
        }
        if !is_bare_scalar(expression) {
            let landed = (|| {
                let expr_bound = self.landed_expression_bound(expression, integer, direction)?;
                let eq_proof = self.facts[index].proof(&self.facts);
                let relation = match direction {
                    Direction::Upper => weaken(eq_proof).ok()?,
                    Direction::Lower => flip(eq_proof).and_then(weaken).ok()?,
                };
                let chained = match direction {
                    Direction::Upper => chain(relation, expr_bound.proof).ok()?,
                    Direction::Lower => chain(expr_bound.proof, relation).ok()?,
                };
                Some(Bound {
                    literal: expr_bound.literal,
                    proof: chained,
                })
            })();
            merge(&mut best, landed);
        }
        // Bitwise AND bounds from `ClosedIntegerRelation`, covering
        // runtime masks and tightening against either operand's bound.
        if matches!(expression, ScalarTerm::IntegerBitwiseAnd { .. }) {
            let bitwise = (|| {
                let expr_bound = self.bitwise_bound(expression, integer, direction)?;
                let eq_proof = self.facts[index].proof(&self.facts);
                let relation = match direction {
                    Direction::Upper => weaken(eq_proof).ok()?,
                    Direction::Lower => flip(eq_proof).and_then(weaken).ok()?,
                };
                let chained = match direction {
                    Direction::Upper => chain(relation, expr_bound.proof).ok()?,
                    Direction::Lower => chain(expr_bound.proof, relation).ok()?,
                };
                Some(Bound {
                    literal: expr_bound.literal,
                    proof: chained,
                })
            })();
            merge(&mut best, bitwise);
        }
        // A mask or an or with an operand that premises fix to a literal.
        if matches!(
            expression,
            ScalarTerm::IntegerBitwiseAnd { .. } | ScalarTerm::IntegerBitwiseOr { .. }
        ) {
            let fixed =
                self.bitwise_with_fixed_operand(index, subject, integer, expression, direction);
            merge(&mut best, fixed);
        }
        // An unsigned remainder is also below its divisor.
        if direction == Direction::Upper {
            let below = self
                .remainder_below_divisor(Some(axiom), subject, expression)
                .and_then(|(divisor, relation)| self.through(relation, &divisor, direction));
            merge(&mut best, below);
        }
        // A remainder by a divisor no literal fixes lies between
        // zero and its dividend.
        let within = self.remainder_within_dividend(axiom, subject, expression, direction);
        merge(&mut best, within);
        // A quotient of a nonnegative dividend by a positive divisor
        // is at most the dividend, and so at most its upper bound.
        if direction == Direction::Upper {
            let quotient = self
                .quotient_order(axiom, subject, expression, false)
                .and_then(|(dividend, relation)| self.through(relation, &dividend, direction));
            merge(&mut best, quotient);
        }
        // A remainder by a divisor its own bounds fix to a literal.
        let fixed = self.remainder_by_fixed_divisor(axiom, subject, expression, direction);
        merge(&mut best, fixed);
        // A remainder of a polynomial multiple of its literal divisor is zero.
        if !self.floor_only() && matches!(expression, ScalarTerm::ExactIntegerRemainder { .. }) {
            let multiple = self.multiple_remainder_bound(subject, Some(axiom), direction);
            merge(&mut best, multiple);
        }
        if !self.floor_only()
            && direction == Direction::Upper
            && matches!(expression, ScalarTerm::ExactIntegerAdd { .. })
        {
            for (end, relation, _) in self.interior_sum_edges(subject, expression) {
                let candidate = self.through(relation, &end, direction);
                merge(&mut best, candidate);
            }
        }
        best
    }

    pub(in crate::proofs::prove) fn compound_order_fact(&mut self, index: usize) -> ProofNode {
        #[cfg(test)]
        {
            let mut work = crate::known::FactProofWork::default();
            let proof = self.facts[index].proof_with_work(&self.facts, &mut work);
            self.activity.compound_order_fact_nodes = self
                .activity
                .compound_order_fact_nodes
                .saturating_add(work.nodes);
            proof
        }
        #[cfg(not(test))]
        {
            self.facts[index].proof(&self.facts)
        }
    }

    pub(in crate::proofs::prove) fn compound_order_fact_arc(
        &mut self,
        index: usize,
    ) -> Arc<ProofNode> {
        #[cfg(test)]
        {
            let mut work = crate::known::FactProofWork::default();
            let proof = self.facts[index].proof_arc_with_work(&self.facts, &mut work);
            self.activity.compound_order_fact_nodes = self
                .activity
                .compound_order_fact_nodes
                .saturating_add(work.nodes);
            proof
        }
        #[cfg(not(test))]
        {
            self.facts[index].proof_arc(&self.facts)
        }
    }

    pub(in crate::proofs::prove) fn compound_order_proof(
        &mut self,
        order: CompoundOrder,
    ) -> Option<ProofNode> {
        match order {
            CompoundOrder::Relation { fact, .. } => Some(self.compound_order_fact(fact)),
            CompoundOrder::Equality { fact } => weaken(self.compound_order_fact(fact)).ok(),
            CompoundOrder::ReversedEquality { fact } => {
                flip(self.compound_order_fact(fact)).and_then(weaken).ok()
            }
        }
    }

    /// Bounds `subject` from an order or non-axiom equality whose endpoints
    /// include exact additions or subtractions, such as `index + 1 < 4` or
    /// `index + 1 < out.length`.
    pub(in crate::proofs::prove) fn compound_bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        if !integer.is_computational() {
            return None;
        }
        let axiom = self.facts[index].axiom;
        let mut orders: [Option<(ScalarTerm, ScalarTerm, CompoundOrder)>; 2] = [None, None];
        let mut order_count = 0usize;
        match self.facts[index].proposition() {
            proposition @ (Proposition::LessOrEqual(left, right)
            | Proposition::LessThan(left, right))
                if !is_bare_scalar(left) || !is_bare_scalar(right) =>
            {
                let wanted = match direction {
                    Direction::Upper => left,
                    Direction::Lower => right,
                };
                if term_mentions(wanted, subject) {
                    orders[0] = Some((
                        left.clone(),
                        right.clone(),
                        CompoundOrder::Relation {
                            fact: index,
                            strict: matches!(proposition, Proposition::LessThan(..)),
                        },
                    ));
                    order_count = 1;
                }
            }
            Proposition::Equal(left, right)
                if axiom.is_none()
                    && left != right
                    && (!is_bare_scalar(left) || !is_bare_scalar(right)) =>
            {
                // Orient so `subject` stands on the bounded side (`left` for an
                // upper bound, `right` for a lower bound).
                match direction {
                    Direction::Upper => {
                        if term_mentions(left, subject) {
                            orders[order_count] = Some((
                                left.clone(),
                                right.clone(),
                                CompoundOrder::Equality { fact: index },
                            ));
                            order_count += 1;
                        }
                        if term_mentions(right, subject) {
                            orders[order_count] = Some((
                                right.clone(),
                                left.clone(),
                                CompoundOrder::ReversedEquality { fact: index },
                            ));
                            order_count += 1;
                        }
                    }
                    Direction::Lower => {
                        if term_mentions(right, subject) {
                            orders[order_count] = Some((
                                left.clone(),
                                right.clone(),
                                CompoundOrder::Equality { fact: index },
                            ));
                            order_count += 1;
                        }
                        if term_mentions(left, subject) {
                            orders[order_count] = Some((
                                right.clone(),
                                left.clone(),
                                CompoundOrder::ReversedEquality { fact: index },
                            ));
                            order_count += 1;
                        }
                    }
                }
            }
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        }
        if order_count == 0 {
            return None;
        }
        orders
            .into_iter()
            .take(order_count)
            .flatten()
            .filter_map(|(left, right, order)| {
                let (open_side, limit_side) = match direction {
                    Direction::Upper => (&left, &right),
                    Direction::Lower => (&right, &left),
                };
                let offset = (open_side != subject)
                    .then(|| exact_constant_offset(open_side, subject, integer))
                    .flatten();
                // Check that the bounded expression can give its bound to
                // the subject before searching for the limit's bound.
                let can_translate = open_side == subject || offset.is_some();
                if !can_translate && !Self::monotone_bound_can_reach(open_side, subject, direction)
                {
                    return None;
                }
                let (m_val, le_proof) = self.compound_limit_as_le(
                    open_side,
                    limit_side,
                    order,
                    subject,
                    integer,
                    direction,
                    current,
                    can_translate,
                )?;
                if open_side == subject {
                    return Some(Bound {
                        literal: m_val,
                        proof: le_proof,
                    });
                }
                let le_proof = if let Some(delta) = &offset {
                    match self.translate_offset_bound(
                        le_proof, subject, integer, &m_val, delta, direction,
                    ) {
                        OffsetTranslation::Translated(exact) => return Some(exact),
                        OffsetTranslation::Original(proof) => proof,
                    }
                } else {
                    le_proof
                };
                let projected = if offset.is_none() {
                    proof_admission::lift_fixed_integer_relation(&le_proof.conclusion).and_then(
                        |order| {
                            self.project_arithmetic_bound(subject, &order, direction, |prover| {
                                proof_admission::restate_integer_relation(
                                    order.clone(),
                                    le_proof.clone(),
                                    prover.assumptions.len(),
                                )
                            })
                        },
                    )
                } else {
                    None
                };
                // A monotone step can tighten the original endpoint by one.
                // Keep that proof available when projection gives no gain.
                if projected
                    .as_ref()
                    .is_some_and(|bound| direction.prefers(bound.literal.compare(integer, &m_val)))
                {
                    return projected;
                }
                self.monotone_open_bound(open_side, le_proof, subject, integer, m_val, direction)
                    .or(projected)
            })
            .reduce(|best, next| direction.tighter(integer, best, next))
    }

    fn below_compound_can_reach(term: &ScalarTerm, sub: &ScalarTerm) -> bool {
        let ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } = term
        else {
            return false;
        };
        scalar_type.is_computational()
            && [left.as_ref(), right.as_ref()]
                .into_iter()
                .any(|branch| branch == sub || Self::below_compound_can_reach(branch, sub))
    }

    fn monotone_bound_can_reach(
        open_side: &ScalarTerm,
        subject: &ScalarTerm,
        direction: Direction,
    ) -> bool {
        match direction {
            Direction::Upper => Self::below_compound_can_reach(open_side, subject),
            Direction::Lower => {
                Self::upper_subterm_can_reach(open_side, |candidate| candidate == subject)
            }
        }
    }

    /// Turns the selected order (`open_side R limit_side` for `Upper`, or
    /// `limit_side R open_side` for `Lower`) into a non-strict literal order
    /// `open_side <= m` or `m <= open_side`.
    pub(in crate::proofs::prove) fn compound_limit_as_le(
        &mut self,
        open_side: &ScalarTerm,
        limit_side: &ScalarTerm,
        order: CompoundOrder,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
        can_translate: bool,
    ) -> Option<(BoundLiteral, ProofNode)> {
        // A direct endpoint needs no later offset or monotone projection.
        // Settle the original queries first; only its unused proof is omitted.
        let improves_direct = |literal: &BoundLiteral, strict: bool| {
            if open_side != subject || current.is_none() {
                return true;
            }
            let adjusted;
            let literal = if strict {
                let Some(stepped) = literal.stepped(integer, direction) else {
                    return false;
                };
                adjusted = stepped;
                &adjusted
            } else {
                literal
            };
            !current.is_some_and(|current| !direction.prefers(literal.compare(integer, current)))
        };
        let step_strict = |literal: BoundLiteral, proof: ProofNode| {
            let adjacent = if matches!(proof.conclusion, Proposition::LessThan(..)) {
                Some(literal.stepped(integer, direction)?)
            } else {
                None
            };
            let bound =
                finish_order_bound(open_side, integer, direction, proof, literal, adjacent)?;
            Some((bound.literal, bound.proof))
        };
        if let Some(literal) = BoundLiteral::from_scalar(limit_side) {
            if !improves_direct(&literal, order.strict()) {
                return None;
            }
            let order_proof = self.compound_order_proof(order)?;
            let at_plain = self.literal_endpoint(order_proof, limit_side, &literal, direction)?;
            return step_strict(literal, at_plain);
        }
        // A computed limit can bound a subject or its constant translation.
        // Skip limits that mention the subject to avoid asking for its bound
        // again while deriving it.
        let direct_image = |prover: &mut Self| {
            if !can_translate || is_bare_scalar(limit_side) || term_mentions(limit_side, subject) {
                return None;
            }
            let bound = prover
                .landed_expression_bound(limit_side, integer, direction)
                .or_else(|| {
                    prover
                        .bound_from_arithmetic_image(limit_side, direction)
                        .ok()
                })
                .or_else(|| prover.direct_policy_or_divide_bound(limit_side, integer, direction))
                .or_else(|| prover.bitwise_bound(limit_side, integer, direction))?;
            let literal = bound.literal;
            if !improves_direct(&literal, order.strict()) {
                return None;
            }
            let relation = prover.compound_order_proof(order)?;
            let chained = match direction {
                Direction::Upper => chain(relation, bound.proof),
                Direction::Lower => chain(bound.proof, relation),
            }
            .ok()?;
            step_strict(literal, chained)
        };
        match direction {
            Direction::Upper => {
                let (upper, step_out) = if matches!(limit_side, ScalarTerm::Value { .. }) {
                    (limit_side.clone(), None)
                } else {
                    let Some((sup, step_out)) = self.upper_subterm(limit_side) else {
                        return direct_image(self);
                    };
                    (sup, Some(step_out))
                };
                let ScalarTerm::Value { id, .. } = upper else {
                    return None;
                };
                if upper == *subject {
                    return None;
                }
                let literal = self.bound_endpoint(id, Direction::Upper)?;
                let strict = order.strict()
                    || step_out
                        .as_ref()
                        .is_some_and(|proof| matches!(proof.conclusion, Proposition::LessThan(..)));
                if !improves_direct(&literal, strict) {
                    return None;
                }
                let upper_bound = self.bound(id, Direction::Upper)?;
                let mut chained = self.compound_order_proof(order)?;
                if let Some(step_out) = step_out {
                    chained = chain(chained, step_out).ok()?;
                }
                chained = chain(chained, upper_bound.proof).ok()?;
                step_strict(literal, chained)
            }
            Direction::Lower => {
                let mut candidates = Vec::new();
                if let ScalarTerm::Value { id, .. } = limit_side {
                    if limit_side != subject
                        && let Some(literal) = self.bound_endpoint(*id, Direction::Lower)
                        && improves_direct(&literal, order.strict())
                        && let Some(lower_bound) = self.bound(*id, Direction::Lower)
                        && let Some(order_proof) = self.compound_order_proof(order)
                        && let Ok(chained) = chain(lower_bound.proof, order_proof)
                        && let Some(candidate) = step_strict(literal, chained)
                    {
                        candidates.push(candidate);
                    }
                } else {
                    let mut order_proof = None;
                    let mut leaves = Vec::new();
                    limit_side.visit_value_ids(|id| {
                        if !leaves.contains(&id) {
                            leaves.push(id);
                        }
                        true
                    });
                    for id in leaves {
                        if self.values.scalar_type(id) != Some(ScalarType::Integer(integer)) {
                            continue;
                        }
                        let leaf = ScalarTerm::value(id, ScalarType::Integer(integer));
                        if &leaf == subject {
                            continue;
                        }
                        let Some(leaf_to_limit) = self.below_compound(&leaf, limit_side) else {
                            continue;
                        };
                        let Some(literal) = self.bound_endpoint(id, Direction::Lower) else {
                            continue;
                        };
                        let strict = matches!(leaf_to_limit.conclusion, Proposition::LessThan(..))
                            || order.strict();
                        if !improves_direct(&literal, strict) {
                            continue;
                        }
                        let Some(lower_bound) = self.bound(id, Direction::Lower) else {
                            continue;
                        };
                        if order_proof.is_none() {
                            order_proof = Some(self.compound_order_proof(order)?);
                        }
                        let proof = order_proof.as_ref()?;
                        if let Ok(first) = chain(lower_bound.proof, leaf_to_limit)
                            && let Ok(chained) = chain(first, proof.clone())
                            && let Some(candidate) = step_strict(literal, chained)
                        {
                            candidates.push(candidate);
                        }
                    }
                }
                candidates
                    .into_iter()
                    .reduce(|best, next| {
                        if direction.prefers(next.0.compare(integer, &best.0)) {
                            next
                        } else {
                            best
                        }
                    })
                    .or_else(|| direct_image(self))
            }
        }
    }

    /// Evaluates a compound integer `expression` to its exact literal bound
    /// when every value `expression` names already has matching lower and upper
    /// literal bounds (`lower == upper`).
    fn landed_expression_bound(
        &mut self,
        expression: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        let mut values = Vec::new();
        expression.visit_value_ids(|id| {
            values.push(id);
            true
        });
        if values.len() > 1 {
            if !values.is_sorted() {
                values.sort_unstable();
            }
            values.dedup();
        }
        let mut bindings = Vec::new();
        for id in values {
            let ty = self.values.scalar_type(id)?.as_integer()?;
            let literal = self.landed_literal(id, ty)?.scalar(ty)?;
            bindings.push((id, literal));
        }
        let closed =
            terminal_semantics::substitution::substitute_bound_scalar_term(expression, &bindings)?;
        let evaluated = BoundLiteral::from_scalar(&closed)?;
        let literal = evaluated.scalar(integer)?;
        let goal = Self::oriented(expression, literal, direction);
        let proof = self
            .closed(goal.clone())
            .or_else(|| self.landed_transport(&goal, true))?;
        Some(Bound {
            literal: evaluated,
            proof,
        })
    }
}

fn direct_order_bound_match<'b>(
    proposition: &'b Proposition,
    subject: &ScalarTerm,
    direction: Direction,
) -> Option<(&'b ScalarTerm, bool, bool, bool)> {
    match (proposition, direction) {
        (Proposition::LessOrEqual(left, literal), Direction::Upper)
        | (Proposition::LessOrEqual(literal, left), Direction::Lower)
            if left == subject =>
        {
            Some((literal, false, false, false))
        }
        (Proposition::LessThan(left, literal), Direction::Upper)
        | (Proposition::LessThan(literal, left), Direction::Lower)
            if left == subject =>
        {
            Some((literal, true, false, false))
        }
        (Proposition::Equal(left, right), _) if left == subject => {
            Some((right, false, true, direction == Direction::Lower))
        }
        (Proposition::Equal(left, right), _) if right == subject => {
            Some((left, false, true, direction == Direction::Upper))
        }
        _ => None,
    }
}

fn finish_order_bound(
    subject: &ScalarTerm,
    integer: IntegerType,
    direction: Direction,
    proof: ProofNode,
    literal: BoundLiteral,
    adjacent: Option<BoundLiteral>,
) -> Option<Bound> {
    let Some(adjacent) = adjacent else {
        return Some(Bound { literal, proof });
    };
    let conclusion = Prover::oriented(subject, adjacent.scalar(integer)?, direction);
    Some(Bound {
        literal: adjacent,
        proof: node(
            conclusion,
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(proof),
            },
        ),
    })
}
