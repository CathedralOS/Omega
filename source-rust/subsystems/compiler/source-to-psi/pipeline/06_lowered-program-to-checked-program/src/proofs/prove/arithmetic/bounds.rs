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
            .ok_or("the image bound is outside the comparison carrier")
    }

    /// Bounds a bitwise AND term via the kernel's pointwise bitwise relation
    /// (`ClosedIntegerRelation`):
    /// - Upper: `(a & b) <= a` and `(a & b) <= b` whenever the kernel accepts
    ///   the order, chained to each operand's literal or upper bound.
    /// - Lower: `0 <= (a & b)` whenever the kernel accepts it (such as a signed
    ///   mask with a nonnegative literal).
    pub(in crate::proofs::prove) fn bitwise_and_bound(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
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
                    let candidate = if operand.integer_value().is_some() {
                        let (literal, proof) =
                            self.literal_endpoint(le_operand, operand, Direction::Upper)?;
                        Some(Bound {
                            literal: literal.into(),
                            proof,
                        })
                    } else if matches!(operand, ScalarTerm::Value { .. }) {
                        self.through(le_operand, operand, Direction::Upper)
                    } else if matches!(operand, ScalarTerm::IntegerBitwiseAnd { .. }) {
                        self.bitwise_and_bound(operand, integer, Direction::Upper)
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

    /// A bound on a term with no value of its own from a fact that it equals
    /// a literal: `7 == items[i]` bounds `items[i]` by 7 both ways. A read
    /// of a shared input's cell that no operation captures has only such
    /// facts.
    pub(in crate::proofs::prove) fn literal_equality_bound(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let (index, literal, term_first) =
            self.facts.iter().enumerate().find_map(|(index, fact)| {
                let Proposition::Equal(left, right) = fact.proposition() else {
                    return None;
                };
                let (literal, term_first) = if left == term {
                    (right, true)
                } else if right == term {
                    (left, false)
                } else {
                    return None;
                };
                let ScalarTerm::Integer { value, .. } = literal else {
                    return None;
                };
                Some((index, *value, term_first))
            })?;
        let equality = self.facts[index].proof(&self.facts);
        // `term <= literal` reads the equality as written when `term` comes
        // first; the lower bound reads it the other way round.
        let proof = if term_first == matches!(direction, Direction::Upper) {
            weaken(equality)
        } else {
            flip(equality).and_then(weaken)
        }
        .ok()?;
        Some(Bound {
            literal: literal.into(),
            proof,
        })
    }

    /// A fact that orders a storage read with no value of its own, such as
    /// an element of a lent slice no operation reads, against a closed
    /// endpoint: `5 < items[0]` bounds `items[0]` from below as a value's
    /// fact would bound that value.
    pub(in crate::proofs::prove) fn literal_order_bound(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        if !matches!(term, ScalarTerm::StructuralRead { .. }) {
            return None;
        }
        let mut best: Option<Bound> = None;
        for index in 0..self.facts.len() {
            let current = best.as_ref().and_then(|bound| bound.literal.compact());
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
                    _ => return None,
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
            self.axioms[index].clone(),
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
            _ => Err("operand outside the scalar subset"),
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

    pub(in crate::proofs::prove) fn copy_recorded_bound(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<Bound> {
        #[cfg(test)]
        {
            self.activity.bound_certificate_copies += 1;
        }
        match &self.bounds.get(value)?[direction.index()] {
            Slot::Done(bound) | Slot::InProgress(bound) => bound.clone(),
            Slot::Unknown => None,
        }
    }

    /// Settle the same search without copying its certificate. A relation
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
        let slot = self.bounds.get(value)?.get(direction.index())?;
        match slot {
            Slot::Done(bound) => return bound.as_ref().map(|bound| bound.literal.clone()),
            // A recursive candidate may reuse an already completed proof,
            // never the candidate currently being derived. With no such
            // proof this relation cycle contributes nothing.
            Slot::InProgress(bound) => {
                #[cfg(test)]
                if bound.is_some() {
                    self.activity.in_progress_bound_reuses += 1;
                }
                return bound.as_ref().map(|bound| bound.literal.clone());
            }
            Slot::Unknown => {}
        }
        self.prewarm_deep_bounds(value, direction);
        if let Slot::Done(bound) = &self.bounds.get(value)?[direction.index()] {
            return bound.as_ref().map(|bound| bound.literal.clone());
        }
        self.settle_bound_slot(value, direction)
    }

    pub(in crate::proofs::prove) fn landed_literal(
        &mut self,
        value: ValueId,
        integer: IntegerType,
    ) -> Option<BoundLiteral> {
        let lower = self.bound_endpoint(value, Direction::Lower)?;
        let upper = self.bound_endpoint(value, Direction::Upper)?;
        (lower.compare(integer, &upper) == Some(Ordering::Equal)).then_some(lower)
    }

    fn settle_bound_slot(&mut self, value: ValueId, direction: Direction) -> Option<BoundLiteral> {
        self.bounds.get_mut(value)?[direction.index()] = Slot::InProgress(None);
        let best = self.search(value, direction);
        let literal = best.as_ref().map(|bound| bound.literal.clone());
        self.bounds.get_mut(value)?[direction.index()] = Slot::Done(best);
        literal
    }

    /// Iteratively pre-settle deep acyclic bound dependency chains bottom-up so
    /// long SSA expression chains (e.g. `0 + 1 + 1 + ...`) never recurse deep
    /// on ordinary thread stacks while preserving exact `Slot::InProgress`
    /// cycle semantics for cyclic relations.
    #[inline(never)]
    fn prewarm_deep_bounds(&mut self, root: ValueId, root_direction: Direction) {
        const PREWARM_DEPTH_THRESHOLD: usize = 16;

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

        let mut state: std::collections::HashMap<(ValueId, usize), u8> =
            std::collections::HashMap::new();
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
                let is_unknown = matches!(
                    self.bounds
                        .get(dep_value)
                        .and_then(|slots| slots.get(dep_dir.index())),
                    Some(Slot::Unknown)
                );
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
        for (value, direction) in order {
            let is_unknown = matches!(
                self.bounds
                    .get(value)
                    .and_then(|slots| slots.get(direction.index())),
                Some(Slot::Unknown)
            );
            if is_unknown {
                let _ = self.settle_bound_slot(value, direction);
            }
        }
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
        while let Some(index) = self.bound_facts.next(value, &mut cursor) {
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
                _ => {}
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

        fn push_expression_deps(
            out: &mut Vec<(ValueId, Direction)>,
            value: ValueId,
            direction: Direction,
            expression: &ScalarTerm,
        ) {
            match expression {
                ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                    if let ScalarTerm::Value { id, .. } = left.as_ref() {
                        push_unique(out, value, (*id, direction));
                    }
                    if let ScalarTerm::Value { id, .. } = right.as_ref() {
                        push_unique(out, value, (*id, direction));
                    }
                }
                ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                    if let ScalarTerm::Value { id, .. } = left.as_ref() {
                        push_unique(out, value, (*id, direction));
                    }
                    if let ScalarTerm::Value { id, .. } = right.as_ref() {
                        push_unique(out, value, (*id, direction.opposite()));
                    }
                }
                ScalarTerm::IntegerWiden { operand: inner, .. }
                | ScalarTerm::IntegerExactCast { operand: inner, .. } => {
                    if let ScalarTerm::Value { id, .. } = inner.as_ref() {
                        push_unique(out, value, (*id, direction));
                    }
                }
                ScalarTerm::ExactIntegerShiftLeft {
                    value: inner,
                    count,
                    ..
                } => {
                    if let ScalarTerm::Value { id, .. } = inner.as_ref() {
                        push_unique(out, value, (*id, direction));
                    }
                    if let ScalarTerm::Value { id, .. } = count.as_ref() {
                        push_unique(out, value, (*id, Direction::Upper));
                        push_unique(out, value, (*id, Direction::Lower));
                    }
                }
                _ => {
                    expression.visit_value_ids(|id| {
                        push_unique(out, value, (id, direction));
                        push_unique(out, value, (id, direction.opposite()));
                        true
                    });
                }
            }
        }

        let mut cursor = BoundFactCursor::default();
        while let Some(index) = self.bound_facts.next(value, &mut cursor) {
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
                _ => {}
            }
        }
    }

    pub(in crate::proofs::prove) fn search(
        &mut self,
        value: ValueId,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarType::Integer(integer) = self.values.scalar_type(value)? else {
            return None;
        };
        #[cfg(test)]
        {
            self.activity.bound_value_searches += 1;
        }
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        let mut best = self.carrier(&subject, integer, direction);
        // Direct endpoints require no recursive search. Make their proofs
        // available before following relations or arithmetic definitions:
        // a wrapping step may need precisely this value's headroom.
        let mut candidates = BoundFactCursor::default();
        while let Some(index) = self.bound_facts.next(value, &mut candidates) {
            #[cfg(test)]
            {
                self.activity.bound_fact_visits += 1;
            }
            if let Some(next) = self.literal_bound_from_fact(
                index,
                &subject,
                integer,
                direction,
                best.as_ref().and_then(|bound| bound.literal.compact()),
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
                    return best;
                }
            }
        }
        if (best.is_none() || integer.maximum_value().is_none())
            && let Some((endpoint, proof)) = self.order_endpoint(&subject, direction)
            && let Some(literal) = BoundLiteral::from_big(integer, endpoint)
        {
            let next = Bound { literal, proof };
            if direction.improves(integer, &next, best.as_ref()) {
                best = Some(next);
            }
        }
        self.bounds.get_mut(value)?[direction.index()] = Slot::InProgress(best.clone());
        let mut candidates = BoundFactCursor::default();
        while let Some(index) = self.bound_facts.next(value, &mut candidates) {
            #[cfg(test)]
            {
                self.activity.bound_fact_visits += 1;
            }
            let current = best.as_ref().and_then(|bound| bound.literal.compact());
            if let Some(next) = self.bound_from_fact(index, &subject, integer, direction, current)
                && direction.improves(integer, &next, best.as_ref())
            {
                best = Some(next);
                self.bounds.get_mut(value)?[direction.index()] = Slot::InProgress(best.clone());
            }
        }
        best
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
    pub(in crate::proofs::prove) fn literal_endpoint(
        &self,
        proof: ProofNode,
        literal: &ScalarTerm,
        direction: Direction,
    ) -> Option<(IntegerValue, ProofNode)> {
        let (integer, value) = literal.integer_value()?;
        if matches!(literal, semantic_vocabulary::scalar_integer_literal!()) {
            return Some((value, proof));
        }
        let plain = ScalarTerm::integer(integer, value).ok()?;
        let restated = match direction {
            Direction::Upper => chain(
                proof,
                self.closed(Proposition::LessOrEqual(literal.clone(), plain))?,
            ),
            Direction::Lower => chain(
                self.closed(Proposition::LessOrEqual(plain, literal.clone()))?,
                proof,
            ),
        };
        Some((value, restated.ok()?))
    }

    /// A fact with a closed endpoint supplies a bound without consulting
    /// any unfinished value bound. The kernel still checks its actual proof.
    pub(in crate::proofs::prove) fn literal_bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<IntegerValue>,
    ) -> Option<Bound> {
        // Compare the adjusted endpoint before building its proof: x < 10 can
        // tighten an existing x <= 10 even though the written endpoints tie.
        let improves = |literal: &ScalarTerm, strict: bool| {
            let Some((_, value)) = literal.integer_value() else {
                return false;
            };
            let value = if strict {
                step(value, direction == Direction::Lower)
            } else {
                Some(value)
            };
            value.is_some_and(|value| {
                current.is_none_or(|current| direction.prefers(integer.compare(value, current)))
            })
        };
        match (self.facts[index].proposition(), direction) {
            // Direct bounds.
            (Proposition::LessOrEqual(left, literal), Direction::Upper)
            | (Proposition::LessOrEqual(literal, left), Direction::Lower)
                if left == subject && improves(literal, false) =>
            {
                let proof = fact_proof_for_literal_bound(&self.facts, index, self.activity);
                let (literal, proof) = self.literal_endpoint(proof, literal, direction)?;
                Some(Bound {
                    literal: literal.into(),
                    proof,
                })
            }
            (Proposition::LessThan(left, literal), Direction::Upper)
            | (Proposition::LessThan(literal, left), Direction::Lower)
                if left == subject && improves(literal, true) =>
            {
                let proof = fact_proof_for_literal_bound(&self.facts, index, self.activity);
                let (value, proof) = self.literal_endpoint(proof, literal, direction)?;
                let adjacent = step(value, direction == Direction::Lower)?;
                let conclusion = Self::oriented(
                    subject,
                    ScalarTerm::integer(integer, adjacent).ok()?,
                    direction,
                );
                Some(Bound {
                    literal: adjacent.into(),
                    proof: node(
                        conclusion,
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Box::new(proof),
                        },
                    ),
                })
            }
            (Proposition::IntegerMathEqual(left, right), _)
                if matches!(left, IntegerMathTerm::IntegerLiteral(_))
                    || matches!(right, IntegerMathTerm::IntegerLiteral(_)) =>
            {
                // This expression has a closed endpoint, so its bound can be
                // built before any neighboring value's bounds are inspected.
                self.bound_from_fact(index, subject, integer, direction, current)
            }
            (Proposition::Equal(left, right), _)
                if (left == subject && right.integer_value().is_some())
                    || (right == subject && left.integer_value().is_some()) =>
            {
                // Orient the equality so the weakened `<=` points the right way.
                let proof = fact_proof_for_literal_bound(&self.facts, index, self.activity);
                let wanted_left_is_subject = direction == Direction::Upper;
                let proof = if (left == subject) == wanted_left_is_subject {
                    proof
                } else {
                    flip(proof).ok()?
                };
                let literal = if left == subject { right } else { left };
                let (literal, proof) =
                    self.literal_endpoint(weaken(proof).ok()?, literal, direction)?;
                Some(Bound {
                    literal: literal.into(),
                    proof,
                })
            }
            _ => None,
        }
    }

    /// A bound on `subject` from one fact, or `None` when the fact says
    /// nothing in this direction.
    pub(in crate::proofs::prove) fn bound_from_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<IntegerValue>,
    ) -> Option<Bound> {
        let axiom = self.facts[index].axiom;
        let proposition = self.facts[index].proposition().clone();
        match (&proposition, direction) {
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
                    right
                } else if right == &embedded {
                    left
                } else {
                    return None;
                };
                let image = self.arithmetic_image(expression, direction).ok()?;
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
                let chained = match direction {
                    Direction::Upper if left == &embedded => {
                        let upper = self.arithmetic_image(right, direction).ok()?;
                        chain_math(self.facts[index].proof(&self.facts), upper)?
                    }
                    Direction::Lower if right == &embedded => {
                        let lower = self.arithmetic_image(left, direction).ok()?;
                        chain_math(lower, self.facts[index].proof(&self.facts))?
                    }
                    _ => return None,
                };
                let chained = self.mathematical_order_image(chained, &embedded, direction)?;
                let unchanged = primitive(
                    Proposition::IntegerMathEqual(embedded.clone(), embedded),
                    PrimitiveJudgment::ReflexiveEquality,
                );
                self.carrier_bound_from_image(subject, chained, unchanged, direction)
            }
            // Relations to another value: chain through its bound.
            (Proposition::LessOrEqual(near, far), _) | (Proposition::LessThan(near, far), _)
                if matches!(far, ScalarTerm::Value { .. })
                    && matches!(near, ScalarTerm::Value { .. })
                    && ((direction == Direction::Upper && near == subject)
                        || (direction == Direction::Lower && far == subject)) =>
            {
                // A strict relation chains as it is; `through` restates a
                // strict result as `<=` with the literal stepped inward.
                let other = if near == subject { far } else { near };
                self.through_fact(index, subject, other, integer, direction, current)
            }
            (Proposition::Equal(left, right), _)
                if matches!(left, ScalarTerm::Value { .. })
                    && matches!(right, ScalarTerm::Value { .. })
                    && left != right
                    && (left == subject || right == subject) =>
            {
                let other = if left == subject { right } else { left };
                self.through_fact(index, subject, other, integer, direction, current)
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
                let mut best: Option<Bound> = None;
                let mut best_literal = current;
                for fact_index in 0..self.facts.len() {
                    if fact_index == index {
                        continue;
                    }
                    let Some(bound) = self.literal_bound_from_fact(
                        fact_index,
                        expression,
                        integer,
                        direction,
                        best_literal,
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
                    best_literal = bound.literal.compact();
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
                        ) if near == expression && far.integer_value().is_none() => far.clone(),
                        (
                            Proposition::LessOrEqual(near, far) | Proposition::LessThan(near, far),
                            Direction::Lower,
                        ) if far == expression && near.integer_value().is_none() => near.clone(),
                        _ => continue,
                    };
                    let other_bound = match &other {
                        ScalarTerm::Value { id, .. } => self.bound(*id, direction),
                        _ => self.carrier(&other, integer, direction),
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
                        Direction::Upper => weaken(eq_proof).and_then(|step| chain(step, bound.proof)),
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
                self.bound_from_definition_fact(
                    index, axiom?, subject, integer, expression, direction,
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
                let expr_bound = self.bitwise_and_bound(expression, integer, direction)?;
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
        current: Option<IntegerValue>,
    ) -> Option<Bound> {
        if !integer.is_computational() {
            return None;
        }
        let proposition = self.facts[index].proposition().clone();
        let axiom = self.facts[index].axiom;
        let mut orders = Vec::with_capacity(2);
        match &proposition {
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                if !is_bare_scalar(left) || !is_bare_scalar(right) =>
            {
                let wanted = match direction {
                    Direction::Upper => left,
                    Direction::Lower => right,
                };
                if term_mentions(wanted, subject) {
                    orders.push((
                        left.clone(),
                        right.clone(),
                        CompoundOrder::Relation {
                            fact: index,
                            strict: matches!(proposition, Proposition::LessThan(..)),
                        },
                    ));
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
                            orders.push((
                                left.clone(),
                                right.clone(),
                                CompoundOrder::Equality { fact: index },
                            ));
                        }
                        if term_mentions(right, subject) {
                            orders.push((
                                right.clone(),
                                left.clone(),
                                CompoundOrder::ReversedEquality { fact: index },
                            ));
                        }
                    }
                    Direction::Lower => {
                        if term_mentions(right, subject) {
                            orders.push((
                                left.clone(),
                                right.clone(),
                                CompoundOrder::Equality { fact: index },
                            ));
                        }
                        if term_mentions(left, subject) {
                            orders.push((
                                right.clone(),
                                left.clone(),
                                CompoundOrder::ReversedEquality { fact: index },
                            ));
                        }
                    }
                }
            }
            _ => return None,
        }
        orders
            .into_iter()
            .filter_map(|(left, right, order)| {
                let (open_side, limit_side) = match direction {
                    Direction::Upper => (&left, &right),
                    Direction::Lower => (&right, &left),
                };
                // Only `subject`, exact constant offsets, or monotone add/sub chains
                // can extract a bound on `subject` after `compound_limit_as_le`.
                // Skip non-extractable compound terms (such as policy ops) before
                // recursing on `limit_side`, preventing deep dead-end chains.
                if !Self::open_side_can_bound_subject(open_side, subject, integer, direction) {
                    return None;
                }
                let (m_val, le_proof) = self.compound_limit_as_le(
                    open_side, limit_side, order, subject, integer, direction, current,
                )?;
                if open_side == subject {
                    return Some(Bound {
                        literal: m_val.into(),
                        proof: le_proof,
                    });
                }
                let le_proof =
                    if let Some(delta) = exact_constant_offset(open_side, subject, integer) {
                        match self.translate_offset_bound(
                            le_proof, subject, integer, m_val, delta, direction,
                        ) {
                            OffsetTranslation::Translated(exact) => return Some(exact),
                            OffsetTranslation::Original(proof) => proof,
                        }
                    } else {
                        le_proof
                    };
                self.monotone_open_bound(open_side, le_proof, subject, integer, m_val, direction)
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

    fn open_side_can_bound_subject(
        open_side: &ScalarTerm,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> bool {
        open_side == subject
            || exact_constant_offset(open_side, subject, integer).is_some()
            || match direction {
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
        current: Option<IntegerValue>,
    ) -> Option<(IntegerValue, ProofNode)> {
        // A direct endpoint needs no later offset or monotone projection.
        // Settle the original queries first; only its unused proof is omitted.
        let improves_direct = |literal: IntegerValue, strict: bool| {
            if open_side != subject {
                return true;
            }
            let literal = if strict {
                step(literal, direction == Direction::Lower)
            } else {
                Some(literal)
            };
            literal.is_some_and(|literal| {
                current.is_none_or(|current| direction.prefers(integer.compare(literal, current)))
            })
        };
        let step_strict =
            |value: IntegerValue, proof: ProofNode| -> Option<(IntegerValue, ProofNode)> {
                if !matches!(proof.conclusion, Proposition::LessThan(..)) {
                    return Some((value, proof));
                }
                let adjacent = step(value, direction == Direction::Lower)?;
                let conclusion = Self::oriented(
                    open_side,
                    ScalarTerm::integer(integer, adjacent).ok()?,
                    direction,
                );
                Some((
                    adjacent,
                    node(
                        conclusion,
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Box::new(proof),
                        },
                    ),
                ))
            };
        if limit_side.integer_value().is_some() {
            let (_, raw) = limit_side.integer_value()?;
            if !improves_direct(raw, order.strict()) {
                return None;
            }
            let order_proof = self.compound_order_proof(order)?;
            let (raw, at_plain) = self.literal_endpoint(order_proof, limit_side, direction)?;
            return step_strict(raw, at_plain);
        }
        // If no operand bounds the expression, its arithmetic image can still
        // bound the subject, as in total <= count * stride.
        let direct_image = |prover: &mut Self| {
            if open_side != subject
                || is_bare_scalar(limit_side)
                || term_mentions(limit_side, subject)
            {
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
                .or_else(|| prover.bitwise_and_bound(limit_side, integer, direction))?;
            let literal = bound.literal.compact()?;
            if !improves_direct(literal, order.strict()) {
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
                let literal = self.bound_literal(id, Direction::Upper)?;
                let strict = order.strict()
                    || step_out
                        .as_ref()
                        .is_some_and(|proof| matches!(proof.conclusion, Proposition::LessThan(..)));
                if !improves_direct(literal, strict) {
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
                        && let Some(literal) = self.bound_literal(*id, Direction::Lower)
                        && improves_direct(literal, order.strict())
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
                        let Some(literal) = self.bound_literal(id, Direction::Lower) else {
                            continue;
                        };
                        let strict = matches!(leaf_to_limit.conclusion, Proposition::LessThan(..))
                            || order.strict();
                        if !improves_direct(literal, strict) {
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
                        if direction.prefers(integer.compare(next.0, best.0)) {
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
        values.sort_unstable();
        values.dedup();
        let mut bindings = Vec::with_capacity(values.len());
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
