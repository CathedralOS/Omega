// Support for `ordering`: proves fixed-carrier integer comparisons via direct
// facts, value-to-value BFS chains, arithmetic/bitwise steps, and interval bounds.

use super::super::*;

// Lazy recipe for one hop in `Prover::relation`'s BFS so we only materialize
// `Fact::proof` nodes along the single winning path to `to`.
enum RelationStep {
    DirectFact(usize), // Fact index of `left <= right` or `left < right`.
    EqualityFact { index: usize, flip: bool }, // Fact index of `a == b`; `flip` reverses before weakening to `<=`.
    Materialized(ProofNode),                   // Already-built compound/arithmetic order step.
}

impl RelationStep {
    fn is_order(&self) -> bool {
        match self {
            Self::DirectFact(_) | Self::EqualityFact { .. } => true,
            Self::Materialized(proof) => order(&proof.conclusion).is_some(),
        }
    }

    fn materialize(&self, facts: &[Fact]) -> Option<ProofNode> {
        match self {
            Self::DirectFact(index) => Some(facts[*index].proof(facts)),
            Self::EqualityFact { index, flip } => {
                let equality = facts[*index].proof_arc(facts);
                if *flip {
                    flip_arc(equality).and_then(weaken).ok()
                } else {
                    weaken_arc(equality).ok()
                }
            }
            Self::Materialized(proof) => Some(proof.clone()),
        }
    }
}

// How `compound_order_step` turns a stored fact into the oriented `left R right`
// proof before chaining the `at -> left` and `right -> next` subterm steps.
pub(in crate::proofs::prove) enum CompoundOrderOrient {
    Direct,     // Fact is already `left <= right` or `left < right`.
    Weaken,     // Fact is `left == right`; weaken to `left <= right`.
    FlipWeaken, // Fact is `right == left`; flip and weaken to `left <= right`.
}

impl<'a> Prover<'a> {
    #[cfg(test)]
    pub(in crate::proofs::prove) fn compare(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
        strict: bool,
    ) -> Result<ProofNode, Unproven> {
        let goal = if strict {
            Proposition::LessThan(left.clone(), right.clone())
        } else {
            Proposition::LessOrEqual(left.clone(), right.clone())
        };
        self.compare_goal(&goal, left, right, strict)
    }

    /// Prove an integer comparison from a known order or bounds on its operands.
    pub(in crate::proofs::prove) fn compare_goal(
        &mut self,
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
        strict: bool,
    ) -> Result<ProofNode, Unproven> {
        let ScalarType::Integer(integer) = left.scalar_type() else {
            return Err("order of non-integers");
        };
        if !strict
            && let Some(fact) =
                self.exact_facts
                    .find_less_than(&self.facts, left, right, self.activity)
        {
            return weaken_arc(self.facts[fact].proof_arc(&self.facts));
        }
        if matches!(right, ScalarTerm::Value { .. })
            && !matches!(left, semantic_vocabulary::scalar_integer_literal!())
            && let Some(proof) = self.relation(left, right, strict).or_else(|| {
                (!strict && matches!(left, ScalarTerm::Value { .. }))
                    .then(|| self.successor(left, right))
                    .flatten()
            })
        {
            return Ok(proof);
        }
        if let Some((_, _, divisor)) = left.integer_remainder_operands()
            && divisor == right
            && let Some((_, proof)) = self.remainder_below_divisor(None, left, left)
        {
            return if strict { Ok(proof) } else { weaken(proof) };
        }
        let fast_sides = matches!(left, semantic_vocabulary::scalar_integer_literal!())
            || matches!(right, semantic_vocabulary::scalar_integer_literal!())
            || (matches!(left, ScalarTerm::Value { id, .. } if self.has_settled_bound(*id, Direction::Upper))
                && matches!(right, ScalarTerm::Value { id, .. } if self.has_settled_bound(*id, Direction::Lower)));
        let mut early_sides_error: Option<Unproven> = None;
        if fast_sides {
            match self.compare_via_sides(left, right, integer, strict) {
                Ok(proof) => return Ok(proof),
                Err(err) => early_sides_error = Some(err),
            }
        }
        if !self.floor_only()
            && let Some(proof) = self
                .saturating_subtract_order(left, right, strict)
                .or_else(|| {
                    (!strict)
                        .then(|| self.guarded_saturating_cancellation(goal))
                        .flatten()
                })
        {
            return Ok(proof);
        }
        if let Some(proof) = self
            .relative_wrapping_order(right, left, goal)
            .or_else(|| self.relative_wrapping_order(left, right, goal))
        {
            return Ok(proof);
        }
        if let Some(proof) = self
            .positive_difference(goal)
            .or_else(|| self.unfolded_arithmetic_order(goal))
            .or_else(|| {
                (!self.floor_only())
                    .then(|| self.guarded_wrapping_order(goal, left, right))
                    .flatten()
            })
        {
            return Ok(proof);
        }
        if let Some(err) = early_sides_error {
            return Err(err);
        }
        self.compare_via_sides(left, right, integer, strict)
    }

    fn compare_via_sides(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
        integer: IntegerType,
        strict: bool,
    ) -> Result<ProofNode, Unproven> {
        let left_side = self.comparison_side(left, Direction::Upper)?;
        let right_side = self.comparison_side(right, Direction::Lower)?;
        let ordered = left_side
            .literal
            .compare(integer, &right_side.literal)
            .ok_or("bounds are not comparable")?;
        if ordered == Ordering::Greater || (strict && ordered == Ordering::Equal) {
            return Err("the bounds do not decide the comparison");
        }
        let literal = |value: &BoundLiteral| value.scalar(integer).ok_or("bound literal");
        let middle_left = match left {
            semantic_vocabulary::scalar_integer_literal!() => left.clone(),
            semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::Value { .. }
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
            | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => literal(&left_side.literal)?,
        };
        let middle_right = match right {
            semantic_vocabulary::scalar_integer_literal!() => right.clone(),
            semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::Value { .. }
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
                literal(&right_side.literal)?
            }
        };
        let middle = if strict {
            Proposition::LessThan(middle_left, middle_right)
        } else {
            Proposition::LessOrEqual(middle_left, middle_right)
        };
        let mut proof = self
            .closed(middle)
            .ok_or("the closed bound relation does not hold")?;
        if let Some(left_proof) = self.comparison_proof(left, Direction::Upper, left_side)? {
            proof = chain(left_proof, proof)?;
        }
        if let Some(right_proof) = self.comparison_proof(right, Direction::Lower, right_side)? {
            proof = chain(proof, right_proof)?;
        }
        Ok(proof)
    }

    /// `left <= right` where the result equations define `left` as one more
    /// than a value below `right`, such as a loop's `position + 1` against a
    /// length the guard `position < length` bounded. Neither side has a
    /// literal bound, so interval reasoning cannot see it. Integers are
    /// discrete: `a < b` gives `a + 1 <= b` (`IntegerOrderDiscreteness`), and
    /// the same equations carry that back onto `left`
    /// (`ValueEqualityTransport`). The kernel recomputes the unfolded form.
    pub(in crate::proofs::prove) fn successor(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        if self.equations.is_empty() {
            return None;
        }
        let goal = Proposition::LessOrEqual(left.clone(), right.clone());
        crate::known::Known::transport_inputs(
            &self.facts,
            &self.equations,
            &goal,
            &self.definitions,
            &mut self.transport,
        );
        let selected: Vec<usize> = self
            .transport
            .selected
            .iter()
            .map(|&index| self.equations[index])
            .collect();
        // A previously computed addend is a usable order endpoint. Keep it
        // intact before trying the full denotation (needed for aliases).
        let immediate: Vec<_> = selected.iter().copied().filter(|&index| {
            matches!(self.facts[index].proposition(), Proposition::Equal(result, operand)
                if result == left || matches!(operand, semantic_vocabulary::scalar_integer_literal!() | ScalarTerm::Value { .. }))
        }).collect();
        if immediate.len() != selected.len()
            && let Some(proof) = self.successor_via(&goal, &immediate)
        {
            return Some(proof);
        }
        self.successor_via(&goal, &selected)
    }

    pub(in crate::proofs::prove) fn successor_via(
        &mut self,
        goal: &Proposition,
        selected: &[usize],
    ) -> Option<ProofNode> {
        // The goal with its values unfolded, such as `a +exact 1 <= b`, and
        // that order read over the mathematical integers.
        let unfolded = check_value_equality_denotation(
            self.context,
            goal,
            selected
                .iter()
                .map(|&index| self.facts[index].proposition()),
        )
        .ok()?;
        let lifted = lift_exact_integer_order(&unfolded)?;
        let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(below, one), above) = &lifted
        else {
            return None;
        };
        let (
            IntegerMathTerm::MathValue {
                source_type,
                value: below,
            },
            IntegerMathTerm::MathValue {
                source_type: other,
                value: above,
            },
        ) = (below.as_ref(), above)
        else {
            return None;
        };
        if source_type != other || **one != IntegerMathTerm::literal(IntegerValue::Unsigned(1)) {
            return None;
        }
        let scalar_type = ScalarType::Integer(*source_type);
        let strict = self.relation(
            &ScalarTerm::value(*below, scalar_type),
            &ScalarTerm::value(*above, scalar_type),
            true,
        )?;
        let upper = IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *above,
        };
        let discrete = node(
            lifted,
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(strict),
            },
        );
        // Substituting the bound for itself changes nothing; the rule lets
        // the mathematical order conclude in the carrier spelling transport
        // unfolds the goal to.
        let unchanged = primitive(
            Proposition::IntegerMathEqual(upper.clone(), upper),
            PrimitiveJudgment::ReflexiveEquality,
        );
        let carrier = node(
            unfolded,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(discrete),
                equality: Arc::new(unchanged),
                endpoint: 1,
            },
        );
        let equalities = selected
            .iter()
            .map(|&index| self.facts[index].proof_arc(&self.facts))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(carrier),
                equalities,
            },
        ))
    }

    /// Compare results from their checked definitions. In the strict form
    /// a strict coordinate is useful only above the larger result's clamp.
    pub(in crate::proofs::prove) fn saturating_subtract_order(
        &mut self,
        smaller: &ScalarTerm,
        larger: &ScalarTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        let definition = |subject: &ScalarTerm| {
            let ScalarTerm::Value { id, .. } = subject else {
                return None;
            };
            let index = self.definitions.get(*id)?.as_ref()?;
            self.facts.get(self.equations[*index])
        };
        let smaller_fact = definition(smaller);
        let larger_fact = definition(larger);
        let saturated = |fact: Option<&crate::known::Fact>, subject: &ScalarTerm| {
            matches!(subject, ScalarTerm::SaturatingIntegerSubtract { .. })
                || fact.is_some_and(|fact| {
                    matches!(
                        fact.proposition(),
                        Proposition::Equal(_, ScalarTerm::SaturatingIntegerSubtract { .. })
                    )
                })
        };
        if !saturated(smaller_fact, smaller) && !saturated(larger_fact, larger) {
            return None;
        }
        // Even when a value is itself a formed difference, its reflexive
        // equation can name it as a whole: (end - cursor) -| 0 is compared
        // with that exact value without needing cursor itself to be zero.
        let equations = |fact: Option<&crate::known::Fact>, subject: &ScalarTerm| {
            let definition = fact
                .filter(|fact| proof_admission::unsigned_difference(fact.proposition()).is_some())
                .map(|fact| fact.proof(&self.facts));
            [
                definition,
                self.reflexive(Proposition::Equal(subject.clone(), subject.clone())),
            ]
        };
        let smaller = equations(smaller_fact, smaller);
        let larger = equations(larger_fact, larger);
        for after in smaller.iter().flatten() {
            for before in larger.iter().flatten() {
                if let Some(proof) = self.unsigned_difference_order(after, before, strict) {
                    return Some(proof);
                }
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn unsigned_difference_order(
        &mut self,
        smaller_equation: &ProofNode,
        larger_equation: &ProofNode,
        strict: bool,
    ) -> Option<ProofNode> {
        let after = proof_admission::unsigned_difference(&smaller_equation.conclusion)?;
        let before = proof_admission::unsigned_difference(&larger_equation.conclusion)?;
        if !after.saturated && !before.saturated {
            return None;
        }
        let smaller = after.result;
        let larger = before.result;
        let larger_minuend = before.minuend.clone();
        let larger_subtrahend = before.subtrahend;
        let minuends = (after.minuend.clone(), larger_minuend.clone());
        let subtrahends = (larger_subtrahend.clone(), after.subtrahend);
        let mut proofs;
        let conclusion = if strict {
            let positive = self
                .prove_direct_subgoal(&Proposition::LessThan(larger_subtrahend, larger_minuend))
                .ok()?;
            proofs = self
                .prove_direct_subgoal(&Proposition::LessThan(
                    minuends.0.clone(),
                    minuends.1.clone(),
                ))
                .and_then(|first| {
                    self.prove_direct_subgoal(&Proposition::LessOrEqual(
                        subtrahends.0.clone(),
                        subtrahends.1.clone(),
                    ))
                    .map(|second| vec![first, second])
                })
                .or_else(|_| {
                    let second = self.prove_direct_subgoal(&Proposition::LessThan(
                        subtrahends.0,
                        subtrahends.1,
                    ))?;
                    let first = self
                        .prove_direct_subgoal(&Proposition::LessOrEqual(minuends.0, minuends.1))?;
                    Ok::<_, Unproven>(vec![first, second])
                })
                .ok()?;
            proofs.push(positive);
            Proposition::LessThan(smaller.clone(), larger.clone())
        } else {
            proofs = vec![
                self.prove_direct_subgoal(&Proposition::LessOrEqual(minuends.0, minuends.1))
                    .ok()?,
                self.prove_direct_subgoal(&Proposition::LessOrEqual(subtrahends.0, subtrahends.1))
                    .ok()?,
            ];
            Proposition::LessOrEqual(smaller.clone(), larger.clone())
        };
        let order = node(
            Proposition::Conjunction(
                proofs
                    .iter()
                    .map(|proof| proof.conclusion.clone())
                    .collect(),
            ),
            ProofRule::ConjunctionIntroduction(proofs.into_iter().map(Arc::new).collect()),
        );
        Some(node(
            conclusion,
            ProofRule::IntegerSubtractAntitone {
                smaller: Arc::new(smaller_equation.clone()),
                larger: Arc::new(larger_equation.clone()),
                order: Arc::new(order),
            },
        ))
    }

    /// `from <= to` (or `<` when `strict`) between two values through order
    /// relations among values, with no literal endpoint: a breadth-first
    /// search whose steps are hypotheses relating two values and exact add or
    /// subtract results ordered against their left operand. Each step is a
    /// node the kernel checks; the selected path is joined into a balanced
    /// transitivity tree so long chains add only logarithmic proof depth.
    pub(in crate::proofs::prove) fn relation(
        &mut self,
        from: &ScalarTerm,
        to: &ScalarTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        struct RelationNode {
            step: RelationStep,
            parent: Option<usize>,
        }
        fn join_balanced(steps: &mut [Option<ProofNode>]) -> Option<ProofNode> {
            match steps {
                [] => None,
                [single] => single.take(),
                many => {
                    let mid = many.len() / 2;
                    let (left, right) = many.split_at_mut(mid);
                    chain(join_balanced(left)?, join_balanced(right)?).ok()
                }
            }
        }
        let mut recorded: Vec<RelationNode> = Vec::new();
        let mut queue: std::collections::VecDeque<(ScalarTerm, usize, bool)> =
            std::collections::VecDeque::new();
        let mut step_scratch: Vec<(ScalarTerm, RelationStep, bool)> = Vec::new();
        self.relation_steps_into(from, to, strict, false, None, &mut step_scratch);
        for (next, step, step_strict) in step_scratch.drain(..) {
            if !step.is_order() {
                continue;
            }
            if &next == to {
                if (step_strict || !strict)
                    && let Some(proof) = step.materialize(&self.facts)
                {
                    return Some(if step_strict && !strict {
                        weaken(proof).ok()?
                    } else {
                        proof
                    });
                }
                continue;
            }
            if !matches!(next, ScalarTerm::Value { .. }) {
                continue;
            }
            let index = recorded.len();
            recorded.push(RelationNode { step, parent: None });
            queue.push_back((next, index, step_strict));
        }
        if queue.is_empty() {
            return None;
        }
        let reconstruct = |recorded: &[RelationNode],
                           facts: &[Fact],
                           tail_index: usize,
                           final_strict: bool|
         -> Option<ProofNode> {
            let mut path = Vec::new();
            let mut cursor = Some(tail_index);
            while let Some(index) = cursor {
                cursor = recorded[index].parent;
                path.push(index);
            }
            path.reverse();
            let mut steps: Option<Vec<Option<ProofNode>>> = path
                .into_iter()
                .map(|index| Some(Some(recorded[index].step.materialize(facts)?)))
                .collect();
            let mut steps = steps.take()?;
            let proof = join_balanced(&mut steps)?;
            Some(if final_strict && !strict {
                weaken(proof).ok()?
            } else {
                proof
            })
        };
        let mut visited = self.definitions.like([false; 2]);
        while let Some((at, node_index, at_strict)) = queue.pop_front() {
            if let ScalarTerm::Value { id, .. } = &at {
                let seen = visited.get_mut(*id)?;
                if seen[usize::from(at_strict)] {
                    continue;
                }
                seen[usize::from(at_strict)] = true;
            } else if &at != to {
                continue;
            }
            if &at == to {
                if (at_strict || !strict)
                    && let Some(proof) = reconstruct(&recorded, &self.facts, node_index, at_strict)
                {
                    return Some(proof);
                }
                continue;
            }
            self.relation_steps_into(
                &at,
                to,
                strict && !at_strict,
                at_strict,
                Some(&visited),
                &mut step_scratch,
            );
            for (next, step, step_strict) in step_scratch.drain(..) {
                if !step.is_order() {
                    continue;
                }
                let next_strict = at_strict || step_strict;
                if &next == to {
                    if next_strict || !strict {
                        let index = recorded.len();
                        recorded.push(RelationNode {
                            step,
                            parent: Some(node_index),
                        });
                        if let Some(proof) = reconstruct(&recorded, &self.facts, index, next_strict)
                        {
                            return Some(proof);
                        }
                    }
                    continue;
                }
                if let ScalarTerm::Value { id, .. } = &next
                    && visited
                        .get(*id)
                        .is_some_and(|seen| seen[usize::from(next_strict)])
                {
                    continue;
                }
                let index = recorded.len();
                recorded.push(RelationNode {
                    step,
                    parent: Some(node_index),
                });
                queue.push_back((next, index, next_strict));
            }
        }
        None
    }

    /// The order steps leaving `at`: `(next, proof of at R next, strict)`.
    #[cfg(test)]
    pub(in crate::proofs::prove) fn steps(
        &mut self,
        at: &ScalarTerm,
        to: &ScalarTerm,
        strict: bool,
    ) -> Vec<(ScalarTerm, ProofNode, bool)> {
        let mut steps = Vec::new();
        self.relation_steps_into(at, to, strict, false, None, &mut steps);
        steps
            .into_iter()
            .filter_map(|(next, step, step_strict)| {
                Some((next, step.materialize(&self.facts)?, step_strict))
            })
            .collect()
    }

    fn relation_steps_into(
        &mut self,
        at: &ScalarTerm,
        to: &ScalarTerm,
        strict: bool,
        at_strict: bool,
        visited: Option<&ValueRows<[bool; 2]>>,
        steps: &mut Vec<(ScalarTerm, RelationStep, bool)>,
    ) {
        steps.clear();
        // A guard can name the unfolded expression instead of its result ID.
        // Any operand selects candidate facts. Only an exact endpoint match
        // can start the chain, and intermediate nodes remain value IDs.
        let value = match at {
            ScalarTerm::Value { id, .. } => *id,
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
                let mut operand = None;
                at.visit_value_ids(|id| {
                    operand = Some(id);
                    false
                });
                let Some(id) = operand else { return };
                id
            }
        };
        let is_seen = |candidate: &ScalarTerm, edge_strict: bool| -> bool {
            let Some(visited) = visited else {
                return false;
            };
            let ScalarTerm::Value { id, .. } = candidate else {
                return false;
            };
            visited
                .get(*id)
                .is_some_and(|seen| seen[usize::from(at_strict || edge_strict)])
        };
        // Every matching case names `at`, either as an endpoint or within a
        // compound term. Reuse the prepared ordinal index, including its
        // opaque-term fallback, without changing which fact is tried first.
        let mut cursor = BoundFactCursor::default();
        while let Some(index) = self.bound_facts().next(value, &mut cursor) {
            let axiom = self.facts[index].axiom;
            // Classify while borrowing `self.facts[index].proposition()` so
            // non-matching facts and direct/equality steps never clone the
            // proposition or eagerly materialize `Fact::proof`.
            enum MatchKind {
                Skip,
                DirectOrder(bool),
                DirectEquality { flip: bool },
                CompoundOrArithmetic,
            }
            let kind = match self.facts[index].proposition() {
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if left == at && (matches!(right, ScalarTerm::Value { .. }) || right == to) =>
                {
                    MatchKind::DirectOrder(matches!(
                        self.facts[index].proposition(),
                        Proposition::LessThan(..)
                    ))
                }
                Proposition::Equal(left, right)
                    if left != right
                        && ((left == at
                            && (matches!(right, ScalarTerm::Value { .. }) || right == to))
                            || (right == at
                                && (matches!(left, ScalarTerm::Value { .. }) || left == to))) =>
                {
                    MatchKind::DirectEquality { flip: left != at }
                }
                _ if !matches!(at, ScalarTerm::Value { .. }) => MatchKind::Skip,
                Proposition::Equal(output, ScalarTerm::ExactIntegerAdd { left, .. })
                    if (matches!(output, ScalarTerm::Value { .. }) && left.as_ref() == at)
                        || (!self.floor_only() && output == at) =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::Equal(output, ScalarTerm::ExactIntegerSubtract { .. })
                    if output == at =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::Equal(output, ScalarTerm::ExactIntegerDivide { .. })
                    if output == at && axiom.is_some() =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::Equal(left_side, right_side)
                    if (left_side == at && right_side.integer_remainder_operands().is_some())
                        || (right_side == at
                            && left_side.integer_remainder_operands().is_some()) =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::Equal(left_side, right_side)
                    if (left_side == at
                        && matches!(right_side, ScalarTerm::IntegerBitwiseAnd { .. }))
                        || (right_side == at
                            && matches!(left_side, ScalarTerm::IntegerBitwiseAnd { .. })) =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if !self.floor_only() && (!is_bare_scalar(left) || !is_bare_scalar(right)) =>
                {
                    MatchKind::CompoundOrArithmetic
                }
                Proposition::Equal(left, right)
                    if !self.floor_only()
                        && left != right
                        && (!is_bare_scalar(left) || !is_bare_scalar(right))
                        && (term_mentions(left, at) || term_mentions(right, at)) =>
                {
                    MatchKind::CompoundOrArithmetic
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
                | Proposition::ModelSpecificWritten { .. } => MatchKind::Skip,
            };
            match kind {
                MatchKind::Skip => continue,
                MatchKind::DirectOrder(edge_strict) => {
                    let (Proposition::LessOrEqual(_, right) | Proposition::LessThan(_, right)) =
                        self.facts[index].proposition()
                    else {
                        unreachable!();
                    };
                    if !is_seen(right, edge_strict) {
                        steps.push((right.clone(), RelationStep::DirectFact(index), edge_strict));
                    }
                    continue;
                }
                MatchKind::DirectEquality { flip } => {
                    let Proposition::Equal(left, right) = self.facts[index].proposition() else {
                        unreachable!();
                    };
                    let next = if flip { left } else { right };
                    if !is_seen(next, false) {
                        steps.push((
                            next.clone(),
                            RelationStep::EqualityFact { index, flip },
                            false,
                        ));
                    }
                    continue;
                }
                MatchKind::CompoundOrArithmetic => {}
            }
            let proposition = self.facts[index].proposition().clone();
            match &proposition {
                // `a < a + d` and `a - d < a` when `0 < d` (or `<=` when `0 <= d`).
                // An arrival can prove the same result equation as an operation
                // axiom. Either equation warrants the checked order step.
                Proposition::Equal(
                    output,
                    sum @ ScalarTerm::ExactIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    },
                ) if matches!(output, ScalarTerm::Value { .. }) && left.as_ref() == at => {
                    let seen_strict = is_seen(output, true);
                    let seen_weak = is_seen(output, false);
                    if seen_strict && seen_weak {
                        continue;
                    }
                    if let Some(positive) = self.positive(*scalar_type, right) {
                        if !seen_strict {
                            let conclusion = Proposition::LessThan(at.clone(), output.clone());
                            steps.push((
                                output.clone(),
                                RelationStep::Materialized(node(
                                    conclusion,
                                    ProofRule::IntegerAddOrder {
                                        sum: self.facts[index].proof_arc(&self.facts),
                                        positive: Arc::new(positive),
                                    },
                                )),
                                true,
                            ));
                        }
                    } else if !seen_weak
                        && let Some(nonnegative) = self.nonnegative(*scalar_type, right)
                        && let Some(at_to_sum) =
                            self.order_from_nonnegative_offset(*scalar_type, nonnegative, at, sum)
                        && let Ok(sum_to_output) =
                            flip_arc(self.facts[index].proof_arc(&self.facts)).and_then(weaken)
                        && let Ok(chained) = chain(at_to_sum, sum_to_output)
                    {
                        steps.push((output.clone(), RelationStep::Materialized(chained), false));
                    }
                }
                Proposition::Equal(
                    output,
                    difference @ ScalarTerm::ExactIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    },
                ) if output == at => {
                    let seen_strict = is_seen(left.as_ref(), true);
                    let seen_weak = is_seen(left.as_ref(), false);
                    if seen_strict && seen_weak {
                        continue;
                    }
                    if let Some(positive) = self.positive(*scalar_type, right) {
                        if !seen_strict {
                            let conclusion =
                                Proposition::LessThan(output.clone(), left.as_ref().clone());
                            steps.push((
                                left.as_ref().clone(),
                                RelationStep::Materialized(node(
                                    conclusion,
                                    ProofRule::IntegerSubtractOrder {
                                        difference: self.facts[index].proof_arc(&self.facts),
                                        positive: Arc::new(positive),
                                    },
                                )),
                                true,
                            ));
                        }
                    } else if !seen_weak
                        && matches!(left.as_ref(), ScalarTerm::Value { .. })
                        && let Some(nonnegative) = self.nonnegative(*scalar_type, right)
                        && let Some(diff_to_left) = self.order_from_nonnegative_offset(
                            *scalar_type,
                            nonnegative,
                            difference,
                            left,
                        )
                        && let Ok(output_to_diff) =
                            weaken_arc(self.facts[index].proof_arc(&self.facts))
                        && let Ok(chained) = chain(output_to_diff, diff_to_left)
                    {
                        steps.push((
                            left.as_ref().clone(),
                            RelationStep::Materialized(chained),
                            false,
                        ));
                    }
                }
                Proposition::Equal(output, sum @ ScalarTerm::ExactIntegerAdd { .. })
                    if !self.floor_only() && output == at =>
                {
                    steps.extend(self.interior_sum_edges(output, sum).into_iter().map(
                        |(next, proof, edge_strict)| {
                            (next, RelationStep::Materialized(proof), edge_strict)
                        },
                    ));
                }
                // `a / d <= a` when `0 <= a` and `0 < d`.
                Proposition::Equal(output, expression @ ScalarTerm::ExactIntegerDivide { .. })
                    if output == at =>
                {
                    if let Some(axiom) = axiom {
                        let relation = strict
                            .then(|| self.quotient_order(axiom, output, expression, true))
                            .flatten()
                            .or_else(|| self.quotient_order(axiom, output, expression, false));
                        if let Some((dividend, proof)) = relation {
                            let strict = matches!(proof.conclusion, Proposition::LessThan(..));
                            steps.push((dividend, RelationStep::Materialized(proof), strict));
                        }
                    }
                }
                // `a % d < d` for an unsigned remainder when `0 < d`.
                // Applies uniformly to operation axioms and call-ensures/contract
                // equalities (such as `Wrapping::rem_u32` and `Saturating::rem_u32`).
                Proposition::Equal(left_side, right_side)
                    if (left_side == at && right_side.integer_remainder_operands().is_some())
                        || (right_side == at
                            && left_side.integer_remainder_operands().is_some()) =>
                {
                    let (expression, reverse) = if left_side == at {
                        (right_side, false)
                    } else {
                        (left_side, true)
                    };
                    if let Some(axiom) = axiom.filter(|_| !reverse)
                        && let Some((divisor, below)) =
                            self.remainder_below_divisor(Some(axiom), at, expression)
                    {
                        steps.push((divisor, RelationStep::Materialized(below), true));
                    } else if let Some((divisor, expr_below)) =
                        self.remainder_below_divisor(None, expression, expression)
                    {
                        let eq = self.facts[index].proof_arc(&self.facts);
                        let weakened = if reverse {
                            flip_arc(eq).and_then(weaken)
                        } else {
                            weaken_arc(eq)
                        };
                        if let Ok(at_le_expr) = weakened
                            && let Ok(chained) = chain(at_le_expr, expr_below)
                        {
                            steps.push((divisor, RelationStep::Materialized(chained), true));
                        }
                    }
                }
                // `a & b <= a` and `a & b <= b` whenever the kernel's pointwise
                // bitwise decision establishes the order (all unsigned fixed
                // integers; signed integers for a nonnegative literal operand).
                // Applies uniformly to operation axioms and join/contract
                // equalities so masked bounds survive joins without new rules.
                Proposition::Equal(left_side, right_side)
                    if matches!(left_side, ScalarTerm::IntegerBitwiseAnd { .. })
                        || matches!(right_side, ScalarTerm::IntegerBitwiseAnd { .. }) =>
                {
                    let (expression, reverse) = if left_side == at
                        && matches!(right_side, ScalarTerm::IntegerBitwiseAnd { .. })
                    {
                        (right_side, false)
                    } else if right_side == at
                        && matches!(left_side, ScalarTerm::IntegerBitwiseAnd { .. })
                    {
                        (left_side, true)
                    } else {
                        continue;
                    };
                    let ScalarTerm::IntegerBitwiseAnd { left, right, .. } = expression else {
                        unreachable!();
                    };
                    let mut at_le_expr: Option<ProofNode> = None;
                    for operand in [left.as_ref(), right.as_ref()] {
                        if !matches!(operand, ScalarTerm::Value { .. })
                            || operand == at
                            || is_seen(operand, false)
                        {
                            continue;
                        }
                        let Some(expr_le_operand) = self.closed(Proposition::LessOrEqual(
                            expression.clone(),
                            operand.clone(),
                        )) else {
                            continue;
                        };
                        let relation = match &at_le_expr {
                            Some(proof) => proof.clone(),
                            None => {
                                let eq = self.facts[index].proof_arc(&self.facts);
                                let weakened = if reverse {
                                    flip_arc(eq).and_then(weaken)
                                } else {
                                    weaken_arc(eq)
                                };
                                let Ok(proof) = weakened else {
                                    break;
                                };
                                at_le_expr = Some(proof.clone());
                                proof
                            }
                        };
                        if let Ok(chained) = chain(relation, expr_le_operand) {
                            steps.push((
                                operand.clone(),
                                RelationStep::Materialized(chained),
                                false,
                            ));
                        }
                    }
                }
                // Guards and contracts often state arithmetic directly, such as
                // `index + 1 < out.length` or `index <= out.length - 1`, without an
                // SSA value naming the sum or difference in the callee.
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)
                    if !self.floor_only() && (!is_bare_scalar(left) || !is_bare_scalar(right)) =>
                {
                    if let Some((next, proof, edge_strict)) = self.compound_order_step(
                        at,
                        left,
                        right,
                        index,
                        CompoundOrderOrient::Direct,
                    ) {
                        steps.push((next, RelationStep::Materialized(proof), edge_strict));
                    }
                }
                Proposition::Equal(left, right)
                    if !self.floor_only()
                        && left != right
                        && (!is_bare_scalar(left) || !is_bare_scalar(right)) =>
                {
                    if term_mentions(left, at)
                        && let Some((next, proof, edge_strict)) = self.compound_order_step(
                            at,
                            left,
                            right,
                            index,
                            CompoundOrderOrient::Weaken,
                        )
                    {
                        steps.push((next, RelationStep::Materialized(proof), edge_strict));
                    }
                    if term_mentions(right, at)
                        && let Some((next, proof, edge_strict)) = self.compound_order_step(
                            at,
                            right,
                            left,
                            index,
                            CompoundOrderOrient::FlipWeaken,
                        )
                    {
                        steps.push((next, RelationStep::Materialized(proof), edge_strict));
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
    }

    /// A proof of `0 < term`.
    pub(in crate::proofs::prove) fn positive(
        &mut self,
        integer: IntegerType,
        term: &ScalarTerm,
    ) -> Option<ProofNode> {
        #[cfg(test)]
        {
            self.activity.sign_queries += 1;
        }
        if term.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        let zero = ScalarTerm::integer(integer, integer.zero()).ok()?;
        self.prove_direct_subgoal(&Proposition::LessThan(zero, term.clone()))
            .ok()
    }

    /// A proof of `0 <= term`.
    pub(in crate::proofs::prove) fn nonnegative(
        &mut self,
        integer: IntegerType,
        term: &ScalarTerm,
    ) -> Option<ProofNode> {
        #[cfg(test)]
        {
            self.activity.sign_queries += 1;
        }
        if term.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        let zero = ScalarTerm::integer(integer, integer.zero()).ok()?;
        self.prove_direct_subgoal(&Proposition::LessOrEqual(zero, term.clone()))
            .ok()
    }

    /// Proves `smaller <= larger` from `nonnegative: 0 <= offset` when
    /// `offset + smaller == larger` over mathematical integers (covering
    /// `a <= a + d`, `a <= d + a`, and `b - d <= b`).
    pub(in crate::proofs::prove) fn order_from_nonnegative_offset(
        &self,
        integer: IntegerType,
        nonnegative: ProofNode,
        smaller: &ScalarTerm,
        larger: &ScalarTerm,
    ) -> Option<ProofNode> {
        if !integer.is_computational() {
            return None;
        }
        let Proposition::LessOrEqual(zero, offset) = &nonnegative.conclusion else {
            return None;
        };
        let zero_math = IntegerMathTerm::embed(zero.clone())?;
        let offset_math = IntegerMathTerm::embed(offset.clone())?;
        let embedded_nonneg =
            Proposition::IntegerMathLessOrEqual(zero_math.clone(), offset_math.clone());
        let goal = Proposition::LessOrEqual(smaller.clone(), larger.clone());
        let lifted = lift_exact_integer_order(&goal);
        let Some(Proposition::IntegerMathLessOrEqual(smaller_math, larger_math)) = &lifted else {
            return None;
        };
        let smaller_math = smaller_math.clone();
        let larger_math = larger_math.clone();
        let zero_refl = self.reflexive(Proposition::Equal(zero.clone(), zero.clone()))?;
        let math_nonneg = node(
            embedded_nonneg,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(nonnegative),
                equality: Arc::new(zero_refl),
                endpoint: 0,
            },
        );
        let translated_left =
            IntegerMathTerm::Add(Box::new(zero_math), Box::new(smaller_math.clone()));
        let translated_right =
            IntegerMathTerm::Add(Box::new(offset_math), Box::new(smaller_math.clone()));
        let translated = node(
            Proposition::IntegerMathLessOrEqual(translated_left.clone(), translated_right.clone()),
            ProofRule::IntegerMathOrderTranslation {
                relation: Arc::new(math_nonneg),
                addend: std::sync::Arc::new(smaller_math.clone()),
            },
        );
        let left_eq = self.closed(sorted_math_equal(translated_left, smaller_math.clone()))?;
        let after_left = node(
            Proposition::IntegerMathLessOrEqual(smaller_math, translated_right.clone()),
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(translated),
                equality: Arc::new(left_eq),
                endpoint: 0,
            },
        );
        let right_eq = self.closed(sorted_math_equal(translated_right, larger_math))?;
        Some(node(
            goal,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(after_left),
                equality: Arc::new(right_eq),
                endpoint: 1,
            },
        ))
    }

    /// One step `branch < sum` (when `0 < other`) or `branch <= sum` (when
    /// `0 <= other`) inside `sum = ExactIntegerAdd`.
    pub(in crate::proofs::prove) fn add_operand_order(
        &mut self,
        integer: IntegerType,
        branch: &ScalarTerm,
        other: &ScalarTerm,
        sum: &ScalarTerm,
        on_left: bool,
    ) -> Option<ProofNode> {
        if !integer.is_computational() {
            return None;
        }
        if let Some(positive) = self.positive(integer, other) {
            if on_left {
                let sum_eq = self.reflexive(Proposition::Equal(sum.clone(), sum.clone()))?;
                return Some(node(
                    Proposition::LessThan(branch.clone(), sum.clone()),
                    ProofRule::IntegerAddOrder {
                        sum: Arc::new(sum_eq),
                        positive: Arc::new(positive),
                    },
                ));
            }
            let commuted =
                ScalarTerm::exact_integer_add(integer, branch.clone(), other.clone()).ok()?;
            let commuted_refl =
                self.reflexive(Proposition::Equal(commuted.clone(), commuted.clone()))?;
            let uncommuted_order = node(
                Proposition::LessThan(branch.clone(), commuted.clone()),
                ProofRule::IntegerAddOrder {
                    sum: Arc::new(commuted_refl),
                    positive: Arc::new(positive),
                },
            );
            let commuted_eq = self.closed(Proposition::Equal(commuted, sum.clone()))?;
            return Some(node(
                Proposition::LessThan(branch.clone(), sum.clone()),
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(uncommuted_order),
                    equality: Arc::new(commuted_eq),
                    endpoint: 1,
                },
            ));
        }
        let nonnegative = self.nonnegative(integer, other)?;
        self.order_from_nonnegative_offset(integer, nonnegative, branch, sum)
    }

    /// Proves `sub < term` or `sub <= term` when `term` adds positive or
    /// nonnegative exact offsets onto `sub`.
    pub(in crate::proofs::prove) fn below_compound(
        &mut self,
        sub: &ScalarTerm,
        term: &ScalarTerm,
    ) -> Option<ProofNode> {
        if term == sub || !term_mentions(term, sub) {
            return None;
        }
        let ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } = term
        else {
            return None;
        };
        if !scalar_type.is_computational() {
            return None;
        }
        let mut best = None;
        for (branch, other, on_left) in [
            (left.as_ref(), right.as_ref(), true),
            (right.as_ref(), left.as_ref(), false),
        ] {
            if !term_mentions(branch, sub) {
                continue;
            }
            let Some(branch_to_term) =
                self.add_operand_order(*scalar_type, branch, other, term, on_left)
            else {
                continue;
            };
            let candidate = if branch == sub {
                Some(branch_to_term)
            } else {
                self.below_compound(sub, branch)
                    .and_then(|inner| chain(inner, branch_to_term).ok())
            };
            let Some(candidate) = candidate else {
                continue;
            };
            if matches!(candidate.conclusion, Proposition::LessThan(..)) {
                return Some(candidate);
            }
            if best.is_none() {
                best = Some(candidate);
            }
        }
        best
    }

    /// Reject an irrelevant subtraction chain before proving any offset signs.
    /// A failed deeper sign proof can leave an intermediate left term as the
    /// result, so every left term remains a possible endpoint here.
    pub(in crate::proofs::prove) fn upper_subterm_can_reach(
        mut term: &ScalarTerm,
        wanted: impl Fn(&ScalarTerm) -> bool,
    ) -> bool {
        while let ScalarTerm::ExactIntegerSubtract {
            scalar_type, left, ..
        } = term
        {
            if !scalar_type.is_computational() {
                return false;
            }
            if wanted(left) {
                return true;
            }
            term = left;
        }
        false
    }

    /// Follows exact subtractions of positive or nonnegative offsets upward to
    /// the underlying minuend: `(sup, proof of term < sup or term <= sup)`.
    pub(in crate::proofs::prove) fn upper_subterm(
        &mut self,
        term: &ScalarTerm,
    ) -> Option<(ScalarTerm, ProofNode)> {
        let ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } = term
        else {
            return None;
        };
        if !scalar_type.is_computational() {
            return None;
        }
        let step_up = if let Some(positive) = self.positive(*scalar_type, right) {
            let diff_eq = self.reflexive(Proposition::Equal(term.clone(), term.clone()))?;
            node(
                Proposition::LessThan(term.clone(), left.as_ref().clone()),
                ProofRule::IntegerSubtractOrder {
                    difference: Arc::new(diff_eq),
                    positive: Arc::new(positive),
                },
            )
        } else {
            let nonnegative = self.nonnegative(*scalar_type, right)?;
            self.order_from_nonnegative_offset(*scalar_type, nonnegative, term, left)?
        };
        if let Some((root, further)) = self.upper_subterm(left)
            && let Ok(chained) = chain(step_up.clone(), further)
        {
            return Some((root, chained));
        }
        Some((left.as_ref().clone(), step_up))
    }

    /// Extracts a value-to-value step `(next, proof of at R next, strict)` from
    /// an order `left <= right` or `left < right` whose endpoints may be
    /// compound exact sums or differences.
    pub(in crate::proofs::prove) fn compound_order_step(
        &mut self,
        at: &ScalarTerm,
        left: &ScalarTerm,
        right: &ScalarTerm,
        order_fact: usize,
        orient: CompoundOrderOrient,
    ) -> Option<(ScalarTerm, ProofNode, bool)> {
        let relevant = if matches!(right, ScalarTerm::Value { .. }) {
            right != at
        } else {
            Self::upper_subterm_can_reach(right, |candidate| {
                matches!(candidate, ScalarTerm::Value { .. }) && candidate != at
            })
        };
        if !relevant {
            return None;
        }
        let at_to_left = if left == at {
            None
        } else {
            Some(self.below_compound(at, left)?)
        };
        let (next, right_to_next) = if matches!(right, ScalarTerm::Value { .. }) {
            (right.clone(), None)
        } else {
            let (sup, step_out) = self.upper_subterm(right)?;
            if !matches!(sup, ScalarTerm::Value { .. }) {
                return None;
            }
            (sup, Some(step_out))
        };
        if &next == at {
            return None;
        }
        let order_proof = match orient {
            CompoundOrderOrient::Direct => self.facts[order_fact].proof(&self.facts),
            CompoundOrderOrient::Weaken => {
                weaken_arc(self.facts[order_fact].proof_arc(&self.facts)).ok()?
            }
            CompoundOrderOrient::FlipWeaken => {
                flip_arc(self.facts[order_fact].proof_arc(&self.facts))
                    .and_then(weaken)
                    .ok()?
            }
        };
        let mut proof = match at_to_left {
            Some(step_in) => chain(step_in, order_proof).ok()?,
            None => order_proof,
        };
        if let Some(step_out) = right_to_next {
            proof = chain(proof, step_out).ok()?;
        }
        let strict = matches!(proof.conclusion, Proposition::LessThan(..));
        Some((next, proof, strict))
    }

    /// Settle each endpoint in order, leaving value proofs in the bound table.
    pub(in crate::proofs::prove) fn comparison_side(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Result<ComparisonSide, Unproven> {
        match term {
            semantic_vocabulary::scalar_integer_literal!() => Ok(ComparisonSide {
                literal: BoundLiteral::from_scalar(term).ok_or("invalid integer literal")?,
                expression_proof: None,
            }),
            ScalarTerm::Value { id, .. } => Ok(ComparisonSide {
                literal: self
                    .bound_endpoint(*id, direction)
                    .ok_or("value has no bound")?,
                expression_proof: None,
            }),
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
                let integer = term
                    .scalar_type()
                    .as_integer()
                    .ok_or("comparison term outside the scalar subset")?;
                // A result's carrier bound can be looser than the arithmetic
                // image, while a result's local facts can sharpen that image.
                let image = self
                    .bound_from_arithmetic_image(term, direction)
                    .or_else(|reason| self.bitwise_bound(term, integer, direction).ok_or(reason));
                let definition = self.bound_on_definition(term, integer, direction);
                let multiple = (!self.floor_only())
                    .then(|| self.multiple_remainder_bound(term, None, direction))
                    .flatten()
                    .or_else(|| self.literal_order_bound(term, integer, direction));
                let best_extra = match (definition, multiple) {
                    (Some(left), Some(right)) => Some(direction.tighter(integer, left, right)),
                    (left, right) => left.or(right),
                };
                let bound = match (image, best_extra) {
                    (Ok(image), Some(definition))
                        if direction
                            .prefers(definition.literal.compare(integer, &image.literal)) =>
                    {
                        definition
                    }
                    (Ok(image), _) => image,
                    (Err(_), Some(definition)) => definition,
                    // A read with no arithmetic image, such as a sum input's
                    // payload, still holds a value of its carrier.
                    (Err(reason), None) => self.carrier(term, integer, direction).ok_or(reason)?,
                };
                // A mask or an or with a literal, from both bounds of its
                // other operand.
                let bound = match self.bitwise_literal_expression_bound(term, direction) {
                    Some(prefix) => direction.tighter(integer, bound, prefix),
                    None => bound,
                };
                Ok(ComparisonSide {
                    literal: bound.literal,
                    expression_proof: Some(bound.proof),
                })
            }
        }
    }

    pub(in crate::proofs::prove) fn comparison_proof(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
        side: ComparisonSide,
    ) -> Result<Option<ProofNode>, Unproven> {
        match term {
            // The endpoint search either completed the slot or reused one
            // owned by an outer search. Neither can change while this
            // comparison settles the other endpoint.
            ScalarTerm::Value { id, .. } => {
                let bound = self
                    .copy_recorded_bound(*id, direction)
                    .ok_or("value has no bound")?;
                debug_assert_eq!(side.literal, bound.literal);
                Ok(Some(bound.proof))
            }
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
            | ScalarTerm::IeeeFloatBits { .. } => Ok(side.expression_proof),
        }
    }
}
