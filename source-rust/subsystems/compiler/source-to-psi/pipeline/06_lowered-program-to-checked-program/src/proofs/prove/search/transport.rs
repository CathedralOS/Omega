use super::super::*;

impl<'a> Prover<'a> {
    /// `c in S::A || c in S::B || ...` naming every case of a theorem's sum
    /// subject once: the kernel derives it by induction over `c`.
    pub(in crate::proofs::prove) fn case_exhaustion(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (place, cases) = proof_admission::case_exhaustion_cases(goal).ok()?;
        let subject = self.data_subjects.iter().find(|data| data.place == place)?;
        (cases.len() == subject.shape.cases.len()
            && subject
                .shape
                .cases
                .iter()
                .all(|(case, _)| cases.contains(case)))
        .then(|| node(goal.clone(), ProofRule::StructuralCaseExhaustion))
    }

    pub(in crate::proofs::prove) fn exact_fact(&mut self, goal: &Proposition) -> Option<usize> {
        self.exact_facts.find(&self.facts, goal, self.activity)
    }

    /// `goal` by `ValueEqualityTransport`: under the definitions the prover
    /// holds, its denotation is `Truth`, or is the denotation of a fact. The
    /// kernel recomputes both denotations from the same definitions. Only
    /// when those definitions do not decide it, an arrival's compound
    /// equality may define its otherwise undefined value too: a match arm
    /// that read `window.length` crosses as `length == count - 0`, which the
    /// window's later measurement `count - start` with `start == 0` meets
    /// only by transport.
    pub(in crate::proofs::prove) fn by_transport(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        self.transport_through(goal, false)
            .or_else(|| self.transport_through(goal, true))
            .or_else(|| self.landed_transport(goal, false))
    }

    /// `goal` by `ValueEqualityTransport` through the goal's definitions,
    /// landing each value whose two literal bounds meet on that literal
    /// (`wiki/spec/proofs/contracts.md`, "Range propagation": "An operand's
    /// bounds are the tightest literal bounds order reasoning gives it", and
    /// order reasoning includes equality substitution). In
    /// `(prefix - 496) + last` with `prefix` fixed at 496 by its operands'
    /// requirements, `prefix - 496` lands on 0, so `result <= last` denotes
    /// `0 + last <= last` without unfolding `prefix`'s 31 summands, which
    /// would exceed the kernel's predicate depth. Each landing is the
    /// antisymmetry of the value's two bound certificates, and the kernel
    /// checks it with the transport. A definition already in the goal's
    /// closure is used as it stands; nothing is landed without both bounds.
    pub(in crate::proofs::prove) fn landed_transport(
        &mut self,
        goal: &Proposition,
        closed_only: bool,
    ) -> Option<ProofNode> {
        if !matches!(
            goal,
            Proposition::LessOrEqual(..) | Proposition::LessThan(..) | Proposition::Equal(..)
        ) || (!closed_only && self.equations.is_empty())
        {
            return None;
        }
        let (target, equalities) = self.landed_denotation(goal, closed_only)?;
        let premise = if target == Proposition::Truth {
            Arc::new(primitive(Proposition::Truth, PrimitiveJudgment::Truth))
        } else if let Some(index) = self.exact_fact(&target) {
            self.facts[index].proof_arc(&self.facts)
        } else {
            Arc::new(
                self.reflexive(target.clone())
                    .or_else(|| self.closed_goal(target.clone()))
                    .or_else(|| {
                        (!closed_only)
                            .then(|| self.prove_direct_subgoal(&target).ok())
                            .flatten()
                    })?,
            )
        };
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            },
        ))
    }

    /// Resolve a value through its checked definition or an incoming equality
    /// when no local definition exists. Keep the bound and equality proofs
    /// that justify the resulting denotation.
    pub(in crate::proofs::prove) fn landed_denotation(
        &mut self,
        goal: &Proposition,
        closed_only: bool,
    ) -> Option<(Proposition, Vec<Arc<ProofNode>>)> {
        let mut pending = Vec::new();
        collect_proposition_values(goal, &mut pending);
        let mut visited: Vec<ValueId> = Vec::new();
        let mut equalities: Vec<Arc<ProofNode>> = Vec::new();
        let mut landed = false;
        while let Some(value) = pending.pop() {
            if visited.contains(&value) {
                continue;
            }
            visited.push(value);
            let definition = self
                .definitions
                .get(value)
                .copied()
                .flatten()
                .map(|pos| self.equations[pos])
                .or_else(|| {
                    self.arrival_definitions
                        .get(value)
                        .copied()
                        .flatten()
                        .map(|pos| self.arrival_equations[pos])
                });
            let defined_by_literal = definition.is_some_and(|definition| {
                matches!(
                    self.facts[definition].proposition(),
                    Proposition::Equal(_, term) if term.integer_value().is_some()
                )
            });
            if !defined_by_literal
                && let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value)
                && let Some(equality) = self.landing_equality(value, integer)
            {
                equalities.push(Arc::new(equality));
                landed = true;
                continue;
            }
            let Some(definition) = definition else {
                continue;
            };
            let fact = &self.facts[definition];
            let Proposition::Equal(subject, term) = fact.proposition() else {
                continue;
            };
            if !matches!(subject, ScalarTerm::Value { id, .. } if *id == value) {
                continue;
            }
            collect_term_values(term, &mut pending);
            equalities.push(fact.proof_arc(&self.facts));
        }
        if (!landed && !closed_only) || equalities.is_empty() {
            return None;
        }
        let target = check_value_equality_denotation(
            self.context,
            goal,
            equalities.iter().map(|equality| &equality.conclusion),
        )
        .ok()?;
        if target == *goal {
            return None;
        }
        Some((target, equalities))
    }

    /// `value == k` when order reasoning bounds `value` by `k` on both
    /// sides; carrier endpoints alone never land a value.
    pub(in crate::proofs::prove) fn landing_equality(
        &mut self,
        value: ValueId,
        integer: IntegerType,
    ) -> Option<ProofNode> {
        let upper = self.bound_literal(value, Direction::Upper)?;
        let lower = self.bound_literal(value, Direction::Lower)?;
        if integer.compare(lower, upper) != Some(Ordering::Equal) {
            return None;
        }
        let upper = self.bound(value, Direction::Upper)?;
        let lower = self.bound(value, Direction::Lower)?;
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        let literal = ScalarTerm::integer(integer, upper.literal).ok()?;
        Some(node(
            Proposition::Equal(subject, literal),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Box::new(upper.proof),
                backward: Box::new(lower.proof),
            },
        ))
    }

    pub(in crate::proofs::prove) fn transport_through(
        &mut self,
        goal: &Proposition,
        arrivals: bool,
    ) -> Option<ProofNode> {
        if arrivals && self.arrival_equations.is_empty() {
            return None;
        }
        let (equations, definitions) = if arrivals {
            (&self.arrival_equations, &self.arrival_definitions)
        } else {
            (&self.equations, &self.definitions)
        };
        if equations.is_empty() {
            return None;
        }
        crate::known::Known::transport_inputs(
            &self.facts,
            equations,
            goal,
            definitions,
            &mut self.transport,
        );
        if arrivals
            && !self.equations.is_empty()
            && !self
                .transport
                .selected
                .iter()
                .any(|&index| index >= self.equations.len())
        {
            return None;
        }
        let target = check_value_equality_denotation(
            self.context,
            goal,
            self.transport
                .selected
                .iter()
                .map(|&index| self.facts[equations[index]].proposition()),
        )
        .ok()?;
        let selected: Vec<usize> = self
            .transport
            .selected
            .iter()
            .map(|&index| equations[index])
            .collect();
        let premise = if target == Proposition::Truth {
            Arc::new(primitive(Proposition::Truth, PrimitiveJudgment::Truth))
        } else if let Some(index) = self.exact_fact(&target) {
            self.facts[index].proof_arc(&self.facts)
        } else {
            // Result equations and qualification aliases can expose identical
            // open expressions. The kernel checks reflexivity without changing
            // the selected operation, including wrapping or saturating terms;
            // transport still checks every equation and the original goal.
            // The denotation leaves mathematical arithmetic as written
            // (fact_validity.md: "Open integer relations, mathematical
            // arithmetic, IEEE relations, and storage observations remain
            // unchanged"), so a mathematical comparison whose values are
            // all fixed to literals arrives here closed and not yet
            // decided. The kernel evaluates it.
            Arc::new(
                self.reflexive(target.clone())
                    .or_else(|| self.closed_goal(target.clone()))
                    .or_else(|| self.equivalent_integer_equality(&target))
                    .or_else(|| {
                        (!self.floor_only())
                            .then(|| self.sum_order(&target))
                            .flatten()
                    })
                    .or_else(|| {
                        (!self.floor_only())
                            .then(|| self.multiple_remainder(&target))
                            .flatten()
                    })
                    // An exact copied value may expose an open relation. Reuse
                    // ordinary proof rules only when its denotation has changed.
                    .or_else(|| {
                        (target != *goal)
                            .then(|| self.prove_direct_subgoal(&target).ok())
                            .flatten()
                    })?,
            )
        };
        let equalities: Vec<Arc<ProofNode>> = selected
            .into_iter()
            .map(|index| self.facts[index].proof_arc(&self.facts))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            },
        ))
    }

    /// Reuse normalization's exact definition closure. Unrelated arithmetic
    /// must not consume this goal's transport budget or duplicate proof trees.
    pub(in crate::proofs::prove) fn select_transport_inputs(&mut self, proposition: &Proposition) {
        crate::known::Known::transport_inputs(
            &self.facts,
            &self.equations,
            proposition,
            &self.definitions,
            &mut self.transport,
        );
    }

    pub(in crate::proofs::prove) fn transported_goal(
        &mut self,
        goal: &Proposition,
    ) -> Option<Proposition> {
        self.select_transport_inputs(goal);
        check_value_equality_denotation(
            self.context,
            goal,
            self.transport
                .selected
                .iter()
                .map(|&index| self.facts[self.equations[index]].proposition()),
        )
        .ok()
    }

    /// A comparison can publish the value of a Boolean through an implication
    /// instead of a literal equation. If the kernel decides its premise, the
    /// implication establishes the result even when the requested bit differs.
    pub(crate) fn establishes_opposite_boolean(&mut self, goal: &Proposition) -> bool {
        let Some((value, wanted)) = boolean_value_literal(goal) else {
            return false;
        };
        let opposite = Proposition::Equal(
            ScalarTerm::value(value, ScalarType::Boolean),
            ScalarTerm::Boolean(!wanted),
        );
        self.exact_fact(&opposite).is_some()
            || self.implications.candidates(&opposite).any(|position| {
                let index = self.implications.positions[position].1;
                let Proposition::Implication {
                    premise,
                    conclusion,
                } = self.facts[index].proposition()
                else {
                    return false;
                };
                conclusion.same_commutative_predicate(&opposite)
                    && self.closed(premise.as_ref().clone()).is_some()
            })
    }

    /// Whether the rules cover `goal`'s form (`covered`) at this prover's
    /// program point: a value one of its equations fixes to a literal is that
    /// literal.
    pub(crate) fn has_rules_for(&mut self, goal: &Proposition) -> bool {
        let fixed = |facts: &[Fact], equations: &[usize], value| {
            equations.iter().any(|&index| {
                let equation = facts[index].proposition();
                matches!(equation,
                    Proposition::Equal(ScalarTerm::Value { id, .. }, semantic_vocabulary::scalar_integer_literal!())
                    if *id == value)
            })
        };
        let binders = self.width_binders();
        let width = |value| binders.contains(&value);
        if covered(
            goal,
            &|value| fixed(&self.facts, &self.equations, value),
            &width,
        ) {
            return true;
        }
        // Use the same exact definitions as certificate construction. A
        // checked update can expose `entry + 1 == entry + 2`: the kernel can
        // decide that comparison even though its original result was open.
        self.transported_goal(goal).is_some_and(|goal| {
            covered(
                &goal,
                &|value| fixed(&self.facts, &self.equations, value),
                &width,
            )
        })
    }

    pub(in crate::proofs::prove) fn closed_goal(
        &self,
        proposition: Proposition,
    ) -> Option<ProofNode> {
        if self.floor_only() && !is_floor_closed_integer_proposition(&proposition) {
            return None;
        }
        self.closed(proposition)
    }

    pub(in crate::proofs::prove) fn closed(&self, proposition: Proposition) -> Option<ProofNode> {
        if matches!(proposition, Proposition::IntegerIeeeFloatExact { .. }) {
            return proof_admission::check_integer_float_exact(self.context, &proposition)
                .ok()
                .map(|()| node(proposition, ProofRule::IntegerFloatExact));
        }
        let integer_conversion = |proposition: &Proposition| {
            matches!(
                proposition,
                Proposition::FloatIntegerConversion(_) | Proposition::IeeeFloatIntegerExact { .. }
            )
        };
        let judgment = if integer_conversion(&proposition)
            || matches!(&proposition, Proposition::Implication { premise, conclusion } if **conclusion == Proposition::Falsehood && integer_conversion(premise))
        {
            PrimitiveJudgment::ClosedFloatIntegerRelation
        } else if matches!(proposition, Proposition::ScalarIeeeFloatComparison { .. })
            || matches!(&proposition, Proposition::Implication { premise, conclusion }
                if **conclusion == Proposition::Falsehood && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. }))
        {
            PrimitiveJudgment::ClosedIeeeFloatRelation
        } else {
            PrimitiveJudgment::ClosedIntegerRelation
        };
        if self.floor_only()
            && !ordering::premise_order::floor_allows_closed_comparison(&proposition)
        {
            return None;
        }
        decide_primitive(self.context, &proposition, judgment)
            .ok()
            .map(|()| primitive(proposition, judgment))
    }

    pub(in crate::proofs::prove) fn antisymmetry(
        &mut self,
        goal: &Proposition,
        forward: Proposition,
        backward: Proposition,
    ) -> Result<ProofNode, Unproven> {
        let forward = self.prove(&forward)?;
        let backward = self.prove(&backward)?;
        Ok(node(
            goal.clone(),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Box::new(forward),
                backward: Box::new(backward),
            },
        ))
    }

    pub(in crate::proofs::prove) fn reflexive(
        &self,
        proposition: Proposition,
    ) -> Option<ProofNode> {
        decide_primitive(
            self.context,
            &proposition,
            PrimitiveJudgment::ReflexiveEquality,
        )
        .ok()
        .map(|()| primitive(proposition, PrimitiveJudgment::ReflexiveEquality))
    }
}

/// Under `--floor-only`, `ClosedIntegerRelation` may decide closed literal
/// relations and order atoms (`literal`, `subject`, or `subject +/- literal`),
/// but not open general linear combinations such as `(a + b) - b == a`
/// (`wiki/spec/proofs/contracts.md#required-automatic-discharge`).
fn is_floor_closed_integer_proposition(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => {
            is_floor_scalar_term(left) && is_floor_scalar_term(right)
        }
        Proposition::IntegerMathEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right)
        | Proposition::IntegerMathLessOrEqual(left, right) => {
            is_floor_math_term(left) && is_floor_math_term(right)
        }
        _ => true,
    }
}

fn is_scalar_subject(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
    )
}

fn is_math_subject(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::MathValue { .. } => true,
        IntegerMathTerm::Embed(scalar) => is_scalar_subject(scalar),
        _ => false,
    }
}

fn is_floor_scalar_term(term: &ScalarTerm) -> bool {
    let mut values = Vec::new();
    collect_term_values(term, &mut values);
    if values.is_empty() || is_scalar_subject(term) {
        return true;
    }
    match term {
        ScalarTerm::ExactIntegerAdd { left, right, .. }
        | ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
            let mut left_values = Vec::new();
            let mut right_values = Vec::new();
            collect_term_values(left, &mut left_values);
            collect_term_values(right, &mut right_values);
            (is_scalar_subject(left) && right_values.is_empty())
                || (left_values.is_empty() && is_scalar_subject(right))
        }
        _ => false,
    }
}

fn is_floor_math_term(term: &IntegerMathTerm) -> bool {
    if closed_mathematical(term, &|_| false) {
        return true;
    }
    match term {
        IntegerMathTerm::MathValue { .. } => true,
        IntegerMathTerm::Embed(scalar) => is_floor_scalar_term(scalar),
        IntegerMathTerm::Add(left, right) | IntegerMathTerm::Subtract(left, right) => {
            (is_math_subject(left) && closed_mathematical(right, &|_| false))
                || (closed_mathematical(left, &|_| false) && is_math_subject(right))
        }
        _ => false,
    }
}
