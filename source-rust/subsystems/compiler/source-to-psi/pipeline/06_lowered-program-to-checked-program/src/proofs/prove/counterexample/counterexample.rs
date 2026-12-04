//! A concrete counterexample can stop an unsuccessful proof search. It
//! supplies no evidence for a contract or for an unreachable-arm warning.

mod known_bits;
mod ranges;

use super::*;
use ranges::{Interval, Seed};
use terminal_semantics::inhabitation::{known_predicate_with_literals, known_scalar_literal_with};

/// One concrete scalar execution of a private helper machine: when every
/// formal in `lowered.parameters` receives `arguments[i]`, the helper reaches
/// a normal exit and returns `result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResultWitness {
    pub(crate) arguments: Vec<ScalarTerm>,
    pub(crate) result: ScalarTerm,
}

/// One direct call site inside a caller machine whose callee has proved
/// concrete return witnesses.
#[derive(Debug, Clone)]
pub(crate) struct CallResultWitness {
    pub(crate) result: ValueId,
    pub(crate) actuals: Vec<ValueId>,
    pub(crate) witnesses: Vec<ResultWitness>,
}

fn goal_violating_endpoint(goal: &Proposition) -> Option<(ValueId, ScalarTerm)> {
    let (subject, literal, direction) = match goal {
        Proposition::LessOrEqual(subject @ ScalarTerm::Value { .. }, literal) => {
            (subject, literal, Some(Direction::Lower))
        }
        Proposition::LessOrEqual(literal, subject @ ScalarTerm::Value { .. }) => {
            (subject, literal, Some(Direction::Upper))
        }
        Proposition::LessThan(subject @ ScalarTerm::Value { .. }, literal)
        | Proposition::LessThan(literal, subject @ ScalarTerm::Value { .. }) => {
            (subject, literal, None)
        }
        _ => return None,
    };
    let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(integer),
    } = subject
    else {
        return None;
    };
    if subject.scalar_type() != literal.scalar_type() {
        return None;
    }
    let bound = BoundLiteral::from_scalar(literal)?;
    let endpoint = match direction {
        Some(direction) => bound.stepped(*integer, direction)?,
        None => bound,
    };
    Some((*id, endpoint.scalar(*integer)?))
}

impl Prover<'_> {
    /// A counterexample replays every checked equality a value has, including
    /// the compound ones an arrival supplies (`arrival_equations`), so a
    /// nested machine's guard over `b * 20 + a` computes the same index as
    /// its caller. The search still validates each assignment against the
    /// original premises before reporting it.
    fn counterexample_equations(&self) -> &[usize] {
        if self.arrival_equations.is_empty() {
            &self.equations
        } else {
            &self.arrival_equations
        }
    }

    pub(super) fn has_scalar_counterexample(&self, goal: &Proposition) -> bool {
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            (known_predicate_with_literals(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &[], &[], falsifies)
                .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        if !seeds.is_empty()
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(upper, &seeds, &[], falsifies)
                    .is_some()
            })
        {
            return true;
        }
        if let Some(endpoint) = goal_violating_endpoint(goal)
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(
                    upper,
                    &seeds,
                    std::slice::from_ref(&endpoint),
                    falsifies,
                )
                .is_some()
            })
        {
            return true;
        }
        false
    }

    pub(super) fn has_any_scalar_counterexample(&self, goals: &[&Proposition]) -> bool {
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            goals
                .iter()
                .any(|goal| known_predicate_with_literals(goal, assigned) == Some(false))
                .then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &[], &[], falsifies)
                .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        !seeds.is_empty()
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(upper, &seeds, &[], falsifies)
                    .is_some()
            })
    }

    /// An input assignment can refute an obligation when every value it observes
    /// follows from machine parameters, the storage they lend at invocation
    /// entry, and exact operation equations. A caller chooses what a borrowed
    /// record holds on entry as freely as a scalar argument, so a guard over
    /// `main.b * 20 + main.a` is refuted the same way as one over `b * 20 + a`.
    /// A call result, a later storage read or an arrival counts only when a
    /// checked equality fixes it from those inputs; none is guessed.
    pub(crate) fn has_input_counterexample(
        &self,
        goal: &Proposition,
        unreached: &[ValueId],
    ) -> bool {
        let mut determined = self.definitions.like(false);
        let is_determined = |rows: &ValueRows<bool>, id| {
            !unreached.contains(&id)
                && (rows.get(id) == Some(&true)
                    || self.values.is_scalar_input(id)
                    || self.values.is_entry_storage_content(id))
        };
        // Copies into local storage and predicate-free join/policy aliases can
        // occur on either side of the operation that uses them. Iterate to a
        // fixed point over prepared equations so alias chains resolve in any order.
        let mut changed = true;
        while changed {
            changed = false;
            for &index in self.counterexample_equations() {
                let fact = &self.facts[index];
                let Some((left, right)) = fact.proposition().as_equal() else {
                    continue;
                };
                for (subject, term) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = subject else {
                        continue;
                    };
                    if unreached.contains(id) || determined.get(*id) == Some(&true) {
                        continue;
                    }
                    // A checked equality fixes its subject whatever produced
                    // it, including a call result its callee's guarantee pins
                    // (`ensures result == a`).
                    if term.visit_value_ids(|input| is_determined(&determined, input))
                        && let Some(slot) = determined.get_mut(*id)
                    {
                        *slot = true;
                        changed = true;
                    }
                }
            }
        }
        if !self
            .assumptions
            .iter()
            .chain(self.axioms)
            .chain([goal])
            .all(|p| {
                let mut grounded = true;
                p.visit_value_ids(|id| grounded &= is_determined(&determined, id)) && grounded
            })
        {
            return false;
        }
        let bounds = self.integer_seeds();
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            (known_predicate_with_literals(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &bounds, &[], falsifies)
                .is_some()
        }) {
            return true;
        }
        // Subtraction, division, and signed products can violate a bound at a
        // mixed corner (e.g. `lhs_max - rhs_min`) even when all-min and all-max
        // satisfy it.
        if bounds.len() >= 2 && bounds.len() <= 5 {
            let total = 1usize << bounds.len();
            for mask in 1..(total - 1) {
                if self
                    .observe_scalar_assignment_masked(
                        false,
                        &bounds,
                        |index| mask & (1usize << index) != 0,
                        &[],
                        falsifies,
                    )
                    .is_some()
                {
                    return true;
                }
            }
        } else if bounds.len() > 5 {
            for flip in 0..bounds.len() {
                for base_upper in [false, true] {
                    if self
                        .observe_scalar_assignment_masked(
                            base_upper,
                            &bounds,
                            |index| base_upper ^ (index == flip),
                            &[],
                            falsifies,
                        )
                        .is_some()
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Collect concrete `(arguments -> result)` executions proved reachable at
    /// one normal exit of a scalar-parameter helper machine. Every value the
    /// exit's assumptions and axioms observe must follow from the helper's
    /// scalar inputs so no internal call or storage read is guessed.
    pub(crate) fn collect_exit_witnesses(
        &self,
        parameters: &[ValueId],
        result: ValueId,
        unreached: &[ValueId],
    ) -> Vec<ResultWitness> {
        let mut determined = self.definitions.like(false);
        let is_determined = |rows: &ValueRows<bool>, id| {
            !unreached.contains(&id)
                && (rows.get(id) == Some(&true) || self.values.is_scalar_input(id))
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &index in self.counterexample_equations() {
                let fact = &self.facts[index];
                let Some((left, right)) = fact.proposition().as_equal() else {
                    continue;
                };
                for (subject, term) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = subject else {
                        continue;
                    };
                    if unreached.contains(id) || determined.get(*id) == Some(&true) {
                        continue;
                    }
                    if term.visit_value_ids(|input| is_determined(&determined, input))
                        && let Some(slot) = determined.get_mut(*id)
                    {
                        *slot = true;
                        changed = true;
                    }
                }
            }
        }
        if !is_determined(&determined, result)
            || !parameters.iter().all(|&p| is_determined(&determined, p))
            || !self.assumptions.iter().chain(self.axioms).all(|p| {
                let mut grounded = true;
                p.visit_value_ids(|id| grounded &= is_determined(&determined, id)) && grounded
            })
        {
            return Vec::new();
        }
        let seeds = self.integer_seeds();
        let mut witnesses = Vec::new();
        let observe = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            let arguments = parameters
                .iter()
                .map(|&p| assigned(p))
                .collect::<Option<Vec<_>>>()?;
            let returned = assigned(result)?;
            Some(ResultWitness {
                arguments,
                result: returned,
            })
        };
        for upper in [false, true] {
            if let Some(witness) = self.observe_scalar_assignment(upper, &seeds, &[], observe)
                && !witnesses.contains(&witness)
            {
                witnesses.push(witness);
            }
        }
        if witnesses.is_empty() {
            for upper in [false, true] {
                if let Some(witness) = self.observe_scalar_assignment(upper, &[], &[], observe)
                    && !witnesses.contains(&witness)
                {
                    witnesses.push(witness);
                }
            }
        }
        witnesses
    }

    /// Extend `has_input_counterexample` to direct calls of scalar-parameter
    /// private helpers whose concrete `(arguments -> result)` executions were
    /// witnessed during local result summarization. Pinning a call's actuals
    /// and return value to a witnessed execution and replaying every premise
    /// and axiom of the caller is sound: any surviving assignment executes
    /// the caller to this obligation and violates `goal`.
    pub(crate) fn has_input_counterexample_with_calls(
        &self,
        goal: &Proposition,
        unreached: &[ValueId],
        call_witnesses: &[CallResultWitness],
    ) -> bool {
        if self.has_input_counterexample(goal, unreached) {
            return true;
        }
        if call_witnesses.is_empty() {
            return false;
        }
        let mut mentioned = Vec::new();
        for p in self.assumptions.iter().chain(self.axioms).chain([goal]) {
            p.visit_value_ids(|id| {
                if !mentioned.contains(&id) {
                    mentioned.push(id);
                }
            });
        }
        let bounds = self.integer_seeds();
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            (known_predicate_with_literals(goal, assigned) == Some(false)).then_some(())
        };
        for call in call_witnesses {
            if !mentioned.contains(&call.result) {
                continue;
            }
            let mut determined = self.definitions.like(false);
            if let Some(slot) = determined.get_mut(call.result) {
                *slot = true;
            }
            let is_determined = |rows: &ValueRows<bool>, id| {
                (id == call.result || !unreached.contains(&id))
                    && (rows.get(id) == Some(&true)
                        || self.values.is_scalar_input(id)
                        || self.values.is_entry_storage_content(id))
            };
            let mut changed = true;
            while changed {
                changed = false;
                for &index in self.counterexample_equations() {
                    let fact = &self.facts[index];
                    let Some((left, right)) = fact.proposition().as_equal() else {
                        continue;
                    };
                    for (subject, term) in [(left, right), (right, left)] {
                        let ScalarTerm::Value { id, .. } = subject else {
                            continue;
                        };
                        if (*id != call.result && unreached.contains(id))
                            || determined.get(*id) == Some(&true)
                        {
                            continue;
                        }
                        if term.visit_value_ids(|input| is_determined(&determined, input))
                            && let Some(slot) = determined.get_mut(*id)
                        {
                            *slot = true;
                            changed = true;
                        }
                    }
                }
            }
            if !self
                .assumptions
                .iter()
                .chain(self.axioms)
                .chain([goal])
                .all(|p| {
                    let mut grounded = true;
                    p.visit_value_ids(|id| grounded &= is_determined(&determined, id)) && grounded
                })
            {
                continue;
            }
            for witness in &call.witnesses {
                if call.actuals.len() != witness.arguments.len() {
                    continue;
                }
                let mut forced = Vec::with_capacity(call.actuals.len() + 1);
                forced.push((call.result, witness.result.clone()));
                let mut consistent = true;
                for (&actual, value) in call.actuals.iter().zip(&witness.arguments) {
                    if let Some((_, existing)) = forced.iter().find(|(id, _)| *id == actual) {
                        if existing != value {
                            consistent = false;
                            break;
                        }
                    } else {
                        forced.push((actual, value.clone()));
                    }
                }
                if !consistent {
                    continue;
                }
                if [false, true].into_iter().any(|upper| {
                    self.observe_scalar_assignment(upper, &bounds, &forced, falsifies)
                        .is_some()
                }) {
                    return true;
                }
            }
        }
        false
    }

    /// A feasible value disproves every proposed bound that excludes it.
    /// Replay the original premises for each assignment before exposing the value.
    pub(super) fn validated_endpoint_values(
        &self,
        id: ValueId,
        subject: &ScalarTerm,
        integer: IntegerType,
        minimum: IntegerValue,
        maximum: IntegerValue,
        candidates: &[IntegerValue],
    ) -> [Option<IntegerValue>; 2] {
        let range = self.projected_endpoints(
            subject,
            Interval::new(integer, minimum.into(), maximum.into()),
        );
        let seeds = self.integer_seeds();
        let observe = |assigned: &dyn Fn(ValueId) -> Option<ScalarTerm>| {
            assigned(id)?.integer_value().map(|(_, n)| n)
        };
        // A low value for the subject can require high values for its peers.
        let mut models = [false, true].map(|upper| {
            let endpoint = range.endpoint(upper).compact()?;
            let ordinary = self.observe_scalar_assignment(upper, &seeds, &[], observe);
            if ordinary == Some(endpoint) {
                return ordinary;
            }
            let forced = [(id, ScalarTerm::integer(integer, endpoint).ok()?)];
            let crossed = self.observe_scalar_assignment(!upper, &seeds, &forced, observe);
            let farther = if upper {
                Ordering::Greater
            } else {
                Ordering::Less
            };
            match (ordinary, crossed) {
                (Some(first), Some(second)) if integer.compare(second, first) == Some(farther) => {
                    Some(second)
                }
                _ => ordinary.or(crossed),
            }
        });

        if let Some(&first) = candidates.first()
            && models[0].is_none_or(|v| integer.compare(first, v) == Some(Ordering::Less))
        {
            for &candidate in candidates {
                if models[0].is_some_and(|v| integer.compare(candidate, v) != Some(Ordering::Less))
                {
                    break;
                }
                let Ok(literal) = ScalarTerm::integer(integer, candidate) else {
                    continue;
                };
                let forced = [(id, literal)];
                let hit = self
                    .observe_scalar_assignment(false, &seeds, &forced, observe)
                    .or_else(|| self.observe_scalar_assignment(true, &seeds, &forced, observe));
                if let Some(found) = hit {
                    if models[0].is_none_or(|v| integer.compare(found, v) == Some(Ordering::Less)) {
                        models[0] = Some(found);
                    }
                    if models[1]
                        .is_none_or(|v| integer.compare(found, v) == Some(Ordering::Greater))
                    {
                        models[1] = Some(found);
                    }
                    break;
                }
            }
        }
        if let Some(&last) = candidates.last()
            && models[1].is_none_or(|v| integer.compare(last, v) == Some(Ordering::Greater))
        {
            for &candidate in candidates.iter().rev() {
                if models[1]
                    .is_some_and(|v| integer.compare(candidate, v) != Some(Ordering::Greater))
                {
                    break;
                }
                let Ok(literal) = ScalarTerm::integer(integer, candidate) else {
                    continue;
                };
                let forced = [(id, literal)];
                let hit = self
                    .observe_scalar_assignment(true, &seeds, &forced, observe)
                    .or_else(|| self.observe_scalar_assignment(false, &seeds, &forced, observe));
                if let Some(found) = hit {
                    if models[1]
                        .is_none_or(|v| integer.compare(found, v) == Some(Ordering::Greater))
                    {
                        models[1] = Some(found);
                    }
                    if models[0].is_none_or(|v| integer.compare(found, v) == Some(Ordering::Less)) {
                        models[0] = Some(found);
                    }
                    break;
                }
            }
        }
        models
    }

    fn observe_scalar_assignment<T>(
        &self,
        upper: bool,
        seeds: &[Seed],
        forced: &[(ValueId, ScalarTerm)],
        observe: impl FnOnce(&dyn Fn(ValueId) -> Option<ScalarTerm>) -> Option<T>,
    ) -> Option<T> {
        self.observe_scalar_assignment_masked(upper, seeds, |_| upper, forced, observe)
    }

    fn observe_scalar_assignment_masked<T>(
        &self,
        upper: bool,
        seeds: &[Seed],
        seed_upper: impl Fn(usize) -> bool,
        forced: &[(ValueId, ScalarTerm)],
        observe: impl FnOnce(&dyn Fn(ValueId) -> Option<ScalarTerm>) -> Option<T>,
    ) -> Option<T> {
        // Extremal free scalars often survive a chain of exclusions. A
        // checked SSA definition, including a known literal or a join/storage
        // alias defined by a prepared equation, takes priority and must not
        // fall back to an arbitrary extremal value before its equation runs.
        let mut is_defined = self.definitions.like(false);
        for position in 0..self.values.count() {
            if let Some(id) = self.values.identity(position)
                && self.definitions.get(id).is_some_and(Option::is_some)
                && let Some(slot) = is_defined.get_mut(id)
            {
                *slot = true;
            }
        }
        for &index in self.counterexample_equations() {
            if let Some((left, right)) = self.facts[index].proposition().as_equal() {
                for subject in [left, right] {
                    // What a borrowed record holds at invocation entry is
                    // an input: the load that reads it is defined from it,
                    // not the other way round.
                    if let ScalarTerm::Value { id, .. } = subject
                        && (self.values.is_storage_content(*id)
                            || self.values.is_block_parameter(*id))
                        && !self.values.is_entry_storage_content(*id)
                        && let Some(slot) = is_defined.get_mut(*id)
                    {
                        *slot = true;
                    }
                }
            }
        }
        let extremal = |id: ValueId| {
            if is_defined.get(id) == Some(&true) {
                return None;
            }
            let ty = self.values.scalar_type(id)?;
            match ty {
                ScalarType::Boolean => Some(ScalarTerm::Boolean(upper)),
                ScalarType::Integer(integer) if integer.bits().is_some() => {
                    // The failed proof may already have tightened an input through
                    // another input, such as x <= limit. Try that endpoint and
                    // validate the whole assignment against the original premises.
                    let direction = if upper {
                        Direction::Upper
                    } else {
                        Direction::Lower
                    };
                    if let Some(Slot::Done(Some(bound))) =
                        self.bounds.get(id).map(|slots| &slots[direction.index()])
                    {
                        return bound.literal.scalar(integer);
                    }
                    Interval::carrier_endpoint(integer, upper)?.scalar(integer)
                }
                _ => None,
            }
        };
        let mut values = self.definitions.like(None);
        let assigned = |values: &ValueRows<Option<ScalarTerm>>, id: ValueId| {
            values.get(id)?.clone().or_else(|| extremal(id))
        };
        // A taken comparison can establish an input's exact value even
        // when that input has no defining SSA operation. Use the prepared
        // equality to propose that value, then replay the original path.
        for fact in &self.facts {
            let Some((left, right)) = fact.proposition().as_equal() else {
                continue;
            };
            for (subject, literal) in [(left, right), (right, left)] {
                let ScalarTerm::Value { id, .. } = subject else {
                    continue;
                };
                if matches!(
                    literal,
                    semantic_vocabulary::scalar_integer_literal!() | ScalarTerm::Boolean(_)
                ) && subject.scalar_type() == literal.scalar_type()
                    && let Some(slot) = values.get_mut(*id)
                {
                    *slot = Some(literal.clone());
                }
            }
        }
        for (index, seed) in seeds.iter().enumerate() {
            if let Some(endpoint) = &seed.endpoints[usize::from(seed_upper(index))]
                && let Some(slot) = values.get_mut(seed.value)
                && slot.is_none()
            {
                *slot = Some(endpoint.clone());
            }
        }
        for (subject, endpoint) in forced {
            if let Some(slot) = values.get_mut(*subject) {
                *slot = Some(endpoint.clone());
            }
        }
        // Exactly one of a sum's case names holds at each boundary
        // (`case_name_premises`). No extremal assignment satisfies that, so
        // without a choice every machine with a sum in scope paid the whole
        // bounded case split. Choose one case: the one a taken fact already
        // names, else the first case on the lower pass and the last on the
        // upper. The other names are false, unless a fact already set them.
        for fact in &self.facts {
            let Proposition::Disjunction(parts) = fact.proposition() else {
                continue;
            };
            let Some(names) = distinct_positive_boolean_choice(parts) else {
                continue;
            };
            // A defined name is computed from its definition below.
            if names
                .iter()
                .any(|id| self.definitions.get(*id).is_some_and(Option::is_some))
            {
                continue;
            }
            let set = |id: &ValueId| values.get(*id).and_then(Option::as_ref);
            let chosen = names
                .iter()
                .position(|id| set(id) == Some(&ScalarTerm::Boolean(true)))
                .or_else(|| {
                    let open = |id: &ValueId| set(id) != Some(&ScalarTerm::Boolean(false));
                    if upper {
                        names.iter().rposition(open)
                    } else {
                        names.iter().position(open)
                    }
                });
            let Some(chosen) = chosen else {
                continue;
            };
            for (position, id) in names.iter().enumerate() {
                if let Some(slot) = values.get_mut(*id)
                    && slot.is_none()
                {
                    *slot = Some(ScalarTerm::Boolean(position == chosen));
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &index in self.counterexample_equations() {
                let Some((left, right)) = self.facts[index].proposition().as_equal() else {
                    continue;
                };
                for (subject, term) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = subject else {
                        continue;
                    };
                    let already = values.get(*id).and_then(Option::as_ref);
                    if already.is_some() {
                        continue;
                    }
                    let calculated = known_scalar_literal_with(term, |id| assigned(&values, id));
                    if let Some(calculated) = calculated
                        && let Some(slot) = values.get_mut(*id)
                    {
                        *slot = Some(calculated);
                        changed = true;
                    }
                }
            }
        }
        // Expose the observation only if this one assignment satisfies every
        // original premise and axiom. An unknown result leaves the proof search open.
        let holds = |p: &Proposition| known_predicate_with_literals(p, |id| assigned(&values, id));
        let observation = observe(&|id| assigned(&values, id))?;
        self.assumptions
            .iter()
            .chain(self.axioms)
            .all(|p| holds(p) == Some(true))
            .then_some(observation)
    }
}
