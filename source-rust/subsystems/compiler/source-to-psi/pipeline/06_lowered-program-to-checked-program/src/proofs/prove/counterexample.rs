//! A concrete counterexample can stop an unsuccessful proof search. It
//! supplies no evidence for a contract or for an unreachable-arm warning.

mod ranges;

use super::*;
use ranges::{Interval, Seed};
use terminal_semantics::inhabitation::{known_predicate_with, known_scalar_value_with};

fn goal_violating_endpoint(goal: &Proposition) -> Option<(ValueId, ScalarType, IntegerValue)> {
    let fits = |integer: IntegerType, value: IntegerValue| {
        let (min, max) = (integer.minimum_value()?, integer.maximum_value()?);
        (integer.compare(value, min) != Some(Ordering::Less)
            && integer.compare(value, max) != Some(Ordering::Greater))
        .then_some(value)
    };
    match goal {
        Proposition::LessOrEqual(
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            },
            ScalarTerm::Integer { value, .. },
        ) => Some((
            *id,
            ScalarType::Integer(*integer),
            fits(*integer, step(*value, true)?)?,
        )),
        Proposition::LessOrEqual(
            ScalarTerm::Integer { value, .. },
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            },
        ) => Some((
            *id,
            ScalarType::Integer(*integer),
            fits(*integer, step(*value, false)?)?,
        )),
        Proposition::LessThan(
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            },
            ScalarTerm::Integer { value, .. },
        )
        | Proposition::LessThan(
            ScalarTerm::Integer { value, .. },
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            },
        ) => Some((*id, ScalarType::Integer(*integer), fits(*integer, *value)?)),
        _ => None,
    }
}

impl Prover<'_> {
    pub(super) fn has_scalar_counterexample(&self, goal: &Proposition) -> bool {
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>| {
            (known_predicate_with(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &[], None, falsifies)
                .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        if !seeds.is_empty()
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(upper, &seeds, None, falsifies)
                    .is_some()
            })
        {
            return true;
        }
        if let Some(endpoint) = goal_violating_endpoint(goal)
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(upper, &seeds, Some(endpoint), falsifies)
                    .is_some()
            })
        {
            return true;
        }
        false
    }

    pub(super) fn has_any_scalar_counterexample(&self, goals: &[&Proposition]) -> bool {
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>| {
            goals
                .iter()
                .any(|goal| known_predicate_with(goal, assigned) == Some(false))
                .then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &[], None, falsifies)
                .is_some()
        }) {
            return true;
        }
        let seeds = self.integer_seeds();
        !seeds.is_empty()
            && [false, true].into_iter().any(|upper| {
                self.observe_scalar_assignment(upper, &seeds, None, falsifies)
                    .is_some()
            })
    }

    /// An input assignment can refute an obligation when every value it observes
    /// follows from machine parameters and exact operation equations. A missing
    /// call result, storage read or arrival cannot be supplied by guessing it.
    pub(crate) fn has_input_counterexample(
        &self,
        goal: &Proposition,
        unreached: &[ValueId],
    ) -> bool {
        let mut determined = self.definitions.like(false);
        let is_determined = |rows: &ValueRows<bool>, id| {
            !unreached.contains(&id)
                && (rows.get(id) == Some(&true) || self.values.is_scalar_input(id))
        };
        // Copies into local storage and predicate-free join/policy aliases can
        // occur on either side of the operation that uses them. Iterate to a
        // fixed point over prepared equations so alias chains resolve in any order.
        let mut changed = true;
        while changed {
            changed = false;
            for &index in &self.equations {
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
                    let allowed = fact.axiom.is_some()
                        || self.values.is_storage_content(*id)
                        || self.values.is_block_parameter(*id);
                    if allowed
                        && term.visit_value_ids(|input| is_determined(&determined, input))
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
        let falsifies = |assigned: &dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>| {
            (known_predicate_with(goal, assigned) == Some(false)).then_some(())
        };
        if [false, true].into_iter().any(|upper| {
            self.observe_scalar_assignment(upper, &bounds, None, falsifies)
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
                    .observe_scalar_assignment_masked(false, &bounds, Some(mask), None, falsifies)
                    .is_some()
                {
                    return true;
                }
            }
        } else if bounds.len() > 5 {
            for flip in 0..bounds.len() {
                for base_upper in [false, true] {
                    let mask = if base_upper {
                        usize::MAX ^ (1usize << flip)
                    } else {
                        1usize << flip
                    };
                    if self
                        .observe_scalar_assignment_masked(
                            base_upper,
                            &bounds,
                            Some(mask),
                            None,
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
        let range = self.projected_endpoints(subject, Interval::new(integer, minimum, maximum));
        let seeds = self.integer_seeds();
        let observe = |assigned: &dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>| {
            assigned(id).map(|(_, n)| n)
        };
        // A low value for the subject can require high values for its peers.
        let mut models = [false, true].map(|upper| {
            let endpoint = range.endpoint(upper);
            let ordinary = self.observe_scalar_assignment(upper, &seeds, None, observe);
            if ordinary == Some(endpoint) {
                return ordinary;
            }
            let crossed = self.observe_scalar_assignment(
                !upper,
                &seeds,
                Some((id, ScalarType::Integer(integer), endpoint)),
                observe,
            );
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
        let ty = ScalarType::Integer(integer);
        if let Some(&first) = candidates.first()
            && models[0].is_none_or(|v| integer.compare(first, v) == Some(Ordering::Less))
        {
            for &candidate in candidates {
                if models[0].is_some_and(|v| integer.compare(candidate, v) != Some(Ordering::Less))
                {
                    break;
                }
                let hit = self
                    .observe_scalar_assignment(false, &seeds, Some((id, ty, candidate)), observe)
                    .or_else(|| {
                        self.observe_scalar_assignment(
                            true,
                            &seeds,
                            Some((id, ty, candidate)),
                            observe,
                        )
                    });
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
                let hit = self
                    .observe_scalar_assignment(true, &seeds, Some((id, ty, candidate)), observe)
                    .or_else(|| {
                        self.observe_scalar_assignment(
                            false,
                            &seeds,
                            Some((id, ty, candidate)),
                            observe,
                        )
                    });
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
        subject_endpoint: Option<(ValueId, ScalarType, IntegerValue)>,
        observe: impl FnOnce(&dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>) -> Option<T>,
    ) -> Option<T> {
        self.observe_scalar_assignment_masked(upper, seeds, None, subject_endpoint, observe)
    }

    fn observe_scalar_assignment_masked<T>(
        &self,
        upper: bool,
        seeds: &[Seed],
        seed_upper_mask: Option<usize>,
        subject_endpoint: Option<(ValueId, ScalarType, IntegerValue)>,
        observe: impl FnOnce(&dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>) -> Option<T>,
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
        for &index in &self.equations {
            if let Some((left, right)) = self.facts[index].proposition().as_equal() {
                for subject in [left, right] {
                    if let ScalarTerm::Value { id, .. } = subject
                        && (self.values.is_storage_content(*id)
                            || self.values.is_block_parameter(*id))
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
            let value = match ty {
                ScalarType::Boolean => IntegerValue::Unsigned(u128::from(upper)),
                ScalarType::Integer(integer) if integer.bits().is_some() => {
                    if upper {
                        integer.maximum_value()?
                    } else {
                        integer.minimum_value()?
                    }
                }
                _ => return None,
            };
            Some((ty, value))
        };
        // A row holds `Some` once an equality below assigns its value. A
        // value nothing assigned reads as its extreme, so the table needs
        // no row per value of the namespace.
        let mut values = self.definitions.like(None);
        let assigned = |values: &ValueRows<Option<Option<(ScalarType, IntegerValue)>>>,
                        id: ValueId| {
            match values.get(id)? {
                Some(assigned) => *assigned,
                None => extremal(id),
            }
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
                let proposed = match literal {
                    ScalarTerm::Integer { scalar_type, value } => {
                        (ScalarType::Integer(*scalar_type), *value)
                    }
                    ScalarTerm::Boolean(holds) => (
                        ScalarType::Boolean,
                        IntegerValue::Unsigned(u128::from(*holds)),
                    ),
                    _ => continue,
                };
                if let Some(slot) = values.get_mut(*id) {
                    *slot = Some(Some(proposed));
                }
            }
        }
        for (seed_index, seed) in seeds.iter().enumerate() {
            let pick_upper =
                seed_upper_mask.map_or(upper, |mask| (mask & (1usize << seed_index)) != 0);
            if let Some(endpoint) = seed.endpoints[usize::from(pick_upper)]
                && let Some(slot) = values.get_mut(seed.value)
                && slot.is_none()
            {
                *slot = Some(Some((ScalarType::Integer(seed.integer), endpoint)));
            }
        }
        if let Some((subject, ty, endpoint)) = subject_endpoint
            && let Some(slot) = values.get_mut(subject)
        {
            *slot = Some(Some((ty, endpoint)));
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
            let set = |id: &ValueId| values.get(*id).copied().flatten().flatten();
            let truth = |holds: bool| {
                (
                    ScalarType::Boolean,
                    IntegerValue::Unsigned(u128::from(holds)),
                )
            };
            let chosen = names
                .iter()
                .position(|id| set(id) == Some(truth(true)))
                .or_else(|| {
                    let open = |id: &ValueId| set(id) != Some(truth(false));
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
                    *slot = Some(Some(truth(position == chosen)));
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &index in &self.equations {
                let Some((left, right)) = self.facts[index].proposition().as_equal() else {
                    continue;
                };
                for (subject, term) in [(left, right), (right, left)] {
                    let ScalarTerm::Value { id, .. } = subject else {
                        continue;
                    };
                    let already = values.get(*id).copied().flatten().flatten();
                    if already.is_some() {
                        continue;
                    }
                    let calculated = known_scalar_value_with(term, |id| assigned(&values, id));
                    if let Some(calculated) = calculated
                        && let Some(slot) = values.get_mut(*id)
                    {
                        *slot = Some(Some(calculated));
                        changed = true;
                    }
                }
            }
        }
        // Expose the observation only if this one assignment satisfies every
        // original premise and axiom. An unknown result leaves the proof search open.
        let holds = |p: &Proposition| known_predicate_with(p, |id| assigned(&values, id));
        let observation = observe(&|id| assigned(&values, id))?;
        self.assumptions
            .iter()
            .chain(self.axioms)
            .all(|p| holds(p) == Some(true))
            .then_some(observation)
    }
}
