// Tracks disjunctive path-condition witnesses (`Witness`, `ActiveConditions`)
// and simplifies subsumed or complementary branch guards across joins.

use super::Assumption;
use super::location::Home;
use std::{borrow::Cow, rc::Rc};

#[derive(Clone)]
pub(in super::super) struct Witness<T> {
    pub(super) value: T,
    pub(super) when: Vec<Assumption>, // Conjunction of guards under which `value` holds; empty means unconditional.
}

impl<T: PartialEq> Witness<T> {
    pub(super) fn include(rows: &mut Vec<Self>, value: T, mut when: Vec<Assumption>) {
        if when.is_empty() {
            rows.retain(|row| row.value != value);
            rows.push(Self { value, when });
            return;
        }
        let mut index = 0;
        while index < rows.len() {
            let row = &rows[index];
            if row.value != value {
                index += 1;
                continue;
            }
            if row.when.len() <= when.len() && row.when.iter().all(|guard| when.contains(guard)) {
                return;
            }
            if when.len() <= row.when.len() && when.iter().all(|guard| row.when.contains(guard)) {
                rows.swap_remove(index);
                continue;
            }
            if row.when.len() == when.len() {
                // Resolution: `A ∧ g` and `A ∧ ¬g` collapse to `A`. Restart the
                // scan from 0 so the shorter conjunction can subsume earlier rows.
                let mut difference = when.iter().filter(|guard| !row.when.contains(guard));
                if let Some(&guard) = difference.next()
                    && difference.next().is_none()
                    && row.when.contains(&guard.selected(false))
                {
                    when.retain(|fact| *fact != guard);
                    rows.swap_remove(index);
                    index = 0;
                    continue;
                }
            }
            index += 1;
        }
        rows.push(Self { value, when });
    }
}

/// A control edge carries one conjunction. A write through a selected borrow
/// can reach one target on several paths and bypass it on all the others.
#[derive(Clone, Copy)]
pub(super) enum BranchConditions<'a> {
    Edge(&'a [Assumption]),
    Alternatives(&'a [Witness<()>]),
    Targets(&'a [Witness<Home>], &'a [Witness<Home>]),
}

impl<'a> BranchConditions<'a> {
    pub(super) const ANY: Self = Self::Edge(&[]);

    pub(super) fn visit(self, mut visit: impl FnMut(&'a [Assumption])) {
        match self {
            Self::Edge(path) => visit(path),
            Self::Alternatives(rows) => {
                for row in rows {
                    visit(&row.when);
                }
            }
            Self::Targets(first, second) => {
                for home in first.iter().chain(second) {
                    visit(&home.when);
                }
            }
        }
    }

    pub(super) fn extend(
        self,
        prior: &[Assumption],
        other: Self,
        mut visit: impl FnMut(Vec<Assumption>),
    ) {
        self.visit(|edge| {
            let mut when = prior.to_vec();
            for guard in edge {
                if !other.requires(guard) && !when.contains(guard) {
                    when.push(*guard);
                }
            }
            visit(when);
        });
    }

    pub(super) fn requires(self, guard: &Assumption) -> bool {
        match self {
            Self::Edge(path) => path.contains(guard),
            Self::Alternatives(rows) => rows.iter().all(|row| row.when.contains(guard)),
            Self::Targets(first, second) => first
                .iter()
                .chain(second)
                .all(|home| home.when.contains(guard)),
        }
    }
}

/// A boolean branch can have several explanations. Later tests constrain those
/// same paths and can exclude a word even if neither test excludes it alone.
#[derive(Clone, Default)]
pub(in super::super) struct ActiveConditions {
    // An empty table places no restriction on the incoming execution.
    alternatives: Rc<Vec<Witness<()>>>,
}

impl ActiveConditions {
    pub(super) fn unrestricted(&self) -> bool {
        self.alternatives.is_empty()
    }

    pub(in super::super) fn awaits_provider(&self) -> bool {
        !self.alternatives.is_empty()
            && self
                .alternatives
                .iter()
                .all(|row| row.when.iter().any(|guard| guard.awaits_provider()))
    }

    pub(super) fn branches(&self) -> BranchConditions<'_> {
        match self.alternatives.as_slice() {
            [] => BranchConditions::ANY,
            [single] => BranchConditions::Edge(&single.when),
            several => BranchConditions::Alternatives(several),
        }
    }

    pub(in super::super) fn common(&self) -> Cow<'_, [Assumption]> {
        let Some((first, rest)) = self.alternatives.split_first() else {
            return Cow::Borrowed(&[]);
        };
        if rest.is_empty() {
            return Cow::Borrowed(&first.when);
        }
        Cow::Owned(
            first
                .when
                .iter()
                .copied()
                .filter(|guard| rest.iter().all(|row| row.when.contains(guard)))
                .collect(),
        )
    }

    pub(super) fn permits(&self, guards: &[Assumption]) -> bool {
        self.alternatives.is_empty()
            || self
                .alternatives
                .iter()
                .any(|row| compatible(&row.when, guards))
    }

    pub(super) fn assume(&mut self, guard: Assumption) {
        if !self.branches().requires(&guard) {
            self.select(std::iter::once(std::slice::from_ref(&guard)));
        }
    }

    pub(super) fn select<'a>(&mut self, explanations: impl Iterator<Item = &'a [Assumption]>) {
        let branches = self.branches();
        let mut allowed = Vec::new();
        for guards in explanations {
            if guards.is_empty() || guards.iter().all(|guard| branches.requires(guard)) {
                return;
            }
            branches.visit(|prior| {
                if compatible(prior, guards) {
                    let mut when = Vec::with_capacity(prior.len() + guards.len());
                    when.extend_from_slice(prior);
                    when.extend(guards.iter().filter(|guard| !prior.contains(guard)));
                    Witness::include(&mut allowed, (), when);
                }
            });
        }
        // Missing evidence for an edge cannot establish that the edge is unreachable.
        if !allowed.is_empty() {
            if allowed.len() == 1 && allowed[0].when.is_empty() {
                allowed.clear();
            }
            self.alternatives = Rc::new(allowed);
        }
    }

    pub(super) fn join(&mut self, incoming: &Self) {
        if Rc::ptr_eq(&self.alternatives, &incoming.alternatives) || self.alternatives.is_empty() {
            return;
        }
        if incoming.alternatives.is_empty() {
            *self = incoming.clone();
            return;
        }
        let rows = Rc::make_mut(&mut self.alternatives);
        for row in incoming.alternatives.iter() {
            Witness::include(rows, (), row.when.clone());
        }
        if rows.iter().any(|row| row.when.is_empty()) {
            rows.clear();
        }
    }
}

pub(super) fn compatible(prior: &[Assumption], next: &[Assumption]) -> bool {
    !prior
        .iter()
        .any(|guard| next.contains(&guard.selected(false)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synchronization::progress::ScalarFact;
    use semantic_vocabulary::ScalarType;

    #[test]
    fn combining_paths_preserves_every_three_condition_truth_table() {
        let conditions = [0, 1, 2].map(|occurrence| {
            Assumption::boolean(ScalarFact::Observation {
                occurrence,
                scalar_type: ScalarType::Boolean,
                pending_provider: false,
            })
            .unwrap()
        });
        let assignments: Vec<_> = (0u8..8)
            .map(|bits| {
                conditions
                    .iter()
                    .enumerate()
                    .map(|(index, guard)| guard.selected(bits & (1 << index) != 0))
                    .collect::<Vec<_>>()
            })
            .collect();
        for table in 0u16..256 {
            for order in [[0usize, 1, 2, 3, 4, 5, 6, 7], [5, 2, 6, 1, 3, 7, 0, 4]] {
                let mut rows = Vec::new();
                for index in order {
                    if table & (1 << index) != 0 {
                        Witness::include(&mut rows, (), assignments[index].clone());
                    }
                }
                for (index, assignment) in assignments.iter().enumerate() {
                    let covered = rows
                        .iter()
                        .any(|row| row.when.iter().all(|guard| assignment.contains(guard)));
                    assert_eq!(
                        covered,
                        table & (1 << index) != 0,
                        "table {table}, input {index}"
                    );
                }
            }
        }
    }

    #[test]
    fn successive_branch_tests_keep_the_inputs_that_can_reach_both() {
        let guards = [0, 1].map(|occurrence| {
            Assumption::boolean(ScalarFact::Observation {
                occurrence,
                scalar_type: ScalarType::Boolean,
                pending_provider: false,
            })
            .unwrap()
        });
        let assignments = [0u8, 1, 2, 3].map(|bits| {
            [
                guards[0].selected(bits & 1 != 0),
                guards[1].selected(bits & 2 != 0),
            ]
        });
        let take = |active: &mut ActiveConditions, table: u16| {
            active.select(assignments.iter().enumerate().filter_map(|(index, facts)| {
                (table & (1 << index) != 0).then_some(facts.as_slice())
            }));
        };
        let accepted = |active: &ActiveConditions| {
            assignments
                .iter()
                .enumerate()
                .fold(0u16, |bits, (index, facts)| {
                    bits | (u16::from(active.permits(facts)) << index)
                })
        };
        for left in 1u16..16 {
            for right in 1u16..16 {
                let mut earlier = ActiveConditions::default();
                take(&mut earlier, left);
                let mut later = earlier.clone();
                take(&mut later, right);
                let both = left & right;
                assert_eq!(accepted(&later), if both == 0 { left } else { both });
                let mut other = ActiveConditions::default();
                take(&mut other, right);
                earlier.join(&other);
                assert_eq!(accepted(&earlier), left | right);
            }
        }
    }
}
