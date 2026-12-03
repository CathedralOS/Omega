//! Different paths can establish the same private word or select the same
//! borrow. Keep each explanation until the conditions themselves show that
//! one covers the other, or that a branch can take either arm.

use super::Assumption;
use super::location::Home;

#[derive(Clone)]
pub(in super::super) struct Witness<T> {
    pub(super) value: T,
    pub(super) when: Vec<Assumption>,
}

impl<T: PartialEq> Witness<T> {
    pub(super) fn include(rows: &mut Vec<Self>, value: T, mut when: Vec<Assumption>) {
        let mut index = 0;
        while index < rows.len() {
            let row = &rows[index];
            if row.value != value {
                index += 1;
                continue;
            }
            if row.when.iter().all(|guard| when.contains(guard)) {
                return;
            }
            if when.iter().all(|guard| row.when.contains(guard)) {
                rows.swap_remove(index);
                continue;
            }
            if row.when.len() == when.len() {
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
    Targets(&'a [Witness<Home>], &'a [Witness<Home>]),
}

impl<'a> BranchConditions<'a> {
    pub(super) const ANY: Self = Self::Edge(&[]);

    pub(super) fn visit(self, mut visit: impl FnMut(&'a [Assumption])) {
        match self {
            Self::Edge(path) => visit(path),
            Self::Targets(first, second) => {
                for home in first.iter().chain(second) {
                    visit(&home.when);
                }
            }
        }
    }

    pub(super) fn requires(self, guard: &Assumption) -> bool {
        match self {
            Self::Edge(path) => path.contains(guard),
            Self::Targets(first, second) => first
                .iter()
                .chain(second)
                .all(|home| home.when.contains(guard)),
        }
    }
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
}
