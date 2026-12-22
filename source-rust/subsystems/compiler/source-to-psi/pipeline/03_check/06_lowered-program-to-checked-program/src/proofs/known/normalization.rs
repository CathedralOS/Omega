// Caches parent-branch normalized premises (`NormalizedPremises`) so child
// case splits reuse identically-derived facts and share their `ProofCell` slots.

use super::{Fact, Proposition, ValueFamily};
use std::ops::Range;
use std::sync::Arc;

struct ResultRow {
    equations: Range<usize>, // Slice into `NormalizedPremises::equation_facts` for the equations that derived `result`.
    result: usize, // Parent fact index of the normalized outcome (equals the input index when unchanged).
}

#[derive(Default)]
pub(crate) struct NormalizedPremises {
    assumption_count: usize,
    rows: Vec<Option<ResultRow>>,
    equation_facts: Vec<usize>,
}

pub(super) enum Inherited<'parent> {
    Unchanged,
    Derived {
        proposition: Arc<Proposition>,
        shared_parent: Option<(&'parent [Fact<'parent>], usize)>,
    },
}

pub(crate) struct BranchPreparation<'parent> {
    parent: Option<(
        &'parent [Fact<'parent>],
        &'parent NormalizedPremises,
        &'parent ValueFamily,
    )>,
    pub(crate) prepared: NormalizedPremises,
}

impl<'parent> BranchPreparation<'parent> {
    pub(crate) fn new(
        parent: Option<(
            &'parent [Fact<'parent>],
            &'parent NormalizedPremises,
            &'parent ValueFamily,
        )>,
    ) -> Self {
        Self {
            parent,
            prepared: NormalizedPremises::default(),
        }
    }

    pub(super) fn parent_family(&self) -> Option<&'parent ValueFamily> {
        self.parent.map(|(_, _, family)| family)
    }

    pub(super) fn parent_fact_count(&self) -> usize {
        self.parent.map_or(0, |(facts, _, _)| facts.len())
    }

    pub(super) fn begin(&mut self, assumptions: usize, declared: usize) {
        self.prepared.assumption_count = assumptions;
        self.prepared.rows.resize_with(declared, || None);
    }

    fn parent_declaration(&self, index: usize, parent: &NormalizedPremises) -> Option<usize> {
        if index >= self.prepared.rows.len() {
            return None;
        }
        // The child appends exactly one assumption. Its conjuncts precede the
        // same axioms. Derived facts have no shared declaration position.
        if index < self.prepared.assumption_count {
            return (index < parent.assumption_count).then_some(index);
        }
        let old = parent.assumption_count + (index - self.prepared.assumption_count);
        (old < parent.rows.len()).then_some(old)
    }

    pub(super) fn inherit_declared_proofs(&self, facts: &mut [Fact<'_>]) {
        let Some((parent, prepared, _)) = self.parent else {
            return;
        };
        for (index, fact) in facts.iter_mut().enumerate() {
            if let Some(old) = self.parent_declaration(index, prepared)
                && let Some(parent_fact) = parent.get(old)
                && parent_fact.proposition() == fact.proposition()
            {
                fact.share_proof_cell_with(parent_fact);
            }
        }
    }

    pub(super) fn inherited(
        &self,
        index: usize,
        facts: &[Fact],
        equations: &[usize],
        selected: &[usize],
    ) -> Option<Inherited<'parent>> {
        let (parent, prepared, _) = self.parent?;
        let old = self.parent_declaration(index, prepared)?;
        let row = prepared.rows.get(old)?.as_ref()?;
        let previous = &prepared.equation_facts[row.equations.clone()];
        if previous.len() != selected.len() {
            return None;
        }
        let mut all_shared = facts[index].shares_proof_cell_with(&parent[old]);
        for (&old_eq, &i) in previous.iter().zip(selected) {
            let current = equations[i];
            let matches_decl = self.parent_declaration(current, prepared) == Some(old_eq);
            if !matches_decl && parent[old_eq].proposition() != facts[current].proposition() {
                return None;
            }
            all_shared &= facts[current].shares_proof_cell_with(&parent[old_eq]);
        }
        if row.result == old {
            Some(Inherited::Unchanged)
        } else {
            Some(Inherited::Derived {
                proposition: parent[row.result].shared_proposition(),
                shared_parent: all_shared.then_some((parent, row.result)),
            })
        }
    }

    pub(super) fn record(
        &mut self,
        index: usize,
        result: usize,
        equations: &[usize],
        selected: &[usize],
    ) {
        let Some(slot) = self.prepared.rows.get_mut(index) else {
            return;
        };
        let inputs = &mut self.prepared.equation_facts;
        let start = inputs.len();
        inputs.extend(selected.iter().map(|&i| equations[i]));
        *slot = Some(ResultRow {
            equations: start..inputs.len(),
            result,
        });
    }
}
