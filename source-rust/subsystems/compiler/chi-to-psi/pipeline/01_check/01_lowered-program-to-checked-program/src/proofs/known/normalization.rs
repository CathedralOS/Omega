// Caches parent-branch normalized premises (`NormalizedPremises`) so child
// case splits reuse identically-derived facts and share their `ProofCell` slots.

use super::{Fact, Proposition, ValueFamily, ValueRows};
use semantic_vocabulary::ValueId;
use std::ops::Range;
use std::sync::Arc;

struct ResultRow {
    equations: Range<usize>, // Slice into `NormalizedPremises::equation_facts` for the equations that derived `result`.
    undefined: Range<usize>, // Slice into `NormalizedPremises::undefined_values` for values left undefined in this fact/derivation.
    result: usize, // Parent fact index of the normalized outcome (equals the input index when unchanged).
}

#[derive(Default)]
pub(crate) struct NormalizedPremises {
    assumption_count: usize,
    rows: Vec<Option<ResultRow>>,
    equation_facts: Vec<usize>,
    undefined_values: Vec<ValueId>,
    /// Parent's initial defined entries before `normalize` ran:
    /// `(Some(value_id), parent_fact_idx)` for `ScalarTerm::Value` definitions
    /// and `(None, parent_fact_idx)` for canonical `ScalarTerm::StructuralRead`
    /// equations, plus `initial_structural_read_count` and whether any
    /// `ScalarTerm::Application` equation was present in `parent`.
    initial_defined_facts: Vec<(Option<ValueId>, usize)>,
    initial_structural_read_count: usize,
    has_application_equations: bool,
}

pub(super) enum Inherited<'parent> {
    Unchanged,
    Derived {
        proposition: Arc<Proposition>,
        shared_parent: Option<(&'parent [Fact<'parent>], usize)>,
    },
}

pub(super) struct FastInherited<'parent> {
    pub(super) outcome: Inherited<'parent>,
    pub(super) undefined: &'parent [ValueId],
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

    pub(super) fn record_initial_definitions(
        &mut self,
        facts: &[Fact],
        defined: &ValueRows<Option<usize>>,
        equations: &[usize],
        has_application_equations: bool,
    ) {
        self.prepared.has_application_equations = has_application_equations;
        self.prepared.initial_defined_facts.clear();
        self.prepared.initial_structural_read_count = 0;
        for (eq_idx, &fact_idx) in equations.iter().enumerate() {
            if let Proposition::Equal(lhs, _) = facts[fact_idx].proposition() {
                if let semantic_vocabulary::ScalarTerm::Value { id, .. } = lhs
                    && defined.get(*id) == Some(&Some(eq_idx))
                {
                    self.prepared
                        .initial_defined_facts
                        .push((Some(*id), fact_idx));
                } else if matches!(lhs, semantic_vocabulary::ScalarTerm::StructuralRead { .. }) {
                    self.prepared.initial_defined_facts.push((None, fact_idx));
                    self.prepared.initial_structural_read_count += 1;
                }
            }
        }
    }

    pub(super) fn mark_application_equations(&mut self) {
        self.prepared.has_application_equations = true;
    }

    /// Build a per-equation map from parent equation fact index -> active child
    /// equation index (into `child_equations`) when neither parent nor child has
    /// application equations and both hold the exact same set of canonical
    /// `StructuralRead` equations. An entry `map[old_eq_fact] = Some(child_eq_idx)`
    /// holds only when `child_defined` (or `child_equations` for structural
    /// reads) still maps that equation's subject to an identical proposition;
    /// values overridden in the child branch stay `None` so only facts citing
    /// them fall back to full normalization.
    pub(super) fn build_fast_equation_map_into(
        &self,
        child_facts: &[Fact],
        child_equations: &[usize],
        child_defined: &ValueRows<Option<usize>>,
        child_has_application_equations: bool,
        map: &mut Vec<Option<usize>>,
    ) -> bool {
        let Some((parent_facts, parent_prepared, _)) = self.parent else {
            return false;
        };
        if parent_prepared.has_application_equations || child_has_application_equations {
            return false;
        }
        let parent_structural_read_count = parent_prepared.initial_structural_read_count;
        let mut child_structural_read_entries: Vec<(u64, usize)> =
            Vec::with_capacity(parent_structural_read_count);
        for (child_eq_idx, &child_fact_idx) in child_equations.iter().enumerate() {
            if let Proposition::Equal(
                lhs @ semantic_vocabulary::ScalarTerm::StructuralRead { .. },
                _,
            ) = child_facts[child_fact_idx].proposition()
            {
                if child_structural_read_entries.len() >= parent_structural_read_count {
                    return false;
                }
                child_structural_read_entries
                    .push((super::flattening::hash_scalar_term(lhs), child_eq_idx));
            }
        }
        if child_structural_read_entries.len() != parent_structural_read_count {
            return false;
        }
        if child_structural_read_entries.len() > 1 {
            child_structural_read_entries.sort_unstable();
        }
        map.clear();
        map.resize(parent_facts.len(), None);
        for &(value, parent_fact_idx) in &parent_prepared.initial_defined_facts {
            if let Some(value) = value {
                let Some(Some(child_eq_idx)) = child_defined.get(value).copied() else {
                    continue;
                };
                let child_fact_index = child_equations[child_eq_idx];
                let parent_prop = parent_facts[parent_fact_idx].proposition();
                let child_prop = child_facts[child_fact_index].proposition();
                if (self.parent_declaration(child_fact_index, parent_prepared)
                    == Some(parent_fact_idx)
                    || std::ptr::eq(parent_prop, child_prop)
                    || parent_prop == child_prop)
                    && parent_fact_idx < map.len()
                {
                    map[parent_fact_idx] = Some(child_eq_idx);
                }
            } else {
                let parent_prop = parent_facts[parent_fact_idx].proposition();
                let Proposition::Equal(
                    parent_lhs @ semantic_vocabulary::ScalarTerm::StructuralRead { .. },
                    _,
                ) = parent_prop
                else {
                    return false;
                };
                let hash = super::flattening::hash_scalar_term(parent_lhs);
                let start = child_structural_read_entries
                    .partition_point(|&(entry_hash, _)| entry_hash < hash);
                let mut matched_child_eq: Option<usize> = None;
                for &(entry_hash, child_eq_idx) in &child_structural_read_entries[start..] {
                    if entry_hash != hash {
                        break;
                    }
                    let child_prop = child_facts[child_equations[child_eq_idx]].proposition();
                    if std::ptr::eq(parent_prop, child_prop) || parent_prop == child_prop {
                        matched_child_eq = Some(child_eq_idx);
                        break;
                    }
                }
                let Some(child_eq_idx) = matched_child_eq else {
                    return false;
                };
                if parent_fact_idx < map.len() {
                    map[parent_fact_idx] = Some(child_eq_idx);
                }
            }
        }
        true
    }

    pub(super) fn try_fast_inherit(
        &self,
        index: usize,
        child_facts: &[Fact],
        child_equations: &[usize],
        child_defined: &ValueRows<Option<usize>>,
        parent_eq_to_child_eq: &[Option<usize>],
        mapped: &mut Vec<usize>,
    ) -> Option<FastInherited<'parent>> {
        let (parent_facts, parent_prepared, _) = self.parent?;
        let old = self.parent_declaration(index, parent_prepared)?;
        let row = parent_prepared.rows.get(old)?.as_ref()?;
        if !child_facts[index].shares_proof_cell_with(&parent_facts[old]) {
            return None;
        }
        let undefined = &parent_prepared.undefined_values[row.undefined.clone()];
        for &value_id in undefined {
            if matches!(child_defined.get(value_id), Some(Some(_))) {
                return None;
            }
        }
        let previous = &parent_prepared.equation_facts[row.equations.clone()];
        mapped.clear();
        let mut all_shared = true;
        for &old_eq_fact in previous {
            let child_eq_index = parent_eq_to_child_eq.get(old_eq_fact).copied().flatten()?;
            let child_fact_index = child_equations[child_eq_index];
            all_shared &=
                child_facts[child_fact_index].shares_proof_cell_with(&parent_facts[old_eq_fact]);
            mapped.push(child_eq_index);
        }
        let outcome = if row.result == old {
            Inherited::Unchanged
        } else {
            Inherited::Derived {
                proposition: parent_facts[row.result].shared_proposition(),
                shared_parent: all_shared.then_some((parent_facts, row.result)),
            }
        };
        Some(FastInherited { outcome, undefined })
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
                && (std::ptr::eq(parent_fact.proposition(), fact.proposition())
                    || parent_fact.proposition() == fact.proposition())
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
        for (&old_eq, &eq_index) in previous.iter().zip(selected) {
            let current = equations[eq_index];
            let matches_declaration = self.parent_declaration(current, prepared) == Some(old_eq);
            if !matches_declaration && parent[old_eq].proposition() != facts[current].proposition()
            {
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
        undefined: &[ValueId],
    ) {
        let Some(slot) = self.prepared.rows.get_mut(index) else {
            return;
        };
        let inputs = &mut self.prepared.equation_facts;
        let eq_start = inputs.len();
        inputs.extend(selected.iter().map(|&eq_index| equations[eq_index]));
        let eq_end = inputs.len();
        let undef = &mut self.prepared.undefined_values;
        let undef_start = undef.len();
        undef.extend_from_slice(undefined);
        let undef_end = undef.len();
        *slot = Some(ResultRow {
            equations: eq_start..eq_end,
            undefined: undef_start..undef_end,
            result,
        });
    }
}
