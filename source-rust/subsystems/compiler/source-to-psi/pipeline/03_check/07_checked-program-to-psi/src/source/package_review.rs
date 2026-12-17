//! Identify numeric declarations a checked package exposes through its entry
//! or its selected provider bodies. Without an exact indirect-call closure,
//! review must cover every declared numeric operation in that package.

use semantic_vocabulary::{BoundaryMachineId, MachineId, TargetMachineCallable};
use std::sync::Mutex;

type NumericRequirements = Result<Vec<BoundaryMachineId>, &'static str>;

const REVIEW_INVENTORY_INLINE_LIMIT: usize = 16;

fn review_roots_hash(roots: &[MachineId]) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, roots)
}

#[derive(Debug, Default)]
struct ReviewInventoryTable {
    hashes: Vec<u64>,
    entries: Vec<(Vec<MachineId>, NumericRequirements)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl ReviewInventoryTable {
    fn find_entry(&self, roots: &[MachineId], roots_hash: u64) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .hashes
                .iter()
                .enumerate()
                .position(|(entry_index, &entry_hash)| {
                    entry_hash == roots_hash && self.entries[entry_index].0.as_slice() == roots
                });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (roots_hash as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.hashes[entry_index] == roots_hash
                && self.entries[entry_index].0.as_slice() == roots
            {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_hash) in self.hashes.iter().enumerate() {
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn get(&self, roots: &[MachineId]) -> Option<&NumericRequirements> {
        let roots_hash = review_roots_hash(roots);
        let entry_index = self.find_entry(roots, roots_hash)?;
        Some(&self.entries[entry_index].1)
    }

    fn insert(&mut self, roots: Vec<MachineId>, requirements: NumericRequirements) {
        let roots_hash = review_roots_hash(&roots);
        if let Some(entry_index) = self.find_entry(&roots, roots_hash) {
            self.entries[entry_index].1 = requirements;
            return;
        }
        let entry_index = self.entries.len();
        self.hashes.push(roots_hash);
        self.entries.push((roots, requirements));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (roots_hash as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > REVIEW_INVENTORY_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

/// One immutable answer per entry and selected provider-body set of this
/// judgment. Deployments selecting the same bodies share the same source fact.
#[derive(Debug, Default)]
pub(crate) struct NumericReviewInventory {
    by_roots: Mutex<ReviewInventoryTable>,
}

fn canonicalize_review_roots(
    entry: Option<MachineId>,
    provider_bodies: impl IntoIterator<Item = MachineId>,
) -> Vec<MachineId> {
    let mut roots: Vec<_> = entry.into_iter().chain(provider_bodies).collect();
    if roots.len() > 1 && !roots.windows(2).all(|pair| pair[0] < pair[1]) {
        roots.sort_unstable();
        roots.dedup();
    }
    roots
}

#[cfg(feature = "legacy-typed-trees")]
impl crate::AcceptedTerminalSource {
    fn package_review_roots(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Vec<MachineId> {
        canonicalize_review_roots(self.entry(), provider_bodies)
    }

    pub(crate) fn publish_package_review_numeric_requirements(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Result<Vec<BoundaryMachineId>, &'static str> {
        let roots = self.package_review_roots(provider_bodies);
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let mut published = self
            .package_review_numeric
            .by_roots
            .lock()
            .map_err(|_| "the package's checked numeric review inventory")?;
        if let Some(existing) = published.get(&roots) {
            return existing.clone();
        }
        let requirements = self.compute_numeric_requirements(&roots);
        published.insert(roots, requirements.clone());
        requirements
    }

    /// Return the source fact issued during provider publication. Package
    /// inspection can verify the target rows without running closure analysis.
    pub fn retained_package_review_numeric_requirements(
        &self,
        provider_bodies: impl IntoIterator<Item = MachineId>,
    ) -> Result<Vec<BoundaryMachineId>, &'static str> {
        let roots = self.package_review_roots(provider_bodies);
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let published = self
            .package_review_numeric
            .by_roots
            .lock()
            .map_err(|_| "the package's checked numeric review inventory")?;
        published
            .get(&roots)
            .ok_or("the package's checked numeric review inventory")?
            .clone()
    }

    fn compute_numeric_requirements(&self, roots: &[MachineId]) -> NumericRequirements {
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let mut numeric_boundaries = arena::IdSet::new();
        let mut numeric = Vec::new();
        for boundary in &self.module().interfaces.boundary_machines {
            if boundary.declaration.as_ref().is_some_and(|declaration| {
                declaration.execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
            }) {
                numeric_boundaries.insert(boundary.id);
                numeric.push(boundary.id);
            }
        }
        if numeric.is_empty() {
            return Ok(Vec::new());
        }
        let elaboration = &self.closure().elaboration();
        let Some(machines) = elaboration.call_closure(roots.iter().copied()) else {
            if numeric.len() > 1 && !numeric.is_sorted() {
                numeric.sort_unstable();
            }
            return Ok(numeric);
        };
        let mut demanded_set = arena::IdSet::new();
        let mut demanded = Vec::new();
        let total_numeric_count = numeric.len();
        'machine_walk: for machine in machines {
            let tables = elaboration
                .tables
                .machines
                .get(machine)
                .ok_or("the reached machine's checked call inventory")?;
            for call in tables.invocations.values() {
                if let terminal_check_tables::edges::Callee::Declared(
                    TargetMachineCallable::Boundary(boundary),
                ) = call.callee
                    && numeric_boundaries.contains(boundary)
                    && demanded_set.insert(boundary)
                {
                    demanded.push(boundary);
                    if demanded.len() == total_numeric_count {
                        break 'machine_walk;
                    }
                }
            }
        }
        if demanded.len() > 1 && !demanded.is_sorted() {
            demanded.sort_unstable();
        }
        Ok(demanded)
    }
}

#[cfg(test)]
mod tests {
    use super::canonicalize_review_roots;
    use semantic_vocabulary::MachineId;

    fn machine(raw: u64) -> MachineId {
        MachineId::new(raw).expect("machine id")
    }

    #[test]
    fn canonicalize_review_roots_preserves_strictly_sorted_and_dedups_unsorted() {
        assert!(canonicalize_review_roots(None, []).is_empty());
        assert_eq!(
            canonicalize_review_roots(Some(machine(1)), [machine(2), machine(5)]),
            vec![machine(1), machine(2), machine(5)]
        );
        assert_eq!(
            canonicalize_review_roots(
                Some(machine(4)),
                [machine(2), machine(4), machine(2), machine(1)]
            ),
            vec![machine(1), machine(2), machine(4)]
        );
    }

    #[test]
    fn review_inventory_table_rehashes_and_matches_root_slices() {
        let mut table = super::ReviewInventoryTable::default();
        for step in 1u64..=30 {
            let roots = vec![machine(step), machine(step + 100)];
            let boundary = super::BoundaryMachineId::new(step * 3).expect("boundary id");
            table.insert(roots, Ok(vec![boundary]));
        }
        assert!(table.slots.is_some());
        for step in 1u64..=30 {
            let roots = [machine(step), machine(step + 100)];
            let boundary = super::BoundaryMachineId::new(step * 3).expect("boundary id");
            assert_eq!(table.get(&roots), Some(&Ok(vec![boundary])));
        }
        assert_eq!(table.get(&[machine(999)]), None);
    }
}
