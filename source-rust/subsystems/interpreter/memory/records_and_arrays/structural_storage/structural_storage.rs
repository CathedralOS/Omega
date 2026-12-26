// Structural storage is keyed by allocation identity and projected path.
// `retirement` applies Psi binding transfers and releases a single identity
// when the last owning binding and loan end. These ordered range operations
// remove its rows without visiting unrelated allocations.

use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
};
use crate::storage::flat_ordered_map::{FlatOrderedMap, cmp_runtime_place};
use semantic_vocabulary::StructuralFieldId;
use std::ops::Bound::{Excluded, Included, Unbounded};

pub(crate) mod contents;
pub(crate) mod original_allocation;
pub(crate) mod retirement;
#[cfg(test)]
mod tests;

pub(crate) use retirement::{StorageLifetimes, StorageLoans};

pub(crate) trait StorageKey: Ord + Clone {
    fn identity_start(identity: u64) -> Self;
    fn subtree_start(root: &StructuralRuntimePlace) -> Self;
    fn parent(&self) -> &StructuralRuntimePlace;
}
impl StorageKey for StructuralRuntimePlace {
    fn identity_start(opaque_identity: u64) -> Self {
        Self {
            opaque_identity,
            path: Vec::new(),
        }
    }
    fn subtree_start(root: &StructuralRuntimePlace) -> Self {
        root.clone()
    }
    fn parent(&self) -> &StructuralRuntimePlace {
        self
    }
}
impl StorageKey for StructuralScalarRuntimeField {
    fn identity_start(identity: u64) -> Self {
        Self::subtree_start(&StructuralRuntimePlace::identity_start(identity))
    }
    fn subtree_start(root: &StructuralRuntimePlace) -> Self {
        Self::member(root.clone(), StructuralFieldId::new(1).unwrap())
    }
    fn parent(&self) -> &StructuralRuntimePlace {
        &self.parent
    }
}
impl StorageKey for StructuralByteSequenceRuntimeField {
    fn identity_start(identity: u64) -> Self {
        Self::subtree_start(&StructuralRuntimePlace::identity_start(identity))
    }
    fn subtree_start(root: &StructuralRuntimePlace) -> Self {
        Self {
            parent: root.clone(),
            namespace: crate::boundary::values::StructuralFieldNamespace::Member,
            field: StructuralFieldId::new(1).unwrap(),
        }
    }
    fn parent(&self) -> &StructuralRuntimePlace {
        &self.parent
    }
}
pub(crate) fn cells<'a, K: StorageKey + 'a, V: 'a>(
    map: &'a impl std::borrow::Borrow<FlatOrderedMap<K, V>>,
    root: &StructuralRuntimePlace,
) -> impl Iterator<Item = (&'a K, &'a V)> {
    let lower = Included(K::subtree_start(root));
    let upper = root
        .opaque_identity
        .checked_add(1)
        .map_or(Unbounded, |identity| Excluded(K::identity_start(identity)));
    map.borrow()
        .range((lower, upper))
        .take_while(move |(key, _)| key.parent().path.starts_with(&root.path))
}

pub(crate) fn identity_cells<'a, K: StorageKey + 'a, V: 'a>(
    map: &'a impl std::borrow::Borrow<FlatOrderedMap<K, V>>,
    identity: u64,
) -> impl Iterator<Item = (&'a K, &'a V)> {
    map.borrow().range(identity_bounds(identity))
}

#[inline]
pub(crate) fn identity_has_cells<K: StorageKey, V>(
    map: &impl std::borrow::Borrow<FlatOrderedMap<K, V>>,
    identity: u64,
) -> bool {
    let map = map.borrow();
    if map.is_empty() {
        return false;
    }
    identity_cells(map, identity).next().is_some()
}

#[cfg(test)]
fn prune<K: StorageKey, V>(map: &mut FlatOrderedMap<K, V>, root: &StructuralRuntimePlace) {
    let keys: Vec<_> = cells(map, root).map(|(key, _)| key.clone()).collect();
    for key in keys {
        map.remove(&key);
    }
}

pub(crate) fn prune_rows<K: StorageKey, V>(
    map: &mut crate::storage::runtime_rows::RuntimeRows<K, V>,
    root: &StructuralRuntimePlace,
) {
    if map.is_empty() {
        return;
    }
    if root.path.is_empty() {
        // A short-lived record often owns the entire table. Drop its
        // payload and lease together and reuse the empty chunk.
        let rows: &FlatOrderedMap<K, V> = std::borrow::Borrow::borrow(map);
        let owns = |(key, _): (&K, &V)| key.parent().opaque_identity == root.opaque_identity;
        if rows.first_key_value().is_some_and(owns) && rows.last_key_value().is_some_and(owns) {
            map.clear();
        } else {
            map.remove_matching_in_range(identity_bounds(root.opaque_identity), |_, _| true);
        }
        return;
    }
    let mut matching_cells = cells(map, root);
    let Some((first_key, _)) = matching_cells.next() else {
        return;
    };
    let first_key = first_key.clone();
    let Some((second_key, _)) = matching_cells.next() else {
        drop(matching_cells);
        map.remove(&first_key);
        return;
    };
    let mut keys = Vec::new();
    keys.push(first_key);
    keys.push(second_key.clone());
    keys.extend(matching_cells.map(|(key, _)| key.clone()));
    map.remove_keys_batch(&keys);
}

#[derive(Clone, Copy)]
pub(crate) enum HostStructuralPayload {
    Activation(u64), // Linear activation owner token; cannot be copied without transferring custody.
    Opaque(u64), // Unmodified opaque host identity; can be forwarded directly back to host boundaries.
    Materialized(u64), // Materialized host identity still matching its original guest fields.
    Modified, // Guest mutated a field under this home; original host identity can no longer be exported as-is.
}

fn identity_bounds<K: StorageKey>(identity: u64) -> impl std::ops::RangeBounds<K> {
    let lower = Included(K::identity_start(identity));
    let upper = identity
        .checked_add(1)
        .map_or(Unbounded, |next| Excluded(K::identity_start(next)));
    (lower, upper)
}

impl crate::engine::execution::TerminalExecution<'_> {
    pub(crate) fn require_guest_storage_mutation(
        &self,
        changed: &StructuralRuntimePlace,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        if self.component_lent_host_atoms.is_empty() {
            return Ok(());
        }
        if self
            .component_lent_host_atoms
            .as_map()
            .range(identity_bounds(changed.opaque_identity))
            .any(|(lender, _)| {
                changed.path.starts_with(&lender.path) || lender.path.starts_with(&changed.path)
            })
        {
            return Err(
                crate::boundary::errors::TerminalInterpretError::UnsupportedSemanticVariant(
                    "opaque component loan lacks original guest storage for mutation",
                ),
            );
        }
        Ok(())
    }

    pub(crate) fn invalidate_stored_provenance(&mut self, changed: &StructuralRuntimePlace) {
        if !self.provider_storage.completed_profiles.is_empty() {
            self.provider_storage
                .completed_profiles
                .remove_matching_in_range(identity_bounds(changed.opaque_identity), |home, _| {
                    changed.path.starts_with(&home.path) || home.path.starts_with(&changed.path)
                });
        }
        if !self.structural_host_atoms.is_empty() {
            for (home, payload) in self
                .structural_host_atoms
                .range_mut(identity_bounds(changed.opaque_identity))
            {
                if changed.path.starts_with(&home.path)
                    && !matches!(payload, HostStructuralPayload::Modified)
                {
                    *payload = HostStructuralPayload::Modified;
                }
            }
        }
    }

    pub(crate) fn export_host_atom(
        &self,
        value: &mut crate::boundary::values::TerminalStructuralValue,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        if self.structural_host_atoms.is_empty() {
            return Ok(());
        }
        if let Some(
            HostStructuralPayload::Opaque(identity) | HostStructuralPayload::Materialized(identity),
        ) = self
            .structural_host_atoms
            .get_by(|existing| cmp_runtime_place(existing, value.opaque_identity, &value.path))
        {
            value.opaque_identity = *identity;
            value.path.clear();
            return Ok(());
        }
        let home = StructuralRuntimePlace::from(&*value);
        let lower = StructuralRuntimePlace::identity_start(home.opaque_identity);
        if self
            .structural_host_atoms
            .as_map()
            .range((Included(&lower), Included(&home)))
            .any(|(parent, payload)| {
                home.path.starts_with(&parent.path)
                    && matches!(payload, HostStructuralPayload::Modified)
            })
        {
            return Err(
                crate::boundary::errors::TerminalInterpretError::UnsupportedSemanticVariant(
                    "modified host structural payload requires materialized host export",
                ),
            );
        }
        Ok(())
    }

    pub(crate) fn forward_host_atom(
        &self,
        value: &mut crate::boundary::values::TerminalStructuralValue,
    ) -> Option<StructuralRuntimePlace> {
        if self.structural_host_atoms.is_empty() {
            return None;
        }
        if let Some(HostStructuralPayload::Opaque(identity)) = self
            .structural_host_atoms
            .get_by(|existing| cmp_runtime_place(existing, value.opaque_identity, &value.path))
        {
            let home = StructuralRuntimePlace::from(&*value);
            value.opaque_identity = *identity;
            value.path.clear();
            Some(home)
        } else {
            None
        }
    }
}
