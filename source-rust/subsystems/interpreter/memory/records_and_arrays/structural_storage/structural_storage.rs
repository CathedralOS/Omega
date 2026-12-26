// Identity-ordered structural storage queries, host provenance tracking, and
// orphan record reclamation for the Terminal Psi interpreter.
//
// Structural runtime tables (`BTreeMap<K, V>` wrapped in `RuntimeRows`) store
// every field, primitive, case tag, byte array, view, and reference keyed by
// `(opaque_identity, path, ...)`. Because `StorageKey` orders keys first by
// `opaque_identity` and then lexicographically by `path`, `cells` and
// `identity_cells` slice any value or subtree in `O(log N + k)` via `BTreeMap`
// range bounds (`[subtree_start, identity + 1)`), and `prune_rows` removes a
// whole identity or sub-path without scanning unrelated values.
//
// Host structural payloads (`HostStructuralPayload`) record whether a runtime
// place still mirrors an unmodified host opaque/materialized identity or was
// mutated by guest writes (`Modified`), which invalidates completed provider
// profiles and forces materialized export on return. Periodic orphan
// reclamation (`reclaim_orphan_scalar_records`) runs `retirement::trace_retained_storage`
// once identity allocation or row counts cross their watermarks, skipping GC
// while a boundary effect is suspended.
//
// Submodules own the heavier traversals:
// - `contents` describes active structural leaves and captures boundary
//   snapshots and pinned mutable scalar endpoints.
// - `original_allocation` locates the shallowest live owned allocation across
//   the call stack supplying an opaque identity and path.
// - `retirement` implements the reachability tracer (`RetainedStorage`) and
//   retired descriptor/resident/scalar-array collection.
//
// Unit tests for range pruning, provenance invalidation, and retirement live in
// `tests.rs` and `retirement.rs`.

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

pub(crate) use retirement::RetainedStorage;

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
    let lower = Included(K::identity_start(identity));
    let upper = identity
        .checked_add(1)
        .map_or(Unbounded, |next| Excluded(K::identity_start(next)));
    map.borrow().range((lower, upper))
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

#[inline]
pub(crate) fn identity_span<K: StorageKey, V>(
    map: &impl std::borrow::Borrow<FlatOrderedMap<K, V>>,
) -> Option<(u64, u64)> {
    let map = map.borrow();
    let (first, _) = map.first_key_value()?;
    let (last, _) = map.last_key_value()?;
    Some((
        first.parent().opaque_identity,
        last.parent().opaque_identity,
    ))
}
#[cfg(test)]
fn prune<K: StorageKey, V>(map: &mut FlatOrderedMap<K, V>, root: &StructuralRuntimePlace) {
    let keys: Vec<_> = cells(map, root).map(|(key, _)| key.clone()).collect();
    for key in keys {
        map.remove(&key);
    }
}

// Every path and field of one allocation lies between two identity starts.
// Seek past the whole allocation when it survives. A dead allocation still
// goes through RuntimeRows so the invocation gets its storage cells back.
pub(crate) fn retain_identities<K: StorageKey, V>(
    rows: &mut crate::storage::runtime_rows::RuntimeRows<K, V>,
    mut keep: impl FnMut(u64, &FlatOrderedMap<K, V>) -> bool,
) {
    let mut start = 0;
    while let Some(identity) = {
        rows.as_map()
            .range(K::identity_start(start)..)
            .next()
            .map(|(key, _)| key.parent().opaque_identity)
    } {
        let next = identity.checked_add(1);
        if !keep(identity, rows.as_map()) {
            let lower = Included(K::identity_start(identity));
            let upper = next.map_or(Unbounded, |id| Excluded(K::identity_start(id)));
            rows.remove_matching_in_range((lower, upper), |_, _| true);
        }
        let Some(next) = next else { break };
        start = next;
    }
}

pub(crate) fn retain_rooted<K: StorageKey, V>(
    rows: &mut crate::storage::runtime_rows::RuntimeRows<K, V>,
    roots: &crate::SortedIdSet<u64>,
) {
    // Both storage keys and roots are ordered by allocation. Walk them
    // together, retiring dead rows in one pass through the metered table.
    let mut live = roots.iter().copied().peekable();
    rows.retain(|key, _| {
        let identity = key.parent().opaque_identity;
        while live.next_if(|root| *root < identity).is_some() {}
        live.peek() == Some(&identity)
    });
}

pub(crate) fn prune_rows<K: StorageKey, V>(
    map: &mut crate::storage::runtime_rows::RuntimeRows<K, V>,
    root: &StructuralRuntimePlace,
) {
    if map.is_empty() {
        return;
    }
    if root.path.is_empty() {
        let lower = Included(K::subtree_start(root));
        let upper = root
            .opaque_identity
            .checked_add(1)
            .map_or(Unbounded, |identity| Excluded(K::identity_start(identity)));
        map.remove_matching_in_range((lower, upper), |_, _| true);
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

fn identity_bounds(
    identity: u64,
) -> (
    std::ops::Bound<StructuralRuntimePlace>,
    std::ops::Bound<StructuralRuntimePlace>,
) {
    let lower = Included(StructuralRuntimePlace::identity_start(identity));
    let upper = identity.checked_add(1).map_or(Unbounded, |next| {
        Excluded(StructuralRuntimePlace::identity_start(next))
    });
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

    pub(crate) fn reclaim_orphan_scalar_records(&mut self) {
        let Some(cursor) = self.local_structural_identities.cursor() else {
            return;
        };
        let collect_scalars = cursor >= self.next_scalar_collection_identity;
        let collect_atoms = self
            .structural_host_atoms
            .len()
            .saturating_add(self.provider_storage.completed_profiles.len())
            >= self.next_host_atom_collection_size;
        if !collect_scalars && !collect_atoms {
            return;
        }
        if collect_scalars {
            self.next_scalar_collection_identity = cursor.saturating_add(1024);
        }
        // Skip full GC while a boundary effect is suspended (boundary buffers
        // may hold guest storage handles not yet committed).
        if self.awaiting_effect.is_some() {
            return;
        }
        let total_rows = self
            .structural_scalar_fields
            .len()
            .saturating_add(self.array_initialization.rows.len())
            .saturating_add(self.structural_cases.len())
            .saturating_add(self.structural_primitive_storage.len())
            .saturating_add(self.structural_byte_storage.len())
            .saturating_add(self.structural_byte_sequence_fields.len());
        let defer_scalars = !collect_scalars || total_rows < 4096;
        if defer_scalars && !collect_atoms {
            return;
        }
        let retained = self.trace_retained_storage(None, None);
        let mut roots = retained.retained_identities();
        // Preserve any host/entry/component/provider-owned storage roots.
        for place in self
            .structural_primitive_entry_places
            .values()
            .chain(self.original_storage_roots.keys())
            .chain(self.component_byte_arrays.keys())
            .chain(self.component_lent_host_atoms.keys())
            .chain(self.provider_storage.descriptors.keys())
        {
            roots.insert(place.opaque_identity);
        }
        retain_rooted(&mut self.structural_host_atoms, &roots);
        retain_rooted(&mut self.provider_storage.completed_profiles, &roots);
        self.next_host_atom_collection_size = self
            .structural_host_atoms
            .len()
            .saturating_add(self.provider_storage.completed_profiles.len())
            .saturating_add(1024);
        if defer_scalars {
            return;
        }
        self.array_initialization.reclaim_orphan_records(&mut roots);
        // Amortize tracing a large live set over comparable allocation
        // growth. Metered runs preserve their exact storage refund cadence.
        if self.account.is_none() {
            self.next_scalar_collection_identity = self
                .next_scalar_collection_identity
                .max(cursor.saturating_add(roots.len() as u64));
        }
        self.structural_scalar_fields.retain_rooted(&roots);
        retain_rooted(&mut self.structural_cases, &roots);
        self.structural_primitive_storage.retain_rooted(&roots);
        retain_rooted(&mut self.structural_byte_storage, &roots);
        retain_rooted(&mut self.structural_byte_sequence_fields, &roots);
        retain_rooted(&mut self.structural_byte_descriptors, &roots);
        retain_rooted(&mut self.structural_element_view_fields, &roots);
        retain_rooted(&mut self.reference_referents, &roots);
        retain_rooted(&mut self.package_owner_storage, &roots);
        self.retired_structural_homes
            .retain(|(_, value, _)| roots.contains(&value.opaque_identity));
    }
}
