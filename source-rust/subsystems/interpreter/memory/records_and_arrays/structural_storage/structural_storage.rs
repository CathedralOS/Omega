use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
};
use semantic_vocabulary::StructuralFieldId;
use std::collections::BTreeMap;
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
    map: &'a impl std::borrow::Borrow<BTreeMap<K, V>>,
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
#[cfg(test)]
fn prune<K: StorageKey, V>(map: &mut BTreeMap<K, V>, root: &StructuralRuntimePlace) {
    let keys: Vec<_> = cells(map, root).map(|(key, _)| key.clone()).collect();
    for key in keys {
        map.remove(&key);
    }
}

pub(crate) fn prune_rows<K: StorageKey, V>(
    map: &mut crate::storage::runtime_rows::RuntimeRows<K, V>,
    root: &StructuralRuntimePlace,
) {
    let keys: Vec<_> = cells(map, root).map(|(key, _)| key.clone()).collect();
    for key in keys {
        map.remove(&key);
    }
}

#[derive(Clone, Copy)]
pub(crate) enum HostStructuralPayload {
    Activation(u64),
    Opaque(u64),
    Materialized(u64),
    Modified,
}

impl crate::engine::execution::TerminalExecution<'_> {
    pub(crate) fn require_guest_storage_mutation(
        &self,
        changed: &StructuralRuntimePlace,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        if self.component_lent_host_atoms.keys().any(|lender| {
            lender.opaque_identity == changed.opaque_identity
                && (changed.path.starts_with(&lender.path)
                    || lender.path.starts_with(&changed.path))
        }) {
            return Err(
                crate::boundary::errors::TerminalInterpretError::UnsupportedSemanticVariant(
                    "opaque component loan lacks original guest storage for mutation",
                ),
            );
        }
        Ok(())
    }

    pub(crate) fn invalidate_stored_provenance(&mut self, changed: &StructuralRuntimePlace) {
        self.provider_storage.completed_profiles.retain(|home, _| {
            home.opaque_identity != changed.opaque_identity
                || (!changed.path.starts_with(&home.path) && !home.path.starts_with(&changed.path))
        });
        for (home, payload) in self.structural_host_atoms.iter_mut() {
            if home.opaque_identity == changed.opaque_identity
                && changed.path.starts_with(&home.path)
            {
                *payload = HostStructuralPayload::Modified;
            }
        }
    }

    pub(crate) fn export_host_atom(
        &self,
        value: &mut crate::boundary::values::TerminalStructuralValue,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        let home = StructuralRuntimePlace::from(&*value);
        if let Some(
            HostStructuralPayload::Opaque(identity) | HostStructuralPayload::Materialized(identity),
        ) = self.structural_host_atoms.get(&home)
        {
            value.opaque_identity = *identity;
            value.path.clear();
            return Ok(());
        }
        if self.structural_host_atoms.iter().any(|(parent, payload)| {
            parent.opaque_identity == home.opaque_identity
                && home.path.starts_with(&parent.path)
                && matches!(payload, HostStructuralPayload::Modified)
        }) {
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
        let home = StructuralRuntimePlace::from(&*value);
        if let Some(HostStructuralPayload::Opaque(identity)) = self.structural_host_atoms.get(&home)
        {
            value.opaque_identity = *identity;
            value.path.clear();
            Some(home)
        } else {
            None
        }
    }

    pub(crate) fn reclaim_orphan_scalar_records(&mut self) {
        use crate::engine::execution::SuspendedCallResult;
        use std::collections::BTreeSet;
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
        let hidden_backings = self.owned_activations.has_retained_backing()
            || !self.primitive_loan_values.is_empty()
            || !self.byte_sequence_values.is_empty()
            || !self.element_view_values.is_empty()
            || !self.structural_element_view_fields.is_empty()
            || !self.structural_byte_descriptors.is_empty()
            || self
                .aggregate_argument_backings
                .values()
                .any(|backing| backing.byte_region.is_some())
            || self.reference_referents.values().any(|referent| {
                referent.primitive_loan.is_some() || referent.byte_region.is_some()
            })
            || self.call_stack.values().any(|frame| {
                !frame.primitive_loan_values.is_empty()
                    || frame
                        .aggregate_argument_backings
                        .values()
                        .any(|backing| backing.byte_region.is_some())
                    || !frame.byte_sequence_values.is_empty()
                    || !frame.element_view_values.is_empty()
                    || matches!(frame.result, SuspendedCallResult::OwnedCleanups { .. })
            });
        let defer_scalars = !collect_scalars
            || self
                .structural_scalar_fields
                .len()
                .saturating_add(self.array_initialization.rows.len())
                < 4096;
        if hidden_backings || (defer_scalars && !collect_atoms) {
            return;
        }
        let mut roots = BTreeSet::new();
        fn collect_frame_roots<'a>(
            roots: &mut BTreeSet<u64>,
            access_view_occurrences: impl Iterator<
                Item = &'a crate::boundary_inputs::access_views::AccessViewOccurrence,
            >,
            structural_values: &crate::storage::runtime_rows::RuntimeRows<
                semantic_vocabulary::PlaceId,
                crate::boundary::values::TerminalStructuralValue,
            >,
            aggregate_argument_backings: &crate::storage::runtime_rows::RuntimeRows<
                semantic_vocabulary::PlaceId,
                crate::storage::reference::AggregateBacking,
            >,
        ) {
            for occurrence in access_view_occurrences {
                roots.insert(occurrence.referent.opaque_identity);
            }
            for value in structural_values.values().chain(
                aggregate_argument_backings
                    .values()
                    .map(|backing| &backing.value),
            ) {
                roots.insert(value.opaque_identity);
            }
        }
        roots.extend(
            self.borrowed_entry_storage
                .iter()
                .map(|(_, _, value)| value.opaque_identity),
        );
        collect_frame_roots(
            &mut roots,
            self.access_view_occurrences.values(),
            &self.structural_values,
            &self.aggregate_argument_backings,
        );
        for frame in self.call_stack.values() {
            collect_frame_roots(
                &mut roots,
                frame.access_view_occurrences.values(),
                &frame.structural_values,
                &frame.aggregate_argument_backings,
            );
            if let SuspendedCallResult::Structural {
                expected_reference_backings,
                ..
            } = &frame.result
            {
                for value in expected_reference_backings.iter().flatten() {
                    roots.insert(value.value.opaque_identity);
                }
            }
        }
        if let Some(crate::boundary::results::TerminalExecutionResult::Structural(result)) =
            &self.result
        {
            roots.insert(
                result
                    .observation_home
                    .as_ref()
                    .map_or(result.value.opaque_identity, |home| home.opaque_identity),
            );
        }
        for referent in self.reference_referents.values() {
            roots.insert(referent.view.opaque_identity);
        }
        self.structural_host_atoms
            .retain(|home, _| roots.contains(&home.opaque_identity));
        self.provider_storage
            .completed_profiles
            .retain(|home, _| roots.contains(&home.opaque_identity));
        self.next_host_atom_collection_size = self
            .structural_host_atoms
            .len()
            .saturating_add(self.provider_storage.completed_profiles.len())
            .saturating_add(1024);
        if defer_scalars {
            return;
        }
        for key in self
            .reference_referents
            .keys()
            .chain(self.structural_primitive_storage.keys())
            .chain(self.structural_primitive_entry_places.values())
            .chain(self.structural_byte_storage.keys())
            .chain(self.structural_byte_descriptors.keys())
            .chain(self.structural_cases.keys())
        {
            roots.insert(key.opaque_identity);
        }
        for key in self.structural_byte_sequence_fields.keys() {
            roots.insert(key.parent.opaque_identity);
        }
        roots.extend(
            self.private_entry_ram
                .iter()
                .map(|original| original.allocation.opaque_identity),
        );
        self.array_initialization.reclaim_orphan_records(&mut roots);
        self.structural_scalar_fields
            .retain(|key, _| roots.contains(&key.parent.opaque_identity));
        self.package_owner_storage
            .retain(|home, _| roots.contains(&home.opaque_identity));
    }
}
