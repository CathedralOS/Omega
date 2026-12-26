// Joins independently executed dependency Build registrations to a single checked Product per source.
//! Join independently executed Build registrations to their checked Product.
use super::{AcquiredBuildSource, DeclaredBuildSource, ResolvedBuildSources, SourceHost};
use std::sync::Arc;

/// A child may be demanded while its parent is running and visited again by its
/// final source join. A live grant identifies exactly one issued registration.
pub(super) struct SettledRegistration {
    pub(super) network: Option<Arc<package_compilation::BuildNetworkInvocation>>, // Matched by `Arc::ptr_eq` so each live issued grant stays distinct.
    pub(super) granted_programs: package_compilation::ProgramLaunchTable,
    pub(super) directories: package_compilation::BuildDirectoryMappings,
    pub(super) delegated_filesystem: Option<package_compilation::DelegatedFilesystem>,
    pub(super) required_programs: package_compilation::ProgramLaunchTable, // Programs actually invoked during this registration's Build.
}

impl SettledRegistration {
    pub(super) fn matches(
        &self,
        backing: &project_build::build_execution::DependencyBacking,
    ) -> bool {
        let same_network = match (&self.network, &backing.network) {
            (Some(prior), Some(current)) => Arc::ptr_eq(prior, current),
            (None, None) => true,
            _ => false,
        };
        same_network
            && self.granted_programs.same_grants(&backing.programs)
            && self.directories == backing.directories
            && self.delegated_filesystem == backing.delegated_filesystem
    }
}

pub(super) struct SettledSource {
    pub(super) registrations: Vec<SettledRegistration>, // All live registrations that agreed on this source's Product.
    pub(super) source: AcquiredBuildSource,
    pub(super) declaration: DeclaredBuildSource,
    pub(super) build: project_build::SettledDependency,
    pub(super) graph: Option<ResolvedBuildSources>, // `None` for restored bundled entries until lazily materialized.
    pub(super) stored_handoffs: Arc<
        [(
            (
                package_compilation::build_declarations::DependencyPurpose,
                target::TargetProfile,
                [u8; 32], // `compilation_inputs_digest` for the precomputed handoff.
            ),
            package_compilation::PackageBuildHandoff,
        )],
    >,
    pub(super) bundled_store_key: Option<[u8; 32]>, // Present when this source was restored from or stored into `bundled-build-store/v1`.
    pub(super) transitive_bundled_children: Arc<[super::bundled_store::StoredBundledChild]>,
}

pub(super) fn require_programs(
    used: &package_compilation::ProgramLaunchTable,
    granted: &package_compilation::ProgramLaunchTable,
) -> Result<(), String> {
    if let Some(missing) = granted.missing_from(used) {
        return Err(format!(
            "this dependency registration lacks the ProgramLaunch grant for `{missing}`"
        ));
    }
    Ok(())
}

const SETTLED_INDEX_INLINE_LIMIT: usize = 16;
const EMPTY_SETTLED_SLOT: u32 = u32::MAX;

/// Flat open-addressed index mapping `AcquiredBuildSource` identity to its row
/// in `SourceHost::settled` with zero heap hashing until more than 16 packages settle.
#[derive(Default)]
pub(super) struct SettledSourceIndex {
    slots: Option<Box<[u32]>>,
}

impl SettledSourceIndex {
    fn find(&self, settled: &[SettledSource], target: &AcquiredBuildSource) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return settled
                .iter()
                .position(|entry| entry.source.same_source(target));
        };
        let mask = slots.len() - 1;
        let mut slot_position = target.source_hash() & mask;
        loop {
            let settled_slot = slots[slot_position];
            if settled_slot == EMPTY_SETTLED_SLOT {
                return None;
            }
            let settled_index = settled_slot as usize;
            if settled[settled_index].source.same_source(target) {
                return Some(settled_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild(&mut self, settled: &[SettledSource], slot_count: usize) {
        let mut slots = vec![EMPTY_SETTLED_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (settled_index, entry) in settled.iter().enumerate() {
            let settled_slot = u32::try_from(settled_index).expect("settled source index fits u32");
            assert!(
                settled_slot != EMPTY_SETTLED_SLOT,
                "settled source index collides with empty slot sentinel"
            );
            let mut slot_position = entry.source.source_hash() & mask;
            while slots[slot_position] != EMPTY_SETTLED_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = settled_slot;
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, settled: &[SettledSource], settled_index: usize) {
        if let Some(slots) = self.slots.as_deref_mut() {
            if settled.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild(settled, next_slot_count);
            } else {
                let settled_slot =
                    u32::try_from(settled_index).expect("settled source index fits u32");
                assert!(
                    settled_slot != EMPTY_SETTLED_SLOT,
                    "settled source index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = settled[settled_index].source.source_hash() & mask;
                while slots[slot_position] != EMPTY_SETTLED_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = settled_slot;
            }
        } else if settled.len() > SETTLED_INDEX_INLINE_LIMIT {
            self.rebuild(settled, 64);
        }
    }
}

impl SourceHost<'_, '_> {
    pub(super) fn find_settled_by_source(&self, target: &AcquiredBuildSource) -> Option<usize> {
        self.settled_by_source.find(&self.settled, target)
    }

    /// Each live registration ran with independent admission and effects. The
    /// source graph may join their Products only when both executions agree.
    pub(super) fn remember_settled(&mut self, mut source: SettledSource) -> Result<usize, String> {
        if let Some(index) = self.find_settled_by_source(&source.source) {
            let earlier = &mut self.settled[index];
            source.source.verify_reused_capture(&earlier.source)?;
            let current = source.build.evaluated();
            let prior = earlier.build.evaluated();
            if source.build.inputs().source_inputs() != earlier.build.inputs().source_inputs()
                || !current.same_product_and_observations(prior)
            {
                return Err(format!(
                    "separate Build executions for package {} produced incompatible results",
                    source.declaration.package_name()
                ));
            }
            earlier.registrations.append(&mut source.registrations);
            if source.stored_handoffs.iter().any(|(key, _)| {
                !earlier
                    .stored_handoffs
                    .iter()
                    .any(|(existing, _)| existing == key)
            }) {
                let mut merged = earlier.stored_handoffs.to_vec();
                for entry in source.stored_handoffs.iter() {
                    if !merged.iter().any(|(key, _)| *key == entry.0) {
                        merged.push(entry.clone());
                    }
                }
                earlier.stored_handoffs = merged.into();
            }
            if earlier.graph.is_none() && source.graph.is_some() {
                earlier.graph = source.graph;
            }
            if !earlier.build.has_live_source() && source.build.has_live_source() {
                earlier.build = source.build;
            }
            return Ok(index);
        }
        let index = self.settled.len();
        let identity = source.declaration.identity();
        self.settled.push(source);
        self.settled_by_source.insert(&self.settled, index);
        match super::search_sorted_by(&self.settled_by_identity, |(existing, _)| {
            existing.cmp(&identity)
        }) {
            Ok(slot) => self.settled_by_identity[slot].1 = index,
            Err(slot) => {
                self.settled_by_identity.push((identity, index));
                if slot + 1 < self.settled_by_identity.len() {
                    self.settled_by_identity[slot..].rotate_right(1);
                }
            }
        }
        Ok(index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_access_to_one_live_registration_keeps_its_execution() {
        let network = Arc::new(package_compilation::BuildNetworkInvocation::Granted);
        let issued = project_build::build_execution::DependencyBacking {
            network: Some(Arc::clone(&network)),
            ..Default::default()
        };
        let first = SettledRegistration {
            network: Some(Arc::clone(&network)),
            granted_programs: Default::default(),
            directories: Default::default(),
            delegated_filesystem: None,
            required_programs: Default::default(),
        };
        let second = project_build::build_execution::DependencyBacking {
            network: Some(Arc::new(*network)),
            ..Default::default()
        };
        assert!(first.matches(&issued.clone()));
        assert!(!first.matches(&second));
        assert!(!first.matches(&Default::default()));
    }
}

pub(super) enum SettledRef {
    Settled(usize),
    Deferred(usize),
}

pub(super) struct DeferredSettlement {
    pub(super) source: AcquiredBuildSource,
    pub(super) declaration: DeclaredBuildSource,
    pub(super) registrations: Vec<SettledRegistration>,
    pub(super) stage: Option<project_build::ReturnedPlanningStage>,
    pub(super) allow_pre_execute: bool,
    pub(super) promoted: Option<usize>,
}

/// Holds dependency Builds executed during an outer `join_sources` walk whose
/// nested closure join is deferred until the outer closure finishes once.
#[derive(Default)]
pub(super) struct DeferredSettlements {
    pub(super) entries: Vec<DeferredSettlement>,
    by_source_slots: Option<Box<[u32]>>,
    by_identity_slots: Option<Box<[u32]>>,
}

fn identity_hash(identity: semantic_vocabulary::PackageKeyIdentity) -> usize {
    let digest = identity.digest();
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ]) as usize
}

impl DeferredSettlements {
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.by_source_slots = None;
        self.by_identity_slots = None;
    }

    pub(super) fn find_by_source(&self, target: &AcquiredBuildSource) -> Option<usize> {
        let Some(slots) = self.by_source_slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|entry| entry.source.same_source(target));
        };
        let mask = slots.len() - 1;
        let mut slot_position = target.source_hash() & mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SETTLED_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].source.same_source(target) {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    pub(super) fn find_by_identity(
        &self,
        identity: semantic_vocabulary::PackageKeyIdentity,
    ) -> Option<usize> {
        let Some(slots) = self.by_identity_slots.as_deref() else {
            return self
                .entries
                .iter()
                .rposition(|entry| entry.declaration.identity() == identity);
        };
        let mask = slots.len() - 1;
        let mut slot_position = identity_hash(identity) & mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SETTLED_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].declaration.identity() == identity {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_source_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SETTLED_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("deferred settlement index fits u32");
            assert!(
                entry_slot != EMPTY_SETTLED_SLOT,
                "deferred settlement index collides with empty slot sentinel"
            );
            let mut slot_position = entry.source.source_hash() & mask;
            while slots[slot_position] != EMPTY_SETTLED_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.by_source_slots = Some(slots);
    }

    fn rebuild_identity_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SETTLED_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("deferred settlement index fits u32");
            assert!(
                entry_slot != EMPTY_SETTLED_SLOT,
                "deferred settlement index collides with empty slot sentinel"
            );
            let identity = entry.declaration.identity();
            let mut slot_position = identity_hash(identity) & mask;
            loop {
                let existing = slots[slot_position];
                if existing == EMPTY_SETTLED_SLOT
                    || self.entries[existing as usize].declaration.identity() == identity
                {
                    slots[slot_position] = entry_slot;
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        self.by_identity_slots = Some(slots);
    }

    pub(super) fn push(&mut self, entry: DeferredSettlement) -> usize {
        let index = self.entries.len();
        let identity = entry.declaration.identity();
        self.entries.push(entry);
        if let Some(slots) = self.by_source_slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild_source_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(index).expect("deferred settlement index fits u32");
                assert!(
                    entry_slot != EMPTY_SETTLED_SLOT,
                    "deferred settlement index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = self.entries[index].source.source_hash() & mask;
                while slots[slot_position] != EMPTY_SETTLED_SLOT {
                    slot_position = (slot_position + 1) & mask;
                }
                slots[slot_position] = entry_slot;
            }
        } else if self.entries.len() > SETTLED_INDEX_INLINE_LIMIT {
            self.rebuild_source_slots(64);
        }
        if let Some(slots) = self.by_identity_slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(64);
                self.rebuild_identity_slots(next_slot_count);
            } else {
                let entry_slot = u32::try_from(index).expect("deferred settlement index fits u32");
                assert!(
                    entry_slot != EMPTY_SETTLED_SLOT,
                    "deferred settlement index collides with empty slot sentinel"
                );
                let mask = slots.len() - 1;
                let mut slot_position = identity_hash(identity) & mask;
                loop {
                    let existing = slots[slot_position];
                    if existing == EMPTY_SETTLED_SLOT
                        || self.entries[existing as usize].declaration.identity() == identity
                    {
                        slots[slot_position] = entry_slot;
                        break;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
            }
        } else if self.entries.len() > SETTLED_INDEX_INLINE_LIMIT {
            self.rebuild_identity_slots(64);
        }
        index
    }

    pub(super) fn take_all(&mut self) -> Vec<DeferredSettlement> {
        self.by_source_slots = None;
        self.by_identity_slots = None;
        std::mem::take(&mut self.entries)
    }
}
