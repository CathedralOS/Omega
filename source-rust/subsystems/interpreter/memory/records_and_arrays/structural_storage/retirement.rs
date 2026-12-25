// Reachability tracer (`RetainedStorage`) and garbage collector for retired
// reference referents, element views, resident cells, and frame scalar arrays.

use crate::boundary::results::TerminalExecutionResult;
use crate::boundary::structural_inputs::byte_arrays::storage::{ArrayStorage, ArrayStorageHome};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::{CleanupContinuation, SuspendedCallResult, TerminalExecution};
use crate::engine::terminators::block_bindings::BlockBindings;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use std::hash::{BuildHasher, Hash, Hasher};
use std::ops::Range;
use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment};

// Linear-scan cutoff before promoting a per-identity or frame-array bucket to
// an open-addressed `u32` slot table; keeps small traces allocation-free.
const BUCKET_SET_THRESHOLD: usize = 8;
const EMPTY_SLOT: u32 = 0; // Stored indices are 1-based so `0` is unoccupied.
const TOMBSTONE_SLOT: u32 = u32::MAX; // Preserves probe chains across `IdentityRegionMap::remove`.

#[derive(Clone, PartialEq, Eq)]
enum Region {
    Whole(u64),
    Subtree(StructuralRuntimePlace),
    Projection {
        root: StructuralRuntimePlace,
        path: Vec<ReferenceOriginProjection>,
    },
    Elements {
        collection: StructuralRuntimePlace,
        window: Range<usize>,
        path: Vec<ReferenceOriginProjection>,
    },
}

impl Hash for Region {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Whole(identity) => {
                identity.hash(state);
            }
            Self::Subtree(root) => {
                root.opaque_identity.hash(state);
                root.path.hash(state);
            }
            Self::Projection { root, path } => {
                root.opaque_identity.hash(state);
                root.path.hash(state);
                path.hash(state);
            }
            Self::Elements {
                collection,
                window,
                path,
            } => {
                collection.opaque_identity.hash(state);
                collection.path.hash(state);
                window.hash(state);
                path.hash(state);
            }
        }
    }
}

impl Region {
    #[inline]
    fn opaque_identity(&self) -> u64 {
        match self {
            Self::Whole(identity) => *identity,
            Self::Subtree(root) | Self::Projection { root, .. } => root.opaque_identity,
            Self::Elements { collection, .. } => collection.opaque_identity,
        }
    }

    fn root(&self) -> &StructuralRuntimePlace {
        match self {
            Self::Whole(_) => unreachable!("whole identity region uses fast identity path"),
            Self::Subtree(root) | Self::Projection { root, .. } => root,
            Self::Elements { collection, .. } => collection,
        }
    }

    fn may_retain_field_parent(&self, parent: &StructuralRuntimePlace) -> bool {
        if let Self::Whole(identity) = self {
            return *identity == parent.opaque_identity;
        }
        let root = self.root();
        root.opaque_identity == parent.opaque_identity
            && (root.path.starts_with(&parent.path) || self.selected_suffix(parent).is_some())
    }

    fn selected_suffix<'region>(
        &'region self,
        place: &StructuralRuntimePlace,
    ) -> Option<&'region [ReferenceOriginProjection]> {
        if let Self::Whole(identity) = self {
            return (*identity == place.opaque_identity).then_some(&[][..]);
        }
        let root = self.root();
        if place.opaque_identity != root.opaque_identity {
            return None;
        }
        let mut storage = place.path.strip_prefix(root.path.as_slice())?;
        let path = match self {
            Self::Whole(_) | Self::Subtree(_) => return Some(&[]),
            Self::Projection { path, .. } => path,
            Self::Elements { window, path, .. } => {
                let (StructuralPathSegment::FixedIndex(index), suffix) = storage.split_first()?
                else {
                    return None;
                };
                if !usize::try_from(*index).is_ok_and(|index| window.contains(&index)) {
                    return None;
                }
                storage = suffix;
                path
            }
        };
        let mut projection = path.as_slice();
        loop {
            let Some((selected, remaining)) = projection.split_first() else {
                return Some(&[]);
            };
            let Some((actual, suffix)) = storage.split_first() else {
                return Some(projection);
            };
            let matches = match selected {
                ReferenceOriginProjection::Exact(selected) => selected == actual,
                ReferenceOriginProjection::Element => {
                    matches!(actual, StructuralPathSegment::FixedIndex(_))
                }
            };
            if !matches {
                return None;
            }
            projection = remaining;
            storage = suffix;
        }
    }
    fn is_whole_identity(&self) -> bool {
        matches!(self, Self::Whole(_))
            || matches!(self, Self::Subtree(root) if root.path.is_empty())
    }
}

/// Compact 8-byte open-addressed set for whole-identity retention checks.
/// Most retained values in a trace carry an empty path; keeping them in a flat
/// `u64` table avoids 72-byte `IdentityRegions` buckets and path `Vec` clones.
#[derive(Default)]
struct WholeIdentityTable {
    slots: Vec<u64>, // Power-of-two linear-probing table; `0` marks an empty slot.
    len: usize,      // Number of nonzero identities currently stored in `slots`.
    has_zero: bool,  // Out-of-band flag for identity `0` since `0` is the empty-slot sentinel.
}

impl WholeIdentityTable {
    #[inline]
    fn hash_identity(identity: u64) -> usize {
        let mixed = identity.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    #[inline]
    fn contains(&self, identity: u64) -> bool {
        if identity == 0 {
            return self.has_zero;
        }
        if self.slots.is_empty() {
            return false;
        }
        let mask = self.slots.len() - 1;
        let mut bucket = Self::hash_identity(identity) & mask;
        loop {
            let slot = self.slots[bucket];
            if slot == 0 {
                return false;
            }
            if slot == identity {
                return true;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let new_capacity = if self.slots.is_empty() {
            32
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![0u64; new_capacity];
        let mask = new_capacity - 1;
        for &identity in &self.slots {
            if identity == 0 {
                continue;
            }
            let mut bucket = Self::hash_identity(identity) & mask;
            while new_slots[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            new_slots[bucket] = identity;
        }
        self.slots = new_slots;
    }

    #[inline]
    fn insert(&mut self, identity: u64) -> bool {
        if identity == 0 {
            let inserted = !self.has_zero;
            self.has_zero = true;
            return inserted;
        }
        if self.slots.is_empty() || (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut bucket = Self::hash_identity(identity) & mask;
        loop {
            let slot = self.slots[bucket];
            if slot == 0 {
                self.slots[bucket] = identity;
                self.len += 1;
                return true;
            }
            if slot == identity {
                return false;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn extend_into(&self, target: &mut Vec<u64>) {
        if self.has_zero {
            target.push(0);
        }
        for &identity in &self.slots {
            if identity != 0 {
                target.push(identity);
            }
        }
    }
}

#[inline]
fn hash_region(region: &Region) -> usize {
    arena::BuildIndexHasher.hash_one(region) as usize
}

#[inline]
fn hash_frame_array(entry: (usize, semantic_vocabulary::PlaceId)) -> usize {
    arena::BuildIndexHasher.hash_one(entry) as usize
}

#[derive(Default)]
struct IdentityRegions {
    indices: Vec<u32>,
    seen_slots: Option<Box<[u32]>>,
}

impl IdentityRegions {
    fn rebuild_seen_slots(&mut self, regions: &[Region], min_capacity: usize) {
        let capacity = min_capacity.next_power_of_two().max(16);
        let mut slots = vec![EMPTY_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for &region_index in &self.indices {
            let mut bucket = hash_region(&regions[region_index as usize]) & mask;
            while slots[bucket] != EMPTY_SLOT {
                bucket = (bucket + 1) & mask;
            }
            slots[bucket] = region_index + 1;
        }
        self.seen_slots = Some(slots);
    }

    fn insert_unique(&mut self, regions: &mut Vec<Region>, region: Region) {
        if let Some(slots) = &mut self.seen_slots {
            let mask = slots.len() - 1;
            let mut bucket = hash_region(&region) & mask;
            loop {
                let slot = slots[bucket];
                if slot == EMPTY_SLOT {
                    let index =
                        u32::try_from(regions.len()).expect("retained region index fits u32");
                    regions.push(region);
                    self.indices.push(index);
                    if self.indices.len() * 2 > slots.len() {
                        let next_capacity = slots.len() * 2;
                        self.rebuild_seen_slots(regions, next_capacity);
                    } else {
                        slots[bucket] = index + 1;
                    }
                    return;
                }
                if regions[(slot - 1) as usize] == region {
                    return;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        if self
            .indices
            .iter()
            .any(|&existing| regions[existing as usize] == region)
        {
            return;
        }
        let index = u32::try_from(regions.len()).expect("retained region index fits u32");
        regions.push(region);
        self.indices.push(index);
        if self.indices.len() > BUCKET_SET_THRESHOLD {
            let min_capacity = self.indices.len() * 2;
            self.rebuild_seen_slots(regions, min_capacity);
        }
    }
}

/// Compact flat map from `u64` opaque identity to partial-path `IdentityRegions`.
/// Uses linear scan for `<= 8` entries (zero hash table allocation) and promotes
/// to a 4-byte `u32` open-addressed slot table above that threshold.
#[derive(Default)]
struct IdentityRegionMap {
    entries: Vec<Option<(u64, IdentityRegions)>>,
    live_len: usize,
    slots: Option<Box<[u32]>>,
    used_slots: usize,
}

impl IdentityRegionMap {
    #[inline]
    fn is_empty(&self) -> bool {
        self.live_len == 0
    }

    #[inline]
    fn len(&self) -> usize {
        self.live_len
    }

    #[inline]
    fn find_entry_index(&self, identity: u64) -> Option<usize> {
        if self.live_len == 0 {
            return None;
        }
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut bucket = WholeIdentityTable::hash_identity(identity) & mask;
            loop {
                let slot = slots[bucket];
                if slot == EMPTY_SLOT {
                    return None;
                }
                if slot != TOMBSTONE_SLOT {
                    let entry_index = (slot - 1) as usize;
                    if self.entries[entry_index]
                        .as_ref()
                        .is_some_and(|(stored, _)| *stored == identity)
                    {
                        return Some(entry_index);
                    }
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.entries.iter().position(|entry| {
            entry
                .as_ref()
                .is_some_and(|(stored, _)| *stored == identity)
        })
    }

    #[inline]
    fn get(&self, identity: u64) -> Option<&IdentityRegions> {
        let entry_index = self.find_entry_index(identity)?;
        self.entries[entry_index].as_ref().map(|(_, bucket)| bucket)
    }

    #[inline]
    fn contains_key(&self, identity: u64) -> bool {
        self.find_entry_index(identity).is_some()
    }

    fn rebuild_slots(&mut self) {
        self.entries.retain(Option::is_some);
        let capacity = (self.entries.len() * 2).next_power_of_two().max(16);
        let mut slots = vec![EMPTY_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let (identity, _) = entry.as_ref().expect("compacted live entry");
            let mut bucket = WholeIdentityTable::hash_identity(*identity) & mask;
            while slots[bucket] != EMPTY_SLOT {
                bucket = (bucket + 1) & mask;
            }
            slots[bucket] = u32::try_from(entry_index + 1).expect("identity region entry fits u32");
        }
        self.used_slots = self.entries.len();
        self.slots = Some(slots);
    }

    fn get_or_insert_mut(&mut self, identity: u64) -> &mut IdentityRegions {
        if let Some(entry_index) = self.find_entry_index(identity) {
            return &mut self.entries[entry_index]
                .as_mut()
                .expect("located live identity region entry")
                .1;
        }
        let new_entry_index = self.entries.len();
        self.entries
            .push(Some((identity, IdentityRegions::default())));
        self.live_len += 1;
        if let Some(slots) = &mut self.slots {
            if (self.used_slots + 1) * 2 > slots.len() {
                self.rebuild_slots();
                let compacted_index = self.entries.len() - 1;
                return &mut self.entries[compacted_index]
                    .as_mut()
                    .expect("freshly pushed identity region entry")
                    .1;
            }
            let mask = slots.len() - 1;
            let mut bucket = WholeIdentityTable::hash_identity(identity) & mask;
            while slots[bucket] != EMPTY_SLOT && slots[bucket] != TOMBSTONE_SLOT {
                bucket = (bucket + 1) & mask;
            }
            if slots[bucket] == EMPTY_SLOT {
                self.used_slots += 1;
            }
            slots[bucket] =
                u32::try_from(new_entry_index + 1).expect("identity region entry fits u32");
        } else if self.entries.len() > BUCKET_SET_THRESHOLD {
            self.rebuild_slots();
            let compacted_index = self.entries.len() - 1;
            return &mut self.entries[compacted_index]
                .as_mut()
                .expect("freshly pushed identity region entry")
                .1;
        }
        &mut self.entries[new_entry_index]
            .as_mut()
            .expect("freshly pushed identity region entry")
            .1
    }

    fn remove(&mut self, identity: u64) {
        if self.live_len == 0 {
            return;
        }
        if let Some(slots) = &mut self.slots {
            let mask = slots.len() - 1;
            let mut bucket = WholeIdentityTable::hash_identity(identity) & mask;
            loop {
                let slot = slots[bucket];
                if slot == EMPTY_SLOT {
                    return;
                }
                if slot != TOMBSTONE_SLOT {
                    let entry_index = (slot - 1) as usize;
                    if self.entries[entry_index]
                        .as_ref()
                        .is_some_and(|(stored, _)| *stored == identity)
                    {
                        self.entries[entry_index] = None;
                        slots[bucket] = TOMBSTONE_SLOT;
                        self.live_len -= 1;
                        return;
                    }
                }
                bucket = (bucket + 1) & mask;
            }
        }
        if let Some(entry_index) = self.entries.iter().position(|entry| {
            entry
                .as_ref()
                .is_some_and(|(stored, _)| *stored == identity)
        }) {
            self.entries.swap_remove(entry_index);
            self.live_len -= 1;
        }
    }

    fn extend_keys_into(&self, target: &mut Vec<u64>) {
        for (identity, _) in self.entries.iter().flatten() {
            target.push(*identity);
        }
    }
}

/// Flat set for retained `(frame_depth, PlaceId)` scalar-array slots.
/// Zero allocation when empty, linear scan up to 8 entries, promoting to a
/// 4-byte `u32` open-addressed slot table when larger.
#[derive(Default)]
struct FrameArraySet {
    entries: Vec<(usize, semantic_vocabulary::PlaceId)>,
    slots: Option<Box<[u32]>>,
}

impl FrameArraySet {
    fn rebuild_slots(&mut self, min_capacity: usize) {
        let capacity = min_capacity.next_power_of_two().max(16);
        let mut slots = vec![EMPTY_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut bucket = hash_frame_array(entry) & mask;
            while slots[bucket] != EMPTY_SLOT {
                bucket = (bucket + 1) & mask;
            }
            slots[bucket] = u32::try_from(entry_index + 1).expect("frame array entry fits u32");
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, entry: (usize, semantic_vocabulary::PlaceId)) {
        if let Some(slots) = &mut self.slots {
            let mask = slots.len() - 1;
            let mut bucket = hash_frame_array(entry) & mask;
            loop {
                let slot = slots[bucket];
                if slot == EMPTY_SLOT {
                    let index = self.entries.len();
                    self.entries.push(entry);
                    if self.entries.len() * 2 > slots.len() {
                        let next_capacity = slots.len() * 2;
                        self.rebuild_slots(next_capacity);
                    } else {
                        slots[bucket] =
                            u32::try_from(index + 1).expect("frame array entry fits u32");
                    }
                    return;
                }
                if self.entries[(slot - 1) as usize] == entry {
                    return;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        if self.entries.contains(&entry) {
            return;
        }
        self.entries.push(entry);
        if self.entries.len() > BUCKET_SET_THRESHOLD {
            let min_capacity = self.entries.len() * 2;
            self.rebuild_slots(min_capacity);
        }
    }

    #[inline]
    fn contains(&self, entry: (usize, semantic_vocabulary::PlaceId)) -> bool {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut bucket = hash_frame_array(entry) & mask;
            loop {
                let slot = slots[bucket];
                if slot == EMPTY_SLOT {
                    return false;
                }
                if self.entries[(slot - 1) as usize] == entry {
                    return true;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.entries.contains(&entry)
    }
}

#[derive(Default)]
pub(crate) struct RetainedStorage {
    regions: Vec<Region>, // Worklist of all discovered retained regions, drained in FIFO order by `trace_retained_storage`.
    whole_identities: WholeIdentityTable, // Fast set for identities retained in full (subsumes any partial paths).
    by_identity: IdentityRegionMap, // Partial-path regions keyed by `opaque_identity`, removed once promoted to whole.
    frame_arrays: FrameArraySet, // Retained `(frame_depth, PlaceId)` pairs for retired `ScalarArrayBindings`.
}

impl RetainedStorage {
    #[inline]
    fn is_whole_identity_retained(&self, opaque_identity: u64) -> bool {
        self.whole_identities.contains(opaque_identity)
    }

    #[inline]
    fn insert_whole(&mut self, identity: u64) {
        if self.whole_identities.insert(identity) {
            if !self.by_identity.is_empty() {
                self.by_identity.remove(identity);
            }
            self.regions.push(Region::Whole(identity));
        }
    }

    pub(crate) fn frame_array(&mut self, depth: usize, place: semantic_vocabulary::PlaceId) {
        self.frame_arrays.insert((depth, place));
    }

    pub(crate) fn primitive_home(
        &mut self,
        home: crate::storage::primitive_storage::PrimitiveStorageHome,
    ) {
        let (depth, place, _) = home.scalar_array_frame();
        self.frame_array(depth, place);
    }

    pub(crate) fn array_storage(&mut self, array: &ArrayStorage) {
        if let ArrayStorageHome::Frame { depth, place, .. } = array.home {
            self.frame_array(depth, place);
        }
        self.place_ref(&array.referent);
    }

    pub(crate) fn primitive_endpoint(&mut self, endpoint: &PrimitiveStorageEndpoint) {
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        match endpoint {
            PrimitiveStorageEndpoint::RepresentationByte(byte) => byte.view.retain_storage(self),
            PrimitiveStorageEndpoint::Projection { fragments, .. } => {
                for fragment in fragments {
                    self.primitive_endpoint(&fragment.storage.endpoint);
                }
            }
            PrimitiveStorageEndpoint::Scalar(home)
            | PrimitiveStorageEndpoint::CaseTagByte { home, .. } => self.place_ref(home),
            PrimitiveStorageEndpoint::ScalarField(field) => self.place_ref(&field.parent),
            PrimitiveStorageEndpoint::OwnedArrayElement { home, .. } => self.primitive_home(*home),
            PrimitiveStorageEndpoint::ArrayElement { array, .. } => self.array_storage(array),
            PrimitiveStorageEndpoint::ViewByte { bytes, .. } => {
                if let Some(original) = bytes.original_array() {
                    self.array_storage(&original.array);
                }
            }
        }
    }

    pub(crate) fn byte_binding(&mut self, binding: &ByteSequenceBinding) {
        use crate::storage::byte_sequences::binding::{ByteOwnerHome, ByteSequenceBinding};
        match binding {
            ByteSequenceBinding::MutableArray { array, .. } => self.array_storage(array),
            ByteSequenceBinding::Representation(view) => view.retain_storage(self),
            ByteSequenceBinding::Immutable(bytes) => {
                if let Some(original) = bytes.original_array() {
                    self.array_storage(&original.array);
                }
            }
            ByteSequenceBinding::MutableField { field, .. } => {
                self.place_ref(&field.parent);
            }
            ByteSequenceBinding::MutableOwner { home, .. } => match home {
                ByteOwnerHome::Storage(place) => self.place_ref(place),
                ByteOwnerHome::Frame { .. } => {}
            },
        }
    }

    fn insert(&mut self, region: Region) {
        let identity = region.opaque_identity();
        if self.whole_identities.contains(identity) {
            return;
        }
        if region.is_whole_identity() {
            self.insert_whole(identity);
            return;
        }
        let bucket = self.by_identity.get_or_insert_mut(identity);
        bucket.insert_unique(&mut self.regions, region);
    }

    #[inline]
    pub(crate) fn value(&mut self, value: &TerminalStructuralValue) {
        let identity = value.opaque_identity;
        if self.whole_identities.contains(identity) {
            return;
        }
        if value.path.is_empty() {
            self.insert_whole(identity);
        } else {
            self.insert(Region::Subtree(StructuralRuntimePlace::from(value)));
        }
    }

    #[inline]
    pub(crate) fn place_ref(&mut self, place: &StructuralRuntimePlace) {
        let identity = place.opaque_identity;
        if self.whole_identities.contains(identity) {
            return;
        }
        if place.path.is_empty() {
            self.insert_whole(identity);
        } else {
            self.insert(Region::Subtree(place.clone()));
        }
    }

    #[cfg(test)]
    #[inline]
    fn place(&mut self, place: StructuralRuntimePlace) {
        if place.path.is_empty() {
            self.insert_whole(place.opaque_identity);
        } else {
            self.insert(Region::Subtree(place));
        }
    }

    pub(crate) fn projection(
        &mut self,
        value: &TerminalStructuralValue,
        path: &[ReferenceOriginProjection],
    ) {
        if self.is_whole_identity_retained(value.opaque_identity) {
            return;
        }
        if path.is_empty() {
            self.value(value);
        } else {
            self.insert(Region::Projection {
                root: StructuralRuntimePlace::from(value),
                path: path.to_vec(),
            });
        }
    }

    pub(crate) fn elements(
        &mut self,
        collection: &TerminalStructuralValue,
        window: Range<usize>,
        path: &[ReferenceOriginProjection],
    ) {
        if self.is_whole_identity_retained(collection.opaque_identity) {
            return;
        }
        self.insert(Region::Elements {
            collection: StructuralRuntimePlace::from(collection),
            window,
            path: path.to_vec(),
        });
    }

    pub(crate) fn aggregate_backing(
        &mut self,
        backing: &crate::storage::reference::AggregateBacking,
    ) {
        self.value(&backing.value);
        if let Some(home) = &backing.collection_home {
            self.primitive_home(home.storage);
        }
        if let Some(loan) = &backing.array_loan {
            loan.retain_storage(self);
        }
        if let Some(region) = &backing.byte_region {
            self.primitive_endpoint(&region.endpoint);
        }
    }

    pub(crate) fn reference(&mut self, reference: &crate::storage::reference::ReferenceReferent) {
        self.value(&reference.view);
        if let Some(loan) = &reference.primitive_loan {
            self.primitive_endpoint(&loan.storage.endpoint);
        }
        if let Some(region) = &reference.byte_region {
            self.primitive_endpoint(&region.endpoint);
        }
        if let Some(binding) = &reference.byte_owner {
            self.byte_binding(binding);
        }
        if let Some(view) = &reference.collection_loan {
            view.retain_storage(self);
        }
    }

    fn continuation(&mut self, continuation: &CleanupContinuation) {
        match continuation {
            CleanupContinuation::Return(returned) => {
                if let TerminalExecutionResult::Structural(value) = &returned.value {
                    self.value(&value.value);
                }
                if let Some(binding) = &returned.byte_sequence {
                    self.byte_binding(binding);
                }
                if let Some(view) = &returned.element_view {
                    view.retain_storage(self);
                }
            }
            CleanupContinuation::Successor { bindings, .. } => bindings.retain_storage(self),
        }
    }

    pub(crate) fn retained_identities(&self) -> crate::SortedIdSet<u64> {
        let mut ids = Vec::with_capacity(
            self.whole_identities.len
                + usize::from(self.whole_identities.has_zero)
                + self.by_identity.len(),
        );
        self.whole_identities.extend_into(&mut ids);
        self.by_identity.extend_keys_into(&mut ids);
        ids.into_iter().collect()
    }

    #[inline]
    fn retains_identity(&self, opaque_identity: u64) -> bool {
        self.whole_identities.contains(opaque_identity)
            || (!self.by_identity.is_empty() && self.by_identity.contains_key(opaque_identity))
    }

    fn reference_is_retained(&self, place: &StructuralRuntimePlace) -> bool {
        if self.whole_identities.contains(place.opaque_identity) {
            return true;
        }
        if self.by_identity.is_empty() {
            return false;
        }
        let Some(bucket) = self.by_identity.get(place.opaque_identity) else {
            return false;
        };
        bucket.indices.iter().any(|&index| {
            self.regions[index as usize]
                .selected_suffix(place)
                .is_some_and(<[_]>::is_empty)
        })
    }

    fn view_is_retained(&self, place: &StructuralRuntimePlace) -> bool {
        if self.whole_identities.contains(place.opaque_identity) {
            return true;
        }
        if self.by_identity.is_empty() {
            return false;
        }
        let Some(bucket) = self.by_identity.get(place.opaque_identity) else {
            return false;
        };
        bucket.indices.iter().any(|&index| {
            self.regions[index as usize]
                .selected_suffix(place)
                .is_some_and(|suffix| {
                    suffix.is_empty()
                        || matches!(
                            suffix.first(),
                            Some(
                                ReferenceOriginProjection::Element
                                    | ReferenceOriginProjection::Exact(
                                        StructuralPathSegment::FixedIndex(_)
                                    )
                            )
                        )
                })
        })
    }
}

impl TerminalExecution<'_> {
    #[inline]
    pub(crate) fn may_have_descriptor_cells(&self) -> bool {
        !self.reference_referents.is_empty()
            || !self.structural_element_view_fields.is_empty()
            || self.structural_primitive_storage.may_have_residents()
            || self.structural_scalar_fields.may_have_residents()
            || self.byte_storage_may_have_residents
    }

    #[inline]
    pub(crate) fn mark_retired_storage_dirty_if_needed(&mut self) {
        if !self.retired_descriptor_homes.is_empty()
            || self.scalar_array_values.has_retired()
            || self
                .call_stack
                .values()
                .any(|frame| frame.scalar_array_values.has_retired())
        {
            self.retired_storage_dirty = true;
        }
    }

    pub(crate) fn descriptor_cells_exist(&self, root: &StructuralRuntimePlace) -> bool {
        if !self.may_have_descriptor_cells() {
            return false;
        }
        (!self.reference_referents.is_empty()
            && super::cells(&self.reference_referents, root)
                .next()
                .is_some())
            || (!self.structural_element_view_fields.is_empty()
                && super::cells(&self.structural_element_view_fields, root)
                    .next()
                    .is_some())
            || self.contains_resident_cells(root)
    }

    #[inline]
    pub(crate) fn needs_descriptor_retirement(
        &self,
        value: &crate::boundary::values::TerminalStructuralValue,
    ) -> bool {
        if !self.may_have_descriptor_cells() {
            return false;
        }
        let root = StructuralRuntimePlace::from(value);
        !self.is_permanently_retained_entry_root(&root) && self.descriptor_cells_exist(&root)
    }

    pub(crate) fn contains_resident_cells(&self, root: &StructuralRuntimePlace) -> bool {
        (self.structural_primitive_storage.may_have_residents()
            && super::cells(&self.structural_primitive_storage, root).any(|(_, cell)| {
                matches!(
                    cell,
                    crate::storage::scalar_storage::ScalarCell::Resident { .. }
                )
            }))
            || (self.structural_scalar_fields.may_have_residents()
                && super::cells(&self.structural_scalar_fields, root).any(|(_, cell)| {
                    matches!(
                        cell,
                        crate::storage::scalar_storage::ScalarCell::Resident { .. }
                    )
                }))
            || (self.byte_storage_may_have_residents
                && !self.structural_byte_storage.is_empty()
                && super::cells(&self.structural_byte_storage, root)
                    .any(|(_, array)| array.has_residents()))
    }

    fn is_permanently_retained_entry_root(&self, root: &StructuralRuntimePlace) -> bool {
        self.borrowed_entry_storage.iter().any(|(_, _, value)| {
            value.opaque_identity == root.opaque_identity && root.path.starts_with(&value.path)
        }) || self.private_entry_ram.iter().any(|original| {
            original.allocation.opaque_identity == root.opaque_identity
                && root.path.starts_with(&original.allocation.path)
        })
    }

    pub(crate) fn queue_retired_descriptor_home(&mut self, root: StructuralRuntimePlace) {
        if !self.is_permanently_retained_entry_root(&root)
            && self.descriptor_cells_exist(&root)
            && !self.retired_descriptor_homes.contains(&root)
        {
            self.retired_descriptor_homes.push(root);
            self.retired_storage_dirty = true;
        }
    }

    pub(crate) fn collect_retired_descriptor_storage(
        &mut self,
        continuation: Option<&CleanupContinuation>,
    ) {
        self.collect_retired_storage(continuation, None);
    }

    pub(crate) fn collect_retired_successor_storage(&mut self, bindings: &BlockBindings) {
        self.collect_retired_storage(None, Some(bindings));
    }

    pub(crate) fn trace_retained_storage(
        &self,
        continuation: Option<&CleanupContinuation>,
        bindings: Option<&BlockBindings>,
    ) -> RetainedStorage {
        macro_rules! retain_frame {
            ($retained:expr, $frame:expr) => {{
                for value in $frame
                    .structural_values
                    .values()
                    .chain($frame.linear_homes.values())
                {
                    $retained.value(value);
                }
                for (place, backing) in &$frame.aggregate_argument_backings {
                    if $frame.structural_values.contains_key(place) {
                        $retained.aggregate_backing(backing);
                    }
                }
                for occurrence in $frame.access_view_occurrences.values() {
                    $retained.place_ref(&occurrence.referent);
                }
                for (place, view) in &$frame.element_view_values {
                    if $frame.structural_values.contains_key(place) {
                        view.retain_storage(&mut $retained);
                    }
                }
                for (place, loan) in &$frame.primitive_loan_values {
                    if $frame.structural_values.contains_key(place) {
                        $retained.primitive_endpoint(&loan.storage.endpoint);
                    }
                }
                for (place, binding) in &$frame.byte_sequence_values {
                    if $frame.structural_values.contains_key(place) {
                        $retained.byte_binding(binding);
                    }
                }
            }};
        }
        let mut retained = RetainedStorage::default();
        self.owned_activations.retain_storage(&mut retained);
        self.core_residents.retain_storage(&mut retained);
        if let Some(control) = &self.owned_step {
            control.retain_storage(&mut retained);
        }
        retain_frame!(retained, self);
        for original in &self.private_entry_ram {
            retained.value(&original.allocation);
        }
        for (_, _, value) in self.borrowed_entry_storage.iter() {
            retained.value(value);
        }
        if let Some(binding) = &self.returned_byte_sequence {
            retained.byte_binding(binding);
        }
        if let Some(view) = &self.returned_element_view {
            view.retain_storage(&mut retained);
        }
        for frame in self.call_stack.values() {
            retain_frame!(retained, frame);
            match &frame.result {
                SuspendedCallResult::Structural {
                    expected_reference_backings,
                    ..
                } => {
                    for backing in expected_reference_backings.all_items() {
                        backing.retain_storage(&mut retained);
                    }
                }
                SuspendedCallResult::OwnedCleanups { continuation, .. } => {
                    retained.continuation(continuation);
                }
                SuspendedCallResult::Scalar(_)
                | SuspendedCallResult::Unit
                | SuspendedCallResult::NoNormal { .. }
                | SuspendedCallResult::ExternalCompletion { .. } => {}
            }
        }
        if let Some(continuation) = continuation {
            retained.continuation(continuation);
        }
        if let Some(bindings) = bindings {
            bindings.retain_storage(&mut retained);
        }
        if let Some(TerminalExecutionResult::Structural(value)) = &self.result {
            retained.value(&value.value);
            if let Some(home) = &value.observation_home {
                retained.place_ref(home);
            }
        }

        // Fast path: if none of the indirect-edge tables contain any entries,
        // no retained region can discover transitive referents, so skip the BFS.
        let ref_span = super::identity_span(&self.reference_referents);
        let byte_field_span = super::identity_span(&self.structural_byte_sequence_fields);
        let byte_desc_span = super::identity_span(&self.structural_byte_descriptors);
        let elem_view_span = super::identity_span(&self.structural_element_view_fields);
        if ref_span.is_none()
            && byte_field_span.is_none()
            && byte_desc_span.is_none()
            && elem_view_span.is_none()
        {
            return retained;
        }

        let in_span = |span: Option<(u64, u64)>, identity: u64| -> bool {
            span.is_some_and(|(low_id, high_id)| identity >= low_id && identity <= high_id)
        };

        let mut cursor = 0;
        while cursor < retained.regions.len() {
            if let Region::Whole(identity) = retained.regions[cursor] {
                cursor += 1;
                if in_span(ref_span, identity) {
                    for (_, reference) in super::identity_cells(&self.reference_referents, identity)
                    {
                        retained.reference(reference);
                    }
                }
                if in_span(byte_field_span, identity) {
                    for (_, binding) in
                        super::identity_cells(&self.structural_byte_sequence_fields, identity)
                    {
                        retained.byte_binding(binding);
                    }
                }
                if in_span(byte_desc_span, identity) {
                    for (_, binding) in
                        super::identity_cells(&self.structural_byte_descriptors, identity)
                    {
                        retained.byte_binding(binding);
                    }
                }
                if in_span(elem_view_span, identity) {
                    for (_, view) in
                        super::identity_cells(&self.structural_element_view_fields, identity)
                    {
                        view.retain_projection_storage(&mut retained, &[]);
                    }
                }
                continue;
            }
            let identity = retained.regions[cursor].opaque_identity();
            if retained.is_whole_identity_retained(identity) {
                cursor += 1;
                continue;
            }
            let region = retained.regions[cursor].clone();
            cursor += 1;
            if in_span(ref_span, identity) {
                for (carrier, reference) in super::cells(&self.reference_referents, region.root()) {
                    if region.selected_suffix(carrier).is_some_and(<[_]>::is_empty) {
                        retained.reference(reference);
                    }
                }
            }
            if in_span(byte_field_span, identity) {
                for (field, binding) in
                    super::identity_cells(&self.structural_byte_sequence_fields, identity)
                {
                    if region.may_retain_field_parent(&field.parent) {
                        retained.byte_binding(binding);
                    }
                }
            }
            if in_span(byte_desc_span, identity) {
                for (carrier, binding) in
                    super::cells(&self.structural_byte_descriptors, region.root())
                {
                    if region.selected_suffix(carrier).is_some_and(<[_]>::is_empty) {
                        retained.byte_binding(binding);
                    }
                }
            }
            if in_span(elem_view_span, identity) {
                for (carrier, view) in
                    super::cells(&self.structural_element_view_fields, region.root())
                {
                    if let Some(suffix) = region.selected_suffix(carrier) {
                        view.retain_projection_storage(&mut retained, suffix);
                    }
                }
            }
        }
        retained
    }

    fn collect_retired_storage(
        &mut self,
        continuation: Option<&CleanupContinuation>,
        bindings: Option<&BlockBindings>,
    ) {
        fn matching_keys<K: super::StorageKey, V>(
            map: &impl std::borrow::Borrow<crate::storage::flat_ordered_map::FlatOrderedMap<K, V>>,
            root: &StructuralRuntimePlace,
            mut pred: impl FnMut(&K, &V) -> bool,
        ) -> Vec<K> {
            super::cells(map, root)
                .filter(|(key, value)| pred(key, value))
                .map(|(key, _)| key.clone())
                .collect()
        }
        let has_retired_arrays = self.scalar_array_values.has_retired()
            || self
                .call_stack
                .values()
                .any(|frame| frame.scalar_array_values.has_retired());
        if self.retired_descriptor_homes.is_empty() && !has_retired_arrays {
            self.retired_storage_dirty = false;
            return;
        }
        let mut home_index = 0;
        while home_index < self.retired_descriptor_homes.len() {
            if self.descriptor_cells_exist(&self.retired_descriptor_homes[home_index]) {
                home_index += 1;
            } else {
                self.retired_descriptor_homes.swap_remove(home_index);
            }
        }
        if self.retired_descriptor_homes.is_empty() && !has_retired_arrays {
            self.retired_storage_dirty = false;
            return;
        }
        let retained = self.trace_retained_storage(continuation, bindings);
        if has_retired_arrays {
            let current_depth = self.call_stack.current();
            if self.scalar_array_values.has_retired() {
                self.scalar_array_values.collect_retired(|place| {
                    retained.frame_arrays.contains((current_depth, place))
                });
            }
            for (depth, frame) in self.call_stack.stored_mut() {
                if frame.scalar_array_values.has_retired() {
                    frame
                        .scalar_array_values
                        .collect_retired(|place| retained.frame_arrays.contains((depth, place)));
                }
            }
        }
        let candidates = std::mem::take(&mut self.retired_descriptor_homes);
        for root in candidates {
            if !self.reference_referents.is_empty() {
                for carrier in matching_keys(&self.reference_referents, &root, |carrier, _| {
                    !retained.reference_is_retained(carrier)
                }) {
                    self.reference_referents.remove(&carrier);
                }
            }
            if !self.structural_element_view_fields.is_empty() {
                for carrier in
                    matching_keys(&self.structural_element_view_fields, &root, |carrier, _| {
                        !retained.view_is_retained(carrier)
                    })
                {
                    self.structural_element_view_fields.remove(&carrier);
                }
            }
            // A materialized resident referent owns its cells even
            // though it has no local place. Keep the occurrence while
            // any carrier, reborrow or continuation reaches its identity.
            if !retained.retains_identity(root.opaque_identity) {
                let is_resident = |cell: &crate::storage::scalar_storage::ScalarCell| {
                    matches!(
                        cell,
                        crate::storage::scalar_storage::ScalarCell::Resident { .. }
                    )
                };
                if self.structural_primitive_storage.may_have_residents() {
                    for home in
                        matching_keys(&self.structural_primitive_storage, &root, |_, cell| {
                            is_resident(cell)
                        })
                    {
                        self.structural_primitive_storage.remove(&home);
                    }
                }
                if self.structural_scalar_fields.may_have_residents() {
                    for home in matching_keys(&self.structural_scalar_fields, &root, |_, cell| {
                        is_resident(cell)
                    }) {
                        self.structural_scalar_fields.remove(&home);
                    }
                }
                if self.byte_storage_may_have_residents && !self.structural_byte_storage.is_empty()
                {
                    for home in matching_keys(&self.structural_byte_storage, &root, |_, array| {
                        array.has_residents()
                    }) {
                        self.structural_byte_storage.remove(&home);
                    }
                }
            }
            if self.descriptor_cells_exist(&root) {
                self.retired_descriptor_homes.push(root);
            }
        }
        self.retired_storage_dirty = false;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn place(opaque_identity: u64, indices: &[u64]) -> StructuralRuntimePlace {
        StructuralRuntimePlace {
            opaque_identity,
            path: indices
                .iter()
                .copied()
                .map(StructuralPathSegment::FixedIndex)
                .collect(),
        }
    }

    #[test]
    fn whole_identity_subsumes_subpaths_and_projections_in_both_orders() {
        let mut retained = RetainedStorage::default();
        retained.place(place(7, &[0]));
        retained.insert(Region::Projection {
            root: place(7, &[]),
            path: vec![ReferenceOriginProjection::Exact(
                StructuralPathSegment::FixedIndex(1),
            )],
        });
        assert!(retained.reference_is_retained(&place(7, &[0])));
        assert!(retained.reference_is_retained(&place(7, &[1])));
        assert!(!retained.reference_is_retained(&place(7, &[2])));
        assert!(!retained.reference_is_retained(&place(8, &[0])));

        retained.place(place(7, &[]));
        let len_after_whole = retained.regions.len();
        retained.place(place(7, &[3]));
        retained.insert(Region::Elements {
            collection: place(7, &[]),
            window: 0..4,
            path: vec![ReferenceOriginProjection::Element],
        });
        assert_eq!(retained.regions.len(), len_after_whole);
        assert!(retained.reference_is_retained(&place(7, &[2])));
        assert!(retained.view_is_retained(&place(7, &[99])));
        assert!(retained.retains_identity(7));
        assert!(!retained.retains_identity(8));
        assert_eq!(
            retained
                .retained_identities()
                .iter()
                .copied()
                .collect::<Vec<_>>(),
            vec![7]
        );
    }

    #[test]
    fn identity_bucket_deduplicates_across_inline_and_promoted_set() {
        let mut retained = RetainedStorage::default();
        for index in 0..16u64 {
            retained.place(place(42, &[index]));
            retained.place(place(42, &[index]));
        }
        assert_eq!(retained.regions.len(), 16);
        assert!(retained.by_identity.get(42).unwrap().seen_slots.is_some());
        for index in 0..16u64 {
            assert!(retained.reference_is_retained(&place(42, &[index])));
        }
        assert!(!retained.reference_is_retained(&place(42, &[16])));
        assert!(!retained.reference_is_retained(&place(43, &[0])));
    }

    #[test]
    fn whole_identity_table_handles_zero_and_growth_and_subsumption() {
        let mut retained = RetainedStorage::default();
        retained.place(place(0, &[1]));
        assert!(retained.reference_is_retained(&place(0, &[1])));
        assert!(!retained.reference_is_retained(&place(0, &[2])));
        retained.place(place(0, &[]));
        assert!(retained.reference_is_retained(&place(0, &[2])));
        assert!(retained.retains_identity(0));
        assert!(!retained.by_identity.contains_key(0));

        for id in 1..64u64 {
            retained.place(place(id, &[]));
            retained.place(place(id, &[0]));
        }
        assert_eq!(retained.regions.len(), 65);
        assert!(retained.by_identity.is_empty());
        for id in 0..64u64 {
            assert!(retained.retains_identity(id));
            assert!(retained.reference_is_retained(&place(id, &[9])));
            assert!(retained.view_is_retained(&place(id, &[9])));
        }
        assert!(!retained.retains_identity(64));
        assert!(!retained.reference_is_retained(&place(64, &[0])));
        assert_eq!(retained.retained_identities().len(), 64);
    }

    #[test]
    fn identity_region_map_and_frame_array_set_promote_and_compact() {
        let mut retained = RetainedStorage::default();
        for id in 0..24u64 {
            retained.place(place(id, &[1]));
        }
        assert!(retained.by_identity.slots.is_some());
        assert_eq!(retained.by_identity.len(), 24);
        for id in (0..24u64).step_by(2) {
            retained.place(place(id, &[]));
            assert!(!retained.by_identity.contains_key(id));
        }
        assert_eq!(retained.by_identity.len(), 12);
        for id in 24..40u64 {
            retained.place(place(id, &[2]));
        }
        assert_eq!(retained.by_identity.len(), 28);
        for id in 0..24u64 {
            if id % 2 == 0 {
                assert!(retained.reference_is_retained(&place(id, &[99])));
            } else {
                assert!(retained.reference_is_retained(&place(id, &[1])));
                assert!(!retained.reference_is_retained(&place(id, &[2])));
            }
        }
        for id in 24..40u64 {
            assert!(retained.reference_is_retained(&place(id, &[2])));
        }

        for i in 1..=20u64 {
            let p = semantic_vocabulary::PlaceId::new(i).unwrap();
            retained.frame_array(i as usize % 3, p);
            retained.frame_array(i as usize % 3, p);
        }
        assert!(retained.frame_arrays.slots.is_some());
        assert_eq!(retained.frame_arrays.entries.len(), 20);
        for i in 1..=20u64 {
            let p = semantic_vocabulary::PlaceId::new(i).unwrap();
            assert!(retained.frame_arrays.contains((i as usize % 3, p)));
            assert!(!retained.frame_arrays.contains((99, p)));
        }
    }

    #[test]
    fn view_byte_and_mutable_byte_bindings_retain_backing_storage() {
        use crate::boundary::values::{
            StructuralByteSequenceRuntimeField, StructuralFieldNamespace, TerminalStructuralValue,
        };
        use crate::storage::byte_sequences::{
            ByteSequenceView, OriginalByteArrayWindow,
            binding::{ByteOwnerHome, ByteSequenceBinding},
            storage::ByteSequenceStorage,
        };
        use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};

        let mut retained = RetainedStorage::default();
        let array_place = PlaceId::new(3).unwrap();
        let array_type = StructuralTypeId::new(1).unwrap();
        let array_referent = place(101, &[2]);
        let array = ArrayStorage {
            referent: array_referent.clone(),
            home: ArrayStorageHome::Frame {
                depth: 1,
                place: array_place,
                structural_type: array_type,
            },
        };
        let storage = ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap();
        let bytes = ByteSequenceView::new(storage).with_original_array(OriginalByteArrayWindow {
            array,
            array_type,
            offset: 0,
            length: 4,
        });
        retained.primitive_endpoint(&PrimitiveStorageEndpoint::ViewByte { bytes, index: 1 });
        assert!(retained.frame_arrays.contains((1, array_place)));
        assert!(retained.reference_is_retained(&array_referent));

        let field_parent = place(202, &[0]);
        let dummy_referent = TerminalStructuralValue {
            structural_type: StructuralTypeId::new(2).unwrap(),
            opaque_identity: 999,
            path: Vec::new(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };
        retained.byte_binding(&ByteSequenceBinding::MutableField {
            field: StructuralByteSequenceRuntimeField {
                parent: field_parent.clone(),
                namespace: StructuralFieldNamespace::Member,
                field: StructuralFieldId::new(1).unwrap(),
            },
            capacity: 16,
            parent_type: StructuralTypeId::new(2).unwrap(),
            referent: dummy_referent.clone(),
            descriptor_home: None,
        });
        assert!(retained.reference_is_retained(&field_parent));

        let storage_owner = place(303, &[]);
        retained.byte_binding(&ByteSequenceBinding::MutableOwner {
            home: ByteOwnerHome::Storage(storage_owner.clone()),
            capacity: 16,
            referent: dummy_referent,
            descriptor_home: None,
        });
        assert!(retained.retains_identity(303));
        assert!(retained.reference_is_retained(&storage_owner));
    }

    #[test]
    fn core_resident_cells_retain_structural_and_scalar_identities() {
        use crate::storage::provider_storage::core_resident::{
            CoreResidentPayload, CoreResidentStorage,
        };
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};

        let mut core_residents = CoreResidentStorage::default();
        let structural_val = TerminalStructuralValue {
            structural_type: StructuralTypeId::new(1).unwrap(),
            opaque_identity: 501,
            path: Vec::new(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };
        let scalar_home = place(502, &[]);
        core_residents
            .insert_cell(
                0x1000,
                CoreResidentPayload::Structural {
                    value: structural_val,
                    structural_type: StructuralTypeId::new(1).unwrap(),
                },
            )
            .unwrap();
        core_residents
            .insert_cell(
                0x1040,
                CoreResidentPayload::Scalar {
                    home: scalar_home.clone(),
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    ),
                },
            )
            .unwrap();

        let mut retained = RetainedStorage::default();
        core_residents.retain_storage(&mut retained);
        assert!(retained.retains_identity(501));
        assert!(retained.retains_identity(502));
        assert!(retained.reference_is_retained(&scalar_home));

        core_residents.clear_cells_in_range(0x1000, 0x40).unwrap();
        let mut retained_after_retire = RetainedStorage::default();
        core_residents.retain_storage(&mut retained_after_retire);
        assert!(!retained_after_retire.retains_identity(501));
        assert!(retained_after_retire.retains_identity(502));
    }
}
