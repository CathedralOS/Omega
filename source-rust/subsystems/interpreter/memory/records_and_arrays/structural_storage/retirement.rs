// A binding owns its allocation or borrows an exact region of one. These
// are direct obligations of the binding, never a transitive list of roots.
// Suspended frames keep their loans until a transfer changes their slot.
use crate::boundary::results::TerminalExecutionResult;
use crate::boundary::structural_inputs::byte_arrays::storage::{ArrayStorage, ArrayStorageHome};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::{CleanupContinuation, SuspendedCallResult, TerminalExecution};
use crate::engine::terminators::block_bindings::BlockBindings;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use std::ops::Range;
use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment};

use super::{StorageKey, identity_cells, prune_rows};
use crate::storage::flat_ordered_map::FlatOrderedMap;
use std::collections::VecDeque;

type ArraySlot = (usize, semantic_vocabulary::PlaceId);
#[derive(Default, PartialEq, Eq)]
pub(crate) struct StorageLoans {
    regions: VecDeque<Region>,
    arrays: VecDeque<ArraySlot>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Region {
    Whole(u64),
    Subtree(StructuralRuntimePlace),
    Projection {
        root: StructuralRuntimePlace,
        path: Vec<ReferenceOriginProjection>,
    },
    Elements {
        collection: StructuralRuntimePlace,
        start: usize,
        end: usize,
        path: Vec<ReferenceOriginProjection>,
    },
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
            Self::Elements {
                start, end, path, ..
            } => {
                let (StructuralPathSegment::FixedIndex(index), suffix) = storage.split_first()?
                else {
                    return None;
                };
                if !usize::try_from(*index).is_ok_and(|index| (*start..*end).contains(&index)) {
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
}

impl StorageLoans {
    pub(crate) fn frame_array(&mut self, depth: usize, place: semantic_vocabulary::PlaceId) {
        self.arrays.push_back((depth, place));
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

    pub(crate) fn value(&mut self, value: &TerminalStructuralValue) {
        self.regions.push_back(if value.path.is_empty() {
            Region::Whole(value.opaque_identity)
        } else {
            Region::Subtree(value.into())
        });
    }
    pub(crate) fn place_ref(&mut self, place: &StructuralRuntimePlace) {
        self.regions.push_back(if place.path.is_empty() {
            Region::Whole(place.opaque_identity)
        } else {
            Region::Subtree(place.clone())
        });
    }
    pub(crate) fn projection(
        &mut self,
        value: &TerminalStructuralValue,
        path: &[ReferenceOriginProjection],
    ) {
        if path.is_empty() {
            self.value(value);
        } else {
            self.regions.push_back(Region::Projection {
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
        self.regions.push_back(Region::Elements {
            collection: StructuralRuntimePlace::from(collection),
            start: window.start,
            end: window.end,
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
}

// Keep the allocation whole for a direct owner. When ownership is passed
// on as projections, each outstanding loan protects only its own carriers.
#[derive(Default)]
struct Allocation {
    owners: usize,
    // Multiple bindings can retain the same projection. Coverage depends on the
    // distinct regions, but each binding must release its own claim.
    borrowed: FlatOrderedMap<Region, usize>,
    fields: StorageLoans,
}

impl Allocation {
    fn ended(&self) -> bool {
        self.owners == 0 && self.borrowed.is_empty()
    }

    fn covers(&self, home: &StructuralRuntimePlace, view: bool) -> bool {
        self.owners != 0
            || self.borrowed.keys().any(|region| {
                region.selected_suffix(home).is_some_and(|suffix| {
                    suffix.is_empty()
                        || view
                            && matches!(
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

#[derive(Default)]
pub(crate) struct StorageLifetimes {
    frames: FlatOrderedMap<usize, StorageLoans>,
    // Reuse the outgoing frame's empty loan buffers on the next transfer.
    scratch: StorageLoans,
    allocations: FlatOrderedMap<u64, Allocation>,
    arrays: FlatOrderedMap<ArraySlot, usize>,
    ended: VecDeque<u64>,
    released_arrays: VecDeque<usize>,
    // The identity cursor delimits temporaries created in this transfer,
    // including values consumed without ever occupying a register.
    pub(crate) issued: u64,
}

impl StorageLifetimes {
    #[inline(always)]
    pub(crate) fn has_frame(&self, slot: usize) -> bool {
        self.frames.contains_key(&slot)
    }

    #[inline(always)]
    pub(crate) fn has_pending_releases(&self) -> bool {
        !self.ended.is_empty() || !self.released_arrays.is_empty()
    }

    /// Returns `true` when `slot` either has no recorded frame loans or holds
    /// exclusively `Region::Whole(identity)` loans (with no array loans), so
    /// replacing `slot`'s bindings with a single `Whole(identity)` preserves
    /// all allocation lifetimes without ending any allocation.
    #[inline]
    pub(crate) fn frame_holds_only_whole(&self, slot: usize, identity: u64) -> bool {
        let Some(loans) = self.frames.get(&slot) else {
            return true;
        };
        loans.arrays.is_empty()
            && !loans.regions.is_empty()
            && loans
                .regions
                .iter()
                .all(|region| *region == Region::Whole(identity))
    }

    /// Collapses duplicate `Region::Whole(identity)` loans on `slot` to a
    /// single loan after `frame_holds_only_whole(slot, identity)` succeeded.
    #[inline]
    pub(crate) fn trim_frame_to_single_whole(&mut self, slot: usize, identity: u64) {
        let Some(loans) = self.frames.get_mut(&slot) else {
            return;
        };
        if loans.regions.len() > 1 {
            let extra = loans.regions.len() - 1;
            loans.regions.truncate(1);
            let allocation = self
                .allocations
                .get_mut(&identity)
                .expect("loan has a backing");
            debug_assert!(allocation.owners > extra);
            allocation.owners -= extra;
        }
    }

    fn allocation(&mut self, id: u64) -> &mut Allocation {
        self.allocations.get_or_default(id)
    }

    fn acquire_region(&mut self, region: &Region) {
        let allocation = self.allocation(region.opaque_identity());
        if matches!(region, Region::Whole(_)) {
            allocation.owners += 1;
        } else if let Some(count) = allocation.borrowed.get_mut(region) {
            *count += 1;
        } else {
            allocation.borrowed.insert(region.clone(), 1);
        }
    }

    fn acquire_array(&mut self, slot: ArraySlot) {
        *self.arrays.get_or_default(slot) += 1;
    }

    fn acquire(&mut self, loans: &StorageLoans) {
        for region in &loans.regions {
            self.acquire_region(region);
        }
        for slot in &loans.arrays {
            self.acquire_array(*slot);
        }
    }

    fn release_region(&mut self, region: Region) {
        let identity = region.opaque_identity();
        let allocation = self
            .allocations
            .get_mut(&identity)
            .expect("loan has a backing");
        if matches!(region, Region::Whole(_)) {
            allocation.owners -= 1;
        } else {
            let count = allocation
                .borrowed
                .get_mut(&region)
                .expect("unmatched storage loan");
            *count -= 1;
            if *count == 0 {
                allocation.borrowed.remove(&region);
            }
        }
        if allocation.owners == 0 {
            self.ended.push_back(identity);
        }
    }

    fn release_array(&mut self, slot: ArraySlot) {
        let count = self.arrays.get_mut(&slot).expect("unmatched array loan");
        *count -= 1;
        if *count == 0 {
            self.arrays.remove(&slot);
            self.released_arrays.push_back(slot.0);
        }
    }

    fn release(&mut self, mut loans: StorageLoans) {
        for region in loans.regions.drain(..) {
            self.release_region(region);
        }
        for slot in loans.arrays.drain(..) {
            self.release_array(slot);
        }
        self.recycle(loans);
    }

    fn recycle(&mut self, mut loans: StorageLoans) {
        if loans.regions.capacity() > self.scratch.regions.capacity() {
            loans.regions.clear();
            self.scratch.regions = loans.regions;
        }
        if loans.arrays.capacity() > self.scratch.arrays.capacity() {
            loans.arrays.clear();
            self.scratch.arrays = loans.arrays;
        }
    }

    fn frame(&mut self, slot: usize, next: StorageLoans) {
        if next.regions.is_empty() && next.arrays.is_empty() {
            if let Some(previous) = self.frames.remove(&slot) {
                self.release(previous);
            }
            self.recycle(next);
            return;
        }
        let Some((
            region_prefix,
            region_suffix,
            array_prefix,
            array_suffix,
            previous_regions_len,
            previous_arrays_len,
        )) = self.frames.get(&slot).map(|previous| {
            let region_prefix = previous
                .regions
                .iter()
                .zip(next.regions.iter())
                .take_while(|(left, right)| *left == *right)
                .count();
            let region_suffix = previous
                .regions
                .iter()
                .skip(region_prefix)
                .rev()
                .zip(next.regions.iter().skip(region_prefix).rev())
                .take_while(|(left, right)| *left == *right)
                .count();
            let array_prefix = previous
                .arrays
                .iter()
                .zip(next.arrays.iter())
                .take_while(|(left, right)| *left == *right)
                .count();
            let array_suffix = previous
                .arrays
                .iter()
                .skip(array_prefix)
                .rev()
                .zip(next.arrays.iter().skip(array_prefix).rev())
                .take_while(|(left, right)| *left == *right)
                .count();
            (
                region_prefix,
                region_suffix,
                array_prefix,
                array_suffix,
                previous.regions.len(),
                previous.arrays.len(),
            )
        })
        else {
            self.acquire(&next);
            self.frames.insert(slot, next);
            return;
        };
        if region_prefix + region_suffix == next.regions.len()
            && previous_regions_len == next.regions.len()
            && array_prefix + array_suffix == next.arrays.len()
            && previous_arrays_len == next.arrays.len()
        {
            self.recycle(next);
            return;
        }
        let next_region_end = next.regions.len() - region_suffix;
        let next_array_end = next.arrays.len() - array_suffix;
        for region in next
            .regions
            .iter()
            .skip(region_prefix)
            .take(next_region_end - region_prefix)
        {
            self.acquire_region(region);
        }
        for slot_entry in next
            .arrays
            .iter()
            .skip(array_prefix)
            .take(next_array_end - array_prefix)
        {
            self.acquire_array(*slot_entry);
        }
        let mut previous = self.frames.insert(slot, next).expect("existing frame");
        let previous_region_end = previous.regions.len() - region_suffix;
        let previous_array_end = previous.arrays.len() - array_suffix;
        if region_prefix < previous_region_end {
            for region in previous.regions.drain(region_prefix..previous_region_end) {
                self.release_region(region);
            }
        }
        if array_prefix < previous_array_end {
            for slot_entry in previous.arrays.drain(array_prefix..previous_array_end) {
                self.release_array(slot_entry);
            }
        }
        previous.regions.clear();
        previous.arrays.clear();
        self.recycle(previous);
    }

    fn transfer_fields(&mut self, id: u64, mut loans: StorageLoans) {
        // Internal views name the same allocation. They transfer no ownership.
        loans
            .regions
            .retain(|borrowed_region| borrowed_region.opaque_identity() != id);
        if self
            .allocations
            .get(&id)
            .is_some_and(|allocation| allocation.fields == loans)
        {
            return;
        }
        if loans.regions.is_empty()
            && loans.arrays.is_empty()
            && !self.allocations.contains_key(&id)
        {
            return;
        }
        self.acquire(&loans);
        let allocation = self.allocation(id);
        let previous = std::mem::replace(&mut allocation.fields, loans);
        if allocation.owners == 0 {
            self.ended.push_back(id);
        }
        self.release(previous);
    }
}

impl TerminalExecution<'_> {
    #[inline(always)]
    pub(crate) fn may_have_descriptor_cells(&self) -> bool {
        !self.reference_referents.is_empty()
            || !self.structural_element_view_fields.is_empty()
            || self.structural_primitive_storage.may_have_residents()
            || self.structural_scalar_fields.may_have_residents()
            || self.byte_storage_may_have_residents
    }

    #[inline]
    pub(crate) fn mark_retired_storage_dirty_if_needed(&mut self) {
        if self.scalar_array_values.has_retired() {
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
        let identity = value.opaque_identity;
        if self.is_permanently_retained_entry_root_parts(identity, &value.path) {
            return false;
        }
        let identity_has_descriptor = (!self.reference_referents.is_empty()
            && super::identity_has_cells(&self.reference_referents, identity))
            || (!self.structural_element_view_fields.is_empty()
                && super::identity_has_cells(&self.structural_element_view_fields, identity))
            || (self.structural_primitive_storage.may_have_residents()
                && super::identity_has_cells(&self.structural_primitive_storage, identity))
            || (self.structural_scalar_fields.may_have_residents()
                && super::identity_has_cells(&self.structural_scalar_fields, identity))
            || (self.byte_storage_may_have_residents
                && !self.structural_byte_storage.is_empty()
                && super::identity_has_cells(&self.structural_byte_storage, identity));
        if !identity_has_descriptor {
            return false;
        }
        let root = StructuralRuntimePlace::from(value);
        self.descriptor_cells_exist(&root)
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

    #[inline]
    fn is_permanently_retained_entry_root_parts(
        &self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> bool {
        self.borrowed_entry_storage.iter().any(|(_, _, value)| {
            value.opaque_identity == opaque_identity && path.starts_with(&value.path)
        }) || self.private_entry_ram.iter().any(|original| {
            original.allocation.opaque_identity == opaque_identity
                && path.starts_with(&original.allocation.path)
        })
    }

    pub(crate) fn end_binding_lifetimes(&mut self, continuation: Option<&CleanupContinuation>) {
        self.transfer_storage(continuation, None);
    }

    pub(crate) fn transfer_successor_storage(&mut self, bindings: &BlockBindings) {
        self.transfer_storage(None, Some(bindings));
    }

    #[inline(always)]
    pub(crate) fn has_pending_storage_transfers(&self) -> bool {
        self.local_structural_identities.cursor() != Some(self.storage_lifetimes.issued)
            || self.call_stack.has_changed_slots()
            || self.core_residents.has_ownership_transfers()
            || self.reference_referents.has_changed_owners()
            || self.structural_element_view_fields.has_changed_owners()
            || self.structural_byte_sequence_fields.has_changed_owners()
            || self.structural_byte_descriptors.has_changed_owners()
            || self.scalar_array_values.has_retired()
            || self.storage_lifetimes.has_pending_releases()
    }

    /// Published loans account for other frames. Check the current bindings
    /// separately because they may have changed since the last transfer.
    pub(crate) fn exclusive_move_roots(
        &self,
        source: semantic_vocabulary::PlaceId,
        from: u64,
        destination: semantic_vocabulary::PlaceId,
        to: u64,
    ) -> bool {
        if from == to
            || self.call_stack.has_changed_slots()
            || self.core_residents.has_ownership_transfers()
        {
            return false;
        }
        // With only the two distinct operands there is no other active binding.
        if self.structural_values.len() > 2
            && self.structural_values.iter().any(|(&place, value)| {
                (place != source && value.opaque_identity == from)
                    || (place != destination && value.opaque_identity == to)
            })
        {
            return false;
        }
        let life = &self.storage_lifetimes;
        let active = life.frames.get(&self.call_stack.current());
        [from, to].into_iter().all(|id| {
            self.local_structural_identities.owns_allocated(id)
                && match life.allocations.get(&id) {
                    Some(allocation) => {
                        allocation.owners == 1
                            && allocation.borrowed.is_empty()
                            && active
                                .is_some_and(|loans| loans.regions.contains(&Region::Whole(id)))
                    }
                    // Only temporaries minted since the last transfer may
                    // legitimately have no published owner yet.
                    None => id >= life.issued,
                }
        })
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn settle_storage_transfers(&mut self) {
        if self.awaiting_effect.is_none() {
            self.transfer_storage(None, None);
        }
    }

    fn descriptor_loans(&self, id: u64) -> StorageLoans {
        let mut held = StorageLoans::default();
        for (_, reference) in identity_cells(&self.reference_referents, id) {
            held.reference(reference);
        }
        for (_, binding) in identity_cells(&self.structural_byte_sequence_fields, id) {
            held.byte_binding(binding);
        }
        for (_, binding) in identity_cells(&self.structural_byte_descriptors, id) {
            held.byte_binding(binding);
        }
        for (_, view) in identity_cells(&self.structural_element_view_fields, id) {
            view.retain_storage(&mut held);
        }
        held
    }

    fn release_allocation(&mut self, id: u64) {
        let home = StructuralRuntimePlace::identity_start(id);
        self.structural_scalar_fields.prune(&home);
        self.structural_primitive_storage.prune(&home);
        prune_rows(&mut self.array_initialization.rows, &home);
        prune_rows(&mut self.structural_cases, &home);
        prune_rows(&mut self.structural_host_atoms, &home);
        prune_rows(&mut self.provider_storage.completed_profiles, &home);
        prune_rows(&mut self.structural_byte_storage, &home);
        prune_rows(&mut self.structural_byte_sequence_fields, &home);
        prune_rows(&mut self.structural_byte_descriptors, &home);
        prune_rows(&mut self.structural_element_view_fields, &home);
        prune_rows(&mut self.reference_referents, &home);
        prune_rows(&mut self.package_owner_storage, &home);
    }

    fn release_unborrowed_fields(&mut self, id: u64) {
        let allocation = self
            .storage_lifetimes
            .allocations
            .get(&id)
            .expect("outstanding projection");
        self.reference_referents
            .remove_matching_in_range(super::identity_bounds(id), |place, _| {
                !allocation.covers(place, false)
            });
        self.structural_element_view_fields
            .remove_matching_in_range(super::identity_bounds(id), |place, _| {
                !allocation.covers(place, true)
            });
        self.structural_byte_descriptors
            .remove_matching_in_range(super::identity_bounds(id), |place, _| {
                !allocation.covers(place, false)
            });
        self.structural_byte_sequence_fields
            .remove_matching_in_range(super::identity_bounds(id), |field, _| {
                !allocation.borrowed.keys().any(|region| {
                    // A byte field may be the backing of a deeper projection.
                    region.root().path.starts_with(&field.parent.path)
                        || region.selected_suffix(&field.parent).is_some()
                })
            });
    }

    fn transfer_storage(
        &mut self,
        continuation: Option<&CleanupContinuation>,
        bindings: Option<&BlockBindings>,
    ) {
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

        let life = &mut self.storage_lifetimes;
        let active = self.call_stack.current();
        while let Some(slot) = self.call_stack.take_changed_slot() {
            if slot == active {
                continue;
            }
            let mut retained = std::mem::take(&mut life.scratch);
            if let Some(frame) = self.call_stack.get(slot) {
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

            life.frame(slot, retained);
        }

        let mut retained = std::mem::take(&mut life.scratch);
        self.owned_activations.retain_storage(&mut retained);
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

        for place in self
            .structural_primitive_entry_places
            .values()
            .chain(self.original_storage_roots.keys())
            .chain(self.component_byte_arrays.keys())
            .chain(self.component_lent_host_atoms.keys())
            .chain(self.provider_storage.descriptors.keys())
            .chain(self.activation_storage.owners.keys())
        {
            retained.place_ref(place);
        }
        life.frame(active, retained);
        for (id, acquired) in self.core_residents.ownership_transfers() {
            let allocation = life.allocation(id);
            if acquired {
                allocation.owners += 1;
            } else {
                allocation.owners -= 1;
                if allocation.owners == 0 {
                    life.ended.push_back(id);
                }
            }
        }
        // Install all incoming and moved loans before releasing any rows.
        let mut fields = Vec::new();
        self.reference_referents.drain_changed_owners(&mut fields);
        self.structural_element_view_fields
            .drain_changed_owners(&mut fields);
        self.structural_byte_sequence_fields
            .drain_changed_owners(&mut fields);
        self.structural_byte_descriptors
            .drain_changed_owners(&mut fields);
        fields.sort_unstable();
        fields.dedup();
        for id in fields {
            self.storage_lifetimes
                .transfer_fields(id, self.descriptor_loans(id));
        }

        if let Some(next) = self.local_structural_identities.cursor() {
            for id in self.storage_lifetimes.issued..next {
                if !self.storage_lifetimes.allocations.contains_key(&id)
                    && self.local_structural_identities.owns_allocated(id)
                {
                    self.release_allocation(id);
                }
            }
            self.storage_lifetimes.issued = next;
        }
        while let Some(id) = self.storage_lifetimes.ended.pop_front() {
            if let Some(allocation) = self.storage_lifetimes.allocations.get(&id)
                && !allocation.ended()
            {
                if allocation.owners == 0 {
                    self.release_unborrowed_fields(id);
                    self.storage_lifetimes
                        .transfer_fields(id, self.descriptor_loans(id));
                }
                continue;
            }
            if let Some(allocation) = self.storage_lifetimes.allocations.remove(&id)
                && (!allocation.fields.regions.is_empty() || !allocation.fields.arrays.is_empty())
            {
                self.storage_lifetimes.release(allocation.fields);
            }
            if self.local_structural_identities.owns_allocated(id) {
                self.release_allocation(id);
            }
        }

        let life = &mut self.storage_lifetimes;
        if self.scalar_array_values.has_retired() {
            self.scalar_array_values
                .release_unborrowed(|place| life.arrays.contains_key(&(active, place)));
        }
        while let Some(slot) = life.released_arrays.pop_front() {
            if slot != active
                && let Some(frame) = self.call_stack.get_mut(slot)
            {
                frame
                    .scalar_array_values
                    .release_unborrowed(|place| life.arrays.contains_key(&(slot, place)));
            }
        }
        self.retired_storage_dirty = false;
    }
}

#[cfg(test)]
mod tests;
