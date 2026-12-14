//! A borrow checks geometry at the original place and at its destination.
//! Follow only the storage that composes those representations.

use crate::source_state::TypedTrees;
use crate::source_state::data::DataMember;
use crate::source_state::layout_storage::LayoutStorageArguments;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

#[derive(Default)]
pub(super) struct RecastStorageScratch {
    pending: Vec<(TypeReferenceHandle, Option<SymbolHandle>)>,
    visited_entries: Vec<(u32, u32)>,
    visited_slots: Vec<Option<usize>>,
}

const INLINE_VISITED_CAP: usize = 16;

fn visited_reference_hash(reference_key: (u32, u32)) -> u64 {
    let packed = ((reference_key.0 as u64) << 32) | (reference_key.1 as u64);
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, packed)
}

impl RecastStorageScratch {
    fn reset(&mut self) {
        self.pending.clear();
        if !self.visited_entries.is_empty() {
            self.visited_entries.clear();
            self.visited_slots.fill(None);
        }
    }

    fn rebuild_visited_slots(&mut self, slot_count: usize) {
        self.visited_slots.clear();
        self.visited_slots.resize(slot_count, None);
        let slot_mask = slot_count - 1;
        for (entry_index, reference_key) in self.visited_entries.iter().copied().enumerate() {
            let mut slot_position = (visited_reference_hash(reference_key) as usize) & slot_mask;
            while self.visited_slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            self.visited_slots[slot_position] = Some(entry_index);
        }
    }

    fn insert_overflow_entry(&mut self, reference_key: (u32, u32)) -> bool {
        let slot_mask = self.visited_slots.len() - 1;
        let mut slot_position = (visited_reference_hash(reference_key) as usize) & slot_mask;
        while let Some(entry_index) = self.visited_slots[slot_position] {
            if self.visited_entries[entry_index] == reference_key {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        let entry_index = self.visited_entries.len();
        self.visited_entries.push(reference_key);
        if self.visited_entries.len() * 2 >= self.visited_slots.len() {
            let next_slot_count = (self.visited_slots.len() * 2).max(64);
            self.rebuild_visited_slots(next_slot_count);
        } else {
            self.visited_slots[slot_position] = Some(entry_index);
        }
        true
    }

    fn promote_and_insert(
        &mut self,
        inline_visited: &[(u32, u32); INLINE_VISITED_CAP],
        reference_key: (u32, u32),
    ) -> bool {
        self.visited_entries.extend_from_slice(inline_visited);
        let initial_slot_count = self.visited_slots.len().max(64);
        self.rebuild_visited_slots(initial_slot_count);
        self.insert_overflow_entry(reference_key)
    }
}

pub(super) fn for_each_storage(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
    scratch: &mut RecastStorageScratch,
    mut on_storage: impl FnMut(LayoutStorageArguments, Option<SymbolHandle>),
) {
    scratch.reset();
    let mut current = Some((reference, None));
    let mut inline_visited = [(0u32, 0u32); INLINE_VISITED_CAP];
    let mut inline_len = 0usize;
    while let Some((reference, containing_data)) = current.take().or_else(|| scratch.pending.pop())
    {
        let reference = typed
            .type_reference_table
            .unconstrained_type_reference(reference);
        let reference_key = (reference.arena_index(), reference.generation());
        if scratch.visited_entries.is_empty() {
            if inline_visited[..inline_len].contains(&reference_key) {
                continue;
            }
            if inline_len < INLINE_VISITED_CAP {
                inline_visited[inline_len] = reference_key;
                inline_len += 1;
            } else if !scratch.promote_and_insert(&inline_visited, reference_key) {
                continue;
            }
        } else if !scratch.insert_overflow_entry(reference_key) {
            continue;
        }
        if let Some(storage) = typed.layout_storage_arguments(reference) {
            if super::storage_can_be_planned(typed, storage) {
                on_storage(storage, containing_data);
                current = Some((storage.semantic_type, None));
            }
            continue;
        }
        match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::FixedArray { element_type, .. } => {
                current = Some((*element_type, containing_data))
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                if let Some(data) = typed.closed_data_definition(reference) {
                    let data_holder = Some(data.symbol);
                    let mut last_member = None;
                    for member in typed.data_members(data) {
                        match member {
                            DataMember::Field(field) if !field.relevance.is_erased() => {
                                if let Some(prev) =
                                    last_member.replace((field.type_reference, data_holder))
                                {
                                    scratch.pending.push(prev);
                                }
                            }
                            DataMember::Variant(case) => {
                                for field in typed.data_payload_fields(case) {
                                    if !field.relevance.is_erased()
                                        && let Some(prev) =
                                            last_member.replace((field.type_reference, data_holder))
                                    {
                                        scratch.pending.push(prev);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    current = last_member;
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod recast_scratch_tests {
    use super::*;

    #[test]
    fn recast_visited_scratch_promotes_rehashes_and_resets_without_stale_hits() {
        let mut scratch = RecastStorageScratch::default();
        let mut inline_visited = [(0u32, 0u32); INLINE_VISITED_CAP];
        for step in 0u32..(INLINE_VISITED_CAP as u32) {
            inline_visited[step as usize] = (step, 1);
        }
        assert!(scratch.promote_and_insert(&inline_visited, (100, 1)));
        assert!(!scratch.insert_overflow_entry((100, 1)));
        assert!(!scratch.insert_overflow_entry((0, 1)));
        for step in 101u32..140u32 {
            assert!(scratch.insert_overflow_entry((step, 2)));
            assert!(!scratch.insert_overflow_entry((step, 2)));
        }
        let retained_capacity = scratch.visited_slots.len();
        assert!(retained_capacity >= 128);

        scratch.reset();
        assert!(scratch.visited_entries.is_empty());
        assert_eq!(scratch.visited_slots.len(), retained_capacity);
        assert!(scratch.promote_and_insert(&inline_visited, (100, 1)));
    }
}
