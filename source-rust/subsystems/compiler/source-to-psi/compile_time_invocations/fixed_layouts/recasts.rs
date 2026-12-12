//! A borrow checks geometry at the original place and at its destination.
//! Follow only the storage that composes those representations.

use crate::source_state::TypedTrees;
use crate::source_state::data::DataMember;
use crate::source_state::layout_storage::LayoutStorageArguments;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

#[derive(Default)]
pub(super) struct RecastStorageScratch {
    pending: Vec<TypeReferenceHandle>,
    visited_overflow: Vec<(u32, u32)>,
}

const INLINE_VISITED_CAP: usize = 8;

pub(super) fn for_each_storage(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
    scratch: &mut RecastStorageScratch,
    mut on_storage: impl FnMut(LayoutStorageArguments),
) {
    scratch.pending.clear();
    scratch.visited_overflow.clear();
    let mut current = Some(reference);
    let mut inline_visited = [(0u32, 0u32); INLINE_VISITED_CAP];
    let mut inline_len = 0usize;
    while let Some(reference) = current.take().or_else(|| scratch.pending.pop()) {
        let reference = typed
            .type_reference_table
            .unconstrained_type_reference(reference);
        let key = (reference.arena_index(), reference.generation());
        if scratch.visited_overflow.is_empty() {
            if inline_visited[..inline_len].contains(&key) {
                continue;
            }
            if inline_len < INLINE_VISITED_CAP {
                inline_visited[inline_len] = key;
                inline_len += 1;
            } else {
                scratch.visited_overflow.extend_from_slice(&inline_visited);
                scratch.visited_overflow.sort_unstable();
                match scratch.visited_overflow.binary_search(&key) {
                    Ok(_) => continue,
                    Err(pos) => scratch.visited_overflow.insert(pos, key),
                }
            }
        } else {
            match scratch.visited_overflow.binary_search(&key) {
                Ok(_) => continue,
                Err(pos) => scratch.visited_overflow.insert(pos, key),
            }
        }
        if let Some(storage) = typed.layout_storage_arguments(reference) {
            if super::storage_can_be_planned(typed, storage) {
                on_storage(storage);
                current = Some(storage.semantic_type);
            }
            continue;
        }
        match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::FixedArray { element_type, .. } => current = Some(*element_type),
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                if let Some(data) = typed.closed_data_definition(reference) {
                    let mut last_member = None;
                    for member in typed.data_members(data) {
                        match member {
                            DataMember::Field(field) if !field.relevance.is_erased() => {
                                if let Some(prev) = last_member.replace(field.type_reference) {
                                    scratch.pending.push(prev);
                                }
                            }
                            DataMember::Variant(case) => {
                                for field in typed.data_payload_fields(case) {
                                    if !field.relevance.is_erased()
                                        && let Some(prev) =
                                            last_member.replace(field.type_reference)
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
