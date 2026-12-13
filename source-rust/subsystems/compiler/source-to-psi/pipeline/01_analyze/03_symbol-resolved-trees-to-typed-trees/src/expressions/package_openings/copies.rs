//! Storage openings and witness equalities that hold on the current control path.
use super::*;

mod assignment;
mod history;
pub(super) use assignment::Assignment;
pub(super) use history::CopyHistory;
use history::CopyPoint;

const LIVE_OPENINGS_INLINE_THRESHOLD: usize = 16;

fn live_key_hash<K: std::hash::Hash>(key: &K) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

fn place_live_slot<K: Copy + std::hash::Hash>(
    slots: &mut [Option<usize>],
    key: K,
    entry_index: usize,
) {
    let mask = slots.len() - 1;
    let mut slot_position = live_key_hash(&key) & mask;
    while slots[slot_position].is_some() {
        slot_position = (slot_position + 1) & mask;
    }
    slots[slot_position] = Some(entry_index);
}

fn rebuild_live_slots<K: Copy + std::hash::Hash>(items: &[K], slots: &mut Vec<Option<usize>>) {
    if items.len() <= LIVE_OPENINGS_INLINE_THRESHOLD {
        slots.clear();
        return;
    }
    let capacity = items
        .len()
        .saturating_mul(2)
        .max(LIVE_OPENINGS_INLINE_THRESHOLD * 2)
        .next_power_of_two();
    let mut next_slots = vec![None; capacity];
    for (entry_index, &item) in items.iter().enumerate() {
        place_live_slot(&mut next_slots, item, entry_index);
    }
    *slots = next_slots;
}

fn contains_live_item<K: Copy + Eq + std::hash::Hash>(
    items: &[K],
    slots: &[Option<usize>],
    target: K,
) -> bool {
    if slots.is_empty() {
        return items.contains(&target);
    }
    let mask = slots.len() - 1;
    let mut slot_position = live_key_hash(&target) & mask;
    while let Some(entry_index) = slots[slot_position] {
        if items[entry_index] == target {
            return true;
        }
        slot_position = (slot_position + 1) & mask;
    }
    false
}

fn record_live_item<K: Copy + Eq + std::hash::Hash>(
    items: &mut Vec<K>,
    slots: &mut Vec<Option<usize>>,
    item: K,
) {
    if contains_live_item(items, slots, item) {
        return;
    }
    let entry_index = items.len();
    items.push(item);
    let item_count = items.len();
    if item_count <= LIVE_OPENINGS_INLINE_THRESHOLD {
        return;
    }
    if slots.is_empty() {
        rebuild_live_slots(items, slots);
    } else if item_count.saturating_mul(4) >= slots.len().saturating_mul(3) {
        let capacity = slots.len().saturating_mul(2);
        let mut next_slots = vec![None; capacity];
        for (existing_index, &existing) in items.iter().enumerate() {
            place_live_slot(&mut next_slots, existing, existing_index);
        }
        *slots = next_slots;
    } else {
        place_live_slot(slots, item, entry_index);
    }
}

#[derive(Clone, Default)]
pub(super) struct LiveOpenings {
    pub(super) openings: Vec<PackageOpeningHandle>,
    opening_slots: Vec<Option<usize>>,
    pub(super) names: Vec<SymbolHandle>,
    name_slots: Vec<Option<usize>>,
    pub(super) copies: CopyPoint,
}

impl LiveOpenings {
    pub(super) fn with_names(names: Vec<SymbolHandle>) -> Self {
        let mut name_slots = Vec::new();
        rebuild_live_slots(&names, &mut name_slots);
        Self {
            openings: Vec::new(),
            opening_slots: Vec::new(),
            names,
            name_slots,
            copies: CopyPoint::default(),
        }
    }

    pub(super) fn contains_opening(&self, opening: PackageOpeningHandle) -> bool {
        contains_live_item(&self.openings, &self.opening_slots, opening)
    }

    pub(super) fn insert_opening(&mut self, opening: PackageOpeningHandle) {
        record_live_item(&mut self.openings, &mut self.opening_slots, opening);
    }

    pub(super) fn retain_openings(&mut self, predicate: impl FnMut(&PackageOpeningHandle) -> bool) {
        let before_len = self.openings.len();
        self.openings.retain(predicate);
        if self.openings.len() != before_len {
            rebuild_live_slots(&self.openings, &mut self.opening_slots);
        }
    }

    pub(super) fn contains_name(&self, symbol: SymbolHandle) -> bool {
        contains_live_item(&self.names, &self.name_slots, symbol)
    }

    pub(super) fn insert_name(&mut self, symbol: SymbolHandle) {
        record_live_item(&mut self.names, &mut self.name_slots, symbol);
    }

    pub(super) fn retain_names(&mut self, predicate: impl FnMut(&SymbolHandle) -> bool) {
        let before_len = self.names.len();
        self.names.retain(predicate);
        if self.names.len() != before_len {
            rebuild_live_slots(&self.names, &mut self.name_slots);
        }
    }

    pub(super) fn retain_common(&mut self, other: &Self, history: &mut CopyHistory) {
        self.retain_openings(|&opening| other.contains_opening(opening));
        self.retain_names(|&name| other.contains_name(name));
        self.copies = history.join(self.copies, other.copies);
    }
}

pub(super) fn stable_subject(
    program: &TypedTrees,
    state: &State,
    subject: &PackageSubject,
) -> Option<PackageSubject> {
    let backed = backing(program, state, subject)?;
    backed
        .steps
        .iter()
        .all(|step| !matches!(step, PackageSubjectStep::IndexBinding(_)))
        .then_some(backed)
}

/// Assignments and local declarations transfer the same witness relation.
pub(super) fn value_copy(
    program: &TypedTrees,
    state: &State,
    statement: &StatementNode,
) -> Option<Assignment> {
    let (ty, value, destination) = match statement {
        StatementNode::LocalData(local) => (
            local.type_reference,
            local.ordinary_value_initializer()?,
            bound_subject(local.symbol),
        ),
        StatementNode::Assignment(assignment) => (
            crate::types::typing_queries::declared_place_type(program, state, assignment.target)
                .ok()?,
            assignment.value,
            stable_subject(program, state, &package_place(program, assignment.target)?)?,
        ),
        _ => return None,
    };
    let types = &program.type_reference_table;
    if !types.contains_type_reference(ty) {
        return None;
    }
    // An enclosing array or record can transfer a package at one of its
    // member paths even when the outer declaration has no hidden parameter.
    let base = types.unconstrained_type_reference(ty);
    let aggregate = match types.type_reference(base) {
        TypeReferenceNode::FixedArray { .. } => true,
        _ => types
            .type_head_symbol(base)
            .and_then(|head| program.unique_data_definition_by_symbol(head))
            .is_some_and(|data| {
                !data.package_parameters.is_empty()
                    || program.stored_data_fields(data).next().is_some()
            }),
    };
    if !aggregate
        || program.stored_value_multiplicity(ty) != language_core::Multiplicity::Unrestricted
    {
        return None;
    }
    Assignment::from_value(program, value, destination)
}

#[cfg(test)]
mod tests;
