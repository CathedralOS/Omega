// Summarizes which scalar formals, borrowed storage inputs, or expired locals
// contribute to a callee's normally returned address via a call-graph fixpoint.

use super::returned_storage::StorageInput;
use super::{AddressCall, AddressDefinition, Position, ReturnedStorage, trace_local};
use arena::IdSet;
use semantic_vocabulary::{MachineId, ValueId};
use std::collections::VecDeque;
use terminal_psi::{StructuralArgument, StructuralPathSegment};

pub struct AddressReturnBody {
    formals: Vec<ValueId>,
    results: Vec<ValueId>,
    definitions: Vec<(ValueId, AddressDefinition<ReturnedStorage>)>,
}

impl AddressReturnBody {
    pub fn new(
        formals: Vec<ValueId>,
        results: Vec<ValueId>,
        mut definition: impl FnMut(ValueId) -> AddressDefinition<StructuralArgument>,
        mut storage: impl FnMut(&StructuralArgument, Position) -> ReturnedStorage,
    ) -> Self {
        let mut pending = results.clone();
        let mut visited = IdSet::new();
        let mut definitions = Vec::new();
        while let Some(value) = pending.pop() {
            if !visited.insert(value) {
                continue;
            }
            let step = match definition(value) {
                AddressDefinition::Parameter => AddressDefinition::Parameter,
                AddressDefinition::Forward(input) => {
                    pending.push(input);
                    AddressDefinition::Forward(input)
                }
                AddressDefinition::Adjust(left, right) => {
                    pending.extend([left, right]);
                    AddressDefinition::Adjust(left, right)
                }
                AddressDefinition::Incoming(inputs) => {
                    pending.extend(inputs.iter().flatten());
                    AddressDefinition::Incoming(inputs)
                }
                AddressDefinition::Call(call) => {
                    pending.extend(&call.scalars);
                    AddressDefinition::Call(AddressCall {
                        callee: call.callee,
                        scalars: call.scalars,
                        storage: call
                            .storage
                            .iter()
                            .map(|source| storage(source, call.at))
                            .collect(),
                        at: call.at,
                    })
                }
                AddressDefinition::Storage(source, at) => {
                    AddressDefinition::Storage(storage(&source, at), at)
                }
                AddressDefinition::Opaque => AddressDefinition::Opaque,
            };
            definitions.push((value, step));
        }
        if definitions.len() > 1 && !definitions.is_sorted_by_key(|&(id, _)| id) {
            definitions.sort_unstable_by_key(|&(id, _)| id);
        }
        Self {
            formals,
            results,
            definitions,
        }
    }

    fn inputs(&self, summaries: &ReturnSources) -> ReturnInputs {
        let mut parameters = Vec::new();
        let mut exact = true;
        let mut storage = Vec::new();
        let mut expired = false;
        let mut opaque = self.results.is_empty();
        for &result in &self.results {
            let origin = trace_local(
                result,
                |id| {
                    self.definitions
                        .binary_search_by_key(&id, |&(key, _)| key)
                        .ok()
                        .map(|definition_index| self.definitions[definition_index].1.clone())
                        .unwrap_or(AddressDefinition::Opaque)
                },
                |call| {
                    ReturnInputs::substitute(
                        summaries.summary(call.callee),
                        call,
                        ReturnedStorage::project,
                    )
                },
            );
            opaque |= origin.opaque;
            expired |= origin.expired;
            for source in origin.sources {
                match source {
                    ReturnedStorage::Borrowed {
                        ordinal,
                        path,
                        exact: precise,
                    } => {
                        exact &= precise;
                        exact &= StorageInput::join(&mut storage, ordinal, path)
                    }
                    ReturnedStorage::Local => expired = true,
                    ReturnedStorage::Opaque => opaque = true,
                }
            }
            exact &= origin.exact;
            for formal in origin.parameters {
                match self.formals.iter().position(|&id| id == formal) {
                    Some(index) => {
                        if parameters.last().is_some_and(|&last| last < index) {
                            parameters.push(index);
                        } else if let Err(insert_index) = parameters.binary_search(&index) {
                            parameters.insert(insert_index, index);
                        }
                    }
                    None => opaque = true,
                }
            }
        }
        ReturnInputs {
            exact: exact && !opaque && !expired && parameters.len() + storage.len() == 1,
            storage,
            expired,
            opaque,
            parameters,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ReturnInputs {
    storage: Vec<StorageInput>,
    expired: bool,
    parameters: Vec<usize>,
    exact: bool,
    opaque: bool,
}

pub(super) struct ReturnedActuals<S> {
    pub values: Vec<ValueId>,
    pub storage: Vec<S>,
    pub exact: bool,
    pub opaque: bool,
    pub expired: bool,
}

impl ReturnInputs {
    fn substitute<S>(
        summary: Option<&Self>,
        call: &AddressCall<S>,
        project: impl Fn(&S, &[StructuralPathSegment]) -> S,
    ) -> ReturnedActuals<S> {
        let mut actuals = ReturnedActuals {
            values: Vec::new(),
            storage: Vec::new(),
            exact: false,
            opaque: true,
            expired: false,
        };
        if let Some(summary) = summary {
            actuals.exact = summary.exact;
            actuals.opaque = summary.opaque;
            actuals.expired = summary.expired;
            for &ordinal in &summary.parameters {
                match call.scalars.get(ordinal) {
                    Some(value) => actuals.values.push(*value),
                    None => {
                        actuals.opaque = true;
                        actuals.exact = false;
                    }
                }
            }
            for input in &summary.storage {
                match call.storage.get(input.ordinal) {
                    Some(source) => actuals.storage.push(project(source, &input.path)),
                    None => {
                        actuals.opaque = true;
                        actuals.exact = false;
                    }
                }
            }
        }
        actuals
    }
}

const RETURN_SUMMARY_INLINE_LIMIT: usize = 16;
const EMPTY_RETURN_SUMMARY_SLOT: u32 = u32::MAX;

#[inline]
fn return_machine_hash(machine: MachineId) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(machine.get())
}

#[derive(Default)]
pub(super) struct ReturnSources {
    summaries: Vec<(MachineId, ReturnInputs)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl ReturnSources {
    fn encode_slot(row_position: usize) -> u32 {
        u32::try_from(row_position)
            .ok()
            .filter(|&slot| slot != EMPTY_RETURN_SUMMARY_SLOT)
            .expect("ReturnSources row index fits in u32 slot")
    }

    fn find_summary_position(&self, machine: MachineId) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (return_machine_hash(machine) as usize) & mask;
            loop {
                let slot_value = slots[slot_position];
                if slot_value == EMPTY_RETURN_SUMMARY_SLOT {
                    return None;
                }
                let row_position = slot_value as usize;
                if self.summaries[row_position].0 == machine {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.summaries
                .iter()
                .position(|(candidate, _)| *candidate == machine)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_RETURN_SUMMARY_SLOT; slot_count];
        let mask = slot_count - 1;
        for (row_position, (candidate, _)) in self.summaries.iter().enumerate() {
            let mut slot_position = (return_machine_hash(*candidate) as usize) & mask;
            while slots[slot_position] != EMPTY_RETURN_SUMMARY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(row_position);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn index_new_summary(&mut self, row_position: usize) {
        if let Some(slots) = &mut self.slots {
            if self.summaries.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let slots = std::sync::Arc::get_mut(slots).expect("ReturnSources slots uniquely owned");
            let mask = slots.len() - 1;
            let mut slot_position =
                (return_machine_hash(self.summaries[row_position].0) as usize) & mask;
            while slots[slot_position] != EMPTY_RETURN_SUMMARY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(row_position);
        } else if self.summaries.len() > RETURN_SUMMARY_INLINE_LIMIT {
            let initial_slot_count = (self.summaries.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    fn summary(&self, machine: MachineId) -> Option<&ReturnInputs> {
        let row_position = self.find_summary_position(machine)?;
        Some(&self.summaries[row_position].1)
    }

    fn upsert_summary(&mut self, machine: MachineId, summary: ReturnInputs) -> bool {
        if let Some(row_position) = self.find_summary_position(machine) {
            if self.summaries[row_position].1 == summary {
                return false;
            }
            self.summaries[row_position].1 = summary;
            return true;
        }
        let row_position = self.summaries.len();
        self.summaries.push((machine, summary));
        self.index_new_summary(row_position);
        true
    }
}

enum InWorkSet {
    Inline(u128),
    Heap(Vec<bool>),
}

impl InWorkSet {
    fn all_set(len: usize) -> Self {
        if len <= 128 {
            let mask = if len == 128 {
                u128::MAX
            } else {
                (1u128 << len) - 1
            };
            Self::Inline(mask)
        } else {
            Self::Heap(vec![true; len])
        }
    }

    #[inline]
    fn clear(&mut self, index: usize) {
        match self {
            Self::Inline(bits) => *bits &= !(1u128 << index),
            Self::Heap(flags) => flags[index] = false,
        }
    }

    #[inline]
    fn mark_if_absent(&mut self, index: usize) -> bool {
        match self {
            Self::Inline(bits) => {
                let bit = 1u128 << index;
                if (*bits & bit) != 0 {
                    false
                } else {
                    *bits |= bit;
                    true
                }
            }
            Self::Heap(flags) => {
                if flags[index] {
                    false
                } else {
                    flags[index] = true;
                    true
                }
            }
        }
    }
}

impl ReturnSources {
    pub(super) fn actuals(
        &mut self,
        call: &AddressCall<StructuralArgument>,
        body: &mut impl FnMut(MachineId) -> Option<AddressReturnBody>,
    ) -> ReturnedActuals<StructuralArgument> {
        let callee = call.callee;
        if self.summary(callee).is_none() {
            let mut visited = IdSet::new();
            let mut bodies = Vec::new();
            let mut edges = Vec::new();
            let mut discover = vec![callee];
            while let Some(id) = discover.pop() {
                if !visited.insert(id) || self.summary(id).is_some() {
                    continue;
                }
                let Some(machine) = body(id) else {
                    continue;
                };
                for (_, step) in &machine.definitions {
                    if let AddressDefinition::Call(call) = step {
                        edges.push((call.callee, id));
                        discover.push(call.callee);
                    }
                }
                bodies.push((id, machine));
            }
            let body_count = bodies.len();
            if body_count == 0 {
                // No newly discovered bodies to summarize.
            } else if edges.is_empty() {
                // Leaf / acyclic batch: one pass with zero graph or queue allocations.
                for (id, machine) in &bodies {
                    let summary = machine.inputs(self);
                    self.upsert_summary(*id, summary);
                }
            } else if body_count == 1 {
                // Single-body fast path: iterate directly on self-recursion without CSR/queue.
                let (id, machine) = &bodies[0];
                let self_recursive = edges
                    .iter()
                    .any(|&(target, caller)| target == *id && caller == *id);
                if self_recursive {
                    loop {
                        let summary = machine.inputs(self);
                        if !self.upsert_summary(*id, summary) {
                            break;
                        }
                    }
                } else {
                    let summary = machine.inputs(self);
                    self.upsert_summary(*id, summary);
                }
            } else {
                if !bodies.is_sorted_by_key(|&(id, _)| id) {
                    bodies.sort_unstable_by_key(|&(id, _)| id);
                }
                if edges.len() > 1 && !edges.windows(2).all(|pair| pair[0] < pair[1]) {
                    edges.sort_unstable();
                    edges.dedup();
                }
                // Pre-index caller body rows per callee body row in a flat CSR so
                // fixpoint propagation avoids binary searching `bodies` on each revisit.
                let mut caller_offsets = vec![0usize; body_count + 1];
                let mut resolved_edges = Vec::with_capacity(edges.len());
                for &(target_id, caller_id) in &edges {
                    if let (Ok(target_row), Ok(caller_row)) = (
                        bodies.binary_search_by_key(&target_id, |&(key, _)| key),
                        bodies.binary_search_by_key(&caller_id, |&(key, _)| key),
                    ) {
                        caller_offsets[target_row + 1] += 1;
                        resolved_edges.push((target_row, caller_row));
                    }
                }
                if resolved_edges.is_empty() {
                    for (id, machine) in &bodies {
                        let summary = machine.inputs(self);
                        self.upsert_summary(*id, summary);
                    }
                } else {
                    for row_index in 0..body_count {
                        caller_offsets[row_index + 1] += caller_offsets[row_index];
                    }
                    // Zero-scratch in-place CSR scatter: advance `caller_offsets[target_row]`
                    // as write cursor, then shift right by 1 to restore exclusive prefix sums.
                    let mut caller_rows = vec![0usize; resolved_edges.len()];
                    for (target_row, caller_row) in resolved_edges {
                        let write_index = caller_offsets[target_row];
                        caller_rows[write_index] = caller_row;
                        caller_offsets[target_row] = write_index + 1;
                    }
                    caller_offsets.copy_within(0..body_count, 1);
                    caller_offsets[0] = 0;

                    // Revisit callers when a return reveals another formal. Recursive
                    // components start with an opaque alternative and retain every
                    // known input they can contribute, including permuted arguments.
                    let mut work: VecDeque<_> = (0..body_count).collect();
                    let mut in_work = InWorkSet::all_set(body_count);
                    while let Some(row) = work.pop_front() {
                        in_work.clear(row);
                        let (id, machine) = &bodies[row];
                        let summary = machine.inputs(self);
                        if !self.upsert_summary(*id, summary) {
                            continue;
                        }
                        let start = caller_offsets[row];
                        let end = caller_offsets[row + 1];
                        for &caller_row in &caller_rows[start..end] {
                            if in_work.mark_if_absent(caller_row) {
                                work.push_back(caller_row);
                            }
                        }
                    }
                }
            }
        }
        ReturnInputs::substitute(self.summary(callee), call, |source, suffix| {
            let mut projected = source.clone();
            projected.path.extend_from_slice(suffix);
            projected
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recursive_return_routes_keep_formals_from_later_iterations() {
        let left = ValueId::FIRST;
        let right = ValueId::new(2).unwrap();
        let recursive = ValueId::new(3).unwrap();
        let result = ValueId::new(4).unwrap();
        let machine = MachineId::new(1).unwrap();
        let mut returns = ReturnSources::default();
        let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);
        let call = |scalars| AddressCall {
            callee: machine,
            scalars,
            storage: Vec::new(),
            at,
        };
        let reached = returns.actuals(&call(vec![left, right]), &mut |_| {
            Some(AddressReturnBody::new(
                vec![left, right],
                vec![result],
                |value| {
                    if value == result {
                        AddressDefinition::Incoming(vec![Some(left), Some(recursive)])
                    } else if value == recursive {
                        AddressDefinition::Call(call(vec![right, left]))
                    } else {
                        AddressDefinition::Parameter
                    }
                },
                |_, _| ReturnedStorage::Opaque,
            ))
        });
        assert_eq!(reached.values, [left, right]);
        assert!(!reached.exact);
    }

    #[test]
    fn return_sources_promotes_to_open_table_past_inline_threshold() {
        let mut sources = ReturnSources::default();
        for raw_id in (1u64..=32u64).rev() {
            let machine = MachineId::new(raw_id).unwrap();
            let summary = ReturnInputs {
                storage: Vec::new(),
                expired: false,
                parameters: vec![usize::try_from(raw_id).unwrap()],
                exact: true,
                opaque: false,
            };
            assert!(sources.upsert_summary(machine, summary.clone()));
            // Idempotent update reports no change.
            assert!(!sources.upsert_summary(machine, summary));
        }
        assert!(sources.slots.is_some());
        for raw_id in 1u64..=32u64 {
            let machine = MachineId::new(raw_id).unwrap();
            let found = sources.summary(machine).expect("summary present");
            assert_eq!(found.parameters, vec![usize::try_from(raw_id).unwrap()]);
            assert!(found.exact);
        }
        let target = MachineId::new(7).unwrap();
        let updated = ReturnInputs {
            storage: Vec::new(),
            expired: true,
            parameters: vec![77],
            exact: false,
            opaque: false,
        };
        assert!(sources.upsert_summary(target, updated));
        let found_target = sources.summary(target).expect("updated target present");
        assert!(found_target.expired);
        assert_eq!(found_target.parameters, vec![77]);
        assert!(sources.summary(MachineId::new(99).unwrap()).is_none());
    }

    #[test]
    fn leaf_and_mutual_recursion_csr_fixpoint_and_in_work_set() {
        let a = ValueId::FIRST;
        let b = ValueId::new(2).unwrap();
        let c = ValueId::new(3).unwrap();
        let ret = ValueId::new(4).unwrap();
        let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);

        // 1. Leaf single-body fast path (`edges.is_empty()`).
        let m_leaf = MachineId::new(10).unwrap();
        let mut sources = ReturnSources::default();
        let leaf_call = AddressCall {
            callee: m_leaf,
            scalars: vec![a, b],
            storage: Vec::new(),
            at,
        };
        let leaf_actuals = sources.actuals(&leaf_call, &mut |id| {
            assert_eq!(id, m_leaf);
            Some(AddressReturnBody::new(
                vec![a, b],
                vec![ret],
                |value| {
                    if value == ret {
                        AddressDefinition::Forward(b)
                    } else {
                        AddressDefinition::Parameter
                    }
                },
                |_, _| ReturnedStorage::Opaque,
            ))
        });
        assert_eq!(leaf_actuals.values, [b]);
        assert!(leaf_actuals.exact);

        // 2. 3-body mutual recursion cycle (m1 -> m2 -> m3 -> m1) permuting 3 formals
        // exercises zero-scratch CSR scatter and inline u128 `InWorkSet`.
        let m1 = MachineId::new(30).unwrap();
        let m2 = MachineId::new(20).unwrap();
        let m3 = MachineId::new(15).unwrap();
        let mut mutual = ReturnSources::default();
        let call_of = |callee, scalars| AddressCall {
            callee,
            scalars,
            storage: Vec::new(),
            at,
        };
        let reached = mutual.actuals(&call_of(m1, vec![a, b, c]), &mut |id| {
            let (base, next) = if id == m1 {
                (a, m2)
            } else if id == m2 {
                (b, m3)
            } else if id == m3 {
                (c, m1)
            } else {
                return None;
            };
            let call_val = ValueId::new(5).unwrap();
            Some(AddressReturnBody::new(
                vec![a, b, c],
                vec![ret],
                move |value| {
                    if value == ret {
                        AddressDefinition::Incoming(vec![Some(base), Some(call_val)])
                    } else if value == call_val {
                        // Rotate arguments `(b, c, a)` around the 3-cycle.
                        AddressDefinition::Call(call_of(next, vec![b, c, a]))
                    } else {
                        AddressDefinition::Parameter
                    }
                },
                |_, _| ReturnedStorage::Opaque,
            ))
        });
        assert_eq!(reached.values, [a, b, c]);
        assert!(!reached.exact);

        // 3. Direct unit coverage of `InWorkSet` inline (<= 128) and heap (> 128) modes.
        let mut inline_set = InWorkSet::all_set(4);
        assert!(!inline_set.mark_if_absent(2));
        inline_set.clear(2);
        assert!(inline_set.mark_if_absent(2));
        assert!(!inline_set.mark_if_absent(2));

        let mut heap_set = InWorkSet::all_set(130);
        assert!(!heap_set.mark_if_absent(129));
        heap_set.clear(129);
        assert!(heap_set.mark_if_absent(129));
        assert!(!heap_set.mark_if_absent(129));
    }
}
