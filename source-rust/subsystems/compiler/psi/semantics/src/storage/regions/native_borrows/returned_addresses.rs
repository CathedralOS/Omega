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

#[inline]
fn return_machine_hash(machine: MachineId) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(machine.get())
}

#[derive(Default)]
pub(crate) struct ReturnSources {
    summaries: arena::InlineProbeTable<(MachineId, ReturnInputs)>,
}

impl ReturnSources {
    fn summary(&self, machine: MachineId) -> Option<&ReturnInputs> {
        let hash = return_machine_hash(machine);
        self.summaries
            .get(hash, |(candidate, _)| *candidate == machine)
            .map(|(_, inputs)| inputs)
    }

    fn upsert_summary(&mut self, machine: MachineId, summary: ReturnInputs) -> bool {
        let hash = return_machine_hash(machine);
        if let Some((_, existing)) = self
            .summaries
            .get_mut(hash, |(candidate, _)| *candidate == machine)
        {
            if *existing == summary {
                return false;
            }
            *existing = summary;
            return true;
        }
        let _ = self.summaries.push_unchecked(hash, (machine, summary));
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
        assert!(sources.summaries.is_promoted());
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
        let first_value_id = ValueId::FIRST;
        let second_value_id = ValueId::new(2).unwrap();
        let third_value_id = ValueId::new(3).unwrap();
        let ret = ValueId::new(4).unwrap();
        let at = (semantic_vocabulary::BlockId::new(1).unwrap(), 0);

        // 1. Leaf single-body fast path (`edges.is_empty()`).
        let m_leaf = MachineId::new(10).unwrap();
        let mut sources = ReturnSources::default();
        let leaf_call = AddressCall {
            callee: m_leaf,
            scalars: vec![first_value_id, second_value_id],
            storage: Vec::new(),
            at,
        };
        let leaf_actuals = sources.actuals(&leaf_call, &mut |id| {
            assert_eq!(id, m_leaf);
            Some(AddressReturnBody::new(
                vec![first_value_id, second_value_id],
                vec![ret],
                |value| {
                    if value == ret {
                        AddressDefinition::Forward(second_value_id)
                    } else {
                        AddressDefinition::Parameter
                    }
                },
                |_, _| ReturnedStorage::Opaque,
            ))
        });
        assert_eq!(leaf_actuals.values, [second_value_id]);
        assert!(leaf_actuals.exact);

        // 2. 3-body mutual recursion cycle (m1 -> m2 -> m3 -> m1) permuting 3 formals
        // exercises zero-scratch CSR scatter and inline u128 `InWorkSet`.
        let first_machine = MachineId::new(30).unwrap();
        let second_machine = MachineId::new(20).unwrap();
        let third_machine = MachineId::new(15).unwrap();
        let mut mutual = ReturnSources::default();
        let call_of = |callee, scalars| AddressCall {
            callee,
            scalars,
            storage: Vec::new(),
            at,
        };
        let reached = mutual.actuals(
            &call_of(
                first_machine,
                vec![first_value_id, second_value_id, third_value_id],
            ),
            &mut |id| {
                let (base, next) = if id == first_machine {
                    (first_value_id, second_machine)
                } else if id == second_machine {
                    (second_value_id, third_machine)
                } else if id == third_machine {
                    (third_value_id, first_machine)
                } else {
                    return None;
                };
                let call_val = ValueId::new(5).unwrap();
                Some(AddressReturnBody::new(
                    vec![first_value_id, second_value_id, third_value_id],
                    vec![ret],
                    move |value| {
                        if value == ret {
                            AddressDefinition::Incoming(vec![Some(base), Some(call_val)])
                        } else if value == call_val {
                            // Rotate arguments `(b, c, a)` around the 3-cycle.
                            AddressDefinition::Call(call_of(
                                next,
                                vec![second_value_id, third_value_id, first_value_id],
                            ))
                        } else {
                            AddressDefinition::Parameter
                        }
                    },
                    |_, _| ReturnedStorage::Opaque,
                ))
            },
        );
        assert_eq!(
            reached.values,
            [first_value_id, second_value_id, third_value_id]
        );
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
