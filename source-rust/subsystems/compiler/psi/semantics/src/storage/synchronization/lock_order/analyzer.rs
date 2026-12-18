// Per-machine forward dataflow analyzer (`Analyzer::compute_machine`) that
// summarizes lock acquisitions, release stores, interrupt-mask state, async
// worker spawns, and protocol events in polynomial time.
//
// We memoize `summarize_machine` by `(MachineId, MaskState)` so each machine is
// analyzed at most once per entry interrupt-mask state. Inside `compute_machine`,
// per-block lattices (`IncomingEdgeBuckets`, `BlockHeldBuckets`,
// `BlockOptSliceTable`, `BlockBindingsPool`) pack all blocks' slices into flat
// backing pools indexed by dense `BlockIndexTable` ordinals, keeping allocation
// count O(1) per machine regardless of basic-block count. After the worklist
// converges, we project formal-parameter facts into the published
// `LockOrderSummary` while retaining local-allocation facts in `BodyAnalysis`
// for root-body and concurrent-worker checks.
//
// Call stepping, async callback handling, affine cleanups, and returned-guard
// extraction live in `calls_cleanup.rs`; sorted-set and summary-projection
// helpers live in `helpers.rs`; targeted regression tests live in
// `path_write_tests.rs` and `bucket_tests` below.

use super::types::ReturnedCasePredicate;
use super::*;
use crate::storage::synchronization::sync_model::{
    ValuePredicate, WriteEffect, masked_subgraph_is_acyclic, scalar_to_u64,
};

const BUCKET_EMPTY: u32 = u32::MAX;

/// Flat intrusive `u32` bucket chain tracking visited incoming edges per block
/// with two allocations regardless of block count.
struct IncomingEdgeBuckets {
    heads: Vec<u32>, // Per-block head index into `nodes`, or `BUCKET_EMPTY`.
    nodes: Vec<(IncomingEdge, u32)>, // `(edge, next_node_index)` singly linked list nodes.
}

impl IncomingEdgeBuckets {
    fn new(block_count: usize) -> Self {
        Self {
            heads: vec![BUCKET_EMPTY; block_count],
            nodes: Vec::new(),
        }
    }

    fn insert(&mut self, block: usize, edge: IncomingEdge) -> bool {
        let mut cursor = self.heads[block];
        while cursor != BUCKET_EMPTY {
            let (existing, next) = self.nodes[cursor as usize];
            if existing == edge {
                return false;
            }
            cursor = next;
        }
        let next_idx = u32::try_from(self.nodes.len()).expect("incoming edge count fits in u32");
        self.nodes.push((edge, self.heads[block]));
        self.heads[block] = next_idx;
        true
    }

    fn collect_into(&self, block: usize, out: &mut Vec<IncomingEdge>) {
        out.clear();
        let mut cursor = self.heads[block];
        while cursor != BUCKET_EMPTY {
            let (edge, next) = self.nodes[cursor as usize];
            out.push(edge);
            cursor = next;
        }
        out.reverse();
    }
}

/// Flat intrusive `u32` bucket chain storing per-block held `(LockResource, SpinCondition)`
/// sets without allocating one `Vec` per basic block.
struct BlockHeldBuckets {
    heads: Vec<u32>, // Per-block head index into `nodes`, or `BUCKET_EMPTY`.
    nodes: Vec<(LockResource, SpinCondition, u32)>, // `(resource, blocking_condition, next_node_index)`.
}

impl BlockHeldBuckets {
    fn new(block_count: usize) -> Self {
        Self {
            heads: vec![BUCKET_EMPTY; block_count],
            nodes: Vec::new(),
        }
    }

    #[cfg(test)]
    fn sorted_entries(&self, block: usize) -> Vec<(LockResource, SpinCondition)> {
        let mut out = Vec::new();
        self.load_sorted_entries_into(block, &mut out);
        out
    }

    fn load_sorted_entries_into(&self, block: usize, out: &mut Vec<(LockResource, SpinCondition)>) {
        out.clear();
        let mut cursor = self.heads[block];
        if cursor == BUCKET_EMPTY {
            return;
        }
        while cursor != BUCKET_EMPTY {
            let (ref resource, condition, next) = self.nodes[cursor as usize];
            out.push((resource.clone(), condition));
            cursor = next;
        }
        out.sort_unstable();
    }

    fn union(&mut self, block: usize, incoming: &[(LockResource, SpinCondition)]) -> bool {
        let mut changed = false;
        for (resource, condition) in incoming {
            let mut cursor = self.heads[block];
            let mut found = false;
            while cursor != BUCKET_EMPTY {
                let (ref existing_res, existing_cond, next) = self.nodes[cursor as usize];
                if existing_res == resource && existing_cond == *condition {
                    found = true;
                    break;
                }
                cursor = next;
            }
            if !found {
                let next_idx =
                    u32::try_from(self.nodes.len()).expect("block held entry count fits in u32");
                self.nodes
                    .push((resource.clone(), *condition, self.heads[block]));
                self.heads[block] = next_idx;
                changed = true;
            }
        }
        changed
    }
}

impl transfer::BlockHeldStore for BlockHeldBuckets {
    fn union_held_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, SpinCondition)],
    ) -> bool {
        self.union(block, incoming)
    }
}

/// Flat 2-allocation storage replacing `Vec<Option<Vec<T>>>` for monotone
/// shrinking (intersection) per-block lattices.
///
/// Uninitialized blocks carry sentinel range `(BUCKET_EMPTY, BUCKET_EMPTY)`.
/// Initialized empty blocks carry `(0, 0)` with zero pool entries. Subsequent
/// intersections compact `&mut pool[start..end]` in-place while preserving order.
struct BlockOptSliceTable<T> {
    ranges: Vec<(u32, u32)>, // Per-block `(start, end)` into `pool`, or `UNSET` before first visit.
    pool: Vec<T>, // Append-only backing buffer; intersections compact in place within `[start..end]`.
}

impl<T: Clone> BlockOptSliceTable<T> {
    const UNSET: (u32, u32) = (BUCKET_EMPTY, BUCKET_EMPTY);

    fn new(block_count: usize) -> Self {
        Self {
            ranges: vec![Self::UNSET; block_count],
            pool: Vec::new(),
        }
    }

    fn init_empty(&mut self, block: usize) {
        self.ranges[block] = (0, 0);
    }

    fn clone_into(&self, block: usize, out: &mut Vec<T>) {
        out.clear();
        let (start, end) = self.ranges[block];
        if start < end && start != BUCKET_EMPTY {
            out.extend_from_slice(&self.pool[start as usize..end as usize]);
        }
    }

    fn set_or_retain<F>(&mut self, block: usize, incoming: &[T], mut retain_fn: F) -> bool
    where
        F: FnMut(&mut T, &mut bool) -> bool,
    {
        let (start, end) = self.ranges[block];
        if start == BUCKET_EMPTY {
            if incoming.is_empty() {
                self.ranges[block] = (0, 0);
            } else {
                let pool_start =
                    u32::try_from(self.pool.len()).expect("block lattice pool fits in u32");
                self.pool.extend_from_slice(incoming);
                let pool_end =
                    u32::try_from(self.pool.len()).expect("block lattice pool fits in u32");
                self.ranges[block] = (pool_start, pool_end);
            }
            return true;
        }
        let s = start as usize;
        let e = end as usize;
        let mut write = s;
        let mut mutated = false;
        for read in s..e {
            if retain_fn(&mut self.pool[read], &mut mutated) {
                if write != read {
                    self.pool.swap(write, read);
                }
                write += 1;
            }
        }
        self.ranges[block] = (start, write as u32);
        mutated || write != e
    }
}

impl transfer::BlockStoresTable for BlockOptSliceTable<(LockResource, Scalar)> {
    fn intersect_store_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, Scalar)],
    ) -> bool {
        if incoming.is_empty() && self.ranges[block].0 != BUCKET_EMPTY {
            let (start, end) = self.ranges[block];
            self.ranges[block] = (0, 0);
            return start < end;
        }
        let mut src_cursor = 0usize;
        self.set_or_retain(block, incoming, |entry, _| {
            while src_cursor < incoming.len() && incoming[src_cursor].0 < entry.0 {
                src_cursor += 1;
            }
            incoming
                .get(src_cursor)
                .is_some_and(|(r, val)| *r == entry.0 && *val == entry.1)
        })
    }
}

/// Dense `BlockId -> block_idx` lookup with `O(1)` contiguous-ID fast path
/// (zero allocation) and `O(log B)` sorted binary-search fallback, replacing
/// `Facts<BlockId, usize>` sorted-vector insertion.
struct BlockIndexTable {
    contiguous_base: Option<u64>, // `Some(base)` when block IDs are `base..base+block_count`; `index` is empty then.
    block_count: usize,           // Total block count for bounds-checking the contiguous fast path.
    index: Vec<(BlockId, u32)>,   // Sorted `(BlockId, block_idx)` fallback for sparse block IDs.
}

impl BlockIndexTable {
    fn from_machine(machine: &TerminalMachine) -> Self {
        Self::from_block_ids(machine.blocks.iter().map(|block| block.id))
    }

    fn from_block_ids<I>(ids: I) -> Self
    where
        I: ExactSizeIterator<Item = BlockId> + Clone,
    {
        let block_count = ids.len();
        let mut iter = ids.clone();
        let contiguous_base = iter.next().and_then(|first| {
            let base = first.get();
            iter.enumerate()
                .all(|(offset, id)| base.checked_add(offset as u64 + 1) == Some(id.get()))
                .then_some(base)
        });
        let index = if contiguous_base.is_some() || block_count == 0 {
            Vec::new()
        } else {
            let mut rows: Vec<(BlockId, u32)> =
                ids.enumerate().map(|(idx, id)| (id, idx as u32)).collect();
            rows.sort_unstable_by_key(|&(id, _)| id);
            rows
        };
        Self {
            contiguous_base,
            block_count,
            index,
        }
    }

    #[inline]
    fn get(&self, id: BlockId) -> Option<usize> {
        if let Some(base) = self.contiguous_base {
            let offset = id.get().checked_sub(base)?;
            let idx = usize::try_from(offset).ok()?;
            (idx < self.block_count).then_some(idx)
        } else {
            self.index
                .binary_search_by_key(&id, |&(bid, _)| bid)
                .ok()
                .map(|pos| self.index[pos].1 as usize)
        }
    }
}

/// Flat 2-allocation storage replacing `Vec<Facts<PlaceId, LockBinding>>`
/// (`block_places`) with per-block `(start, end)` ranges over one contiguous
/// pool plus an internal scratch `Facts` for zero-allocation joins.
struct BlockBindingsPool {
    ranges: Vec<(u32, u32)>, // Per-block `(start, end)` slice in `pool`; `(0, 0)` when empty.
    pool: Vec<(PlaceId, LockBinding)>, // Contiguous backing buffer reused in place when updated slice shrinks.
    join_scratch: Facts<PlaceId, LockBinding>, // Reusable scratch buffer for `join_bindings_with`.
}

impl BlockBindingsPool {
    fn new(block_count: usize) -> Self {
        Self {
            ranges: vec![(0u32, 0u32); block_count],
            pool: Vec::new(),
            join_scratch: Facts::default(),
        }
    }

    #[inline]
    fn slice(&self, block: usize) -> &[(PlaceId, LockBinding)] {
        let (start, end) = self.ranges[block];
        &self.pool[start as usize..end as usize]
    }

    fn load_into(&self, block: usize, out: &mut Facts<PlaceId, LockBinding>) {
        let rows = out.rows_mut();
        rows.clear();
        rows.extend_from_slice(self.slice(block));
    }

    fn write_slice(&mut self, block: usize, incoming: &[(PlaceId, LockBinding)]) {
        if incoming.is_empty() {
            self.ranges[block] = (0, 0);
            return;
        }
        let (cur_start, cur_end) = self.ranges[block];
        let cur_len = (cur_end - cur_start) as usize;
        if incoming.len() <= cur_len {
            let start = cur_start as usize;
            for (dst, src) in self.pool[start..start + incoming.len()]
                .iter_mut()
                .zip(incoming.iter())
            {
                dst.clone_from(src);
            }
            self.ranges[block] = (cur_start, cur_start + incoming.len() as u32);
        } else {
            let start = u32::try_from(self.pool.len()).expect("block bindings pool fits in u32");
            self.pool.extend_from_slice(incoming);
            let end = u32::try_from(self.pool.len()).expect("block bindings pool fits in u32");
            self.ranges[block] = (start, end);
        }
    }
}

impl transfer::BlockBindingsTable for BlockBindingsPool {
    fn set_bindings(&mut self, block: usize, incoming: &Facts<PlaceId, LockBinding>) {
        self.write_slice(block, incoming.as_slice());
    }

    fn replace_bindings_if_changed(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
    ) -> bool {
        let inc = incoming.as_slice();
        if self.slice(block) == inc {
            false
        } else {
            self.write_slice(block, inc);
            true
        }
    }

    fn join_bindings_with(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
        edge: &JoinEdge,
    ) -> bool {
        let (start, end) = self.ranges[block];
        let rows = self.join_scratch.rows_mut();
        rows.clear();
        rows.extend_from_slice(&self.pool[start as usize..end as usize]);
        let changed = transfer::join_places(&mut self.join_scratch, incoming, edge);
        if changed {
            let mut updated = std::mem::take(&mut self.join_scratch);
            self.write_slice(block, updated.as_slice());
            updated.clear();
            self.join_scratch = updated;
        }
        changed
    }
}

pub(super) struct ObservedSpinState {
    observed_atomics: Option<Vec<LockSubject>>,
    cycle_wait_atomics: Option<Vec<LockSubject>>,
    callee_interrupt_wait_subjects: Option<Vec<LockSubject>>,
    callee_interrupt_wait_predicates: Vec<(LockSubject, ValuePredicate)>,
    has_callee_interrupt_wait: bool,
    non_interrupt_unresolved: bool,
}

impl ObservedSpinState {
    fn new() -> Self {
        Self {
            observed_atomics: Some(Vec::new()),
            cycle_wait_atomics: Some(Vec::new()),
            callee_interrupt_wait_subjects: Some(Vec::new()),
            callee_interrupt_wait_predicates: Vec::new(),
            has_callee_interrupt_wait: false,
            non_interrupt_unresolved: false,
        }
    }

    fn record_targets(dest: &mut Option<Vec<LockSubject>>, target: &LockTargets) {
        let Some(subjects) = dest.as_mut() else {
            return;
        };
        for resource in target.resources() {
            if let Some(formal) = resource.as_formal() {
                if !subjects.contains(formal) {
                    subjects.push(formal.clone());
                }
            } else {
                *dest = None;
                return;
            }
        }
    }

    fn merge_subjects(
        dest: &mut Option<Vec<LockSubject>>,
        callee_subjects: Option<&[LockSubject]>,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        let Some(callee_subjects) = callee_subjects else {
            *dest = None;
            return;
        };
        if callee_subjects.is_empty() || dest.is_none() {
            return;
        }
        let bindings: Vec<_> = actuals
            .iter()
            .map(|arg| capture_argument_binding(places, arg))
            .collect();
        for subject in callee_subjects {
            if let Some(mapped) = substitute_in_bindings(subject, &bindings) {
                Self::record_targets(dest, &mapped);
            } else {
                *dest = None;
                return;
            }
        }
    }

    fn record_atomic_observation(&mut self, target: &LockTargets) {
        Self::record_targets(&mut self.observed_atomics, target);
    }

    fn mark_unknown_observation(&mut self) {
        self.observed_atomics = None;
    }

    fn merge_cycle_wait_atomics(
        &mut self,
        callee_subjects: Option<&[LockSubject]>,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        Self::merge_subjects(
            &mut self.cycle_wait_atomics,
            callee_subjects,
            actuals,
            places,
        );
    }

    fn mark_unknown_cycle_wait_observation(&mut self) {
        self.cycle_wait_atomics = None;
    }

    fn mark_non_interrupt_unresolved(&mut self) {
        self.non_interrupt_unresolved = true;
    }

    fn merge_callee_observations(
        &mut self,
        summary: &LockOrderSummary,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        Self::merge_subjects(
            &mut self.observed_atomics,
            summary.observed_atomics.as_deref(),
            actuals,
            places,
        );
    }

    fn record_callee_unresolved(
        &mut self,
        summary: &LockOrderSummary,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        if summary.interrupt_wait_subjects.is_some() && summary.nonformal_wait.is_none() {
            self.has_callee_interrupt_wait = true;
            Self::merge_subjects(
                &mut self.callee_interrupt_wait_subjects,
                summary.interrupt_wait_subjects.as_deref(),
                actuals,
                places,
            );
            if !summary.interrupt_wait_predicates.is_empty() {
                let bindings: Vec<_> = actuals
                    .iter()
                    .map(|arg| capture_argument_binding(places, arg))
                    .collect();
                for (subject, predicate) in &summary.interrupt_wait_predicates {
                    if let Some(mapped) = substitute_in_bindings(subject, &bindings) {
                        for resource in mapped.resources() {
                            if let Some(formal) = resource.as_formal()
                                && !self
                                    .callee_interrupt_wait_predicates
                                    .iter()
                                    .any(|(s, p)| s == formal && p == predicate)
                            {
                                self.callee_interrupt_wait_predicates
                                    .push((formal.clone(), *predicate));
                            }
                        }
                    }
                }
            }
        } else {
            self.non_interrupt_unresolved = true;
        }
    }
}

/// Maskable-interrupt state at a CFG point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum MaskState {
    /// Maskable interrupts are disabled on every path reaching this point.
    Masked,
    /// Maskable interrupts are enabled on every path reaching this point.
    Unmasked,
    /// An unknown or mixed state is enough to expose locks, never to prove a wake.
    MayUnmasked,
}

impl MaskState {
    pub(super) fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else {
            Self::MayUnmasked
        }
    }

    pub(super) fn on_return(masked: bool, unmasked: bool) -> Self {
        match (masked, unmasked) {
            (true, false) => Self::Masked,
            (false, true) => Self::Unmasked,
            _ => Self::MayUnmasked,
        }
    }
}

#[derive(Clone)]
pub(super) struct PreparedWorker {
    pub(super) preparation: (MachineId, OperationId),
    pub(super) entry_machine: MachineId,
    pub(super) arguments: Vec<Option<LockBinding>>,
    pub(super) initial_stores: Vec<(LockResource, Scalar)>,
    pub(super) guaranteed: bool,
}

#[derive(Clone)]
pub(super) struct BodyAnalysis {
    pub(super) summary: LockOrderSummary,
    pub(super) all_constraints: Vec<LockOrderEdge<LockResource>>,
    pub(super) all_protocol_events: Vec<ProtocolEvent<LockResource>>,
    pub(super) exit_held: Vec<(LockResource, SpinCondition)>,
    pub(super) prepared_workers: Vec<PreparedWorker>,
    pub(super) spawns_async_callbacks: bool,
}

/// Value of a local place during polynomial-time lock-order dataflow.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum LockBinding {
    /// Direct storage (a formal parameter or local allocation).
    Resource(LockTargets),
    /// A reference/borrow pointing to `LockResource` (dereferenced via `Segment::Referent`).
    Reference(LockTargets),
    /// A struct/record holding field-level reference bindings and optional guard cleanup.
    Record {
        fields: Vec<(Vec<StructuralPathSegment>, LockTargets)>,
        guard: Option<GuardBinding>,
    },
}

pub(super) fn binding_has_local(binding: &LockBinding) -> bool {
    fn resource_has_local(res: &LockResource) -> bool {
        match res {
            LockResource::Local { .. } => true,
            LockResource::Formal(_) => false,
            LockResource::ProviderResult { input_regions, .. } => {
                input_regions.iter().any(resource_has_local)
            }
        }
    }
    let has_local = |targets: &LockTargets| targets.resources().iter().any(resource_has_local);
    match binding {
        LockBinding::Resource(targets) | LockBinding::Reference(targets) => has_local(targets),
        LockBinding::Record { fields, guard } => {
            fields.iter().any(|(_, targets)| has_local(targets))
                || guard.as_ref().is_some_and(|guard| {
                    guard
                        .cleanup_stores
                        .iter()
                        .any(|(targets, _)| has_local(targets))
                })
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct GuardBinding {
    pub(super) cleanup: MachineId,
    pub(super) cleanup_stores: Vec<(LockTargets, Scalar)>,
}

pub(super) struct Analyzer<'m, 'b> {
    module: &'m TerminalModule,
    type_index: crate::descriptor_lifetimes::StructuralTypeIndex<'m>,
    boundary: BoundaryResolver<'b>,
    spins: Summaries, // Cached single-machine spin-wait summaries.
    completed: Facts<(MachineId, MaskState), Option<BodyAnalysis>>, // Memoized per-(machine, entry_mask) results.
    visiting: Facts<(MachineId, MaskState), ()>, // Active recursion stack for cycle detection.
    prepared_by_boundary: Facts<BoundaryMachineId, MachineId>, // `OwnedActivation::Prepare` boundary -> worker entry.
}

impl<'m, 'b> Analyzer<'m, 'b> {
    pub(super) fn new(module: &'m TerminalModule, boundary: BoundaryResolver<'b>) -> Self {
        let mut prepared_by_boundary = Facts::default();
        for demand in &module.execution.task_activation_demands {
            if let TerminalActivationOrigin::Caller(prepared) = demand.origin {
                prepared_by_boundary.insert(prepared.preparation, prepared.entry_machine);
            }
        }
        for row in &module.interfaces.boundary_machines {
            if prepared_by_boundary.get(&row.id).is_some() {
                continue;
            }
            let Some(decl) = row.declaration.as_ref() else {
                continue;
            };
            if decl.execution
                != CheckedBoundaryExecution::OwnedActivation(ActivationOperation::Prepare)
            {
                continue;
            }
            for arg in &decl.method_arguments {
                if let Some(entry_id) = find_machine_by_reach_arg(module, arg) {
                    prepared_by_boundary.insert(row.id, entry_id);
                    break;
                }
            }
        }
        Self {
            module,
            type_index: crate::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            ),
            boundary,
            spins: Summaries::default(),
            completed: Facts::default(),
            visiting: Facts::default(),
            prepared_by_boundary,
        }
    }

    pub(super) fn summarize_machine(
        &mut self,
        id: MachineId,
        entry_mask: MaskState,
    ) -> Option<BodyAnalysis> {
        let key = (id, entry_mask);
        if let Some(cached) = self.completed.get(&key) {
            return cached.clone();
        }
        if self.visiting.insert(key, ()).is_some() {
            return None;
        }
        let result = self.compute_machine(id, entry_mask);
        self.visiting.remove(&key);
        self.completed.insert(key, result.clone());
        result
    }

    pub(super) fn compute_machine(
        &mut self,
        id: MachineId,
        entry_mask: MaskState,
    ) -> Option<BodyAnalysis> {
        let machine = self.module.machine(id)?;

        // Check if this machine itself is a primitive exclusive lock acquisition
        // or read-only signal wait spin loop.
        if let Some(wait) = self.spins.get(self.module, id, self.boundary) {
            let first_op = machine
                .blocks
                .iter()
                .flat_map(|b| &b.operations)
                .next()
                .map(|o| o.id);
            if let Some((subject, condition)) = exclusive_acquisition(&wait) {
                let held_while_unmasked = if entry_mask != MaskState::Masked
                    && let Some(op_id) = first_op
                {
                    vec![(subject.clone(), id, op_id)]
                } else {
                    Vec::new()
                };
                let protocol_events = first_op
                    .map(|op_id| {
                        vec![ProtocolEvent::AcquireLock {
                            subject: subject.clone(),
                            while_value: condition,
                            machine: id,
                            operation: op_id,
                        }]
                    })
                    .unwrap_or_default();
                let all_protocol_events = first_op
                    .map(|op_id| {
                        vec![ProtocolEvent::AcquireLock {
                            subject: LockResource::Formal(subject.clone()),
                            while_value: condition,
                            machine: id,
                            operation: op_id,
                        }]
                    })
                    .unwrap_or_default();
                let exit_held = vec![(LockResource::Formal(subject.clone()), condition)];
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject.clone(), condition)],
                        held_while_unmasked,
                        protocol_events,
                        masks_on_return: entry_mask == MaskState::Masked,
                        unmasked_on_return: entry_mask == MaskState::Unmasked,
                        observed_atomics: Some(vec![subject]),
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    all_protocol_events,
                    exit_held,
                    prepared_workers: Vec::new(),
                    spawns_async_callbacks: false,
                });
            }
            if let Some((subject, while_value)) = signal_wait(&wait)
                && let Some(op_id) = first_op
            {
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject: subject.clone(),
                            while_value,
                            held_locks: Vec::new(),
                            machine: id,
                            operation: op_id,
                        }],
                        masks_on_return: entry_mask == MaskState::Masked,
                        unmasked_on_return: entry_mask == MaskState::Unmasked,
                        observed_atomics: Some(vec![subject.clone()]),
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    all_protocol_events: vec![ProtocolEvent::WaitSignal {
                        subject: LockResource::Formal(subject),
                        while_value,
                        held_locks: Vec::new(),
                        machine: id,
                        operation: op_id,
                    }],
                    exit_held: Vec::new(),
                    prepared_workers: Vec::new(),
                    spawns_async_callbacks: false,
                });
            }
        }

        let block_count = machine.blocks.len();
        if block_count == 0 {
            return None;
        }

        // Map BlockId -> dense block index with O(1) contiguous fast path.
        let block_indices = BlockIndexTable::from_machine(machine);
        let entry_idx = block_indices.get(machine.entry)?;

        // All three graph walks must agree on which lock operations can execute.
        let scalar_index = std::cell::OnceCell::new();
        let conditions: Vec<_> = machine
            .blocks
            .iter()
            .map(|block| {
                let Terminator::Conditional { condition, .. } = block.terminator else {
                    return None;
                };
                let index = scalar_index.get_or_init(|| crate::MachineScalarIndex::new(machine));
                match index.constant_value(condition)? {
                    (
                        semantic_vocabulary::ScalarType::Boolean,
                        semantic_vocabulary::IntegerValue::Unsigned(0),
                    ) => Some(false),
                    (
                        semantic_vocabulary::ScalarType::Boolean,
                        semantic_vocabulary::IntegerValue::Unsigned(1),
                    ) => Some(true),
                    _ => None,
                }
            })
            .collect();

        let transfer::ReachableCfg {
            order: rpo_order,
            successor_ranges,
            mut successors,
        } = rpo_reachable_blocks(block_count, entry_idx, |source| {
            crate::control_graph::feasible_bindings(&machine.blocks[source], conditions[source])
                .map(|edge| block_indices.get(edge.target))
        });
        let mut visit_order = vec![0; block_count];
        for (position, &block) in rpo_order.iter().enumerate() {
            visit_order[block] = position;
        }

        let mut block_flags = vec![0u16; block_count];
        for &source in &rpo_order {
            for edge in &successors[successor_ranges[source].clone()] {
                if let Some(target) = edge.target()
                    && visit_order[target] <= visit_order[source]
                {
                    block_flags[target] |= BLOCK_LOOP_HEADER;
                }
            }
        }
        let mut incoming_edges = IncomingEdgeBuckets::new(block_count);
        let mut previous_edges: Vec<IncomingEdge> = Vec::new();
        // Allocate stable local IDs per (block_idx, op_idx) so revisiting a block
        // in the fixed-point worklist always produces the exact same LockResource ID.
        let mut next_alloc_base = vec![0usize; block_count];
        let mut cursor = 0usize;
        for (idx, block) in machine.blocks.iter().enumerate() {
            next_alloc_base[idx] = cursor;
            cursor += block.operations.len() + 1;
        }

        // Initial place bindings at machine entry.
        let mut entry_places: Facts<PlaceId, LockBinding> = Facts::default();
        for (param_idx, formal) in machine.structural_parameters.iter().enumerate() {
            entry_places.insert(
                formal.place,
                LockBinding::Resource(LockTargets::One(LockResource::formal(
                    param_idx,
                    Vec::new(),
                ))),
            );
        }

        let mut block_held = BlockHeldBuckets::new(block_count);
        let mut block_stores: BlockOptSliceTable<(LockResource, Scalar)> =
            BlockOptSliceTable::new(block_count);
        let mut block_mask: Vec<Option<MaskState>> = vec![None; block_count];
        let mut block_places = BlockBindingsPool::new(block_count);
        let mut block_event_ranges: Vec<(u32, u32)> = vec![(0u32, 0u32); block_count];
        let mut block_event_pool: Vec<Option<ProtocolEvent<LockResource>>> = Vec::new();
        let mut block_async_backed: BlockOptSliceTable<AsyncBackedField<LockResource>> =
            BlockOptSliceTable::new(block_count);
        let mut block_guaranteed_writes: BlockOptSliceTable<LockResource> =
            BlockOptSliceTable::new(block_count);
        let mut block_path_writes: BlockOptSliceTable<LockResource> =
            BlockOptSliceTable::new(block_count);
        let mut block_guaranteed_write_effects: BlockOptSliceTable<(LockResource, WriteEffect)> =
            BlockOptSliceTable::new(block_count);
        let mut block_incoming_predicate: Vec<
            Option<Option<(LockResource, ValuePredicate, bool)>>,
        > = vec![None; block_count];

        let mut non_zero_written_resources: Vec<LockResource> = Vec::new();

        // An incoming mask describes the caller. A helper must establish
        // its own enable effect on every returning path, so entry starts with
        // `saw_must_unmasked = Some(false)` (`BLOCK_SAW_UNMASKED_SET` without `VAL`).
        block_flags[entry_idx] |= BLOCK_REACHABLE | BLOCK_SAW_UNMASKED_SET | BLOCK_IN_QUEUE;
        block_stores.init_empty(entry_idx);
        block_mask[entry_idx] = Some(entry_mask);
        block_places.write_slice(entry_idx, entry_places.as_slice());
        block_async_backed.init_empty(entry_idx);
        block_guaranteed_writes.init_empty(entry_idx);
        block_path_writes.init_empty(entry_idx);
        block_guaranteed_write_effects.init_empty(entry_idx);
        block_incoming_predicate[entry_idx] = Some(None);

        let mut worklist: Vec<u32> = vec![entry_idx as u32];

        let mut all_acquires: Vec<LockResource> = Vec::new();
        let mut all_constraints: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut all_unmasked: Vec<(LockResource, MachineId, OperationId)> = Vec::new();
        let mut enables_interrupts = false;
        let mut spawns_async_callbacks = false;
        let mut exit_held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut exit_stores: Option<Vec<(LockResource, Scalar)>> = None;
        let mut exit_mask: Option<MaskState> = None;
        let mut exit_async_backed: Option<Vec<AsyncBackedField<LockResource>>> = None;
        let mut exit_guaranteed_writes: Option<Vec<LockResource>> = None;
        let mut exit_guaranteed_write_effects: Option<Vec<(LockResource, WriteEffect)>> = None;
        let mut exit_saw_must_unmasked: Option<bool> = None;
        let mut returned_case_preds: Vec<(
            semantic_vocabulary::StructuralCaseId,
            Option<(LockResource, ValuePredicate, bool)>,
        )> = Vec::new();
        let mut exit_returned_case: Option<Option<semantic_vocabulary::StructuralCaseId>> = None;
        let mut wait_predicates: Vec<(LockResource, ValuePredicate)> = Vec::new();
        let mut const_u64: Facts<ValueId, u64> = Facts::default();
        let mut const_bool: Facts<ValueId, bool> = Facts::default();
        let mut atomic_origins: Facts<ValueId, (LockResource, bool)> = Facts::default();
        let mut masked_origins: Facts<ValueId, (LockResource, u64, bool)> = Facts::default();
        let mut value_predicates: Facts<ValueId, (LockResource, ValuePredicate, bool)> =
            Facts::default();
        let mut place_case: Facts<PlaceId, semantic_vocabulary::StructuralCaseId> =
            Facts::default();
        let mut place_returned_case_preds: Facts<
            PlaceId,
            Vec<ReturnedCasePredicate<LockResource>>,
        > = Facts::default();
        let mut unknown_while_holding: Option<(MachineId, OperationId)> = None;
        let self_enabling_spin = self
            .spins
            .get(self.module, machine.id, self.boundary)
            .is_some_and(|wait| !wait.can_block_without_inputs());
        let (spin_cycle_failure, mut cycle_wait_formals) = if self_enabling_spin {
            (None, Vec::new())
        } else {
            match super::super::spin::atomic_dependent_cycle_status(
                self.module,
                machine,
                self.boundary,
            ) {
                super::super::spin::AtomicCycleStatus::None => (None, Vec::new()),
                super::super::spin::AtomicCycleStatus::SharedParameters(params) => (None, params),
                super::super::spin::AtomicCycleStatus::PrivateOrUnresolved => {
                    let op_id = machine
                        .operations()
                        .find(|op| matches!(op.kind, OperationKind::AtomicAccess { .. }))
                        .or_else(|| {
                            machine.operations().find(|op| {
                                op.declared_invocation().is_some()
                                    || op.kind.callable_invocation().is_some()
                            })
                        })
                        .or_else(|| machine.operations().next())
                        .map(|op| op.id)
                        .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                    (
                        Some(PrivateWaitFailure {
                            machine: machine.id,
                            operation: op_id,
                            cause: ProgressFailure::Unproved,
                        }),
                        Vec::new(),
                    )
                }
            }
        };
        let own_shared_cycle = !cycle_wait_formals.is_empty();
        let mut unresolved_binding: Option<PrivateWaitFailure> = None;
        let mut spin_state = ObservedSpinState::new();
        let mut unknown_call: Option<(MachineId, OperationId)> = None;
        let mut opaque_boundary_call: Option<(MachineId, OperationId)> = None;
        let mut callee_may_diverge = false;
        let mut machine_may_crash = !machine.contract.crash_routes.is_empty()
            || machine
                .contract
                .declared_crash_routes
                .as_ref()
                .is_some_and(|routes| !routes.is_empty());
        let mut callee_prepares_workers = false;
        let mut block_worker_ranges: Vec<(u32, u32)> = vec![(0u32, 0u32); block_count];
        let mut block_worker_pool: Vec<Option<PreparedWorker>> = Vec::new();
        let mut prepared_workers_scratch: Vec<PreparedWorker> = Vec::new();
        let mut events: Vec<ProtocolEvent<LockResource>> = Vec::new();
        let mut held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut places: Facts<PlaceId, LockBinding> = Facts::default();
        let mut scalars: Facts<ValueId, Scalar> = Facts::default();
        let mut def_stores: Vec<(LockResource, Scalar)> = Vec::new();
        let mut async_backed: Vec<AsyncBackedField<LockResource>> = Vec::new();
        let mut guaranteed_writes: Vec<LockResource> = Vec::new();
        let mut path_writes: Vec<LockResource> = Vec::new();
        let mut guaranteed_write_effects: Vec<(LockResource, WriteEffect)> = Vec::new();

        while let Some(b_idx) = worklist.pop() {
            let b_idx = b_idx as usize;
            block_flags[b_idx] &= !BLOCK_IN_QUEUE;
            let block = &machine.blocks[b_idx];
            let prepared_workers = &mut prepared_workers_scratch;
            prepared_workers.clear();
            block_held.load_sorted_entries_into(b_idx, &mut held);
            block_stores.clone_into(b_idx, &mut def_stores);
            let mut mask = block_mask[b_idx].unwrap_or(entry_mask);
            block_places.load_into(b_idx, &mut places);
            block_async_backed.clone_into(b_idx, &mut async_backed);
            block_guaranteed_writes.clone_into(b_idx, &mut guaranteed_writes);
            block_path_writes.clone_into(b_idx, &mut path_writes);
            block_guaranteed_write_effects.clone_into(b_idx, &mut guaranteed_write_effects);
            let mut saw_must_unmasked = mask == MaskState::Unmasked;
            let mut saw_must_unmasked_path = (block_flags[b_idx]
                & (BLOCK_SAW_UNMASKED_SET | BLOCK_SAW_UNMASKED_VAL))
                == (BLOCK_SAW_UNMASKED_SET | BLOCK_SAW_UNMASKED_VAL);
            scalars.clear();
            events.clear();
            let mut may_have_crashed = (block_flags[b_idx] & BLOCK_MAY_HAVE_CRASHED) != 0;
            let alloc_base = next_alloc_base[b_idx];

            for (op_idx, op) in block.operations.iter().enumerate() {
                if let Some(value) = constant(op) {
                    if let Some(res) = op.result.scalar() {
                        scalars.insert(res.id, value);
                        if let Some(n) = scalar_to_u64(value) {
                            const_u64.insert(res.id, n);
                        }
                        if let Scalar::Boolean(b) = value {
                            const_bool.insert(res.id, b);
                        }
                    }
                    continue;
                }

                if let Some(call) = op.declared_invocation() {
                    let prev_len = events.len();
                    let preceded_by_crash_or_wait = may_have_crashed
                        || events.iter().any(|ev| {
                            matches!(
                                ev,
                                ProtocolEvent::WaitSignal { .. }
                                    | ProtocolEvent::AcquireLock { .. }
                            )
                        });
                    let held_before_call = !held.is_empty();
                    let mut call_enables = false;
                    let mut call_definitely_enables = false;
                    let (call_may_diverge, call_may_crash) = self.step_declared_call(
                        calls_cleanup::DeclaredCallSite {
                            machine,
                            operation: op,
                            allocation_id: alloc_base + op_idx,
                            call: &call,
                            may_have_crashed,
                            preceded_by_crash_or_wait,
                        },
                        calls_cleanup::CallLockFlowState {
                            places: &mut places,
                            held: &mut held,
                            def_stores: &mut def_stores,
                            mask: &mut mask,
                            enables_interrupts: &mut call_enables,
                            call_definitely_enables: &mut call_definitely_enables,
                            all_acquires: &mut all_acquires,
                            all_constraints: &mut all_constraints,
                            all_unmasked: &mut all_unmasked,
                            events: &mut events,
                        },
                        calls_cleanup::CallDiagnosticsAndSpinState {
                            unknown_while_holding: &mut unknown_while_holding,
                            unknown_call: &mut unknown_call,
                            opaque_boundary_call: &mut opaque_boundary_call,
                            unresolved_binding: &mut unresolved_binding,
                            spin_state: &mut spin_state,
                        },
                        calls_cleanup::CallAsyncAndWriteState {
                            prepared_workers,
                            callee_prepares_workers: &mut callee_prepares_workers,
                            cycle_wait_formals: &mut cycle_wait_formals,
                            async_backed: &mut async_backed,
                            guaranteed_writes: &mut guaranteed_writes,
                            path_writes: &mut path_writes,
                            guaranteed_write_effects: &mut guaranteed_write_effects,
                            place_case: &mut place_case,
                            place_returned_case_preds: &mut place_returned_case_preds,
                            spawns_async_callbacks: &mut spawns_async_callbacks,
                        },
                    );
                    if call_enables {
                        enables_interrupts = true;
                    }
                    if call_definitely_enables {
                        saw_must_unmasked = true;
                        saw_must_unmasked_path = true;
                    }
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    let callee_may_crash =
                        call_may_crash || declared_callee_may_crash(self.module, call.callee);
                    if callee_may_crash || call_may_diverge {
                        may_have_crashed = true;
                        block_flags[b_idx] |= BLOCK_MAY_CRASH;
                    }
                    let known_callee_may_crash = call_may_crash
                        || (matches!(call.callee, TargetMachineCallable::Machine(_))
                            && callee_may_crash);
                    if (known_callee_may_crash || call_may_diverge)
                        && (held_before_call || !held.is_empty())
                    {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                    callee_may_diverge |= call_may_diverge;
                    machine_may_crash |= known_callee_may_crash;
                    continue;
                }

                if let Some(call) = op.kind.callable_invocation() {
                    may_have_crashed = true;
                    block_flags[b_idx] |= BLOCK_MAY_CRASH;
                    spin_state.mark_unknown_observation();
                    // Always resolve runtime callback targets even when `held` is empty so
                    // callbacks cannot hide AB-BA lock-order edges, interrupt-unmasked locks,
                    // or signal waits/resets. Only record `unknown_while_holding` if targets
                    // cannot be resolved while a lock is held.
                    let resolved = resolve_callback_targets(self.module, machine, &call);
                    if let Some(targets) = resolved {
                        let mut merged_held = held.clone();
                        let mut merged_stores: Option<Vec<(LockResource, Scalar)>> = None;
                        let mut merged_mask = mask;
                        for &target in &targets {
                            if let Some(callee) = self.summarize_machine(target, mask) {
                                let mut arm_held = held.clone();
                                let mut arm_stores = def_stores.clone();
                                let mut arm_mask = mask;
                                let prev_len = events.len();
                                if let Err(failure) = apply_callee_summary(
                                    &callee.summary,
                                    call.structural_arguments,
                                    &places,
                                    machine.id,
                                    op.id,
                                    &mut arm_held,
                                    &mut arm_stores,
                                    &mut arm_mask,
                                    &mut enables_interrupts,
                                    &mut all_acquires,
                                    &mut all_constraints,
                                    &mut all_unmasked,
                                    &mut events,
                                ) {
                                    unresolved_binding.get_or_insert(failure);
                                    spin_state.mark_non_interrupt_unresolved();
                                }
                                // Indirect call targets are conditional, so never promote
                                // their WriteSignal events to unconditional enablers, while
                                // preserving them as may-writes for reset detection.
                                for ev in &mut events[prev_len..] {
                                    if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                        *guaranteed = false;
                                    }
                                }
                                if callee.summary.unknown_call.is_some() {
                                    unknown_call.get_or_insert((machine.id, op.id));
                                    if !held.is_empty() || !arm_held.is_empty() {
                                        unknown_while_holding.get_or_insert((machine.id, op.id));
                                    }
                                }
                                if callee.summary.opaque_boundary_call.is_some() {
                                    opaque_boundary_call.get_or_insert((machine.id, op.id));
                                    if !held.is_empty() || !arm_held.is_empty() {
                                        unknown_while_holding.get_or_insert((machine.id, op.id));
                                    }
                                }
                                if callee.summary.unknown_while_holding.is_some()
                                    || ((callee.summary.may_diverge || callee.summary.may_crash)
                                        && (!held.is_empty() || !arm_held.is_empty()))
                                {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                }
                                if callee.summary.definitely_enables_interrupts
                                    && targets.len() == 1
                                {
                                    saw_must_unmasked = true;
                                    saw_must_unmasked_path = true;
                                }
                                callee_may_diverge |= callee.summary.may_diverge;
                                machine_may_crash |= callee.summary.may_crash;
                                callee_prepares_workers |= callee.summary.prepares_workers;
                                spawns_async_callbacks |= callee.spawns_async_callbacks
                                    || !callee.summary.spawns_async_workers_on.is_empty();
                                if targets.len() == 1 {
                                    record_guaranteed_writes_from_summary(
                                        &callee.summary.guaranteed_writes,
                                        call.structural_arguments,
                                        &places,
                                        &mut path_writes,
                                    );
                                    if !may_have_crashed {
                                        record_guaranteed_writes_from_summary(
                                            &callee.summary.guaranteed_writes,
                                            call.structural_arguments,
                                            &places,
                                            &mut guaranteed_writes,
                                        );
                                        record_write_effects_from_summary(
                                            &callee.summary.guaranteed_write_effects,
                                            call.structural_arguments,
                                            &places,
                                            &mut guaranteed_write_effects,
                                        );
                                    }
                                    record_async_worker_subjects(
                                        &callee.summary.spawns_async_workers_on,
                                        call.structural_arguments,
                                        &places,
                                        &mut async_backed,
                                    );
                                }
                                if propagate_cycle_wait_formals(
                                    &callee.summary.cycle_wait_formals,
                                    callee.summary.cycle_wait_atomics.as_deref(),
                                    call.structural_arguments,
                                    &places,
                                    machine.id,
                                    op.id,
                                    &async_backed,
                                    &path_writes,
                                    &mut cycle_wait_formals,
                                    &mut unresolved_binding,
                                ) {
                                    spin_state.merge_cycle_wait_atomics(
                                        callee.summary.cycle_wait_atomics.as_deref(),
                                        call.structural_arguments,
                                        &places,
                                    );
                                }
                                if !callee.prepared_workers.is_empty() {
                                    let caller_args: Vec<Option<LockBinding>> = call
                                        .structural_arguments
                                        .iter()
                                        .map(|arg| capture_argument_binding(&places, arg))
                                        .collect();
                                    for worker in &callee.prepared_workers {
                                        if worker.arguments.iter().flatten().any(binding_has_local)
                                        {
                                            unresolved_binding.get_or_insert(PrivateWaitFailure {
                                                machine: worker.preparation.0,
                                                operation: worker.preparation.1,
                                                cause: ProgressFailure::Unproved,
                                            });
                                        }
                                        let remapped = worker
                                            .arguments
                                            .iter()
                                            .map(|arg| {
                                                arg.as_ref().and_then(|b| {
                                                    substitute_binding(b, &caller_args)
                                                })
                                            })
                                            .collect();
                                        prepared_workers.push(PreparedWorker {
                                            preparation: worker.preparation,
                                            entry_machine: worker.entry_machine,
                                            arguments: remapped,
                                            initial_stores: Vec::new(),
                                            guaranteed: false,
                                        });
                                    }
                                }
                                union_held(&mut merged_held, &arm_held);
                                intersect_stores(&mut merged_stores, &arm_stores);
                                merged_mask = merged_mask.join(arm_mask);
                            } else {
                                callee_may_diverge = true;
                                machine_may_crash = true;
                                unknown_call.get_or_insert((machine.id, op.id));
                                if !held.is_empty() {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                    for (held_lock, _) in &held {
                                        all_unmasked.push((held_lock.clone(), machine.id, op.id));
                                    }
                                }
                                intersect_stores(&mut merged_stores, &[]);
                                merged_mask = MaskState::MayUnmasked;
                                enables_interrupts = true;
                            }
                        }
                        held = merged_held;
                        mask = merged_mask;
                        if let Some(s) = merged_stores {
                            def_stores = s;
                        }
                    } else {
                        callee_may_diverge = true;
                        machine_may_crash = true;
                        unknown_call.get_or_insert((machine.id, op.id));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                            for (held_lock, _) in &held {
                                all_unmasked.push((held_lock.clone(), machine.id, op.id));
                            }
                        }
                        def_stores.clear();
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                    }
                    continue;
                }

                // Ordinary non-call operation: track local allocations, references,
                // record fields, moves, interrupt control, and atomic stores (releases).
                match &op.kind {
                    OperationKind::RegisterAccess {
                        event: RegisterAccessEvent::InterruptControl { kind },
                        ..
                    } => match kind {
                        AsmInterruptControlKind::Disable => {
                            mask = MaskState::Masked;
                        }
                        AsmInterruptControlKind::Enable => {
                            mask = MaskState::Unmasked;
                            enables_interrupts = true;
                            saw_must_unmasked = true;
                            saw_must_unmasked_path = true;
                            for (resource, _) in &held {
                                all_unmasked.push((resource.clone(), machine.id, op.id));
                            }
                        }
                    },
                    OperationKind::RegisterAccess {
                        event:
                            RegisterAccessEvent::Write {
                                register: language_core::inline_assembly::AsmSystemRegister::Rflags,
                                ..
                            },
                        ..
                    } => {
                        // Writing RFLAGS may enable interrupts (May-unmasked for lock
                        // preemption) or clear IF (so it cannot prove Must-unmasked).
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                        for (resource, _) in &held {
                            all_unmasked.push((resource.clone(), machine.id, op.id));
                        }
                    }
                    OperationKind::EstablishZeroedStructural {}
                    | OperationKind::EstablishStructuralLocal {} => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Resource(LockTargets::One(LockResource::local(
                                    alloc_base + op_idx,
                                    Vec::new(),
                                ))),
                            );
                        }
                    }
                    OperationKind::EstablishReference {
                        source,
                        storage: None,
                    } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) =
                                resolve_resource(&places, source.place, &source.path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::EstablishRecord { fields, .. } => {
                        if let Some(res) = op.result.structural() {
                            let mut field_refs = Vec::new();
                            if let Some(ty) = self.module.structural_type(res.structural_type)
                                && let Some(direct) = ty.shape.direct_fields()
                            {
                                for init in fields {
                                    if let terminal_psi::RecordFieldValue::Structural(src) =
                                        &init.value
                                        && let Some(field_decl) =
                                            terminal_psi::live_field_by_id(direct, init.field)
                                        && let Some(binding) =
                                            capture_argument_binding(&places, src)
                                    {
                                        let seg = StructuralPathSegment::Field(field_decl.identity);
                                        match binding {
                                            LockBinding::Resource(target)
                                            | LockBinding::Reference(target) => {
                                                field_refs.push((vec![seg], target));
                                            }
                                            LockBinding::Record {
                                                fields: sub_fields, ..
                                            } => {
                                                for (sub_path, target) in sub_fields {
                                                    let mut full =
                                                        Vec::with_capacity(1 + sub_path.len());
                                                    full.push(seg.clone());
                                                    full.extend(sub_path);
                                                    field_refs.push((full, target));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if !field_refs.is_empty() {
                                places.insert(
                                    res.place,
                                    LockBinding::Record {
                                        fields: field_refs,
                                        guard: None,
                                    },
                                );
                            } else if super::transfer::structural_type_is_purely_owned(
                                self.module,
                                res.structural_type,
                            ) {
                                places.insert(
                                    res.place,
                                    LockBinding::Resource(LockTargets::One(LockResource::local(
                                        alloc_base + op_idx,
                                        Vec::new(),
                                    ))),
                                );
                            }
                        }
                    }
                    OperationKind::EstablishStructuralCase { result_case, .. }
                    | OperationKind::EstablishScalarCase { result_case, .. } => {
                        if let Some(res) = op.result.structural() {
                            place_case.insert(res.place, *result_case);
                        }
                    }
                    OperationKind::MoveStructuralValue { source } => {
                        if let Some(res) = op.result.structural() {
                            if let Some(binding) = capture_argument_binding(&places, source) {
                                places.insert(res.place, binding);
                            }
                            if source.path.is_empty() {
                                if let Some(&case) = place_case.get(&source.place) {
                                    place_case.insert(res.place, case);
                                }
                                if let Some(preds) =
                                    place_returned_case_preds.get(&source.place).cloned()
                                {
                                    place_returned_case_preds.insert(res.place, preds);
                                }
                            }
                        }
                    }
                    OperationKind::IntegerBitwiseAnd { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (origin_val, const_val) in [(left, right), (right, left)] {
                                if let Some((lock, consumed)) = atomic_origins.get(origin_val)
                                    && let Some(&mask) = const_u64.get(const_val)
                                {
                                    masked_origins.insert(res.id, (lock.clone(), mask, *consumed));
                                    break;
                                }
                            }
                        }
                    }
                    OperationKind::IntegerEqual { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (lhs, rhs) in [(left, right), (right, left)] {
                                if let Some((lock, mask, consumed)) = masked_origins.get(lhs)
                                    && let Some(&expected) = const_u64.get(rhs)
                                {
                                    value_predicates.insert(
                                        res.id,
                                        (
                                            lock.clone(),
                                            ValuePredicate::MaskEq {
                                                mask: *mask,
                                                expected,
                                            },
                                            *consumed,
                                        ),
                                    );
                                    break;
                                }
                                if let Some((lock, consumed)) = atomic_origins.get(lhs)
                                    && let Some(&expected) = const_u64.get(rhs)
                                {
                                    value_predicates.insert(
                                        res.id,
                                        (lock.clone(), ValuePredicate::Eq(expected), *consumed),
                                    );
                                    break;
                                }
                            }
                        }
                    }
                    OperationKind::BooleanEqual { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (lhs, rhs) in [(left, right), (right, left)] {
                                if let Some(&expected) = const_bool.get(rhs) {
                                    if let Some((lock, pred, consumed)) =
                                        value_predicates.get(lhs).cloned()
                                    {
                                        value_predicates.insert(
                                            res.id,
                                            (
                                                lock,
                                                if expected { pred } else { pred.negate() },
                                                consumed,
                                            ),
                                        );
                                        break;
                                    }
                                    if let Some((lock, consumed)) = atomic_origins.get(lhs).cloned()
                                    {
                                        value_predicates.insert(
                                            res.id,
                                            (
                                                lock,
                                                ValuePredicate::Eq(u64::from(expected)),
                                                consumed,
                                            ),
                                        );
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    OperationKind::BooleanNot { operand } => {
                        if let Some(res) = op.result.scalar() {
                            if let Some((lock, pred, consumed)) =
                                value_predicates.get(operand).cloned()
                            {
                                value_predicates.insert(res.id, (lock, pred.negate(), consumed));
                            } else if let Some((lock, consumed)) =
                                atomic_origins.get(operand).cloned()
                            {
                                value_predicates
                                    .insert(res.id, (lock, ValuePredicate::Eq(0), consumed));
                            }
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        if path.is_empty() && field.is_none() && value.path.is_empty() {
                            if let Some(&case) = place_case.get(&value.place) {
                                place_case.insert(*destination, case);
                            }
                            if let Some(preds) =
                                place_returned_case_preds.get(&value.place).cloned()
                            {
                                place_returned_case_preds.insert(*destination, preds);
                            }
                        }
                        let mut full_path = path.clone();
                        if let Some(field_id) = field
                            && let Some(root_ty) = machine.structural_place_type(*destination)
                            && let Some(decl) = crate::projected_field_declaration(
                                &self.type_index,
                                root_ty,
                                path,
                                *field_id,
                            )
                        {
                            full_path.push(StructuralPathSegment::Field(decl.identity));
                        }
                        if full_path.is_empty() {
                            if let Some(binding) = capture_argument_binding(&places, value) {
                                places.insert(*destination, binding);
                            } else {
                                places.remove(destination);
                            }
                        } else {
                            // Replacing a field invalidates its previous backing, including
                            // a cleanup derived from the old reference. Siblings stay known.
                            let mut additions = Vec::new();
                            if let Some(binding) = capture_argument_binding(&places, value) {
                                match binding {
                                    LockBinding::Resource(target)
                                    | LockBinding::Reference(target) => {
                                        additions.push((full_path.clone(), target));
                                    }
                                    LockBinding::Record {
                                        fields: sub_fields, ..
                                    } => {
                                        for (sub_path, target) in sub_fields {
                                            let mut joined = Vec::with_capacity(
                                                full_path.len() + sub_path.len(),
                                            );
                                            joined.extend(full_path.iter().cloned());
                                            joined.extend(sub_path);
                                            additions.push((joined, target));
                                        }
                                    }
                                }
                            }
                            if let Some(LockBinding::Record { fields, guard }) =
                                places.get_mut(destination)
                            {
                                fields.retain(|(path, _)| {
                                    !path.starts_with(&full_path) && !full_path.starts_with(path)
                                });
                                *guard = None;
                                fields.extend(additions);
                            } else {
                                places.insert(
                                    *destination,
                                    LockBinding::Record {
                                        fields: additions,
                                        guard: None,
                                    },
                                );
                            }
                        }
                    }
                    OperationKind::MoveStructuralField {
                        source,
                        path,
                        field,
                    } => {
                        if let Some(res) = op.result.structural() {
                            let mut full_path = path.clone();
                            if let Some(field_id) = field
                                && let Some(root_ty) = machine.structural_place_type(*source)
                                && let Some(decl) = crate::projected_field_declaration(
                                    &self.type_index,
                                    root_ty,
                                    path,
                                    *field_id,
                                )
                            {
                                full_path.push(StructuralPathSegment::Field(decl.identity));
                            }
                            if let Some(binding) =
                                places.get(source).and_then(|b| b.project(&full_path))
                            {
                                places.insert(res.place, binding);
                            }
                        }
                    }
                    OperationKind::StructuralLeafCopy { source, path } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) = resolve_resource(&places, *source, path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event,
                        resident_obligation: _,
                    } => {
                        let resolved = resolve_resource(&places, *place, path);
                        if !matches!(event, AtomicAccessEvent::Store { .. }) {
                            if let Some(target) = &resolved {
                                spin_state.record_atomic_observation(target);
                                if let Some(res) = op.result.scalar()
                                    && let Some(lock) = target.exact()
                                {
                                    let consumed_to_zero = match event {
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation: terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                            operand,
                                            ..
                                        }
                                        | AtomicAccessEvent::Swap { value: operand, .. } => {
                                            scalars.get(operand).copied().and_then(scalar_to_u64)
                                                == Some(0)
                                        }
                                        _ => false,
                                    };
                                    atomic_origins.insert(res.id, (lock.clone(), consumed_to_zero));
                                }
                            } else {
                                spin_state.mark_unknown_observation();
                            }
                        }
                        if !matches!(event, AtomicAccessEvent::Load { .. }) {
                            if let Some(target) = resolved {
                                // Any non-zero write to a cell invalidates prior
                                // `consumed_to_zero` flags on that cell in this block.
                                let clears_to_zero = matches!(
                                    event,
                                    AtomicAccessEvent::ReadModifyWrite {
                                        operation: terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                        operand,
                                        ..
                                    } | AtomicAccessEvent::Swap { value: operand, .. }
                                        | AtomicAccessEvent::Store { value: operand, .. }
                                        if scalars
                                            .get(operand)
                                            .copied()
                                            .and_then(scalar_to_u64)
                                            == Some(0)
                                );
                                if !clears_to_zero {
                                    for res in target.resources() {
                                        insert_resource(
                                            &mut non_zero_written_resources,
                                            res.clone(),
                                        );
                                        place_returned_case_preds.retain(|_, preds| {
                                            for entry in preds.iter_mut() {
                                                if entry.subject.conflicts_with(res) {
                                                    entry.consumed_to_zero = false;
                                                }
                                            }
                                            true
                                        });
                                    }
                                }
                                if let Some(lock) = target.exact() {
                                    match event {
                                        AtomicAccessEvent::Store { value, .. }
                                        | AtomicAccessEvent::Swap { value, .. } => {
                                            insert_resource(&mut path_writes, lock.clone());
                                            if !may_have_crashed {
                                                insert_resource(
                                                    &mut guaranteed_writes,
                                                    lock.clone(),
                                                );
                                                let eff = scalars
                                                    .get(value)
                                                    .copied()
                                                    .and_then(scalar_to_u64)
                                                    .map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::StoreConst,
                                                    );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    eff,
                                                );
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation: terminal_psi::AtomicReadModifyWrite::FetchOr,
                                            operand,
                                            ..
                                        } => {
                                            let const_op = scalars
                                                .get(operand)
                                                .copied()
                                                .and_then(scalar_to_u64);
                                            if const_op != Some(0) {
                                                insert_resource(&mut path_writes, lock.clone());
                                                if !may_have_crashed {
                                                    insert_resource(
                                                        &mut guaranteed_writes,
                                                        lock.clone(),
                                                    );
                                                    let eff = const_op.map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::FetchOrConst,
                                                    );
                                                    insert_write_effect(
                                                        &mut guaranteed_write_effects,
                                                        lock.clone(),
                                                        eff,
                                                    );
                                                }
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation: terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                            operand,
                                            ..
                                        } => {
                                            if !may_have_crashed {
                                                let eff = scalars
                                                    .get(operand)
                                                    .copied()
                                                    .and_then(scalar_to_u64)
                                                    .map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::FetchAndConst,
                                                    );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    eff,
                                                );
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation:
                                                terminal_psi::AtomicReadModifyWrite::FetchAdd
                                                | terminal_psi::AtomicReadModifyWrite::FetchSub
                                                | terminal_psi::AtomicReadModifyWrite::FetchXor,
                                            operand,
                                            ..
                                        } if scalars
                                            .get(operand)
                                            .is_some_and(|&s| !is_zero_scalar(s)) =>
                                        {
                                            insert_resource(&mut path_writes, lock.clone());
                                            if !may_have_crashed {
                                                insert_resource(
                                                    &mut guaranteed_writes,
                                                    lock.clone(),
                                                );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    WriteEffect::Unknown,
                                                );
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if let AtomicAccessEvent::Store { value, .. } = event
                                    && let Some(&scalar) = scalars.get(value)
                                {
                                    apply_store_to_targets(
                                        &target,
                                        scalar,
                                        &mut held,
                                        &mut def_stores,
                                    );
                                    for lock in target.resources() {
                                        events.push(ProtocolEvent::WriteSignal {
                                            subject: lock.clone(),
                                            value: scalar,
                                            guaranteed: !may_have_crashed
                                                && target.exact().is_some(),
                                        });
                                    }
                                } else {
                                    def_stores.retain(|(lock, _)| !target.may_write(lock));
                                    for lock in target.resources() {
                                        events.push(ProtocolEvent::MayResetSignal {
                                            subject: lock.clone(),
                                        });
                                    }
                                }
                            } else {
                                unresolved_binding.get_or_insert(PrivateWaitFailure {
                                    machine: machine.id,
                                    operation: op.id,
                                    cause: ProgressFailure::Unproved,
                                });
                                spin_state.mark_non_interrupt_unresolved();
                            }
                        }
                    }
                    OperationKind::TrappingInteger { .. } => {
                        may_have_crashed = true;
                        block_flags[b_idx] |= BLOCK_MAY_CRASH;
                        machine_may_crash = true;
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    _ => {}
                }
            }
            let cleanup_op = block
                .operations
                .last()
                .map(|op| op.id)
                .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));

            // Apply owned cleanup actions on the block's terminator edges.
            match &block.terminator {
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                }
                | Terminator::Return {
                    cleanup_actions, ..
                }
                | Terminator::ReturnStructural {
                    cleanup_actions, ..
                } => {
                    if let Terminator::ReturnStructural { source, .. } = &block.terminator {
                        let this_case = place_case.get(source).copied();
                        exit_returned_case = Some(match exit_returned_case {
                            None => this_case,
                            Some(prev) if prev == this_case => prev,
                            Some(_) => None,
                        });
                        if let Some(case_id) = this_case {
                            let incoming_pred = block_incoming_predicate[b_idx]
                                .as_ref()
                                .and_then(|o| o.clone());
                            if let Some((_, existing)) =
                                returned_case_preds.iter_mut().find(|(c, _)| *c == case_id)
                            {
                                if *existing != incoming_pred {
                                    *existing = None;
                                }
                            } else {
                                returned_case_preds.push((case_id, incoming_pred));
                            }
                        }
                    } else {
                        exit_returned_case = Some(None);
                    }
                    let prev_len = events.len();
                    let cleanup_may_fail = self.apply_cleanups(
                        cleanup_actions,
                        &places,
                        machine.id,
                        cleanup_op,
                        &mut held,
                        &mut def_stores,
                        &mut mask,
                        &mut enables_interrupts,
                        &mut all_acquires,
                        &mut all_constraints,
                        &mut all_unmasked,
                        &mut events,
                        &mut unknown_while_holding,
                        &mut unknown_call,
                        &mut opaque_boundary_call,
                        &mut unresolved_binding,
                        &mut spin_state,
                        &mut callee_prepares_workers,
                    );
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    if cleanup_may_fail {
                        block_flags[b_idx] |= BLOCK_MAY_CRASH;
                        callee_may_diverge = true;
                        machine_may_crash = true;
                    }
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    intersect_async_backed(&mut exit_async_backed, &async_backed);
                    intersect_resources(&mut exit_guaranteed_writes, &guaranteed_writes);
                    intersect_write_effects(
                        &mut exit_guaranteed_write_effects,
                        &guaranteed_write_effects,
                    );
                    exit_saw_must_unmasked = Some(
                        exit_saw_must_unmasked.map_or(saw_must_unmasked_path, |prev| {
                            prev && saw_must_unmasked_path
                        }),
                    );
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. } => {
                    let outgoing = &mut successors[successor_ranges[b_idx].clone()];
                    let multi_arm = outgoing.len() > 1;
                    let feasible =
                        crate::control_graph::feasible_bindings(block, conditions[b_idx]);
                    for (arm, edge) in feasible.enumerate() {
                        let masked_edge = &mut outgoing[arm];
                        let (mut cleaned_held, mut cleaned_stores, mut cleaned_mask);
                        let (edge_held, edge_stores, edge_mask) = if edge.cleanup_actions.is_empty()
                        {
                            (&held, &def_stores, mask)
                        } else {
                            cleaned_held = held.clone();
                            cleaned_stores = def_stores.clone();
                            cleaned_mask = mask;
                            let prev_len = events.len();
                            let cleanup_may_fail = self.apply_cleanups(
                                edge.cleanup_actions,
                                &places,
                                machine.id,
                                cleanup_op,
                                &mut cleaned_held,
                                &mut cleaned_stores,
                                &mut cleaned_mask,
                                &mut enables_interrupts,
                                &mut all_acquires,
                                &mut all_constraints,
                                &mut all_unmasked,
                                &mut events,
                                &mut unknown_while_holding,
                                &mut unknown_call,
                                &mut opaque_boundary_call,
                                &mut unresolved_binding,
                                &mut spin_state,
                                &mut callee_prepares_workers,
                            );
                            if may_have_crashed || multi_arm {
                                for ev in &mut events[prev_len..] {
                                    if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                        *guaranteed = false;
                                    }
                                }
                            }
                            if cleanup_may_fail {
                                block_flags[b_idx] |= BLOCK_MAY_CRASH;
                                callee_may_diverge = true;
                                machine_may_crash = true;
                            }
                            (&cleaned_held, &cleaned_stores, cleaned_mask)
                        };
                        let Some(successor) = masked_edge.target() else {
                            continue;
                        };
                        let incoming = (b_idx, arm);
                        incoming_edges.collect_into(successor, &mut previous_edges);
                        let join = JoinEdge {
                            block: (machine.id, edge.target),
                            previous: &previous_edges,
                            incoming,
                            loop_header: (block_flags[successor] & BLOCK_LOOP_HEADER) != 0,
                            back_edge: visit_order[successor] <= visit_order[b_idx],
                        };
                        if join.back_edge
                            && !edge_held.is_empty()
                            && machine.contract.termination
                                != semantic_vocabulary::Termination::Terminates
                        {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                        }
                        propagate_edge(
                            &machine.blocks[successor],
                            successor,
                            &join,
                            edge.structural_arguments,
                            &places,
                            edge_held,
                            edge_stores,
                            edge_mask,
                            &mut block_flags,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_mask,
                            &mut block_places,
                            &mut worklist,
                        );
                        for (param, arg) in machine.blocks[successor]
                            .structural_parameters
                            .iter()
                            .zip(edge.structural_arguments.iter())
                        {
                            if arg.path.is_empty() {
                                if let Some(&case) = place_case.get(&arg.place) {
                                    place_case.insert(param.place, case);
                                }
                                if let Some(preds) =
                                    place_returned_case_preds.get(&arg.place).cloned()
                                {
                                    place_returned_case_preds.insert(param.place, preds);
                                }
                            }
                        }
                        let async_changed = block_async_backed.set_or_retain(
                            successor,
                            &async_backed,
                            |entry, mutated| {
                                let Some(inc) =
                                    async_backed.iter().find(|e| e.mutated == entry.mutated)
                                else {
                                    return false;
                                };
                                match (&mut entry.blocked_on, &inc.blocked_on) {
                                    (None, None) | (Some(_), None) => {}
                                    (None, Some(w)) => {
                                        entry.blocked_on = Some(w.clone());
                                        *mutated = true;
                                    }
                                    (Some(a), Some(b)) => {
                                        let before = a.len();
                                        a.retain(|w| b.contains(w));
                                        if a.len() != before {
                                            *mutated = true;
                                        }
                                    }
                                }
                                true
                            },
                        );
                        let written_changed = block_guaranteed_writes.set_or_retain(
                            successor,
                            &guaranteed_writes,
                            |r, _| guaranteed_writes.contains(r),
                        );
                        let path_written_changed =
                            block_path_writes.set_or_retain(successor, &path_writes, |r, _| {
                                path_writes.contains(r)
                            });
                        let enabling_changed = block_guaranteed_write_effects.set_or_retain(
                            successor,
                            &guaranteed_write_effects,
                            |(res, eff), mutated| {
                                if let Some((_, inc_eff)) =
                                    guaranteed_write_effects.iter().find(|(r, _)| r == res)
                                {
                                    let next = eff.meet(*inc_eff);
                                    if next != *eff {
                                        *eff = next;
                                        *mutated = true;
                                    }
                                    true
                                } else {
                                    false
                                }
                            },
                        );
                        let edge_incoming_pred: Option<(LockResource, ValuePredicate, bool)> =
                            match &block.terminator {
                                Terminator::Conditional {
                                    condition,
                                    when_true,
                                    when_false,
                                } => value_predicates.get(condition).and_then(|(res, pred, c)| {
                                    if edge.target == when_true.target
                                        && (when_true.target != when_false.target || arm == 0)
                                    {
                                        Some((res.clone(), *pred, *c))
                                    } else if edge.target == when_false.target {
                                        Some((res.clone(), pred.negate(), *c))
                                    } else {
                                        None
                                    }
                                }),
                                Terminator::Jump { .. } => block_incoming_predicate[b_idx]
                                    .as_ref()
                                    .and_then(|o| o.clone()),
                                _ => None,
                            };
                        let incoming_pred_changed = match &mut block_incoming_predicate[successor] {
                            None => {
                                block_incoming_predicate[successor] = Some(edge_incoming_pred);
                                true
                            }
                            Some(existing) => {
                                if *existing != edge_incoming_pred {
                                    let changed = existing.is_some();
                                    *existing = None;
                                    changed
                                } else {
                                    false
                                }
                            }
                        };
                        let mut consumed_wake = None;
                        if let Terminator::StructuralCase { source, cases, .. } = &block.terminator
                            && let Some(case_edge) = cases.get(arm)
                            && let Some(preds) = place_returned_case_preds.get(source)
                        {
                            for entry in preds.iter().filter(|p| p.case == case_edge.case) {
                                if entry.consumed_to_zero
                                    && WriteEffect::StoreConst(0).implies(entry.predicate.negate())
                                {
                                    // Predicate slots stay stable through the cycle check.
                                    let predicate_index = wait_predicates
                                        .iter()
                                        .position(|(resource, predicate)| {
                                            resource == &entry.subject
                                                && *predicate == entry.predicate
                                        })
                                        .unwrap_or_else(|| {
                                            let index = wait_predicates.len();
                                            wait_predicates
                                                .push((entry.subject.clone(), entry.predicate));
                                            index
                                        });
                                    if multi_arm {
                                        consumed_wake = Some(predicate_index);
                                    }
                                }
                            }
                        }
                        masked_edge.classify(saw_must_unmasked, consumed_wake);
                        let crash_changed = may_have_crashed
                            && (block_flags[successor] & BLOCK_MAY_HAVE_CRASHED) == 0;
                        if crash_changed {
                            block_flags[successor] |= BLOCK_MAY_HAVE_CRASHED;
                        }
                        let succ_flags = block_flags[successor];
                        let saw_unmasked_changed = if (succ_flags & BLOCK_SAW_UNMASKED_SET) == 0 {
                            let val_bit = if saw_must_unmasked_path {
                                BLOCK_SAW_UNMASKED_VAL
                            } else {
                                0
                            };
                            block_flags[successor] |= BLOCK_SAW_UNMASKED_SET | val_bit;
                            true
                        } else {
                            let prev = (succ_flags & BLOCK_SAW_UNMASKED_VAL) != 0;
                            let next = prev && saw_must_unmasked_path;
                            if !next {
                                block_flags[successor] &= !BLOCK_SAW_UNMASKED_VAL;
                            }
                            next != prev
                        };
                        if (async_changed
                            || written_changed
                            || path_written_changed
                            || enabling_changed
                            || incoming_pred_changed
                            || crash_changed
                            || saw_unmasked_changed)
                            && (block_flags[successor] & BLOCK_IN_QUEUE) == 0
                        {
                            block_flags[successor] |= BLOCK_IN_QUEUE;
                            worklist.push(successor as u32);
                        }
                        incoming_edges.insert(successor, incoming);
                    }
                }
                Terminator::InvokeNoNormal {
                    callee,
                    structural_arguments,
                    ..
                } => {
                    callee_may_diverge = true;
                    block_flags[b_idx] |= BLOCK_MAY_CRASH;
                    machine_may_crash = true;
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                    if let Some(callee_body) = self.summarize_machine(*callee, mask) {
                        let preceded_by_crash_or_wait = may_have_crashed
                            || events.iter().any(|ev| {
                                matches!(
                                    ev,
                                    ProtocolEvent::WaitSignal { .. }
                                        | ProtocolEvent::AcquireLock { .. }
                                )
                            });
                        let pre_call_stores = if callee_body.prepared_workers.is_empty() {
                            Vec::new()
                        } else {
                            def_stores.clone()
                        };
                        let held_before_call = !held.is_empty();
                        let prev_len = events.len();
                        spin_state.merge_callee_observations(
                            &callee_body.summary,
                            structural_arguments,
                            &places,
                        );
                        if let Err(failure) = apply_callee_summary(
                            &callee_body.summary,
                            structural_arguments,
                            &places,
                            machine.id,
                            cleanup_op,
                            &mut held,
                            &mut def_stores,
                            &mut mask,
                            &mut enables_interrupts,
                            &mut all_acquires,
                            &mut all_constraints,
                            &mut all_unmasked,
                            &mut events,
                        ) {
                            unresolved_binding.get_or_insert(failure);
                            spin_state.record_callee_unresolved(
                                &callee_body.summary,
                                structural_arguments,
                                &places,
                            );
                        }
                        if may_have_crashed {
                            for ev in &mut events[prev_len..] {
                                if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                    *guaranteed = false;
                                }
                            }
                        }
                        if callee_body.summary.unknown_call.is_some() {
                            unknown_call.get_or_insert((machine.id, cleanup_op));
                            if held_before_call || !held.is_empty() {
                                unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            }
                        }
                        if callee_body.summary.opaque_boundary_call.is_some() {
                            opaque_boundary_call.get_or_insert((machine.id, cleanup_op));
                            if held_before_call || !held.is_empty() {
                                unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            }
                        }
                        if callee_body.summary.unknown_while_holding.is_some() {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                        }
                        record_guaranteed_writes_from_summary(
                            &callee_body.summary.guaranteed_writes,
                            structural_arguments,
                            &places,
                            &mut path_writes,
                        );
                        if !may_have_crashed {
                            record_guaranteed_writes_from_summary(
                                &callee_body.summary.guaranteed_writes,
                                structural_arguments,
                                &places,
                                &mut guaranteed_writes,
                            );
                            record_write_effects_from_summary(
                                &callee_body.summary.guaranteed_write_effects,
                                structural_arguments,
                                &places,
                                &mut guaranteed_write_effects,
                            );
                        }
                        record_async_worker_subjects(
                            &callee_body.summary.spawns_async_workers_on,
                            structural_arguments,
                            &places,
                            &mut async_backed,
                        );
                        let had_unresolved = unresolved_binding.is_some();
                        let prev_waits = cycle_wait_formals.len();
                        if propagate_cycle_wait_formals(
                            &callee_body.summary.cycle_wait_formals,
                            callee_body.summary.cycle_wait_atomics.as_deref(),
                            structural_arguments,
                            &places,
                            machine.id,
                            cleanup_op,
                            &async_backed,
                            &path_writes,
                            &mut cycle_wait_formals,
                            &mut unresolved_binding,
                        ) {
                            spin_state.merge_cycle_wait_atomics(
                                callee_body.summary.cycle_wait_atomics.as_deref(),
                                structural_arguments,
                                &places,
                            );
                        }
                        if (!had_unresolved && unresolved_binding.is_some())
                            || cycle_wait_formals.len() > prev_waits
                        {
                            spin_state.record_callee_unresolved(
                                &callee_body.summary,
                                structural_arguments,
                                &places,
                            );
                        }
                        callee_prepares_workers |= callee_body.summary.prepares_workers;
                        if !callee_body.prepared_workers.is_empty() {
                            let caller_args: Vec<Option<LockBinding>> = structural_arguments
                                .iter()
                                .map(|arg| capture_argument_binding(&places, arg))
                                .collect();
                            for worker in &callee_body.prepared_workers {
                                if worker.arguments.iter().flatten().any(binding_has_local) {
                                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                                        machine: worker.preparation.0,
                                        operation: worker.preparation.1,
                                        cause: ProgressFailure::Unproved,
                                    });
                                }
                                let remapped = worker
                                    .arguments
                                    .iter()
                                    .map(|arg| {
                                        arg.as_ref()
                                            .and_then(|b| substitute_binding(b, &caller_args))
                                    })
                                    .collect();
                                let guaranteed = worker.guaranteed && !preceded_by_crash_or_wait;
                                let mut remapped_stores = if guaranteed {
                                    pre_call_stores.clone()
                                } else {
                                    Vec::new()
                                };
                                if guaranteed {
                                    for (res, val) in &worker.initial_stores {
                                        if let Some(formal) = res.as_formal()
                                            && let Some(mapped) =
                                                substitute_in_bindings(formal, &caller_args)
                                        {
                                            let Some(mapped_lock) = mapped.exact() else {
                                                remapped_stores.retain(|(resource, _)| {
                                                    !mapped.may_write(resource)
                                                });
                                                continue;
                                            };
                                            if let Some(existing) = remapped_stores
                                                .iter_mut()
                                                .find(|(r, _)| r == mapped_lock)
                                            {
                                                existing.1 = *val;
                                            } else {
                                                remapped_stores.push((mapped_lock.clone(), *val));
                                            }
                                        }
                                    }
                                }
                                prepared_workers.push(PreparedWorker {
                                    preparation: worker.preparation,
                                    entry_machine: worker.entry_machine,
                                    arguments: remapped,
                                    initial_stores: remapped_stores,
                                    guaranteed,
                                });
                            }
                        }
                    } else {
                        spin_state.mark_unknown_observation();
                        unknown_call.get_or_insert((machine.id, cleanup_op));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            for (held_lock, _) in &held {
                                all_unmasked.push((held_lock.clone(), machine.id, cleanup_op));
                            }
                        }
                        def_stores.clear();
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                    }
                }
                Terminator::Crash { .. } => {
                    block_flags[b_idx] |= BLOCK_MAY_CRASH;
                    machine_may_crash = true;
                    intersect_resources(&mut exit_guaranteed_writes, &[]);
                    intersect_write_effects(&mut exit_guaranteed_write_effects, &[]);
                    exit_saw_must_unmasked = Some(false);
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                }
                Terminator::EliminateEmpty { .. } | Terminator::ExternalCompletion { .. } => {}
                Terminator::PrivilegeExit { .. } => {
                    enables_interrupts = true;
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                }
            }
            if events.iter().any(|ev| {
                matches!(
                    ev,
                    ProtocolEvent::WaitSignal { .. } | ProtocolEvent::AcquireLock { .. }
                )
            }) {
                block_flags[b_idx] |= BLOCK_MAY_BLOCK;
            }
            if events.is_empty() {
                block_event_ranges[b_idx] = (0u32, 0u32);
            } else {
                let start =
                    u32::try_from(block_event_pool.len()).expect("block event count fits in u32");
                block_event_pool.extend(events.drain(..).map(Some));
                let end =
                    u32::try_from(block_event_pool.len()).expect("block event count fits in u32");
                block_event_ranges[b_idx] = (start, end);
            }
            if prepared_workers.is_empty() {
                block_worker_ranges[b_idx] = (0u32, 0u32);
            } else {
                let start =
                    u32::try_from(block_worker_pool.len()).expect("block worker count fits in u32");
                block_worker_pool.extend(prepared_workers.drain(..).map(Some));
                let end =
                    u32::try_from(block_worker_pool.len()).expect("block worker count fits in u32");
                block_worker_ranges[b_idx] = (start, end);
            }
        }

        // Check if this machine constructs an owned guard whose cleanup releases formal locks.
        let returned_guard = self.extract_returned_guard(machine);

        // Project formal-only facts into the published LockOrderSummary.
        let mut formal_acquires: Vec<LockSubject> = all_acquires
            .into_iter()
            .filter_map(|r| match r {
                LockResource::Formal(subject) => Some(subject),
                _ => None,
            })
            .collect();
        if formal_acquires.len() > 1 && !formal_acquires.windows(2).all(|pair| pair[0] < pair[1]) {
            if !formal_acquires.is_sorted() {
                formal_acquires.sort();
            }
            formal_acquires.dedup();
        }

        let formal_holds: Vec<(LockSubject, SpinCondition)> = exit_held
            .iter()
            .filter_map(|(r, c)| Some((r.as_formal()?.clone(), *c)))
            .collect();

        let formal_stores: Vec<(LockSubject, Scalar)> = exit_stores
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(r, s)| match r {
                LockResource::Formal(subject) => Some((subject, s)),
                _ => None,
            })
            .collect();

        dedup_edges(&mut all_constraints);

        let mut formal_constraints: Vec<LockOrderEdge<LockSubject>> = all_constraints
            .iter()
            .filter_map(|e| {
                Some(LockOrderEdge {
                    before: e.before.as_formal()?.clone(),
                    after: e.after.as_formal()?.clone(),
                    machine: e.machine,
                    operation: e.operation,
                })
            })
            .collect();
        dedup_edges(&mut formal_constraints);

        let mut formal_unmasked: Vec<(LockSubject, MachineId, OperationId)> = all_unmasked
            .into_iter()
            .filter_map(|(r, m, o)| match r {
                LockResource::Formal(subject) => Some((subject, m, o)),
                _ => None,
            })
            .collect();
        dedup_unmasked(&mut formal_unmasked);

        if let Some(self_loop) = all_constraints
            .iter()
            .find(|e| e.before == e.after && e.before.as_formal().is_none())
        {
            unresolved_binding.get_or_insert(PrivateWaitFailure {
                machine: self_loop.machine,
                operation: self_loop.operation,
                cause: ProgressFailure::Deadlock,
            });
        }

        let has_guaranteed_write_signal = rpo_order.iter().any(|&idx| {
            let (start, end) = block_event_ranges[idx];
            (block_flags[idx] & BLOCK_REACHABLE) != 0
                && block_event_pool[start as usize..end as usize]
                    .iter()
                    .flatten()
                    .any(|ev| {
                        matches!(
                            ev,
                            ProtocolEvent::WriteSignal {
                                guaranteed: true,
                                ..
                            }
                        )
                    })
        });
        let must_execute = if has_guaranteed_write_signal {
            must_execute_without_crash(
                machine,
                entry_idx,
                &block_flags,
                BLOCK_MAY_CRASH,
                &successor_ranges,
                &successors,
                |idx| {
                    let (start, end) = block_event_ranges[idx];
                    block_event_pool[start as usize..end as usize]
                        .iter()
                        .flatten()
                        .any(|ev| {
                            matches!(
                                ev,
                                ProtocolEvent::WriteSignal {
                                    guaranteed: true,
                                    ..
                                }
                            )
                        })
                },
            )
        } else {
            Vec::new()
        };
        // If a block `b_wait` containing a `WaitSignal`/`AcquireLock` appears
        // AFTER `idx` in `rpo_order` yet can reach `idx` in the CFG (e.g. a loop
        // body after its loop exit in RPO), flattening in `rpo_order` would emit
        // `idx`'s `WriteSignal` before `b_wait`'s wait. Clear `guaranteed` there.
        if has_guaranteed_write_signal && block_flags.iter().any(|&f| (f & BLOCK_MAY_BLOCK) != 0) {
            let mut seen = vec![false; block_count];
            let mut stack: Vec<u32> = Vec::new();
            for wait_block in 0..block_count {
                if (block_flags[wait_block] & (BLOCK_REACHABLE | BLOCK_MAY_BLOCK))
                    != (BLOCK_REACHABLE | BLOCK_MAY_BLOCK)
                {
                    continue;
                }
                let wait_position = visit_order[wait_block];
                seen.fill(false);
                stack.clear();
                stack.push(wait_block as u32);
                seen[wait_block] = true;
                while let Some(source) = stack.pop() {
                    let source = source as usize;
                    for edge in &successors[successor_ranges[source].clone()] {
                        if let Some(target) = edge.target()
                            && !seen[target]
                        {
                            seen[target] = true;
                            if visit_order[target] < wait_position {
                                block_flags[target] |= BLOCK_PRECEDED_BY_LATER_RPO_WAIT;
                            }
                            stack.push(target as u32);
                        }
                    }
                }
            }
        }
        let mut all_protocol_events: Vec<ProtocolEvent<LockResource>> = Vec::new();
        for idx in rpo_order {
            if (block_flags[idx] & BLOCK_REACHABLE) == 0 {
                continue;
            }
            let (start, end) = block_event_ranges[idx];
            if start == end {
                continue;
            }
            let is_must = has_guaranteed_write_signal
                && must_execute[idx]
                && (block_flags[idx] & BLOCK_PRECEDED_BY_LATER_RPO_WAIT) == 0;
            for slot in &mut block_event_pool[start as usize..end as usize] {
                if let Some(ev) = slot.take() {
                    all_protocol_events.push(match ev {
                        ProtocolEvent::WriteSignal {
                            subject,
                            value,
                            guaranteed,
                        } => ProtocolEvent::WriteSignal {
                            subject,
                            value,
                            guaranteed: guaranteed && is_must,
                        },
                        other => other,
                    });
                }
            }
        }
        let formal_protocol_events: Vec<ProtocolEvent<LockSubject>> = all_protocol_events
            .iter()
            .filter_map(|ev| match ev {
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => Some(ProtocolEvent::AcquireLock {
                    subject: subject.as_formal()?.clone(),
                    while_value: *while_value,
                    machine: *machine,
                    operation: *operation,
                }),
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => Some(ProtocolEvent::WaitSignal {
                    subject: subject.as_formal()?.clone(),
                    while_value: *while_value,
                    held_locks: held_locks
                        .iter()
                        .filter_map(|l| l.as_formal().cloned())
                        .collect(),
                    machine: *machine,
                    operation: *operation,
                }),
                ProtocolEvent::WriteSignal {
                    subject,
                    value,
                    guaranteed,
                } => Some(ProtocolEvent::WriteSignal {
                    subject: subject.as_formal()?.clone(),
                    value: *value,
                    guaranteed: *guaranteed,
                }),
                ProtocolEvent::MayResetSignal { subject } => Some(ProtocolEvent::MayResetSignal {
                    subject: subject.as_formal()?.clone(),
                }),
            })
            .collect();

        let nonformal_wait = all_protocol_events.iter().find_map(|ev| match ev {
            ProtocolEvent::WaitSignal {
                subject,
                machine,
                operation,
                ..
            } if subject.as_formal().is_none() => Some((*machine, *operation)),
            _ => None,
        });
        let may_diverge = machine.contract.termination
            != semantic_vocabulary::Termination::Terminates
            && (super::super::spin::has_control_cycle(machine)
                || callee_may_diverge
                || unknown_call.is_some()
                || nonformal_wait.is_some());

        let prepared_workers: Vec<PreparedWorker> =
            if block_worker_ranges.iter().any(|&(start, end)| start < end) {
                let must_execute_before_wait = must_execute_without_crash(
                    machine,
                    entry_idx,
                    &block_flags,
                    BLOCK_MAY_CRASH | BLOCK_MAY_BLOCK,
                    &successor_ranges,
                    &successors,
                    |idx| {
                        let (start, end) = block_worker_ranges[idx];
                        start < end
                    },
                );
                let mut collected = Vec::new();
                for (idx, &(start, end)) in block_worker_ranges.iter().enumerate() {
                    if start >= end {
                        continue;
                    }
                    let block_guaranteed =
                        (block_flags[idx] & BLOCK_REACHABLE) != 0 && must_execute_before_wait[idx];
                    for slot in &mut block_worker_pool[(start as usize)..(end as usize)] {
                        if let Some(mut worker) = slot.take() {
                            worker.guaranteed &= block_guaranteed;
                            if !worker.guaranteed {
                                worker.initial_stores.clear();
                            }
                            collected.push(worker);
                        }
                    }
                }
                collected
            } else {
                Vec::new()
            };
        let prepares_workers = !prepared_workers.is_empty() || callee_prepares_workers;
        super::types::sort_dedup_if_needed(&mut cycle_wait_formals);
        let formal_async_spawns: Vec<AsyncBackedField<LockSubject>> = exit_async_backed
            .unwrap_or_default()
            .into_iter()
            .filter_map(|entry| {
                let LockResource::Formal(mutated) = entry.mutated else {
                    return None;
                };
                let blocked_on = entry.blocked_on.map(|waits| {
                    waits
                        .into_iter()
                        .filter_map(|w| match w {
                            LockResource::Formal(subject) => Some(subject),
                            _ => None,
                        })
                        .collect()
                });
                Some(AsyncBackedField {
                    mutated,
                    blocked_on,
                })
            })
            .collect();
        let mut formal_guaranteed_writes: Vec<LockSubject> = exit_guaranteed_writes
            .unwrap_or_default()
            .into_iter()
            .filter_map(|res| match res {
                LockResource::Formal(subject) => Some(subject),
                _ => None,
            })
            .collect();
        super::types::sort_dedup_if_needed(&mut formal_guaranteed_writes);
        let mut formal_guaranteed_write_effects: Vec<(LockSubject, WriteEffect)> =
            exit_guaranteed_write_effects
                .unwrap_or_default()
                .into_iter()
                .filter_map(|(res, eff)| match res {
                    LockResource::Formal(subject) => Some((subject, eff)),
                    _ => None,
                })
                .collect();
        super::types::sort_dedup_if_needed(&mut formal_guaranteed_write_effects);
        let mut formal_returned_case_predicates: Vec<ReturnedCasePredicate<LockSubject>> =
            returned_case_preds
                .into_iter()
                .filter_map(|(case, pred_opt)| {
                    let (LockResource::Formal(subject), predicate, consumed_to_zero) = pred_opt?
                    else {
                        return None;
                    };
                    Some(ReturnedCasePredicate {
                        case,
                        subject,
                        predicate,
                        consumed_to_zero,
                    })
                })
                .collect();
        super::types::sort_dedup_if_needed(&mut formal_returned_case_predicates);
        let own_cycle_wait = spin_cycle_failure.is_some() || own_shared_cycle;
        let masked_cycles_excluded = if !own_cycle_wait {
            true
        } else {
            let reachable: Vec<bool> = block_flags
                .iter()
                .map(|&f| (f & BLOCK_REACHABLE) != 0)
                .collect();
            masked_subgraph_is_acyclic(
                &reachable,
                &successor_ranges,
                &successors,
                &wait_predicates,
                &non_zero_written_resources,
            )
        };
        if let Some(failure) = spin_cycle_failure {
            unresolved_binding.get_or_insert(failure);
        }
        let mut formal_interrupt_wait_predicates: Vec<(LockSubject, ValuePredicate)> =
            wait_predicates
                .into_iter()
                .filter_map(|(res, pred)| match res {
                    LockResource::Formal(subject) => Some((subject, pred)),
                    _ => None,
                })
                .collect();
        for entry in spin_state.callee_interrupt_wait_predicates {
            if !formal_interrupt_wait_predicates.contains(&entry) {
                formal_interrupt_wait_predicates.push(entry);
            }
        }
        super::types::sort_dedup_if_needed(&mut formal_interrupt_wait_predicates);
        let interrupt_wait_subjects = if !spin_state.non_interrupt_unresolved
            && (unresolved_binding.is_some() || !cycle_wait_formals.is_empty())
            && masked_cycles_excluded
        {
            let mut combined: Option<Vec<LockSubject>> = Some(Vec::new());
            if own_cycle_wait {
                if let Some(obs) = &spin_state.observed_atomics {
                    if obs.is_empty() {
                        combined = None;
                    } else if let Some(dest) = combined.as_mut() {
                        for subject in obs {
                            if !dest.contains(subject) {
                                dest.push(subject.clone());
                            }
                        }
                    }
                } else {
                    combined = None;
                }
            }
            if spin_state.has_callee_interrupt_wait {
                if let Some(callee_waits) = spin_state.callee_interrupt_wait_subjects {
                    if callee_waits.is_empty() {
                        combined = None;
                    } else if let Some(dest) = combined.as_mut() {
                        for subject in callee_waits {
                            if !dest.contains(&subject) {
                                dest.push(subject);
                            }
                        }
                    }
                } else {
                    combined = None;
                }
            }
            combined.filter(|subjects| !subjects.is_empty())
        } else {
            None
        };

        let mut cycle_wait_atomics = spin_state.cycle_wait_atomics;
        if own_shared_cycle {
            match (&mut cycle_wait_atomics, &spin_state.observed_atomics) {
                (_, None) => cycle_wait_atomics = None,
                (Some(dest), Some(obs)) => {
                    for subj in obs {
                        if !dest.contains(subj) {
                            dest.push(subj.clone());
                        }
                    }
                }
                (None, Some(_)) => {}
            }
        }

        Some(BodyAnalysis {
            summary: LockOrderSummary {
                acquires: formal_acquires,
                holds_on_return: formal_holds,
                definite_stores: formal_stores,
                constraints: formal_constraints,
                held_while_unmasked: formal_unmasked,
                enables_interrupts,
                definitely_enables_interrupts: exit_saw_must_unmasked.unwrap_or(false),
                masks_on_return: exit_mask == Some(MaskState::Masked),
                unmasked_on_return: exit_mask == Some(MaskState::Unmasked),
                returned_guard,
                returned_references: self.returned_references(machine),
                protocol_events: formal_protocol_events,
                unknown_while_holding,
                unknown_call,
                unresolved_binding,
                may_diverge,
                prepares_workers,
                nonformal_wait,
                opaque_boundary_call,
                may_crash: machine_may_crash,
                observed_atomics: spin_state.observed_atomics,
                interrupt_wait_subjects,
                cycle_wait_formals,
                cycle_wait_atomics,
                spawns_async_workers_on: formal_async_spawns,
                guaranteed_writes: formal_guaranteed_writes,
                guaranteed_write_effects: formal_guaranteed_write_effects,
                interrupt_wait_predicates: formal_interrupt_wait_predicates,
                returned_case_predicates: formal_returned_case_predicates,
                returned_case: exit_returned_case.flatten(),
            },
            all_constraints,
            all_protocol_events,
            exit_held,
            prepared_workers,
            spawns_async_callbacks,
        })
    }
}

mod calls_cleanup;
mod helpers;
#[cfg(test)]
mod path_write_tests;

use helpers::*;

#[cfg(test)]
mod bucket_tests {
    use super::*;

    #[test]
    fn incoming_edge_buckets_dedup_and_preserve_insertion_order() {
        let mut buckets = IncomingEdgeBuckets::new(4);
        assert!(buckets.insert(2, (0, 0)));
        assert!(buckets.insert(2, (1, 3)));
        assert!(!buckets.insert(2, (0, 0)));
        assert!(buckets.insert(3, (2, 1)));

        let mut scratch = Vec::new();
        buckets.collect_into(0, &mut scratch);
        assert!(scratch.is_empty());
        buckets.collect_into(2, &mut scratch);
        assert_eq!(scratch, vec![(0, 0), (1, 3)]);
        buckets.collect_into(3, &mut scratch);
        assert_eq!(scratch, vec![(2, 1)]);
    }

    #[test]
    fn block_held_buckets_union_dedups_and_returns_sorted_entries() {
        use super::super::super::spin::{Comparison, Operand};
        let mut buckets = BlockHeldBuckets::new(3);
        let r0 = LockResource::formal(0, Vec::new());
        let r2 = LockResource::formal(2, Vec::new());
        let cond = SpinCondition {
            comparison: Comparison {
                mask: None,
                order: std::cmp::Ordering::Equal,
                pivot: Operand::Literal(Scalar::Boolean(true)),
            },
            positive: true,
        };

        assert!(buckets.sorted_entries(0).is_empty());
        assert!(buckets.union(1, &[(r2.clone(), cond)]));
        assert!(!buckets.union(1, &[(r2.clone(), cond)]));
        assert!(buckets.union(1, &[(r0.clone(), cond), (r2.clone(), cond)]));
        assert!(!buckets.union(1, &[(r0.clone(), cond)]));

        assert_eq!(buckets.sorted_entries(1), vec![(r0, cond), (r2, cond)]);
        assert!(buckets.sorted_entries(2).is_empty());
    }

    #[test]
    fn block_opt_slice_table_initializes_shrinks_in_place_and_preserves_order() {
        let mut table: BlockOptSliceTable<u32> = BlockOptSliceTable::new(3);
        let mut scratch = Vec::new();
        table.clone_into(0, &mut scratch);
        assert!(scratch.is_empty());

        table.init_empty(0);
        assert!(!table.set_or_retain(0, &[10, 20], |_, _| false));

        assert!(table.set_or_retain(1, &[10, 20, 30, 40], |_, _| true));
        table.clone_into(1, &mut scratch);
        assert_eq!(scratch, vec![10, 20, 30, 40]);

        // Retain only 10, 30, 40 in-place: order preserved, changed == true.
        assert!(table.set_or_retain(1, &[10, 30, 40], |x, _| *x != 20));
        table.clone_into(1, &mut scratch);
        assert_eq!(scratch, vec![10, 30, 40]);

        // Retaining same set again: changed == false.
        assert!(!table.set_or_retain(1, &[10, 30, 40], |x, _| *x != 20));

        // Mutating an element in-place without dropping reports changed == true.
        assert!(table.set_or_retain(1, &[], |x, mutated| {
            if *x == 30 {
                *x = 35;
                *mutated = true;
            }
            true
        }));
        table.clone_into(1, &mut scratch);
        assert_eq!(scratch, vec![10, 35, 40]);
    }

    #[test]
    fn block_index_table_contiguous_and_sparse_lookup() {
        let bid = |v: u64| BlockId::new(v).expect("non-zero block id");
        let mut ids: Vec<BlockId> = (5..15).map(bid).collect();
        let contig = BlockIndexTable::from_block_ids(ids.iter().copied());
        assert_eq!(contig.contiguous_base, Some(5));
        assert!(contig.index.is_empty());
        assert_eq!(contig.get(bid(5)), Some(0));
        assert_eq!(contig.get(bid(14)), Some(9));
        assert_eq!(contig.get(bid(4)), None);
        assert_eq!(contig.get(bid(15)), None);

        ids[3] = bid(999);
        let sparse = BlockIndexTable::from_block_ids(ids.iter().copied());
        assert_eq!(sparse.contiguous_base, None);
        assert_eq!(sparse.get(bid(999)), Some(3));
        assert_eq!(sparse.get(bid(8)), None);
    }

    #[test]
    fn block_bindings_pool_replaces_in_place_and_grows() {
        use super::transfer::BlockBindingsTable;
        let pid = |v: u64| PlaceId::new(v).expect("non-zero place id");
        let b0 = LockBinding::Resource(LockTargets::One(LockResource::formal(0, Vec::new())));
        let b1 = LockBinding::Resource(LockTargets::One(LockResource::formal(1, Vec::new())));
        let b2 = LockBinding::Resource(LockTargets::One(LockResource::formal(2, Vec::new())));

        let mut pool = BlockBindingsPool::new(2);
        let mut inc: Facts<PlaceId, LockBinding> = Facts::default();
        inc.insert(pid(1), b0.clone());
        inc.insert(pid(2), b1.clone());

        pool.set_bindings(0, &inc);
        assert_eq!(pool.pool.len(), 2);
        assert!(!pool.replace_bindings_if_changed(0, &inc));

        // Shrink in-place reuses existing pool slice without appending.
        let mut smaller: Facts<PlaceId, LockBinding> = Facts::default();
        smaller.insert(pid(1), b2.clone());
        assert!(pool.replace_bindings_if_changed(0, &smaller));
        assert_eq!(pool.pool.len(), 2);
        let mut loaded: Facts<PlaceId, LockBinding> = Facts::default();
        pool.load_into(0, &mut loaded);
        assert!(loaded.as_slice() == [(pid(1), b2.clone())]);

        // Growing past current range appends cleanly.
        inc.insert(pid(3), b2.clone());
        assert!(pool.replace_bindings_if_changed(0, &inc));
        assert_eq!(pool.pool.len(), 5);
        pool.load_into(0, &mut loaded);
        assert!(loaded.as_slice() == inc.as_slice());
    }
}
