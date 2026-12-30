//! Per-machine fixed-point state preparation and pruned case-arm analysis.

use super::*;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

/// Operation permission checks walk back through many of the same callers.
/// Keep only repeated top-level preparations, in this exact graph, for one
/// validation. The largest history tables are shared through Arc.
pub(crate) struct PermissionStates<'a> {
    rows: crate::module_analyses::DescriptorRowView<'a>,
    types: &'a [StructuralTypeDeclaration],
    owner: Option<&'a ModuleSummaries<'a>>,
    machines: Vec<(MachineId, PermissionSlot)>, // Sorted by `MachineId` for `unique_machine_row` lookup.
}

#[derive(Default)]
struct PermissionSlot {
    visited: AtomicBool,
    prepared: OnceLock<Arc<PreparedStates>>,
}

impl PermissionSlot {
    fn repeated(&self) -> bool {
        // Only the first visit may skip retention. OnceLock publishes evidence.
        self.visited.swap(true, Ordering::Relaxed)
    }
}

impl<'a> PermissionStates<'a> {
    pub(crate) fn new(analysis: &DescriptorAnalysis<'a>) -> Self {
        let rows = analysis.dataflow.machines;
        let mut machines: Vec<_> = rows
            .machine_ids()
            .map(|identity| (identity, PermissionSlot::default()))
            .collect();
        if !machines.is_sorted_by_key(|row| row.0) {
            machines.sort_unstable_by_key(|row| row.0);
        }
        Self {
            rows,
            types: analysis.dataflow.types,
            owner: analysis.dataflow.shared,
            machines,
        }
    }

    fn repeated(&self, identity: MachineId) -> Option<&PermissionSlot> {
        let (_, slot) = unique_machine_row(&self.machines, identity, |row| row.0)?;
        slot.repeated().then_some(slot)
    }
}

/// The top-level root history borrowed by the remaining checks of that
/// machine. The candidate wave and the single-root closure have different
/// member lists, but follow the same validated edges in the same row family.
pub struct ReferenceHistory<'a> {
    machine: MachineId,
    family: crate::module_analyses::RowFamilyIdentity,
    owner: &'a ModuleSummaries<'a>,
    prepared: Arc<PreparedStates>,
}

#[cfg(test)]
impl ReferenceHistory<'_> {
    pub(crate) fn shares_history_with(
        &self,
        mut analysis: DescriptorAnalysis<'_>,
        depth: usize,
    ) -> bool {
        analysis
            .dataflow
            .states(self.machine, depth)
            .is_some_and(|states| Arc::ptr_eq(&self.prepared.before, &states))
    }
}

impl<'a> DescriptorAnalysis<'a> {
    /// Called only for the root of a fresh candidate analysis, after flow
    /// preparation. Owned dynamic closures have no shareable row family.
    pub(crate) fn reference_history(&self, machine: MachineId) -> Option<ReferenceHistory<'a>> {
        let flow = &self.dataflow;
        let prepared = flow.snapshots.get(&machine)?.ready_arc()?;
        if !prepared
            .callees
            .iter()
            .all(|callee| matches!(flow.summaries.get(callee), Some(Some(_))))
        {
            return None;
        }
        Some(ReferenceHistory {
            machine,
            family: flow.machines.family()?,
            owner: flow.shared?,
            prepared: Arc::clone(prepared),
        })
    }

    /// Only an unchanged, concrete borrowed-storage closure shares the
    /// root's history. The dataflow still checks the entire dependency chain.
    pub fn with_reference_history(mut self, history: Option<&'a ReferenceHistory<'a>>) -> Self {
        let flow = &mut self.dataflow;
        if let Some(history) = history
            && flow.machines.family() == Some(history.family)
            && flow.machines.contains_member(history.machine)
            && flow
                .shared
                .is_some_and(|owner| std::ptr::eq(owner, history.owner))
            && flow.slot_kind == DescriptorSlotKind::BorrowedStorage
            && flow.call_inputs.is_none()
            && !flow.follows_current_returns
            && flow.precomputed.is_none()
            && flow.replaced_rows.is_none()
        {
            flow.reference_history = Some(history);
        }
        self
    }

    pub(crate) fn with_permission_states(mut self, states: &'a PermissionStates<'a>) -> Self {
        let flow = &mut self.dataflow;
        if let Some(owner) = flow.shared
            && flow.slot_kind == DescriptorSlotKind::BorrowedStorage
            && flow.call_inputs.is_none()
            && !flow.follows_current_returns
            && flow.precomputed.is_none()
            && flow.machines.same_rows(states.rows)
            && std::ptr::eq(flow.types, states.types)
            && states
                .owner
                .is_some_and(|original| std::ptr::eq(original, owner))
        {
            flow.permission_states = Some(states);
        }
        self
    }
}

/// Both directions of the permutation share one allocation. The two fields
/// use different indices, so writing one must preserve the other.
#[derive(Clone, Copy, Default)]
struct RankLink {
    row_for_rank: usize,
    rank_for_row: Option<std::num::NonZeroUsize>,
}

impl RankLink {
    fn rank(self) -> usize {
        self.rank_for_row.expect("complete flow permutation").get() - 1
    }
}

pub(crate) struct RankTable<'flow> {
    rows: &'flow [(DescriptorPosition, DescriptorFlowStep)],
    links: &'flow [RankLink], // Bijection between `rows` indices and DFS postorder ranks (higher rank = visited earlier in RPO).
    /// Per-block `[start..end)` slice bounds in `rows` when block IDs are dense.
    block_offsets: &'flow [u32],
}

impl<'flow> RankTable<'flow> {
    fn from_validated_into(
        rows: &'flow [(DescriptorPosition, DescriptorFlowStep)],
        validated: &'flow super::super::case_flow::ValidatedGraph,
        links: &'flow mut Vec<RankLink>,
    ) -> Option<Self> {
        if validated.order_rows.len() != rows.len() {
            return None;
        }
        links.clear();
        links.resize(rows.len(), RankLink::default());
        for (rank, &row) in validated.order_rows.iter().enumerate() {
            let row = row as usize;
            let link = links.get_mut(row)?;
            if link.rank_for_row.is_some() {
                return None;
            }
            link.rank_for_row = std::num::NonZeroUsize::new(rank + 1);
            links[rank].row_for_rank = row;
        }
        Some(Self {
            rows,
            links: links.as_slice(),
            block_offsets: &validated.block_offsets,
        })
    }

    #[inline]
    pub(crate) fn get(&self, position: &DescriptorPosition) -> Option<usize> {
        let row = super::super::case_flow::lookup_row(self.rows, self.block_offsets, position)?;
        Some(self.links[row].rank())
    }

    #[inline]
    fn at(&self, rank: usize) -> (DescriptorPosition, &'flow DescriptorFlowStep) {
        let (position, step) = &self.rows[self.links[rank].row_for_rank];
        (*position, step)
    }

    /// Move snapshots out in flow order so the map never needs to sort states.
    /// Reachable unique states occupy indices `0..reachable_unique_cutoff`, so
    /// after compaction `unique[..reachable_unique_len]` contains strictly the
    /// live reachable states.
    fn snapshots_with_count(
        &self,
        unique_states: &mut Vec<State>,
        state_refcounts: &mut [u32],
        state_id_by_rank: &[u32],
        populated: usize,
        reachable_unique_cutoff: usize,
    ) -> States {
        if populated == 0 {
            unique_states.clear();
            return States::default();
        }
        // Counts are dead after convergence. Reuse them as the old-to-live ID map.
        let mut live = 0u32;
        let mut reachable_live = 0usize;
        for (index, count) in state_refcounts.iter_mut().enumerate() {
            if index == reachable_unique_cutoff {
                reachable_live = live as usize;
            }
            if *count != 0 {
                *count = live;
                live += 1;
            } else {
                *count = u32::MAX;
            }
        }
        if state_refcounts.len() <= reachable_unique_cutoff {
            reachable_live = live as usize;
        }
        if live as usize != unique_states.len() {
            let mut ids = state_refcounts.iter();
            unique_states.retain(|_| *ids.next().expect("one count per state") != u32::MAX);
        }
        let mut entries = Vec::with_capacity(populated);
        for (row, link) in self.links.iter().enumerate() {
            let raw = state_id_by_rank[link.rank()];
            if raw != u32::MAX {
                let reachability = if (raw & PRUNED_STATE_TAG) != 0 {
                    Reachability::PrunedCaseArm
                } else {
                    Reachability::Reachable
                };
                let old_id = (raw & !PRUNED_STATE_TAG) as usize;
                let id = state_refcounts[old_id];
                debug_assert!(id < live);
                debug_assert!(
                    (reachability == Reachability::Reachable) == ((id as usize) < reachable_live)
                );
                entries.push(StateEntry {
                    position: self.rows[row].0,
                    state_id: id,
                    reachability,
                });
            }
        }
        States {
            unique: std::mem::take(unique_states).into_boxed_slice(),
            entries: entries.into_boxed_slice(),
            reachable_unique_len: reachable_live,
        }
    }
}

/// Pending bits drain between passes. Normal exits stay fixed for the machine.
#[derive(Clone, Copy, Default)]
struct RankWord {
    pending: u64,
    normal_exits: u64,
}

/// Reusable per-frame worklist and rank buffers pooled in `MachineSemanticArena`.
/// Recursive `prepare_state_rows` calls lease independent warm frames without
/// allocating fresh `Arc<[RankLink]>`, `Box<[RankWord]>`, or `Vec<State>`.
/// Contiguous pure-passthrough runs share a single `u32` state ID instead of
/// cloning `State` (and bumping 4 `Arc` refcounts) at every scalar operation.
#[derive(Default)]
struct DataflowFrameScratch {
    rank_links: Vec<RankLink>,
    pending_words: Vec<RankWord>,
    unique_states: Vec<State>,
    state_refcounts: Vec<u32>,
    state_id_by_rank: Vec<u32>,
    assigned: Vec<(DescriptorLocation, Value)>,
}

const DATAFLOW_FRAME_RETENTION_LIMIT: usize = 8_192;

impl crate::machine_arena::ReusableArena for DataflowFrameScratch {
    fn reset(&mut self) {
        self.rank_links.clear();
        self.pending_words.clear();
        self.unique_states.clear();
        self.state_refcounts.clear();
        self.state_id_by_rank.clear();
        self.assigned.clear();
    }

    fn trim_oversized(&mut self) {
        self.reset();
        if self.rank_links.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.rank_links = Vec::new();
        }
        if self.pending_words.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.pending_words = Vec::new();
        }
        if self.unique_states.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.unique_states = Vec::new();
        }
        if self.state_refcounts.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.state_refcounts = Vec::new();
        }
        if self.state_id_by_rank.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.state_id_by_rank = Vec::new();
        }
        if self.assigned.capacity() > DATAFLOW_FRAME_RETENTION_LIMIT {
            self.assigned = Vec::new();
        }
    }
}

/// High bit in `state_id_by_rank` marking a pruned case-arm snapshot (`u32::MAX`
/// remains the unpopulated sentinel).
pub(super) const PRUNED_STATE_TAG: u32 = 1u32 << 31;

#[inline]
fn is_reachable_rank_state(raw: u32) -> bool {
    raw != u32::MAX && (raw & PRUNED_STATE_TAG) == 0
}

#[inline]
fn push_unique_state(
    unique_states: &mut Vec<State>,
    state_refcounts: &mut Vec<u32>,
    state: State,
) -> u32 {
    let id = u32::try_from(unique_states.len()).expect("state table fits in u32");
    assert!(
        id < PRUNED_STATE_TAG,
        "state table exceeded 31-bit id limit"
    );
    unique_states.push(state);
    state_refcounts.push(1);
    id
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn merge_owned_into_rank(
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    unique_states: &mut Vec<State>,
    state_refcounts: &mut Vec<u32>,
    state_id_by_rank: &mut [u32],
    states_populated: &mut usize,
    pending: &mut PendingRanks<'_>,
    target_rank: usize,
    carried: State,
    reachability: Reachability,
) {
    let tag = match reachability {
        Reachability::Reachable => 0,
        Reachability::PrunedCaseArm => PRUNED_STATE_TAG,
    };
    let target_id = state_id_by_rank[target_rank];
    if target_id == u32::MAX {
        let id = push_unique_state(unique_states, state_refcounts, carried);
        state_id_by_rank[target_rank] = id | tag;
        *states_populated += 1;
        pending.insert(target_rank);
        return;
    }
    debug_assert!(
        reachability == Reachability::Reachable || (target_id & PRUNED_STATE_TAG) != 0,
        "pruned case-arm merge must never overwrite a reachable snapshot"
    );
    let target_slot = (target_id & !PRUNED_STATE_TAG) as usize;
    if state_refcounts[target_slot] <= 1 {
        if merge_state(type_index, &mut unique_states[target_slot], &carried) {
            pending.insert(target_rank);
        }
    } else if unique_states[target_slot] != carried {
        let mut forked = unique_states[target_slot].clone();
        if merge_state(type_index, &mut forked, &carried) {
            state_refcounts[target_slot] -= 1;
            let new_id = push_unique_state(unique_states, state_refcounts, forked);
            state_id_by_rank[target_rank] = new_id | tag;
            pending.insert(target_rank);
        }
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn propagate_rank_state_id(
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    unique_states: &mut Vec<State>,
    state_refcounts: &mut Vec<u32>,
    state_id_by_rank: &mut [u32],
    states_populated: &mut usize,
    pending: &mut PendingRanks<'_>,
    source_rank: usize,
    target_rank: usize,
) {
    if target_rank == source_rank {
        return;
    }
    let src_id = state_id_by_rank[source_rank];
    let dst_id = state_id_by_rank[target_rank];
    if dst_id == u32::MAX {
        state_id_by_rank[target_rank] = src_id;
        state_refcounts[src_id as usize] += 1;
        *states_populated += 1;
        pending.insert(target_rank);
        return;
    }
    if dst_id == src_id {
        return;
    }
    let src_slot = src_id as usize;
    let dst_slot = dst_id as usize;
    if state_refcounts[dst_slot] <= 1 {
        let changed = if dst_slot < src_slot {
            let (left, right) = unique_states.split_at_mut(src_slot);
            merge_state(type_index, &mut left[dst_slot], &right[0])
        } else {
            let (left, right) = unique_states.split_at_mut(dst_slot);
            merge_state(type_index, &mut right[0], &left[src_slot])
        };
        if changed {
            pending.insert(target_rank);
        }
    } else if unique_states[dst_slot] != unique_states[src_slot] {
        let mut forked = unique_states[dst_slot].clone();
        if merge_state(type_index, &mut forked, &unique_states[src_slot]) {
            state_refcounts[dst_slot] -= 1;
            let new_id = push_unique_state(unique_states, state_refcounts, forked);
            state_id_by_rank[target_rank] = new_id;
            pending.insert(target_rank);
        }
    }
}

thread_local! {
    static DATAFLOW_FRAME_POOL: std::cell::RefCell<Vec<DataflowFrameScratch>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = DATAFLOW_FRAME_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

struct PendingRanks<'a> {
    words: &'a mut [RankWord],
    /// Exclusive upper bound on words that may still have pending bits.
    active_words: usize,
}

impl PendingRanks<'_> {
    fn mark_normal_exit(&mut self, rank: usize) {
        self.words[rank / 64].normal_exits |= 1u64 << (rank % 64);
    }

    #[inline]
    fn insert(&mut self, rank: usize) {
        let word_index = rank / 64;
        self.words[word_index].pending |= 1u64 << (rank % 64);
        self.active_words = self.active_words.max(word_index + 1);
    }

    // Pop the highest pending rank so we drain the worklist in reverse postorder
    // (acyclic predecessors before their joins), using `leading_zeros` for O(1) bit scan.
    #[inline]
    fn pop_last(&mut self) -> Option<(usize, bool)> {
        while self.active_words != 0 {
            let word_index = self.active_words - 1;
            let word = &mut self.words[word_index];
            if word.pending == 0 {
                self.active_words = word_index;
                continue;
            }
            let bit = 63 - word.pending.leading_zeros() as usize;
            let mask = 1u64 << bit;
            word.pending &= !mask;
            if word.pending == 0 {
                self.active_words = word_index;
            }
            return Some((word_index * 64 + bit, word.normal_exits & mask != 0));
        }
        None
    }
}

fn direct_call_in(calls: &[DescriptorInvocation]) -> Option<&DescriptorInvocation> {
    let [call] = calls else {
        return None;
    };
    matches!(
        call.owner,
        DescriptorInvocationOwner::Operation(_) | DescriptorInvocationOwner::InvokeNoNormal(_)
    )
    .then_some(call)
}

/// The suffix starts at the first candidate for this edge. Application
/// stops at the next edge and validates each owner before using it.
pub(super) struct CleanupCalls<'a> {
    pub(super) edge: semantic_vocabulary::EdgeId,
    pub(super) candidates: &'a [DescriptorInvocation],
}

impl<'a> CleanupCalls<'a> {
    fn for_edge(
        calls: &'a [DescriptorInvocation],
        edge: Option<semantic_vocabulary::EdgeId>,
    ) -> Option<Self> {
        let edge = edge?;
        let first = calls.partition_point(|call| {
            call.owner
                < DescriptorInvocationOwner::Cleanup {
                    edge,
                    action_ordinal: 0,
                }
        });
        let candidates = &calls[first..];
        if let DescriptorInvocationOwner::Cleanup {
            edge: owner_edge, ..
        } = candidates.first()?.owner
            && owner_edge != edge
        {
            return None;
        }
        Some(Self { edge, candidates })
    }

    /// A normal exit can have multiple actions but only one cleanup edge.
    fn for_exit(calls: &'a [DescriptorInvocation]) -> Result<Option<Self>, ()> {
        let mut selected: Option<Self> = None;
        for (index, call) in calls.iter().enumerate() {
            if let DescriptorInvocationOwner::Cleanup { edge, .. } = call.owner {
                match &selected {
                    Some(previous) if previous.edge != edge => return Err(()),
                    Some(_) => {}
                    None => {
                        selected = Some(Self {
                            edge,
                            candidates: &calls[index..],
                        })
                    }
                }
            }
        }
        Ok(selected)
    }
}

#[inline]
fn edge_is_passthrough(edge: &descriptor_lifetimes::DescriptorFlowEdge) -> bool {
    edge.parameters.is_empty() && edge.definitions.is_empty() && edge.bindings.is_empty()
}

/// Compact only the current frame. Its parent still owns the preceding requests.
fn freeze_callees(requests: &mut [MachineId]) -> Arc<[MachineId]> {
    if requests.is_empty() {
        return Arc::default();
    }
    if requests.windows(2).all(|pair| pair[0] < pair[1]) {
        return Arc::from(&*requests);
    }
    requests.sort_unstable();
    let mut unique = 1;
    for index in 1..requests.len() {
        if requests[index] != requests[unique - 1] {
            requests[unique] = requests[index];
            unique += 1;
        }
    }
    Arc::from(&requests[..unique])
}

impl<'a> DescriptorDataflow<'a> {
    pub(crate) fn states(&mut self, identity: MachineId, depth: usize) -> Option<Arc<States>> {
        if let Some(cached) = self.snapshots.get(&identity) {
            return cached.ready().map(|prepared| prepared.before.clone());
        }
        self.snapshots
            .insert(identity, PreparedStateCache::Preparing);
        // The Preparing marker must already be visible to dependency
        // adoption. Never reuse nested, specialized or recursive work.
        #[cfg(feature = "publication-profile")]
        let start = self
            .permission_states
            .and_then(|_| crate::publication_profile::clock());
        let share_eligible = depth == 0
            && self.requested_frame_starts.is_empty()
            && !matches!(self.summaries.get(&identity), Some(None));
        let repeated = self
            .permission_states
            .filter(|_| share_eligible)
            .and_then(|table| table.repeated(identity));
        let root = self.reference_history.filter(|history| {
            share_eligible
                && history.machine == identity
                && self.call_inputs.is_none()
                && !self.follows_current_returns
                && self.precomputed.is_none()
                && self.replaced_rows.is_none()
                && self
                    .shared
                    .is_some_and(|owner| std::ptr::eq(owner, history.owner))
        });
        if let Some(known) = repeated
            .and_then(|slot| slot.prepared.get())
            .or_else(|| root.map(|history| &history.prepared))
            && self.adopt_state_dependencies(&known.callees).is_some()
        {
            self.snapshots
                .insert(identity, PreparedStateCache::Ready(Arc::clone(known)));
            #[cfg(feature = "publication-profile")]
            if let Some(start) = start {
                crate::publication_profile::HISTORY_HIT.record(
                    self.machine(identity).map_or(0, |row| row.flow.len()),
                    start,
                );
            }
            return Some(known.before.clone());
        }
        #[cfg(feature = "publication-profile")]
        let measuring = start.map(|start| {
            use crate::publication_profile as profile;
            let positions = self.machine(identity).map_or(0, |row| row.flow.len());
            let counter = match repeated {
                None if depth > 0
                    || !self.requested_frame_starts.is_empty()
                    || matches!(self.summaries.get(&identity), Some(None)) =>
                {
                    &profile::HISTORY_NESTED
                }
                None => &profile::HISTORY_FIRST,
                Some(slot) if slot.prepared.get().is_some() => &profile::HISTORY_BLOCKED,
                Some(_) => &profile::HISTORY_REBUILD,
            };
            (counter, positions, start)
        });
        let incomplete = |position, detail| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: Some(detail),
        };
        let mut failure = incomplete(None, "descriptor state preparation reached its depth bound");
        if self.shared.is_some() {
            self.requested_frame_starts
                .push(self.requested_machines.len());
        }
        let prepared = self.prepare_state_rows(identity, depth, &mut failure);
        if self.shared.is_some()
            && let Some(frame_start) = self.requested_frame_starts.pop()
        {
            self.requested_machines.truncate(frame_start);
        }
        if prepared.is_none() {
            self.snapshots
                .insert(identity, PreparedStateCache::Failed(failure));
        } else if let Some(ready) = self
            .snapshots
            .get(&identity)
            .and_then(PreparedStateCache::ready_arc)
            && ready
                .callees
                .iter()
                .all(|callee| matches!(self.summaries.get(callee), Some(Some(_))))
            && let Some(slot) = repeated
        {
            #[cfg(feature = "publication-profile")]
            let _save = crate::publication_profile::HISTORY_SAVED
                .start(self.machine(identity).map_or(0, |row| row.flow.len()));
            let _ = slot.prepared.set(Arc::clone(ready));
        }
        #[cfg(feature = "publication-profile")]
        if let Some((counter, positions, start)) = measuring {
            counter.record(positions, start);
        }
        prepared
    }

    fn stops_at_direct_call(&mut self, call: Option<&DescriptorInvocation>, depth: usize) -> bool {
        self.follows_current_returns
            && call
                .and_then(DescriptorInvocation::callee)
                .and_then(|callee| self.summary(callee, depth))
                .is_some_and(|summary| summary.result.is_unobserved())
    }

    pub(super) fn prepare_state_rows(
        &mut self,
        identity: MachineId,
        depth: usize,
        failure: &mut DescriptorGraphError,
    ) -> Option<Arc<States>> {
        let incomplete = |position, detail| DescriptorGraphError::IncompleteMachine {
            machine: identity,
            position,
            successor: None,
            detail: Some(detail),
        };
        if depth >= DATAFLOW_CALL_DEPTH_LIMIT {
            return None;
        }
        *failure = DescriptorGraphError::MissingOrAmbiguousMachine(identity);
        let machine = self.machine(identity)?;
        *failure = incomplete(
            None,
            "descriptor case graph or invocation owners are incomplete",
        );
        let validated = self.validate_graph_cached(machine)?;
        *failure = incomplete(
            Some(machine.entry),
            "descriptor entry or initial slot inventory is incomplete",
        );
        let case_storage = super::super::case_flow::Storage::new(self, machine);
        let mut invocation_states = InvocationStates::new();
        let mut pruned_edges = PrunedEdgeTable::default();
        // Visit a branch join after its acyclic predecessors. A backedge still
        // requeues a changed state, and several arrivals only queue it once.
        let mut frame = crate::machine_arena::MachineSemanticArena::acquire(&DATAFLOW_FRAME_POOL);
        let DataflowFrameScratch {
            rank_links,
            pending_words,
            unique_states,
            state_refcounts,
            state_id_by_rank,
            assigned,
        } = &mut *frame;
        let ranks =
            RankTable::from_validated_into(machine.flow.as_slice(), &validated, rank_links)?;
        let entry_rank = ranks.get(&machine.entry)?;
        let row_count = validated.order_rows.len();
        state_id_by_rank.resize(row_count, u32::MAX);
        let mut arrivals = MutableStates::new();
        let mut normal_exits = MutableStates::new();
        let entry_state_id =
            push_unique_state(unique_states, state_refcounts, self.initial(machine)?);
        state_id_by_rank[entry_rank] = entry_state_id;
        let mut states_populated = 1usize;
        let word_count = row_count.div_ceil(64);
        pending_words.resize(word_count, RankWord::default());
        let mut pending = PendingRanks {
            words: pending_words.as_mut_slice(),
            active_words: 0,
        };
        for exit in &machine.normal_exits {
            if let Some(rank) = ranks.get(exit) {
                pending.mark_normal_exit(rank);
            }
        }
        let has_unresolved_writes = !machine.unresolved_contents_writes.is_empty();
        let has_calls = !machine.calls.is_empty();
        let has_case_constructors = !machine.case_constructors.is_empty();
        let has_zeroed_case_roots = !machine.zeroed_case_roots.is_empty();
        let has_contents_transfers = !machine.contents_transfers.is_empty();
        let has_originations = !machine.originations.is_empty();
        let has_case_successors = !machine.case_successors.is_empty();
        let has_edge_predicates = !machine.payload_edge_predicates.is_empty();
        let evaluate_predicates = has_edge_predicates
            && self
                .call_inputs
                .as_ref()
                .is_some_and(|inputs| inputs.machine == machine.id);
        let visit_bound = machine.flow.len().saturating_mul(4096).max(4096);
        pending.insert(entry_rank);
        let mut visits = 0usize;
        while let Some((rank, is_normal_exit)) = pending.pop_last() {
            let (position, step) = ranks.at(rank);
            *failure = incomplete(
                Some(position),
                "descriptor dataflow did not stabilize within its bound",
            );
            visits += 1;
            if visits > visit_bound {
                return None;
            }
            *failure = incomplete(
                Some(position),
                "descriptor flow point has no exact incoming state",
            );
            let calls_at_position = if has_calls {
                machine.calls_at(position)
            } else {
                &[]
            };
            let direct_call = direct_call_in(calls_at_position);
            if self.stops_at_direct_call(direct_call, depth + 1) {
                continue;
            }
            let unresolved_write =
                has_unresolved_writes && machine.unresolved_contents_writes.contains(&position);
            let constructors = if has_case_constructors {
                machine.case_constructors.get(&position)
            } else {
                None
            };
            let zeroed_root = if has_zeroed_case_roots {
                machine.zeroed_case_roots.get(&position).copied()
            } else {
                None
            };
            let contents_transfers = if has_contents_transfers {
                machine.contents_transfers.get(&position)
            } else {
                None
            };
            let originations = if has_originations {
                machine.originations.get(&position)
            } else {
                None
            };
            let pure_passthrough = step.definitions.is_empty()
                && step.consumed.is_empty()
                && step.derivations.is_empty()
                && !unresolved_write
                && direct_call.is_none()
                && constructors.is_none()
                && zeroed_root.is_none()
                && contents_transfers.is_none()
                && originations.is_none()
                && step.native_borrow.is_none();
            let case_successors = if has_case_successors {
                machine.case_successors.get(&position)
            } else {
                None
            };
            let edge_predicates = if has_edge_predicates {
                machine.payload_edge_predicates.get(&position)
            } else {
                None
            };
            let before_id = state_id_by_rank[rank];
            if before_id == u32::MAX {
                return None;
            }
            // Validate the entire fan-out before sharing the source ID with any arm.
            if pure_passthrough
                && !is_normal_exit
                && case_successors.is_none()
                && edge_predicates.is_none()
                && step.successors.iter().all(|edge| {
                    edge_is_passthrough(edge)
                        && edge.effects.is_empty()
                        && edge.borrowed_header_ends.is_empty()
                        && CleanupCalls::for_edge(calls_at_position, edge.edge).is_none()
                })
            {
                for ordinal in 0..step.successor_count() {
                    let target = step.successor_target(ordinal)?;
                    *failure = incomplete(
                        Some(position),
                        "descriptor successor has no actual target flow point",
                    );
                    let target_rank = ranks.get(&target)?;
                    propagate_rank_state_id(
                        &self.type_index,
                        unique_states,
                        state_refcounts,
                        state_id_by_rank,
                        &mut states_populated,
                        &mut pending,
                        rank,
                        target_rank,
                    );
                }
                continue;
            }
            let edge_predicates = edge_predicates.filter(|_| evaluate_predicates);
            let after = if pure_passthrough {
                unique_states[before_id as usize].clone()
            } else {
                let before = &unique_states[before_id as usize];
                let history = HistoryStates::Ranked {
                    unique_states,
                    state_id_by_rank,
                    ranks: &ranks,
                };
                let reads = DescriptorReadDepth::at(machine, before, Some(history));
                *failure = incomplete(
                    Some(position),
                    "descriptor storage transfer cannot be reconstructed",
                );
                let mut after = self.transfer_states(
                    machine,
                    (before, before),
                    &step.definitions,
                    &step.consumed,
                    step.derivations
                        .iter()
                        .map(|(source, destination)| (source, destination)),
                    super::super::case_flow::Transfer::Operation {
                        position,
                        reads: &reads,
                    },
                    &case_storage,
                    assigned,
                )?;
                after.contents_invalidated |= unresolved_write;
                // Escaping a value keeps its loans alive; it does not write
                // its case tag. The transfer above retires case facts at
                // actual writes, including unresolved storage queries.
                if unresolved_write
                    || direct_call
                        .is_some_and(|call| !call.argument_contents.iter().all(Option::is_some))
                {
                    after.cases = Arc::default();
                }
                *failure = incomplete(
                    Some(position),
                    "descriptor case establishment has no exact storage subject",
                );
                if let Some(constructors) = constructors {
                    super::super::case_flow::establish_batch_validated(
                        self,
                        machine,
                        &mut after,
                        constructors,
                        &case_storage,
                    )?;
                }
                if let Some((root, structural_type)) = zeroed_root {
                    super::super::case_flow::establish_zeroed(
                        self,
                        machine,
                        &mut after,
                        root,
                        structural_type,
                    )?;
                }
                if let Some(transfers) = contents_transfers {
                    self.transfer_contents(
                        machine,
                        before,
                        &mut after,
                        transfers,
                        &step.derivations,
                        &reads,
                    );
                }
                *failure = incomplete(
                    Some(position),
                    "descriptor origination has no exact completion coordinate",
                );
                if let Some(origins) = originations {
                    let completed = Some((machine.id, (position.0, position.1.checked_add(1)?)));
                    let empty_projection = Projection::new(&[]);
                    let is_storage_origin =
                        |location: &DescriptorLocation, origin: &DescriptorCallOrigin| {
                            location.path.is_empty()
                                && matches!(origin, DescriptorCallOrigin::Argument { source, projection } if *source == location.root && projection == &empty_projection)
                                && machine.place_types.get(&location.root).is_some_and(|ty| {
                                    !self.is_descriptor(*ty)
                                        || machine
                                            .sequence_construction_indexed(
                                                &self.type_index,
                                                location.root,
                                                completed,
                                            )
                                            .is_some()
                                })
                        };
                    let matches_existing =
                        |location: &DescriptorLocation,
                         origin: &DescriptorCallOrigin,
                         as_storage: bool| {
                            matches!(
                                after.slots.get(location),
                                Some(Some(existing))
                                    if existing.len() == 1
                                        && if as_storage {
                                            matches!(existing.first(), Some(Origin::Storage(current)) if current == location)
                                        } else {
                                            matches!(existing.first(), Some(Origin::Backing(current)) if current == origin)
                                        }
                            )
                        };
                    if let [(location, origin)] = origins {
                        let as_storage = is_storage_origin(location, origin);
                        if !matches_existing(location, origin, as_storage) {
                            let value = if as_storage {
                                Origin::Storage(location.clone())
                            } else {
                                Origin::Backing(origin.clone())
                            };
                            after
                                .slots_mut()
                                .insert(location.clone(), Some(OriginSet::singleton(value)));
                        }
                    } else if !origins.is_empty() {
                        let mut first_update: Option<(DescriptorLocation, Value)> = None;
                        let mut updates: Vec<(DescriptorLocation, Value)> = Vec::new();
                        for (location, origin) in origins {
                            let as_storage = is_storage_origin(location, origin);
                            if matches_existing(location, origin, as_storage) {
                                continue;
                            }
                            let value = if as_storage {
                                Origin::Storage(location.clone())
                            } else {
                                Origin::Backing(origin.clone())
                            };
                            let entry = (location.clone(), Some(OriginSet::singleton(value)));
                            if !updates.is_empty() {
                                updates.push(entry);
                            } else if let Some(first) = first_update.take() {
                                updates.reserve(origins.len());
                                updates.push(first);
                                updates.push(entry);
                            } else {
                                first_update = Some(entry);
                            }
                        }
                        if let Some((location, value)) = first_update {
                            after.slots_mut().insert(location, value);
                        } else if !updates.is_empty() {
                            sort_and_merge_assigned(&mut updates);
                            after.slots_mut().insert_sorted_batch(updates);
                        }
                    }
                }
                if let Some(formation) = step.native_borrow.as_deref() {
                    let (destination, sources) = formation;
                    let mut values = OriginSet::new();
                    if let Some(issued) = originations {
                        for (location, origin) in issued {
                            if location == destination
                                && matches!(origin, DescriptorCallOrigin::NativeAddress { .. })
                            {
                                values.insert(Origin::Backing(origin.clone()));
                            }
                        }
                    }
                    for source in sources {
                        values.extend(self.observed_native_source(machine, source, &reads)?);
                    }
                    if !after.slots.has_origins(destination, &values) {
                        after.slots_mut().insert(destination.clone(), Some(values));
                    }
                }
                if let Some(call) = direct_call
                    && call.argument_contents.iter().all(Option::is_some)
                    && let Err(detail) = self.apply_invocation(
                        machine,
                        before,
                        &mut after,
                        call,
                        depth,
                        &case_storage,
                        &reads,
                    )
                {
                    *failure = self
                        .failed_invocation_preparation(call)
                        .unwrap_or_else(|| incomplete(Some(position), detail));
                    return None;
                }
                after
            };
            if step.successors.iter().any(|edge| {
                edge.bindings
                    .iter()
                    .any(|binding| matches!(binding.source, DescriptorFlowSource::Contents(_)))
            }) {
                arrivals.insert(position, after.clone());
            }
            *failure = incomplete(
                Some(position),
                "descriptor case successors differ from actual control flow",
            );
            let successor_count = step.successor_count();
            if case_successors.is_some_and(|cases| cases.len() != successor_count) {
                return None;
            }
            let mut remaining_after = Some(after);
            if is_normal_exit {
                let Ok(exit_cleanups) = CleanupCalls::for_exit(calls_at_position) else {
                    return None;
                };
                *failure = incomplete(
                    Some(position),
                    "descriptor normal-exit cleanup state cannot be reconstructed",
                );
                let exit_after = if successor_count == 0 {
                    remaining_after
                        .take()
                        .expect("normal exit without successors takes post-step state")
                } else {
                    remaining_after
                        .as_ref()
                        .expect("normal exit with successors borrows post-step state")
                        .clone()
                };
                let completed = if let Some(cleanups) = exit_cleanups {
                    let history = HistoryStates::Ranked {
                        unique_states,
                        state_id_by_rank,
                        ranks: &ranks,
                    };
                    self.apply_cleanup_calls(
                        machine,
                        position,
                        cleanups,
                        exit_after,
                        history,
                        depth,
                        &case_storage,
                        &mut invocation_states,
                    )?
                } else {
                    exit_after
                };
                normal_exits.insert(position, completed);
            }
            match step.flow_successors() {
                crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                    *failure = incomplete(
                        Some(position),
                        "descriptor successor has no actual target flow point",
                    );
                    let target_rank = ranks.get(&target)?;
                    *failure = incomplete(
                        Some(position),
                        "descriptor case selection cannot be reconstructed",
                    );
                    let predicate_blocked = matches!(
                        edge_predicates.and_then(|edges| edges.first()),
                        Some(Some(semantic_vocabulary::Proposition::Equal(left, right)))
                            if matches!(
                                (
                                    self.call_boolean(machine.id, left),
                                    self.call_boolean(machine.id, right),
                                ),
                                (Some(left), Some(right)) if left != right
                            )
                    );
                    if !predicate_blocked {
                        let mut selected = remaining_after
                            .take()
                            .expect("fallthrough successor takes remaining post-step state");
                        let selected = if let Some((predicate, truth)) =
                            case_successors.and_then(|cases| cases.first())
                        {
                            if !super::super::case_flow::select(
                                self,
                                machine,
                                &mut selected,
                                predicate,
                                *truth,
                                &case_storage,
                            )? {
                                if self.call_inputs.is_none() {
                                    pruned_edges.insert_or_replace((position, 0), selected);
                                }
                                None
                            } else {
                                Some(selected)
                            }
                        } else {
                            Some(selected)
                        };
                        if let Some(selected) = selected {
                            merge_owned_into_rank(
                                &self.type_index,
                                unique_states,
                                state_refcounts,
                                state_id_by_rank,
                                &mut states_populated,
                                &mut pending,
                                target_rank,
                                selected,
                                Reachability::Reachable,
                            );
                        }
                    }
                }
                crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                    for (ordinal, edge) in edges.iter().enumerate() {
                        *failure = incomplete(
                            Some(position),
                            "descriptor successor has no actual target flow point",
                        );
                        let target_rank = ranks.get(&edge.target)?;
                        *failure = incomplete(
                            Some(position),
                            "descriptor case selection cannot be reconstructed",
                        );
                        if let Some(Some(semantic_vocabulary::Proposition::Equal(left, right))) =
                            edge_predicates.and_then(|edges| edges.get(ordinal))
                            && let (Some(left), Some(right)) = (
                                self.call_boolean(machine.id, left),
                                self.call_boolean(machine.id, right),
                            )
                            && left != right
                        {
                            continue;
                        }
                        let mut selected = if ordinal + 1 == successor_count {
                            remaining_after
                                .take()
                                .expect("last successor takes remaining post-step state")
                        } else {
                            remaining_after
                                .as_ref()
                                .expect("non-last successor borrows post-step state")
                                .clone()
                        };
                        if let Some((predicate, truth)) =
                            case_successors.and_then(|cases| cases.get(ordinal))
                            && !super::super::case_flow::select(
                                self,
                                machine,
                                &mut selected,
                                predicate,
                                *truth,
                                &case_storage,
                            )?
                        {
                            if self.call_inputs.is_none() {
                                pruned_edges.insert_or_replace((position, ordinal), selected);
                            }
                            continue;
                        }
                        *failure = incomplete(
                            Some(position),
                            "descriptor successor cleanup state cannot be reconstructed",
                        );
                        let edge_cleanups = CleanupCalls::for_edge(calls_at_position, edge.edge);
                        let carried = if edge_is_passthrough(edge) {
                            if let Some(cleanups) = edge_cleanups {
                                let history = HistoryStates::Ranked {
                                    unique_states,
                                    state_id_by_rank,
                                    ranks: &ranks,
                                };
                                self.apply_cleanup_calls(
                                    machine,
                                    position,
                                    cleanups,
                                    selected,
                                    history,
                                    depth,
                                    &case_storage,
                                    &mut invocation_states,
                                )?
                            } else {
                                selected
                            }
                        } else {
                            let history = HistoryStates::Ranked {
                                unique_states,
                                state_id_by_rank,
                                ranks: &ranks,
                            };
                            let cleanup_completed;
                            let completed = if let Some(cleanups) = edge_cleanups {
                                cleanup_completed = self.apply_cleanup_calls(
                                    machine,
                                    position,
                                    cleanups,
                                    selected.clone(),
                                    history,
                                    depth,
                                    &case_storage,
                                    &mut invocation_states,
                                )?;
                                &cleanup_completed
                            } else {
                                &selected
                            };
                            *failure = incomplete(
                                Some(position),
                                "descriptor successor binding cannot be reconstructed",
                            );
                            let reads = DescriptorReadDepth::at(machine, &selected, Some(history));
                            self.transfer_edge_with_scratch(
                                machine,
                                &selected,
                                completed,
                                edge,
                                &case_storage,
                                &reads,
                                assigned,
                            )?
                        };
                        merge_owned_into_rank(
                            &self.type_index,
                            unique_states,
                            state_refcounts,
                            state_id_by_rank,
                            &mut states_populated,
                            &mut pending,
                            target_rank,
                            carried,
                            Reachability::Reachable,
                        );
                    }
                }
            }
        }
        let reachable_unique_cutoff = unique_states.len();
        if !pruned_edges.is_empty() {
            self.analyze_pruned_case_arms(
                machine,
                &ranks,
                &mut pending,
                unique_states,
                state_refcounts,
                state_id_by_rank,
                &mut states_populated,
                pruned_edges,
                depth,
                &case_storage,
                &mut arrivals,
                &mut invocation_states,
            );
        }
        let states = ranks.snapshots_with_count(
            unique_states,
            state_refcounts,
            state_id_by_rank,
            states_populated,
            reachable_unique_cutoff,
        );
        state_refcounts.clear();
        state_id_by_rank.clear();
        assigned.clear();
        let states = Arc::new(states);
        let callees = match self.requested_frame_starts.last() {
            Some(&start) => freeze_callees(&mut self.requested_machines[start..]),
            None => Arc::default(),
        };
        self.snapshots.insert(
            identity,
            PreparedStateCache::Ready(Arc::new(PreparedStates {
                before: states.clone(),
                arrivals,
                invocations: invocation_states,
                normal_exits,
                callees,
                #[cfg(test)]
                visits,
            })),
        );
        Some(states)
    }

    /// Populate [`Reachability::PrunedCaseArm`]-tagged snapshots for blocks
    /// reached only through case-pruned edges (for example, an exhaustive match
    /// arm on a callee whose current body returns only one variant). Never
    /// overwrites any reachable rank or mutates `normal_exits`, so summaries,
    /// frames, and reachable joins stay exact.
    #[allow(clippy::too_many_arguments)]
    fn analyze_pruned_case_arms(
        &mut self,
        machine: &DescriptorMachine,
        ranks: &RankTable<'_>,
        pending: &mut PendingRanks<'_>,
        unique_states: &mut Vec<State>,
        state_refcounts: &mut Vec<u32>,
        state_id_by_rank: &mut [u32],
        states_populated: &mut usize,
        pruned_edges: PrunedEdgeTable,
        depth: usize,
        case_storage: &super::super::case_flow::Storage,
        arrivals: &mut MutableStates,
        invocation_states: &mut InvocationStates,
    ) {
        let has_unresolved_writes = !machine.unresolved_contents_writes.is_empty();
        let has_calls = !machine.calls.is_empty();
        let has_case_constructors = !machine.case_constructors.is_empty();
        let has_zeroed_case_roots = !machine.zeroed_case_roots.is_empty();
        let has_contents_transfers = !machine.contents_transfers.is_empty();
        let has_originations = !machine.originations.is_empty();
        let has_case_successors = !machine.case_successors.is_empty();
        debug_assert_eq!(pending.active_words, 0);
        for ((position, ordinal), mut selected) in pruned_edges.into_entries() {
            let Some(rank) = ranks.get(&position) else {
                continue;
            };
            let (_, step) = ranks.at(rank);
            let Some(edge) = step.successors.get(ordinal) else {
                continue;
            };
            let Some(target_rank) = ranks.get(&edge.target) else {
                continue;
            };
            if is_reachable_rank_state(state_id_by_rank[target_rank]) {
                continue;
            }
            if has_case_successors
                && let Some((predicate, truth)) = machine
                    .case_successors
                    .get(&position)
                    .and_then(|cases| cases.get(ordinal))
                && super::super::case_flow::assume(
                    self,
                    machine,
                    &mut selected,
                    predicate,
                    *truth,
                    case_storage,
                )
                .is_none()
            {
                continue;
            }
            let calls_at_position = if has_calls {
                machine.calls_at(position)
            } else {
                &[]
            };
            let edge_cleanups = CleanupCalls::for_edge(calls_at_position, edge.edge);
            let carried = if edge_is_passthrough(edge) {
                if let Some(cleanups) = edge_cleanups {
                    let history = HistoryStates::Ranked {
                        unique_states,
                        state_id_by_rank,
                        ranks,
                    };
                    let Some(completed) = self.apply_cleanup_calls(
                        machine,
                        position,
                        cleanups,
                        selected,
                        history,
                        depth,
                        case_storage,
                        invocation_states,
                    ) else {
                        continue;
                    };
                    completed
                } else {
                    selected
                }
            } else {
                let history = HistoryStates::Ranked {
                    unique_states,
                    state_id_by_rank,
                    ranks,
                };
                let cleanup_completed;
                let completed = if let Some(cleanups) = edge_cleanups {
                    let Some(completed) = self.apply_cleanup_calls(
                        machine,
                        position,
                        cleanups,
                        selected.clone(),
                        history,
                        depth,
                        case_storage,
                        invocation_states,
                    ) else {
                        continue;
                    };
                    cleanup_completed = completed;
                    &cleanup_completed
                } else {
                    &selected
                };
                let reads = DescriptorReadDepth::at(machine, &selected, Some(history));
                let Some(carried) =
                    self.transfer_edge(machine, &selected, completed, edge, case_storage, &reads)
                else {
                    continue;
                };
                carried
            };
            merge_owned_into_rank(
                &self.type_index,
                unique_states,
                state_refcounts,
                state_id_by_rank,
                states_populated,
                pending,
                target_rank,
                carried,
                Reachability::PrunedCaseArm,
            );
        }
        let mut visits = 0usize;
        let visit_bound = machine.flow.len().saturating_mul(64).max(256);
        while let Some((rank, is_normal_exit)) = pending.pop_last() {
            let raw_before = state_id_by_rank[rank];
            if raw_before == u32::MAX || is_reachable_rank_state(raw_before) {
                continue;
            }
            visits += 1;
            if visits > visit_bound {
                break;
            }
            let (position, step) = ranks.at(rank);
            let calls_at_position = if has_calls {
                machine.calls_at(position)
            } else {
                &[]
            };
            let direct_call = direct_call_in(calls_at_position);
            if self.stops_at_direct_call(direct_call, depth + 1) {
                continue;
            }
            let Some(after) = (|| {
                let before = &unique_states[(raw_before & !PRUNED_STATE_TAG) as usize];
                let history = HistoryStates::Ranked {
                    unique_states,
                    state_id_by_rank,
                    ranks,
                };
                let reads = DescriptorReadDepth::at(machine, before, Some(history));
                let mut after = self.transfer(
                    machine,
                    before,
                    &step.definitions,
                    &step.consumed,
                    step.derivations
                        .iter()
                        .map(|(source, destination)| (source, destination)),
                    super::super::case_flow::Transfer::Operation {
                        position,
                        reads: &reads,
                    },
                    case_storage,
                )?;
                let unresolved_write =
                    has_unresolved_writes && machine.unresolved_contents_writes.contains(&position);
                after.contents_invalidated |= unresolved_write;
                if unresolved_write
                    || direct_call
                        .is_some_and(|call| !call.argument_contents.iter().all(Option::is_some))
                {
                    after.cases = Arc::default();
                }
                if has_case_constructors
                    && let Some(constructors) = machine.case_constructors.get(&position)
                {
                    super::super::case_flow::establish_batch_validated(
                        self,
                        machine,
                        &mut after,
                        constructors,
                        case_storage,
                    )?;
                }
                if has_zeroed_case_roots
                    && let Some(&(root, structural_type)) = machine.zeroed_case_roots.get(&position)
                {
                    super::super::case_flow::establish_zeroed(
                        self,
                        machine,
                        &mut after,
                        root,
                        structural_type,
                    )?;
                }
                if has_contents_transfers
                    && let Some(transfers) = machine.contents_transfers.get(&position)
                {
                    self.transfer_contents(
                        machine,
                        before,
                        &mut after,
                        transfers,
                        &step.derivations,
                        &reads,
                    );
                }
                let originations = if has_originations {
                    machine.originations.get(&position)
                } else {
                    None
                };
                if let Some(origins) = originations {
                    let completed = Some((machine.id, (position.0, position.1.checked_add(1)?)));
                    for (location, origin) in origins {
                        let origin = if matches!(origin, DescriptorCallOrigin::Argument { source, projection } if *source == location.root && location.path.is_empty() && projection == &Projection::new(&[]))
                            && machine.place_types.get(&location.root).is_some_and(|ty| {
                                !self.is_descriptor(*ty)
                                    || machine
                                        .sequence_construction_indexed(
                                            &self.type_index,
                                            location.root,
                                            completed,
                                        )
                                        .is_some()
                            }) {
                            Origin::Storage(location.clone())
                        } else {
                            Origin::Backing(origin.clone())
                        };
                        if !after.slots.has_singleton(location, &origin) {
                            after
                                .slots_mut()
                                .insert(location.clone(), Some(OriginSet::singleton(origin)));
                        }
                    }
                }
                if let Some(formation) = step.native_borrow.as_deref() {
                    let (destination, sources) = formation;
                    let mut values = OriginSet::new();
                    if let Some(issued) = originations {
                        for (location, origin) in issued {
                            if location == destination
                                && matches!(origin, DescriptorCallOrigin::NativeAddress { .. })
                            {
                                values.insert(Origin::Backing(origin.clone()));
                            }
                        }
                    }
                    for source in sources {
                        values.extend(self.observed_native_source(machine, source, &reads)?);
                    }
                    if !after.slots.has_origins(destination, &values) {
                        after.slots_mut().insert(destination.clone(), Some(values));
                    }
                }
                if let Some(call) = direct_call
                    && call.argument_contents.iter().all(Option::is_some)
                    && self
                        .apply_invocation(
                            machine,
                            before,
                            &mut after,
                            call,
                            depth,
                            case_storage,
                            &reads,
                        )
                        .is_err()
                {
                    return None;
                }
                Some(after)
            })() else {
                continue;
            };
            if step.successors.iter().any(|edge| {
                edge.bindings
                    .iter()
                    .any(|binding| matches!(binding.source, DescriptorFlowSource::Contents(_)))
            }) {
                arrivals.insert(position, after.clone());
            }
            if is_normal_exit && let Ok(Some(cleanups)) = CleanupCalls::for_exit(calls_at_position)
            {
                let history = HistoryStates::Ranked {
                    unique_states,
                    state_id_by_rank,
                    ranks,
                };
                let _ = self.apply_cleanup_calls(
                    machine,
                    position,
                    cleanups,
                    after.clone(),
                    history,
                    depth,
                    case_storage,
                    invocation_states,
                );
            }
            let case_successors = if has_case_successors {
                machine.case_successors.get(&position)
            } else {
                None
            };
            let successor_count = step.successor_count();
            let mut remaining_after = Some(after);
            match step.flow_successors() {
                crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                    if let Some(target_rank) = ranks.get(&target)
                        && !is_reachable_rank_state(state_id_by_rank[target_rank])
                    {
                        let mut selected = remaining_after
                            .take()
                            .expect("fallthrough successor takes remaining post-step state");
                        let case_ok = if let Some((predicate, truth)) =
                            case_successors.and_then(|cases| cases.first())
                        {
                            match super::super::case_flow::select(
                                self,
                                machine,
                                &mut selected,
                                predicate,
                                *truth,
                                case_storage,
                            ) {
                                Some(true) => true,
                                Some(false) => super::super::case_flow::assume(
                                    self,
                                    machine,
                                    &mut selected,
                                    predicate,
                                    *truth,
                                    case_storage,
                                )
                                .is_some(),
                                None => false,
                            }
                        } else {
                            true
                        };
                        if case_ok {
                            merge_owned_into_rank(
                                &self.type_index,
                                unique_states,
                                state_refcounts,
                                state_id_by_rank,
                                states_populated,
                                pending,
                                target_rank,
                                selected,
                                Reachability::PrunedCaseArm,
                            );
                        }
                    }
                }
                crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                    for (ordinal, edge) in edges.iter().enumerate() {
                        let Some(target_rank) = ranks.get(&edge.target) else {
                            continue;
                        };
                        if is_reachable_rank_state(state_id_by_rank[target_rank]) {
                            continue;
                        }
                        let mut selected = if ordinal + 1 == successor_count {
                            remaining_after
                                .take()
                                .expect("last successor takes remaining post-step state")
                        } else {
                            remaining_after
                                .as_ref()
                                .expect("non-last successor borrows post-step state")
                                .clone()
                        };
                        if let Some((predicate, truth)) =
                            case_successors.and_then(|cases| cases.get(ordinal))
                        {
                            match super::super::case_flow::select(
                                self,
                                machine,
                                &mut selected,
                                predicate,
                                *truth,
                                case_storage,
                            ) {
                                Some(true) => {}
                                Some(false) => {
                                    if super::super::case_flow::assume(
                                        self,
                                        machine,
                                        &mut selected,
                                        predicate,
                                        *truth,
                                        case_storage,
                                    )
                                    .is_none()
                                    {
                                        continue;
                                    }
                                }
                                None => continue,
                            }
                        }
                        let edge_cleanups = CleanupCalls::for_edge(calls_at_position, edge.edge);
                        let carried = if edge_is_passthrough(edge) {
                            if let Some(cleanups) = edge_cleanups {
                                let history = HistoryStates::Ranked {
                                    unique_states,
                                    state_id_by_rank,
                                    ranks,
                                };
                                let Some(completed) = self.apply_cleanup_calls(
                                    machine,
                                    position,
                                    cleanups,
                                    selected,
                                    history,
                                    depth,
                                    case_storage,
                                    invocation_states,
                                ) else {
                                    continue;
                                };
                                completed
                            } else {
                                selected
                            }
                        } else {
                            let history = HistoryStates::Ranked {
                                unique_states,
                                state_id_by_rank,
                                ranks,
                            };
                            let cleanup_completed;
                            let completed = if let Some(cleanups) = edge_cleanups {
                                let Some(completed) = self.apply_cleanup_calls(
                                    machine,
                                    position,
                                    cleanups,
                                    selected.clone(),
                                    history,
                                    depth,
                                    case_storage,
                                    invocation_states,
                                ) else {
                                    continue;
                                };
                                cleanup_completed = completed;
                                &cleanup_completed
                            } else {
                                &selected
                            };
                            let reads = DescriptorReadDepth::at(machine, &selected, Some(history));
                            let Some(carried) = self.transfer_edge(
                                machine,
                                &selected,
                                completed,
                                edge,
                                case_storage,
                                &reads,
                            ) else {
                                continue;
                            };
                            carried
                        };
                        merge_owned_into_rank(
                            &self.type_index,
                            unique_states,
                            state_refcounts,
                            state_id_by_rank,
                            states_populated,
                            pending,
                            target_rank,
                            carried,
                            Reachability::PrunedCaseArm,
                        );
                    }
                }
            }
        }
    }

    pub(crate) fn prepare_states(&mut self, identity: MachineId) -> Option<()> {
        self.prepare_states_checked(identity).ok()
    }

    pub(crate) fn prepare_states_checked(
        &mut self,
        identity: MachineId,
    ) -> Result<(), DescriptorGraphError> {
        if !self.snapshots.contains_key(&identity) {
            let _ = self.states(identity, 0);
        }
        match self.snapshots.get(&identity) {
            Some(PreparedStateCache::Ready(_)) => Ok(()),
            Some(PreparedStateCache::Failed(error)) => Err(*error),
            Some(PreparedStateCache::Preparing) => Err(DescriptorGraphError::IncompleteMachine {
                machine: identity,
                position: None,
                successor: None,
                detail: Some("descriptor state preparation is recursively in progress"),
            }),
            None => Err(DescriptorGraphError::MissingOrAmbiguousMachine(identity)),
        }
    }

    pub(super) fn failed_invocation_preparation(
        &self,
        call: &DescriptorInvocation,
    ) -> Option<DescriptorGraphError> {
        let failed = |identity| match self.snapshots.get(&identity) {
            Some(PreparedStateCache::Failed(error)) => Some(*error),
            _ => None,
        };
        match &call.target {
            DescriptorInvocationTarget::Machine(identity)
            | DescriptorInvocationTarget::PrepareWorker {
                worker: identity, ..
            } => failed(*identity),
            DescriptorInvocationTarget::Public {
                effects_machine: Some(identity),
                ..
            } => failed(*identity),
            DescriptorInvocationTarget::Public { realizations, .. } => {
                realizations.iter().find_map(|identity| failed(*identity))
            }
            DescriptorInvocationTarget::Provider { .. } => None,
        }
    }
}

#[test]
fn frozen_callees_are_unique_and_survive_frame_reuse() {
    let machine = |raw| MachineId::new(raw).unwrap();
    let mut requests = [9, 3, 9, 2, 3, 2].map(machine);
    let inner = freeze_callees(&mut requests[1..]);
    assert_eq!(requests[0], machine(9));
    assert_eq!(&*inner, &[machine(2), machine(3), machine(9)]);
    requests[1] = machine(10);
    let outer = freeze_callees(&mut requests[..2]);
    assert_eq!(&*outer, &[machine(9), machine(10)]);
    assert_eq!(inner[0], machine(2));
    assert!(freeze_callees(&mut []).is_empty());
}

#[test]
fn cleanup_selection_borrows_from_the_first_matching_action() {
    let edge = |raw| semantic_vocabulary::EdgeId::new(raw).unwrap();
    let invocation = |owner| DescriptorInvocation {
        owner,
        target: DescriptorInvocationTarget::Machine(MachineId::new(1).unwrap()),
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        arguments: Vec::new(),
        argument_contents: Vec::new(),
        result: None,
    };
    let cleanup = |raw, action_ordinal| {
        invocation(DescriptorInvocationOwner::Cleanup {
            edge: edge(raw),
            action_ordinal,
        })
    };
    let calls = [
        invocation(DescriptorInvocationOwner::InvokeNoNormal(edge(1))),
        cleanup(2, 0),
        cleanup(2, 3),
        cleanup(4, 1),
    ];
    for missing in [None, Some(edge(1)), Some(edge(3)), Some(edge(5))] {
        assert!(CleanupCalls::for_edge(&calls, missing).is_none());
    }
    for (raw, first) in [(2, 1), (4, 3)] {
        let selected = CleanupCalls::for_edge(&calls, Some(edge(raw))).unwrap();
        assert_eq!(selected.edge, edge(raw));
        assert!(std::ptr::eq(selected.candidates, &calls[first..]));
    }
    assert!(CleanupCalls::for_exit(&[]).unwrap().is_none());
    assert!(CleanupCalls::for_exit(&calls[..1]).unwrap().is_none());
    let exit = CleanupCalls::for_exit(&calls[..3]).unwrap().unwrap();
    assert_eq!(exit.edge, edge(2));
    assert!(std::ptr::eq(exit.candidates, &calls[1..3]));
    assert!(CleanupCalls::for_exit(&calls).is_err());
}

#[test]
fn permission_history_reuses_every_repeat_without_a_wrapping_visit_count() {
    let slot = PermissionSlot::default();
    assert!(!slot.repeated());
    for _ in 0..=u8::MAX {
        assert!(slot.repeated());
    }
}

#[cfg(test)]
mod rank_tests {
    use super::*;
    use semantic_vocabulary::BlockId;

    #[test]
    fn pending_ranks_preserve_normal_exits_across_passes() {
        let mut words = [RankWord::default(); 5];
        let mut pending = PendingRanks {
            words: &mut words,
            active_words: 0,
        };
        assert_eq!(pending.pop_last(), None);
        for rank in [0, 64, 256] {
            pending.mark_normal_exit(rank);
        }
        for rank in [5, 70, 127, 70, 63, 64, 256, 0] {
            pending.insert(rank);
        }
        for expected in [
            (256, true),
            (127, false),
            (70, false),
            (64, true),
            (63, false),
            (5, false),
            (0, true),
        ] {
            assert_eq!(pending.pop_last(), Some(expected));
        }
        assert_eq!(pending.pop_last(), None);
        assert_eq!(pending.active_words, 0);

        pending.insert(64);
        pending.insert(256);
        assert_eq!(pending.pop_last(), Some((256, true)));
        assert_eq!(pending.pop_last(), Some((64, true)));
        assert_eq!(pending.pop_last(), None);
        assert_eq!(pending.active_words, 0);
    }

    #[test]
    fn sparse_flow_ranks_round_trip_and_require_a_permutation() {
        use super::super::case_flow::{ValidatedGraph, build_block_offsets};

        let first = (BlockId::new(1).unwrap(), 0);
        let second = (first.0, 5);
        let last = (BlockId::new(90).unwrap(), 2);
        let rows = [first, second, last].map(|point| (point, DescriptorFlowStep::default()));
        let order = [last, first, second];
        let validated = ValidatedGraph {
            order_rows: std::sync::Arc::from([2, 0, 1]),
            block_offsets: build_block_offsets(&rows),
        };
        let mut links = Vec::new();
        let ranks = RankTable::from_validated_into(&rows, &validated, &mut links).unwrap();
        for (rank, &point) in order.iter().enumerate() {
            assert_eq!(ranks.get(&point), Some(rank));
            let (position, step) = ranks.at(rank);
            assert_eq!(position, point);
            assert!(std::ptr::eq(step, &rows[[2, 0, 1][rank]].1));
        }
        let invalidated = State {
            contents_invalidated: true,
            ..State::default()
        };
        let mut unique = vec![State::default(), invalidated, State::default()];
        let mut refcounts = [0u32, 1, 1];
        let snapshots =
            ranks.snapshots_with_count(&mut unique, &mut refcounts, &[1, 2, u32::MAX], 2, 3);
        assert_eq!(snapshots.len(), 2);
        assert_eq!(snapshots.unique.len(), 2);
        assert!(!snapshots.get(&first).unwrap().contents_invalidated);
        assert!(snapshots.get(&second).is_none());
        assert!(snapshots.get(&last).unwrap().contents_invalidated);
        assert!(
            ranks
                .snapshots_with_count(&mut Vec::new(), &mut [], &[u32::MAX; 3], 0, 0)
                .entries
                .is_empty()
        );

        let missing = (first.0, 1);
        assert_eq!(ranks.get(&missing), None);
        let oob = ValidatedGraph {
            order_rows: std::sync::Arc::from([2, 0, 9]),
            block_offsets: std::sync::Arc::from([]),
        };
        let dup = ValidatedGraph {
            order_rows: std::sync::Arc::from([2, 0, 2]),
            block_offsets: std::sync::Arc::from([]),
        };
        let short = ValidatedGraph {
            order_rows: std::sync::Arc::from([2, 0]),
            block_offsets: std::sync::Arc::from([]),
        };
        let empty = ValidatedGraph {
            order_rows: std::sync::Arc::from([]),
            block_offsets: std::sync::Arc::from([]),
        };
        let mut scratch_links = Vec::new();
        assert!(RankTable::from_validated_into(&rows, &oob, &mut scratch_links).is_none());
        assert!(RankTable::from_validated_into(&rows, &dup, &mut scratch_links).is_none());
        assert!(RankTable::from_validated_into(&rows, &short, &mut scratch_links).is_none());
        assert!(RankTable::from_validated_into(&[], &empty, &mut scratch_links).is_some());
    }

    #[test]
    fn pruned_edge_table_promotes_past_inline_threshold_and_replaces_in_place() {
        let mut table = PrunedEdgeTable::default();
        assert!(table.is_empty());
        for step in 1..=36u32 {
            let key = (
                (BlockId::new(u64::from(step)).unwrap(), step),
                step as usize % 3,
            );
            let initial = State {
                contents_invalidated: false,
                ..State::default()
            };
            table.insert_or_replace(key, initial);
        }
        assert!(table.entries.is_promoted());
        let target_key = ((BlockId::new(5).unwrap(), 5), 2usize);
        table.insert_or_replace(
            target_key,
            State {
                contents_invalidated: true,
                ..State::default()
            },
        );
        let entries = table.into_entries();
        assert_eq!(entries.len(), 36);
        let replaced = entries
            .iter()
            .find(|&&(key, _)| key == target_key)
            .expect("replaced entry present");
        assert!(replaced.1.contents_invalidated);
    }
}

fn hash_pruned_edge_key(key: (DescriptorPosition, usize)) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(key)
}

// Small-table map from pruned `(position, successor_ordinal)` edges to their incoming
// state; backed by `arena::InlineProbeTable`.
#[derive(Default)]
struct PrunedEdgeTable {
    entries: arena::InlineProbeTable<((DescriptorPosition, usize), State)>,
}

impl PrunedEdgeTable {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn into_entries(self) -> Vec<((DescriptorPosition, usize), State)> {
        self.entries.into_vec()
    }

    fn insert_or_replace(&mut self, key: (DescriptorPosition, usize), state: State) {
        let hash = hash_pruned_edge_key(key);
        if let Some((_, existing)) = self
            .entries
            .get_mut(hash, |&(entry_key, _)| entry_key == key)
        {
            *existing = state;
        } else {
            let _ = self.entries.push_unchecked(hash, (key, state));
        }
    }
}
