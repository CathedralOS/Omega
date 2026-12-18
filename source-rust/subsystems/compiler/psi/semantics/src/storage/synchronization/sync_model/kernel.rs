// Support module for `sync_model`: implements the Layer 3 universal (`∀`)
// witness-checking kernel for lock-order acyclicity over `ConflictCheck`,
// monotone fixed-point wait discharge, async-worker enabling, and
// compositional signal/capacity-pool progress.

use super::predicates::{ValuePredicate, WriteEffect};
use crate::storage::synchronization::composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolStep, SignalId,
};
use crate::storage::synchronization::lock_order::{
    AsyncBackedField, ConflictCheck, LockOrderEdge, LockResource,
};
use crate::storage::synchronization::progress::{PrivateWaitFailure, ProgressFailure};
use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::StructuralPathSegment;

/// Exact cell identity check for positive properties (discharging a wait or
/// proving a release). Always implies `ConflictCheck::conflicts_with`
/// (`may_overlap`) and never returns `true` across `AllElements`,
/// `RuntimeIndex`, or `ProviderResult` aliases.
pub(in crate::storage::synchronization) fn lock_resource_must_equal(
    a: &LockResource,
    b: &LockResource,
) -> bool {
    let exact_path = |path: &[StructuralPathSegment]| {
        path.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Referent
            )
        })
    };
    match (a, b) {
        (LockResource::Formal(la), LockResource::Formal(lb)) => {
            la.parameter == lb.parameter && la.path == lb.path && exact_path(&la.path)
        }
        (
            LockResource::Local {
                allocation: aa,
                path: pa,
            },
            LockResource::Local {
                allocation: ab,
                path: pb,
            },
        ) => aa == ab && pa == pb && exact_path(pa),
        _ => false,
    }
}

/// Check 1: Lock-order and interrupt-preemption acyclicity over `may_overlap`
/// (`ConflictCheck`).
///
/// Rejects self-loops (`Deadlock`) and multi-node cycles (`LockOrderCycle`).
/// Store each request once and share each resource's possible holders
/// across all requests, including the independent rank check.
pub(in crate::storage::synchronization) fn check_lock_order_acyclic<R: Ord + ConflictCheck>(
    edges: &[LockOrderEdge<R>],
) -> Option<PrivateWaitFailure> {
    for edge in edges {
        if edge.before.conflicts_with(&edge.after) {
            return Some(PrivateWaitFailure {
                machine: edge.machine,
                operation: edge.operation,
                cause: ProgressFailure::Deadlock,
            });
        }
    }
    if edges.is_empty() {
        return None;
    }

    let mut nodes: Vec<&R> = Vec::with_capacity(edges.len() * 2);
    for edge in edges {
        nodes.push(&edge.before);
        nodes.push(&edge.after);
    }
    if nodes.len() > 1 && nodes.windows(2).any(|pair| pair[0] >= pair[1]) {
        nodes.sort_unstable();
        nodes.dedup();
    }

    let node_count = nodes.len();
    let node_index = |resource: &R| nodes.binary_search(&resource).expect("node indexed");
    // A row starts with the resource itself, then aliases in node order.
    let mut conflict_pairs = Vec::new();
    let mut conflict_offsets = vec![1usize; node_count + 1];
    conflict_offsets[0] = 0;
    for left_index in 0..node_count {
        for right_index in (left_index + 1)..node_count {
            if nodes[left_index].conflicts_with(nodes[right_index]) {
                conflict_pairs.push((left_index, right_index));
                conflict_offsets[left_index + 1] += 1;
                conflict_offsets[right_index + 1] += 1;
            }
        }
    }
    for node in 0..node_count {
        conflict_offsets[node + 1] += conflict_offsets[node];
    }
    let mut conflict_slots = vec![0usize; conflict_offsets[node_count]];
    let mut conflict_cursors = conflict_offsets[..node_count].to_vec();
    for node in 0..node_count {
        conflict_slots[conflict_cursors[node]] = node;
        conflict_cursors[node] += 1;
    }
    for (left_index, right_index) in conflict_pairs {
        conflict_slots[conflict_cursors[left_index]] = right_index;
        conflict_cursors[left_index] += 1;
        conflict_slots[conflict_cursors[right_index]] = left_index;
        conflict_cursors[right_index] += 1;
    }

    let possible_holders = |requested: usize| {
        &conflict_slots[conflict_offsets[requested]..conflict_offsets[requested + 1]]
    };

    struct Request {
        held: usize,
        requested: usize,
        next: usize,
    }

    #[derive(Clone, Copy, Default)]
    struct Walk {
        pending: usize,
        holder_index: usize,
        parent: usize,
    }

    // Keep the input index as the diagnostic site. Prepending in reverse
    // preserves the original request order for each held lock. Zero ends a row.
    let mut walks = vec![Walk::default(); node_count];
    let mut requests: Vec<_> = edges
        .iter()
        .map(|edge| Request {
            held: node_index(&edge.before),
            requested: node_index(&edge.after),
            next: 0,
        })
        .collect();
    for (index, request) in requests.iter_mut().enumerate().rev() {
        let walk = &mut walks[request.held];
        request.next = walk.pending;
        walk.pending = index + 1;
    }

    // Zero means unseen, one means active, and completed nodes get ranks
    // from two. A root resumes at its own completed row to end the walk.
    let mut rank = conflict_cursors;
    rank.fill(0);
    let mut next_rank = 2usize;
    for root in 0..node_count {
        if rank[root] != 0 {
            continue;
        }
        let mut held = root;
        rank[held] = 1;
        walks[held].parent = held;
        while rank[held] == 1 {
            let walk = &mut walks[held];
            let Some(index) = walk.pending.checked_sub(1) else {
                rank[held] = next_rank;
                next_rank += 1;
                held = walk.parent;
                continue;
            };
            let request = &requests[index];
            let holders = possible_holders(request.requested);
            let holder = holders[walk.holder_index];
            walk.holder_index += 1;
            if walk.holder_index == holders.len() {
                walk.pending = request.next;
                walk.holder_index = 0;
            }
            match rank[holder] {
                1 => {
                    return Some(PrivateWaitFailure {
                        machine: edges[index].machine,
                        operation: edges[index].operation,
                        cause: ProgressFailure::LockOrderCycle,
                    });
                }
                0 => {
                    walks[holder].parent = held;
                    rank[holder] = 1;
                    held = holder;
                }
                _ => {}
            }
        }
    }

    // Check every input obligation independently of the links consumed
    // above. Every possible holder must rank below the held resource.
    for (edge, request) in edges.iter().zip(&requests) {
        if !certifies_lock_edge(
            &rank,
            request.held,
            request.requested,
            possible_holders(request.requested),
        ) {
            return Some(PrivateWaitFailure {
                machine: edge.machine,
                operation: edge.operation,
                cause: ProgressFailure::Unproved,
            });
        }
    }
    None
}

fn certifies_lock_edge(rank: &[usize], before: usize, after: usize, aliases: &[usize]) -> bool {
    let Some(&held) = rank.get(before) else {
        return false;
    };
    let lower = |target: usize| {
        rank.get(target)
            .is_some_and(|&value| value >= 2 && value < held)
    };
    lower(after) && aliases.iter().copied().all(lower)
}

/// One wait obligation in the universal fixed-point wait discharge check.
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct WaitObligation {
    pub resource: LockResource,
    pub predicate: ValuePredicate,
    pub machine: MachineId,
    pub operation: OperationId,
}

/// Summary of one concurrent participant for fixed-point wait discharge.
#[cfg_attr(not(test), allow(dead_code))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct WaitParticipant {
    pub waits: Vec<WaitObligation>,
    pub must_writes: Vec<(LockResource, WriteEffect)>,
    pub may_diverge: bool, // If true, participant can never enter `unblocked` or publish `must_writes`.
    pub may_crash: bool, // If true, participant can never enter `unblocked` or publish `must_writes`.
    pub has_unknown_call: bool, // If true, fail closed and withhold `must_writes`.
}

/// Check 2: Monotone fixed-point wait discharge (`∀` waits).
///
/// A wait `(P, pred)` is discharged only by an active guaranteed write
/// `(Q, eff)` with `lock_resource_must_equal(P, Q)` and `eff.implies(pred)`.
/// A participant enters `unblocked` (publishing its `must_writes`) only when
/// **all** of its waits are discharged and it has
/// `!may_diverge && !may_crash && !has_unknown_call`.
#[cfg_attr(not(test), allow(dead_code))]
pub(in crate::storage::synchronization) fn check_wait_discharge(
    initial_writes: &[(LockResource, WriteEffect)],
    participants: &[WaitParticipant],
) -> Option<PrivateWaitFailure> {
    if participants.is_empty() {
        return None;
    }
    let mut active_writes: Vec<(LockResource, WriteEffect)> = initial_writes.to_vec();
    let mut unblocked = vec![false; participants.len()];

    loop {
        let mut progressed = false;
        for (idx, participant) in participants.iter().enumerate() {
            if unblocked[idx] {
                continue;
            }
            if participant.may_diverge || participant.may_crash || participant.has_unknown_call {
                continue;
            }
            let all_discharged = participant.waits.iter().all(|wait| {
                active_writes.iter().any(|(q, eff)| {
                    lock_resource_must_equal(&wait.resource, q) && eff.implies(wait.predicate)
                })
            });
            if all_discharged {
                unblocked[idx] = true;
                active_writes.extend(participant.must_writes.iter().cloned());
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }

    for (idx, participant) in participants.iter().enumerate() {
        if unblocked[idx] {
            continue;
        }
        for wait in &participant.waits {
            let satisfied = active_writes.iter().any(|(q, eff)| {
                lock_resource_must_equal(&wait.resource, q) && eff.implies(wait.predicate)
            });
            if !satisfied {
                return Some(PrivateWaitFailure {
                    machine: wait.machine,
                    operation: wait.operation,
                    cause: ProgressFailure::Unproved,
                });
            }
        }
    }
    None
}

/// Universal (`∀`) check for whether an asynchronous worker's guaranteed
/// mutation of `target` is enabled by the caller's `guaranteed_writes`.
///
/// Enforces strict `lock_resource_must_equal` (never May-overlap
/// `conflicts_with`) for both matching `target` against `entry.mutated` and
/// discharging **every** wait in `entry.blocked_on` (never `waits.iter().any`).
pub(in crate::storage::synchronization) fn async_entry_is_enabled(
    entry: &AsyncBackedField<LockResource>,
    guaranteed_writes: &[LockResource],
) -> bool {
    match &entry.blocked_on {
        None => true,
        Some(waits) => {
            !waits.is_empty()
                && waits.iter().all(|w| {
                    guaranteed_writes
                        .iter()
                        .any(|gw| lock_resource_must_equal(w, gw))
                })
        }
    }
}

/// Universal (`∀`) check for whether `resource` is backed by an enabled
/// asynchronous worker mutation.
pub(in crate::storage::synchronization) fn resource_is_async_backed(
    resource: &LockResource,
    async_backed: &[AsyncBackedField<LockResource>],
    guaranteed_writes: &[LockResource],
) -> bool {
    async_backed.iter().any(|entry| {
        lock_resource_must_equal(resource, &entry.mutated)
            && async_entry_is_enabled(entry, guaranteed_writes)
    })
}

/// Packed bitset with open-addressed sparse overflow for enabled signal IDs.
/// IDs `< 64` live inline with zero heap allocation; IDs `< 65_536` use dense
/// packed `u64` words; higher sparse IDs use an open-addressed table.
#[derive(Clone, Default)]
struct EnabledSignals {
    low_mask: u64,          // Inline bitset for signal IDs 0..64.
    extra_words: Vec<u64>, // Dense packed bitset for signal IDs 64..DENSE_LIMIT; word 0 covers 64..128.
    sparse_slots: Vec<u32>, // Power-of-two linear-probing table for IDs >= DENSE_LIMIT; 0 marks empty (valid because DENSE_LIMIT > 0).
    sparse_count: usize,    // Occupied entries in `sparse_slots`.
}

impl EnabledSignals {
    const DENSE_LIMIT: u32 = 65_536;
    const EMPTY_SPARSE_SLOT: u32 = 0;

    fn from_slice(signals: &[SignalId]) -> Self {
        let mut set = Self::default();
        for &signal in signals {
            set.insert(signal);
        }
        set
    }

    fn hash_signal(raw: u32) -> usize {
        (raw.wrapping_mul(0x9E37_79B1)) as usize
    }

    fn contains(&self, signal: SignalId) -> bool {
        let raw = signal.0;
        if raw < 64 {
            return (self.low_mask & (1u64 << raw)) != 0;
        }
        if raw < Self::DENSE_LIMIT {
            let word_index = ((raw >> 6) - 1) as usize;
            return self
                .extra_words
                .get(word_index)
                .is_some_and(|&word| (word & (1u64 << (raw & 63))) != 0);
        }
        if self.sparse_slots.is_empty() {
            return false;
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::hash_signal(raw) & mask;
        loop {
            let stored = self.sparse_slots[slot_index];
            if stored == Self::EMPTY_SPARSE_SLOT {
                return false;
            }
            if stored == raw {
                return true;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert(&mut self, signal: SignalId) {
        let raw = signal.0;
        if raw < 64 {
            self.low_mask |= 1u64 << raw;
            return;
        }
        if raw < Self::DENSE_LIMIT {
            let word_index = ((raw >> 6) - 1) as usize;
            if word_index >= self.extra_words.len() {
                self.extra_words.resize(word_index + 1, 0);
            }
            self.extra_words[word_index] |= 1u64 << (raw & 63);
            return;
        }
        debug_assert_ne!(raw, Self::EMPTY_SPARSE_SLOT);
        if self.sparse_slots.is_empty() {
            self.sparse_slots.resize(16, Self::EMPTY_SPARSE_SLOT);
        } else if (self.sparse_count + 1) * 10 >= self.sparse_slots.len() * 7 {
            // Keep load factor under 70% using integer multiplication to avoid division.
            let next_capacity = self.sparse_slots.len() * 2;
            let old_slots = std::mem::replace(
                &mut self.sparse_slots,
                vec![Self::EMPTY_SPARSE_SLOT; next_capacity],
            );
            let mask = next_capacity - 1;
            for existing in old_slots {
                if existing == Self::EMPTY_SPARSE_SLOT {
                    continue;
                }
                let mut slot_index = Self::hash_signal(existing) & mask;
                while self.sparse_slots[slot_index] != Self::EMPTY_SPARSE_SLOT {
                    slot_index = (slot_index + 1) & mask;
                }
                self.sparse_slots[slot_index] = existing;
            }
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::hash_signal(raw) & mask;
        loop {
            let stored = self.sparse_slots[slot_index];
            if stored == Self::EMPTY_SPARSE_SLOT {
                self.sparse_slots[slot_index] = raw;
                self.sparse_count += 1;
                return;
            }
            if stored == raw {
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

/// Check 4: Monotone fixed-point progress checking over cooperating
/// participants, signals, finite capacity pools, and timeout alternatives.
pub(in crate::storage::synchronization) fn check_protocol_composition(
    initial_signals: &[SignalId],
    pools: &[CapacityPool],
    participants: &[ParticipantProtocol],
) -> Option<PrivateWaitFailure> {
    let mut enabled = EnabledSignals::from_slice(initial_signals);

    // Worker pools already arrive in ID order. Only arbitrary compositions
    // need a private copy to sort or combine conflicting declarations.
    let mut normalized;
    let pools = if pools.windows(2).all(|pair| pair[0].id < pair[1].id) {
        pools
    } else {
        normalized = pools.to_vec();
        normalized.sort_unstable_by_key(|pool| (pool.id, pool.capacity));
        // Keep the least capacity if declarations disagree.
        normalized.dedup_by_key(|pool| pool.id);
        &normalized
    };

    // Positions and pool balances coexist during scheduling. The order and
    // interleaving proofs then reuse the balances as held counts and flags.
    let mut scratch = Vec::with_capacity(participants.len() + pools.len());
    scratch.resize(participants.len(), 0usize);
    scratch.extend(pools.iter().map(|pool| pool.capacity));
    let (positions, pool_scratch) = scratch.split_at_mut(participants.len());

    // Publications reachable without consuming capacity are guaranteed even
    // if every contested pool is exhausted. Keep this set apart from signals
    // observed only on the successful schedule.
    let guaranteed = if pools.is_empty() {
        EnabledSignals::default()
    } else {
        let mut guaranteed = enabled.clone();
        advance_protocols(participants, positions, &mut guaranteed, &[], &mut []);
        positions.fill(0);
        guaranteed
    };
    let complete = advance_protocols(participants, positions, &mut enabled, pools, pool_scratch);
    if !complete && let Some(failure) = classify_stuck(participants, positions) {
        return Some(failure);
    }
    check_pool_order(pools, participants, pool_scratch).or_else(|| {
        check_capacity_interleaving_sorted(&guaranteed, pools, participants, pool_scratch)
    })
}

// Lock-derived pool IDs are dense. A sparse ID can still name a declared
// pool anywhere in the sorted slice.
fn pool_index(pools: &[CapacityPool], id: PoolId) -> Option<usize> {
    let index = id.0 as usize;
    if pools.get(index).is_some_and(|pool| pool.id == id) {
        Some(index)
    } else {
        pools.binary_search_by_key(&id, |pool| pool.id).ok()
    }
}

fn classify_stuck(
    participants: &[ParticipantProtocol],
    positions: &[usize],
) -> Option<PrivateWaitFailure> {
    // Classify any stuck participant in deterministic order: capacity
    // exhaustion takes precedence over signal waits blocked on that
    // exhausted participant, and both precede opaque unknown steps.
    let mut failure: Option<PrivateWaitFailure> = None;
    for (participant, &position) in participants.iter().zip(positions) {
        let Some(stuck) = participant.steps.get(position) else {
            continue;
        };
        match stuck {
            ProtocolStep::AcquireCapacity {
                machine, operation, ..
            }
            | ProtocolStep::WaitAlternative {
                timeout_pool: Some(_),
                machine,
                operation,
                ..
            } => {
                return Some(PrivateWaitFailure {
                    machine: *machine,
                    operation: *operation,
                    cause: ProgressFailure::CapacityExhausted,
                });
            }
            ProtocolStep::WaitSignal {
                machine, operation, ..
            }
            | ProtocolStep::WaitAlternative {
                timeout_pool: None,
                machine,
                operation,
                ..
            } => {
                if failure
                    .is_none_or(|previous| previous.cause != ProgressFailure::CircularCompletion)
                {
                    failure = Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::CircularCompletion,
                    });
                }
            }
            ProtocolStep::OpaqueUnknown { machine, operation } => {
                failure.get_or_insert(PrivateWaitFailure {
                    machine: *machine,
                    operation: *operation,
                    cause: ProgressFailure::UnprovedContinuation,
                });
            }
            ProtocolStep::EnableSignal(_) | ProtocolStep::ReleaseCapacity { .. } => {}
        }
    }

    failure
}

/// A later participant can unblock an earlier one. Repeat only while
/// someone advanced and another step remains.
fn advance_protocols(
    participants: &[ParticipantProtocol],
    positions: &mut [usize],
    enabled: &mut EnabledSignals,
    pools: &[CapacityPool],
    available: &mut [usize],
) -> bool {
    loop {
        let mut progressed = false;
        let mut complete = true;
        for (participant, position) in participants.iter().zip(positions.iter_mut()) {
            let start = *position;
            while let Some(step) = participant.steps.get(*position) {
                match step {
                    ProtocolStep::EnableSignal(signal) => {
                        enabled.insert(*signal);
                    }
                    ProtocolStep::ReleaseCapacity { pool, permits } => {
                        if let Some(index) = pool_index(pools, *pool) {
                            available[index] = available[index].saturating_add(*permits);
                        }
                    }
                    ProtocolStep::AcquireCapacity { pool, permits, .. } => {
                        if let Some(index) = pool_index(pools, *pool)
                            && available[index] >= *permits
                        {
                            available[index] -= *permits;
                        } else {
                            break;
                        }
                    }
                    ProtocolStep::WaitSignal { signal, .. } => {
                        if !enabled.contains(*signal) {
                            break;
                        }
                    }
                    ProtocolStep::WaitAlternative {
                        signals,
                        timeout_pool,
                        ..
                    } => {
                        let any_signal = signals.iter().any(|signal| enabled.contains(*signal));
                        let timeout_runnable = timeout_pool.is_some_and(|pool| {
                            pool_index(pools, pool).is_some_and(|index| available[index] > 0)
                        });
                        if !any_signal && !timeout_runnable {
                            break;
                        }
                    }
                    ProtocolStep::OpaqueUnknown { .. } => break,
                }
                *position += 1;
            }
            progressed |= *position != start;
            complete &= *position == participant.steps.len();
        }
        if complete || !progressed {
            return complete;
        }
    }
}

/// Retain the strict cross-pool acquisition order check and its cycle diagnostic.
fn check_pool_order(
    pools: &[CapacityPool],
    participants: &[ParticipantProtocol],
    held: &mut [usize],
) -> Option<PrivateWaitFailure> {
    if pools.len() < 2 || participants.is_empty() {
        return None;
    }

    let mut cross_pool_edges: Vec<LockOrderEdge<PoolId>> = Vec::new();

    for participant in participants {
        held.fill(0);
        let mut held_pools = 0usize;
        for step in &participant.steps {
            match step {
                ProtocolStep::AcquireCapacity {
                    pool,
                    permits,
                    machine,
                    operation,
                } if *permits > 0 => {
                    let Some(destination) = pool_index(pools, *pool) else {
                        continue;
                    };
                    if held_pools > usize::from(held[destination] > 0) {
                        for (source, &count) in held.iter().enumerate() {
                            if count > 0 && source != destination {
                                cross_pool_edges.push(LockOrderEdge {
                                    before: pools[source].id,
                                    after: pools[destination].id,
                                    machine: *machine,
                                    operation: *operation,
                                });
                            }
                        }
                    }
                    if held[destination] == 0 {
                        held_pools += 1;
                    }
                    held[destination] = held[destination].saturating_add(*permits);
                }
                ProtocolStep::ReleaseCapacity { pool, permits } => {
                    if let Some(index) = pool_index(pools, *pool) {
                        let was_held = held[index] > 0;
                        held[index] = held[index].saturating_sub(*permits);
                        if was_held && held[index] == 0 {
                            held_pools -= 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    check_lock_order_acyclic(&cross_pool_edges)
}

/// A successful sweep only witnesses one schedule. In any terminal schedule,
/// every peer is either finished or parked at a blocking instruction. Bound
/// its retained permits at those positions, counting each peer at most once.
/// A pool whose requests fit even with those holds cannot block, so remove
/// its wait sites and repeat. This also handles nested requests and timeouts.
fn check_capacity_interleaving_sorted(
    initial: &EnabledSignals,
    pools: &[CapacityPool],
    participants: &[ParticipantProtocol],
    proved: &mut [usize],
) -> Option<PrivateWaitFailure> {
    proved.fill(0);
    loop {
        let mut changed = false;
        let mut failure = None;
        for (index, pool) in pools.iter().enumerate() {
            if proved[index] != 0 {
                continue;
            }
            let settled = |id: PoolId| pool_index(pools, id).is_some_and(|slot| proved[slot] != 0);
            if let Some(blocked) =
                check_pool(initial, participants, pool.id, pool.capacity, settled)
            {
                failure.get_or_insert(blocked);
            } else {
                proved[index] = 1;
                changed = true;
            }
        }
        if !changed || failure.is_none() {
            return failure;
        }
    }
}

/// Possible publications before a single owner's current request. Other
/// participants can run ahead, but the owner contributes only its prefix.
/// Page zero is empty. One-based pages cover even sparse signal identities.
#[derive(Default)]
struct PossiblePublications {
    page: u32,    // 1-based 64-signal page currently cached; 0 means uninitialized.
    signals: u64, // Bitmask of signals published on `page` within the owner prefix + all peers.
}

impl PossiblePublications {
    fn page_for(signal: SignalId) -> u32 {
        signal.0 / u64::BITS + 1
    }

    fn record(&mut self, signal: SignalId) {
        if self.page == Self::page_for(signal) {
            self.signals |= 1u64 << (signal.0 % u64::BITS);
        }
    }

    fn contains(
        &mut self,
        participants: &[ParticipantProtocol],
        owner: usize,
        request_index: usize,
        signal: SignalId,
    ) -> bool {
        let page = Self::page_for(signal);
        if self.page != page {
            self.page = page;
            self.signals = 0;
            for (index, participant) in participants.iter().enumerate() {
                let steps = if index == owner {
                    &participant.steps[..request_index]
                } else {
                    &participant.steps
                };
                for step in steps {
                    if let ProtocolStep::EnableSignal(published) = step {
                        self.record(*published);
                    }
                }
            }
        }
        self.signals & (1u64 << (signal.0 % u64::BITS)) != 0
    }
}

fn check_pool(
    initial: &EnabledSignals,
    participants: &[ParticipantProtocol],
    pool: PoolId,
    capacity: usize,
    settled: impl Fn(PoolId) -> bool,
) -> Option<PrivateWaitFailure> {
    use ProtocolStep::{
        AcquireCapacity, EnableSignal, OpaqueUnknown, ReleaseCapacity, WaitAlternative, WaitSignal,
    };
    for (owner, participant) in participants.iter().enumerate() {
        let mut held = 0usize;
        let mut publications = PossiblePublications::default();
        for (request_index, step) in participant.steps.iter().enumerate() {
            let (need, machine, operation) = match step {
                EnableSignal(signal) => {
                    publications.record(*signal);
                    continue;
                }
                AcquireCapacity {
                    pool: id,
                    permits,
                    machine,
                    operation,
                } if *id == pool => (*permits, *machine, *operation),
                WaitAlternative {
                    signals,
                    timeout_pool: Some(id),
                    machine,
                    operation,
                } if *id == pool && !signals.iter().any(|s| initial.contains(*s)) => {
                    (1, *machine, *operation)
                }
                ReleaseCapacity { pool: id, permits } if *id == pool => {
                    held = held.saturating_sub(*permits);
                    continue;
                }
                _ => continue,
            };
            if need == 0 {
                continue;
            }
            let blocked = PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::CapacityExhausted,
            };
            let Some(mut spare) = capacity
                .checked_sub(held)
                .and_then(|free| free.checked_sub(need))
            else {
                return Some(blocked);
            };
            for (peer_index, peer) in participants.iter().enumerate() {
                if peer_index == owner {
                    continue;
                }
                let mut retained = 0usize;
                let mut peak = 0usize;
                for event in &peer.steps {
                    let can_park = match event {
                        AcquireCapacity {
                            pool: id, permits, ..
                        } => *permits != 0 && !settled(*id),
                        WaitSignal { signal, .. } => !initial.contains(*signal),
                        WaitAlternative {
                            signals,
                            timeout_pool,
                            ..
                        } => {
                            !signals.iter().any(|s| initial.contains(*s))
                                && !timeout_pool.is_some_and(&settled)
                        }
                        OpaqueUnknown { .. } => true,
                        _ => false,
                    };
                    if can_park {
                        peak = peak.max(retained);
                        // A mandatory wait cuts off the peer's suffix when its
                        // only publisher is still behind this request.
                        if let WaitSignal { signal, .. } = event
                            && !publications.contains(participants, owner, request_index, *signal)
                        {
                            break;
                        }
                    }
                    match event {
                        AcquireCapacity {
                            pool: id, permits, ..
                        } if *id == pool => {
                            let Some(next) = retained.checked_add(*permits) else {
                                return Some(blocked);
                            };
                            retained = next;
                        }
                        ReleaseCapacity { pool: id, permits } if *id == pool => {
                            retained = retained.saturating_sub(*permits)
                        }
                        _ => {}
                    }
                }
                let Some(left) = spare.checked_sub(peak.max(retained)) else {
                    return Some(blocked);
                };
                spare = left;
            }
            if matches!(step, AcquireCapacity { .. }) {
                held += need;
            }
        }
    }
    None
}

impl ConflictCheck for PoolId {
    fn conflicts_with(&self, other: &Self) -> bool {
        self == other
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::TerminalIdentityIndex;

    fn machine(n: u64) -> MachineId {
        MachineId::new(n).unwrap()
    }

    fn op(n: u64) -> OperationId {
        OperationId::new(n).unwrap()
    }

    fn field_res(param: usize, field: u32) -> LockResource {
        LockResource::formal(
            param,
            vec![StructuralPathSegment::Field(TerminalIdentityIndex(field))],
        )
    }

    #[test]
    fn must_equal_and_may_overlap_algebraic_laws() {
        let f0 = StructuralPathSegment::Field(TerminalIdentityIndex(1));
        let f1 = StructuralPathSegment::Field(TerminalIdentityIndex(2));
        let i0 = StructuralPathSegment::FixedIndex(0);
        let i1 = StructuralPathSegment::FixedIndex(1);
        let any = StructuralPathSegment::AllElements;

        let universe = [
            LockResource::formal(0, vec![]),
            LockResource::formal(0, vec![f0.clone()]),
            LockResource::formal(0, vec![f1.clone()]),
            LockResource::formal(0, vec![f0.clone(), i0.clone()]),
            LockResource::formal(0, vec![f0.clone(), i1.clone()]),
            LockResource::formal(0, vec![f0.clone(), any.clone()]),
            LockResource::formal(1, vec![f0.clone(), i0.clone()]),
            LockResource::local(0, vec![f0.clone(), i0.clone()]),
        ];

        for a in &universe {
            assert!(a.conflicts_with(a), "may_overlap must be reflexive: {a:?}");
            for b in &universe {
                assert_eq!(a.conflicts_with(b), b.conflicts_with(a));
                assert_eq!(
                    lock_resource_must_equal(a, b),
                    lock_resource_must_equal(b, a)
                );
                if lock_resource_must_equal(a, b) {
                    assert!(a.conflicts_with(b));
                }
            }
        }

        let arr0 = LockResource::formal(0, vec![f0.clone(), i0]);
        let arr_any = LockResource::formal(0, vec![f0, any]);
        assert!(arr0.conflicts_with(&arr_any));
        assert!(!lock_resource_must_equal(&arr0, &arr_any));
        assert!(!lock_resource_must_equal(&arr_any, &arr_any));
        assert!(lock_resource_must_equal(&arr0, &arr0));
    }

    #[test]
    fn multi_wait_async_worker_requires_all_waits_discharged() {
        let a = field_res(0, 1);
        let b = field_res(0, 2);
        let c = field_res(0, 3);

        let entry = AsyncBackedField {
            mutated: c.clone(),
            blocked_on: Some(vec![a.clone(), b.clone()]),
        };

        // Writing only `a` leaves `b` undischarged -> must reject!
        assert!(!resource_is_async_backed(
            &c,
            std::slice::from_ref(&entry),
            std::slice::from_ref(&a),
        ));
        // Writing both `a` and `b` discharges all waits -> accepted!
        assert!(resource_is_async_backed(&c, &[entry], &[a, b]));
    }

    #[test]
    fn wildcard_write_cannot_discharge_concrete_wait() {
        let arr0 = LockResource::formal(0, vec![StructuralPathSegment::FixedIndex(0)]);
        let arr_any = LockResource::formal(0, vec![StructuralPathSegment::AllElements]);
        let done = field_res(0, 9);

        let entry = AsyncBackedField {
            mutated: done.clone(),
            blocked_on: Some(vec![arr0]),
        };

        // `arr_any` may_overlap `arr0`, but does NOT must_equal `arr0` -> must reject!
        assert!(!resource_is_async_backed(&done, &[entry], &[arr_any]));
    }

    #[test]
    fn fixed_point_wait_discharge_rejects_wrong_bitmask_and_accepts_chain() {
        let p_a = field_res(0, 1);
        let p_b = field_res(0, 2);

        let p0 = WaitParticipant {
            waits: vec![WaitObligation {
                resource: p_a.clone(),
                predicate: ValuePredicate::MaskEq {
                    mask: 1,
                    expected: 1,
                },
                machine: machine(1),
                operation: op(1),
            }],
            must_writes: vec![(p_b.clone(), WriteEffect::StoreConst(1))],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        let p1 = WaitParticipant {
            waits: vec![WaitObligation {
                resource: p_b,
                predicate: ValuePredicate::Eq(1),
                machine: machine(2),
                operation: op(2),
            }],
            must_writes: vec![],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };

        assert!(
            check_wait_discharge(
                &[(p_a.clone(), WriteEffect::FetchOrConst(2))],
                &[p0.clone(), p1.clone()],
            )
            .is_some()
        );
        assert!(check_wait_discharge(&[(p_a, WriteEffect::FetchOrConst(1))], &[p0, p1]).is_none());
    }

    #[test]
    fn lock_certificate_requires_strict_descent_for_every_possible_holder() {
        let ranks = [4, 3, 2, 1, 0];
        assert!(certifies_lock_edge(&ranks, 0, 1, &[1, 2]));
        assert!(!certifies_lock_edge(&ranks, 1, 2, &[0, 2]));
        assert!(!certifies_lock_edge(&ranks, 1, 0, &[2]));
        assert!(!certifies_lock_edge(&ranks, 1, 1, &[]));
        for invalid in [3, 4, 5] {
            assert!(!certifies_lock_edge(&ranks, 0, 1, &[invalid]));
            assert!(!certifies_lock_edge(&ranks, invalid, 1, &[]));
        }
    }

    #[test]
    fn shared_holders_preserve_input_order_and_the_cycle_closing_site() {
        let leader = LockResource::formal(0, vec![]);
        let all_cells = LockResource::formal(1, vec![StructuralPathSegment::AllElements]);
        let cell = LockResource::formal(1, vec![StructuralPathSegment::FixedIndex(0)]);
        let other = LockResource::formal(2, vec![]);
        let request = |before: &LockResource, after: &LockResource, site| LockOrderEdge {
            before: before.clone(),
            after: after.clone(),
            machine: machine(site),
            operation: op(site + 10),
        };
        let mut edges = [
            request(&leader, &all_cells, 1),
            request(&other, &all_cells, 2),
            request(&leader, &other, 3),
            request(&leader, &all_cells, 4),
            request(&other, &leader, 5),
            request(&cell, &leader, 6),
        ];
        assert_eq!(check_lock_order_acyclic(&edges[..4]), None);
        let cycle_at = |site| {
            Some(PrivateWaitFailure {
                machine: machine(site),
                operation: op(site + 10),
                cause: ProgressFailure::LockOrderCycle,
            })
        };
        // Visit the exact resource before the alias that closes the first cycle.
        assert_eq!(check_lock_order_acyclic(&edges), cycle_at(6));
        edges.swap(0, 2);
        edges.swap(1, 4);
        assert_eq!(check_lock_order_acyclic(&edges), cycle_at(5));

        // A direct conflict still takes precedence over any longer cycle.
        edges[5] = request(&cell, &all_cells, 7);
        assert_eq!(
            check_lock_order_acyclic(&edges),
            Some(PrivateWaitFailure {
                machine: machine(7),
                operation: op(17),
                cause: ProgressFailure::Deadlock,
            })
        );
    }

    #[test]
    fn lock_order_rejects_self_reentrant_and_three_lock_cycle_and_accepts_diamond() {
        let l0 = field_res(0, 1);
        let l1 = field_res(0, 2);
        let l2 = field_res(0, 3);
        let l3 = field_res(0, 4);

        // Self-reentrant lock: L0 -> L0
        let self_cycle = [LockOrderEdge {
            before: l0.clone(),
            after: l0.clone(),
            machine: machine(1),
            operation: op(1),
        }];
        assert!(check_lock_order_acyclic(&self_cycle).is_some());

        // 3-lock cycle: L0 -> L1 -> L2 -> L0
        let three_cycle = [
            LockOrderEdge {
                before: l0.clone(),
                after: l1.clone(),
                machine: machine(1),
                operation: op(1),
            },
            LockOrderEdge {
                before: l1.clone(),
                after: l2.clone(),
                machine: machine(2),
                operation: op(2),
            },
            LockOrderEdge {
                before: l2.clone(),
                after: l0.clone(),
                machine: machine(3),
                operation: op(3),
            },
        ];
        assert!(check_lock_order_acyclic(&three_cycle).is_some());

        // Diamond DAG: L0 -> L1, L0 -> L2, L1 -> L3, L2 -> L3 (acyclic)
        let diamond = [
            LockOrderEdge {
                before: l0.clone(),
                after: l1.clone(),
                machine: machine(1),
                operation: op(1),
            },
            LockOrderEdge {
                before: l0,
                after: l2.clone(),
                machine: machine(2),
                operation: op(2),
            },
            LockOrderEdge {
                before: l1,
                after: l3.clone(),
                machine: machine(3),
                operation: op(3),
            },
            LockOrderEdge {
                before: l2,
                after: l3,
                machine: machine(4),
                operation: op(4),
            },
        ];
        assert!(check_lock_order_acyclic(&diamond).is_none());
    }

    #[test]
    fn wait_discharge_rejects_circular_self_partial_and_unsafe_wakers() {
        let c0 = field_res(0, 10);
        let c1 = field_res(0, 11);
        let c2 = field_res(0, 12);
        let eq1 = ValuePredicate::Eq(1);
        let store1 = WriteEffect::StoreConst(1);

        // 1. Three-participant circular wait: P0 waits on c2, P1 on c0, P2 on c1.
        let p0 = WaitParticipant {
            waits: vec![WaitObligation {
                resource: c2.clone(),
                predicate: eq1,
                machine: machine(1),
                operation: op(1),
            }],
            must_writes: vec![(c0.clone(), store1)],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        let p1 = WaitParticipant {
            waits: vec![WaitObligation {
                resource: c0.clone(),
                predicate: eq1,
                machine: machine(2),
                operation: op(2),
            }],
            must_writes: vec![(c1.clone(), store1)],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        let p2 = WaitParticipant {
            waits: vec![WaitObligation {
                resource: c1.clone(),
                predicate: eq1,
                machine: machine(3),
                operation: op(3),
            }],
            must_writes: vec![(c2.clone(), store1)],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        assert!(check_wait_discharge(&[], &[p0, p1, p2]).is_some());

        // 2. Self-wait: P0 waits on c0 and only writes c0 after its wait.
        let self_wait = WaitParticipant {
            waits: vec![WaitObligation {
                resource: c0.clone(),
                predicate: eq1,
                machine: machine(4),
                operation: op(4),
            }],
            must_writes: vec![(c0.clone(), store1)],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        assert!(check_wait_discharge(&[], &[self_wait]).is_some());

        // 3. Partial multi-wait: P0 waits on both c0 and c1; only c0 is written.
        let multi_wait = WaitParticipant {
            waits: vec![
                WaitObligation {
                    resource: c0.clone(),
                    predicate: eq1,
                    machine: machine(5),
                    operation: op(5),
                },
                WaitObligation {
                    resource: c1.clone(),
                    predicate: eq1,
                    machine: machine(5),
                    operation: op(6),
                },
            ],
            must_writes: vec![(c2.clone(), store1)],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        let downstream = WaitParticipant {
            waits: vec![WaitObligation {
                resource: c2.clone(),
                predicate: eq1,
                machine: machine(6),
                operation: op(7),
            }],
            must_writes: vec![],
            may_diverge: false,
            may_crash: false,
            has_unknown_call: false,
        };
        assert!(
            check_wait_discharge(
                &[(c0.clone(), store1)],
                &[multi_wait.clone(), downstream.clone()],
            )
            .is_some()
        );
        // Positive twin: both c0 and c1 written -> multi_wait fires and discharges downstream.
        assert!(
            check_wait_discharge(
                &[(c0.clone(), store1), (c1.clone(), store1)],
                &[multi_wait, downstream.clone()],
            )
            .is_none()
        );

        // 4. Sole waker that may diverge, may crash, or has an unknown call must NOT discharge.
        for (may_diverge, may_crash, has_unknown_call) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            let unsafe_waker = WaitParticipant {
                waits: vec![],
                must_writes: vec![(c2.clone(), store1)],
                may_diverge,
                may_crash,
                has_unknown_call,
            };
            assert!(
                check_wait_discharge(&[], &[unsafe_waker, downstream.clone()]).is_some(),
                "unsafe waker ({may_diverge}, {may_crash}, {has_unknown_call}) must not discharge wait"
            );
        }
    }

    #[test]
    fn later_publications_resume_earlier_waiters_before_classification() {
        use ProtocolStep::{AcquireCapacity, EnableSignal, WaitSignal};

        let wait = |signal, site| WaitSignal {
            signal: SignalId(signal),
            machine: machine(1),
            operation: op(site),
        };
        let mut participants = [
            ParticipantProtocol {
                steps: vec![wait(2, 1)],
            },
            ParticipantProtocol {
                steps: vec![wait(1, 2), EnableSignal(SignalId(2))],
            },
            ParticipantProtocol {
                steps: vec![EnableSignal(SignalId(1))],
            },
        ];
        assert_eq!(check_protocol_composition(&[], &[], &participants), None);

        // The last participant can no longer start the chain. Its capacity
        // failure takes precedence over both earlier signal waits.
        participants[2].steps[0] = AcquireCapacity {
            pool: PoolId(0),
            permits: 1,
            machine: machine(3),
            operation: op(4),
        };
        assert_eq!(
            check_protocol_composition(&[], &[], &participants),
            Some(PrivateWaitFailure {
                machine: machine(3),
                operation: op(4),
                cause: ProgressFailure::CapacityExhausted,
            })
        );
    }

    #[test]
    fn possible_publications_follow_the_owner_prefix_across_signal_pages() {
        use ProtocolStep::EnableSignal;
        let participants = [
            ParticipantProtocol {
                steps: vec![
                    EnableSignal(SignalId(63)),
                    EnableSignal(SignalId(63)),
                    EnableSignal(SignalId(64)),
                    EnableSignal(SignalId(u32::MAX)),
                ],
            },
            ParticipantProtocol {
                steps: vec![EnableSignal(SignalId(0)), EnableSignal(SignalId(64))],
            },
        ];
        for (owner, participant) in participants.iter().enumerate() {
            let mut publications = PossiblePublications::default();
            for position in 0..=participant.steps.len() {
                for signal in [63, 0, 1, 64, 65, u32::MAX, 63] {
                    let signal = SignalId(signal);
                    let expected = participants.iter().enumerate().any(|(index, writer)| {
                        let end = if index == owner {
                            position
                        } else {
                            writer.steps.len()
                        };
                        writer.steps[..end].contains(&EnableSignal(signal))
                    });
                    assert_eq!(
                        publications.contains(&participants, owner, position, signal),
                        expected,
                        "owner {owner}, position {position}, signal {signal:?}"
                    );
                }
                if let Some(EnableSignal(signal)) = participant.steps.get(position) {
                    publications.record(*signal);
                }
            }
        }
    }

    #[test]
    fn publication_between_capacity_requests_changes_the_second_verdict() {
        use ProtocolStep::{AcquireCapacity, EnableSignal, ReleaseCapacity, WaitSignal};

        let pool = PoolId(0);
        let pools = [CapacityPool {
            id: pool,
            capacity: 2,
        }];
        let acquire = |site| AcquireCapacity {
            pool,
            permits: 1,
            machine: machine(1),
            operation: op(site),
        };
        let wait = |signal, site| WaitSignal {
            signal,
            machine: machine(2),
            operation: op(site),
        };
        let start = SignalId(63);
        let finish = SignalId(64);
        let mut participants = [
            ParticipantProtocol {
                steps: vec![
                    acquire(1),
                    EnableSignal(start),
                    acquire(3),
                    ReleaseCapacity { pool, permits: 2 },
                    EnableSignal(finish),
                ],
            },
            ParticipantProtocol {
                steps: vec![
                    wait(start, 6),
                    AcquireCapacity {
                        pool,
                        permits: 1,
                        machine: machine(2),
                        operation: op(7),
                    },
                    wait(finish, 8),
                    ReleaseCapacity { pool, permits: 1 },
                ],
            },
        ];
        assert_eq!(
            check_protocol_composition(&[], &pools, &participants),
            Some(PrivateWaitFailure {
                machine: machine(1),
                operation: op(3),
                cause: ProgressFailure::CapacityExhausted,
            })
        );
        participants[1].steps.swap(0, 2);
        assert_eq!(check_protocol_composition(&[], &pools, &participants), None);
    }

    #[test]
    fn retained_permits_are_not_proof_flags_for_sparse_pools() {
        let first = PoolId(1);
        let second = PoolId(u32::MAX);
        let pools = [
            CapacityPool {
                id: second,
                capacity: 3,
            },
            CapacityPool {
                id: first,
                capacity: 1,
            },
            CapacityPool {
                id: second,
                capacity: 2,
            },
        ];
        let acquire = |pool, permits, site| ProtocolStep::AcquireCapacity {
            pool,
            permits,
            machine: machine(1),
            operation: op(site),
        };
        let participants = [
            ParticipantProtocol {
                steps: vec![
                    acquire(first, 1, 1),
                    acquire(second, 2, 2),
                    ProtocolStep::ReleaseCapacity {
                        pool: second,
                        permits: 2,
                    },
                ],
            },
            ParticipantProtocol {
                steps: vec![acquire(second, 1, 4)],
            },
        ];
        // The concrete sweep finishes, but the last worker could run first
        // and keep one permit. The smaller duplicate capacity must win.
        assert_eq!(
            check_protocol_composition(&[], &pools, &participants),
            Some(PrivateWaitFailure {
                machine: machine(1),
                operation: op(2),
                cause: ProgressFailure::CapacityExhausted,
            })
        );
        assert_eq!(
            check_protocol_composition(&[], &pools[..2], &participants),
            None
        );
        assert_eq!(
            check_protocol_composition(&[], &[pools[1], pools[0]], &participants),
            None
        );
    }

    #[test]
    fn capacity_interleaving_rejects_cross_pool_cycle_and_oversubscription() {
        let check_capacity_interleaving =
            |pools: &[CapacityPool], participants: &[ParticipantProtocol]| {
                check_protocol_composition(&[], pools, participants)
            };
        let pool_a = PoolId(1);
        let pool_b = PoolId(2);
        let pools = [
            CapacityPool {
                id: pool_a,
                capacity: 2,
            },
            CapacityPool {
                id: pool_b,
                capacity: 2,
            },
        ];

        // Cross-pool cycle: worker 1 holds A then acquires B; worker 2 holds B then acquires A.
        let cycle_workers = [
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(1),
                        operation: op(1),
                    },
                    ProtocolStep::AcquireCapacity {
                        pool: pool_b,
                        permits: 1,
                        machine: machine(1),
                        operation: op(2),
                    },
                ],
            },
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: pool_b,
                        permits: 1,
                        machine: machine(2),
                        operation: op(3),
                    },
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(2),
                        operation: op(4),
                    },
                ],
            },
        ];
        assert!(check_capacity_interleaving(&pools, &cycle_workers).is_some());

        // Single-pool nested oversubscription: 2 workers each hold 1 and request 1 more on capacity 2.
        let oversubscribed = [
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(1),
                        operation: op(1),
                    },
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(1),
                        operation: op(2),
                    },
                ],
            },
            ParticipantProtocol {
                steps: vec![
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(2),
                        operation: op(3),
                    },
                    ProtocolStep::AcquireCapacity {
                        pool: pool_a,
                        permits: 1,
                        machine: machine(2),
                        operation: op(4),
                    },
                ],
            },
        ];
        assert!(check_capacity_interleaving(&pools, &oversubscribed).is_some());

        // Without releases the workers need four permits even when serialized.
        let sufficient = [
            CapacityPool {
                id: pool_a,
                capacity: 3,
            },
            CapacityPool {
                id: pool_b,
                capacity: 2,
            },
        ];
        assert!(check_capacity_interleaving(&sufficient, &oversubscribed).is_some());
        let released = oversubscribed.map(|mut worker| {
            worker.steps.push(ProtocolStep::ReleaseCapacity {
                pool: pool_a,
                permits: 2,
            });
            worker
        });
        assert!(check_capacity_interleaving(&pools, &released).is_some());
        assert!(check_capacity_interleaving(&sufficient, &released).is_none());
    }

    #[test]
    fn enabled_signals_handles_low_dense_and_sparse_tiers() {
        let mut set = EnabledSignals::default();
        let samples = [
            SignalId(0),
            SignalId(63),
            SignalId(64),
            SignalId(512),
            SignalId(65_535),
            SignalId(65_536),
            SignalId(1_000_000),
            SignalId(u32::MAX),
        ];
        for (step, &signal) in samples.iter().enumerate() {
            assert!(!set.contains(signal));
            set.insert(signal);
            assert!(set.contains(signal));
            // Insert 20 more sparse IDs around the growth threshold.
            if step == samples.len() - 1 {
                for extra in 0..24u32 {
                    set.insert(SignalId(70_000 + extra * 17));
                }
            }
        }
        for &signal in &samples {
            assert!(set.contains(signal));
        }
        for extra in 0..24u32 {
            assert!(set.contains(SignalId(70_000 + extra * 17)));
            assert!(!set.contains(SignalId(70_001 + extra * 17)));
        }
        assert!(!set.contains(SignalId(1)));
        assert!(!set.contains(SignalId(65)));
        assert!(!set.contains(SignalId(65_537)));
    }
}
