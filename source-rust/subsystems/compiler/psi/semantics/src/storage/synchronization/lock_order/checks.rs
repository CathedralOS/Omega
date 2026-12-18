// Extract single-cell lock/signal waits, bind and deduplicate lock-order
// edges, and verify multi-worker lock-and-signal protocols via
// `ProtocolComposition` with per-wait parked-worker simulation.

use super::super::sync_model::lock_resource_must_equal;
use super::*;
use std::hash::{BuildHasher, Hash};

struct SignalEntry<'a> {
    resource: &'a LockResource,
    condition: &'a SpinCondition,
    resettable: bool, // True if any worker can write a blocking value or non-literal RMW to `resource`.
    initially_enabled: bool, // True if `initial_stores` (or zero-init local) discharges `condition` before start.
}

struct LockEntry<'a> {
    resource: &'a LockResource,
    condition: &'a SpinCondition, // Every acquisition of `resource` must share one blocking predicate.
    machine: MachineId,
    operation: OperationId,
}

/// Inline-first open-addressed lookup table mapping `(resource, condition)` to
/// its first-use index in `signals`.
#[derive(Default)]
struct SignalIndexTable {
    slots: Vec<u32>,
}

impl SignalIndexTable {
    const INLINE_LIMIT: usize = 16;
    const EMPTY: u32 = u32::MAX;

    fn hash_key(resource: &LockResource, condition: &SpinCondition) -> usize {
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        resource.hash(&mut hasher);
        condition.hash(&mut hasher);
        std::hash::Hasher::finish(&hasher) as usize
    }

    fn lookup(
        &self,
        signals: &[SignalEntry<'_>],
        resource: &LockResource,
        condition: &SpinCondition,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return signals
                .iter()
                .position(|entry| entry.resource == resource && entry.condition == condition);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(resource, condition) & mask;
        loop {
            let stored = self.slots[slot_index];
            if stored == Self::EMPTY {
                return None;
            }
            let entry_index = stored as usize;
            let entry = &signals[entry_index];
            if entry.resource == resource && entry.condition == condition {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn record(&mut self, signals: &[SignalEntry<'_>], new_index: usize) {
        if self.slots.is_empty() {
            if signals.len() <= Self::INLINE_LIMIT {
                return;
            }
            self.rebuild(signals, (signals.len() * 2).next_power_of_two().max(32));
            return;
        }
        // Keep load factor under 70% (`len / cap >= 7 / 10`) without division.
        if signals.len() * 10 >= self.slots.len() * 7 {
            self.rebuild(signals, self.slots.len() * 2);
            return;
        }
        self.insert_slot(signals, new_index);
    }

    fn rebuild(&mut self, signals: &[SignalEntry<'_>], capacity: usize) {
        self.slots.clear();
        self.slots.resize(capacity, Self::EMPTY);
        for entry_index in 0..signals.len() {
            self.insert_slot(signals, entry_index);
        }
    }

    fn insert_slot(&mut self, signals: &[SignalEntry<'_>], entry_index: usize) {
        let entry = &signals[entry_index];
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(entry.resource, entry.condition) & mask;
        while self.slots[slot_index] != Self::EMPTY {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = entry_index as u32;
    }
}

/// Inline-first open-addressed lookup table mapping `LockResource` to its
/// first-use index in `locks`.
#[derive(Default)]
struct LockIndexTable {
    slots: Vec<u32>,
}

impl LockIndexTable {
    const INLINE_LIMIT: usize = 16;
    const EMPTY: u32 = u32::MAX;

    fn hash_key(resource: &LockResource) -> usize {
        arena::BuildIndexHasher.hash_one(resource) as usize
    }

    fn lookup(&self, locks: &[LockEntry<'_>], resource: &LockResource) -> Option<usize> {
        if self.slots.is_empty() {
            return locks.iter().position(|entry| entry.resource == resource);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(resource) & mask;
        loop {
            let stored = self.slots[slot_index];
            if stored == Self::EMPTY {
                return None;
            }
            let entry_index = stored as usize;
            if locks[entry_index].resource == resource {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn record(&mut self, locks: &[LockEntry<'_>], new_index: usize) {
        if self.slots.is_empty() {
            if locks.len() <= Self::INLINE_LIMIT {
                return;
            }
            self.rebuild(locks, (locks.len() * 2).next_power_of_two().max(32));
            return;
        }
        // Keep load factor under 70% (`len / cap >= 7 / 10`) without division.
        if locks.len() * 10 >= self.slots.len() * 7 {
            self.rebuild(locks, self.slots.len() * 2);
            return;
        }
        self.insert_slot(locks, new_index);
    }

    fn rebuild(&mut self, locks: &[LockEntry<'_>], capacity: usize) {
        self.slots.clear();
        self.slots.resize(capacity, Self::EMPTY);
        for entry_index in 0..locks.len() {
            self.insert_slot(locks, entry_index);
        }
    }

    fn insert_slot(&mut self, locks: &[LockEntry<'_>], entry_index: usize) {
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(locks[entry_index].resource) & mask;
        while self.slots[slot_index] != Self::EMPTY {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = entry_index as u32;
    }
}

/// Extract a read-only observation wait (completion/signal wait) from a single-cell `SpinWait`.
pub(super) fn signal_wait(wait: &SpinWait) -> Option<(LockSubject, SpinCondition)> {
    let cell = wait.single_cell()?;
    if !matches!(cell.update, CellUpdate::Observe) {
        return None;
    }
    let subject = LockSubject::from_spin_subject(&cell.subject)?;
    Some((subject, cell.while_value))
}

/// Extract a nonrecursive exclusive lock acquisition from a single-cell `SpinWait`.
pub(super) fn exclusive_acquisition(wait: &SpinWait) -> Option<(LockSubject, SpinCondition)> {
    let cell = wait.single_cell()?;
    let subject = LockSubject::from_spin_subject(&cell.subject)?;
    let mut enabled = cell.while_value;
    enabled.positive = !enabled.positive;
    let update = cell.update.try_map(|operand| operand.literal())?;
    let held = match update {
        CellUpdate::Replace(value) => value,
        CellUpdate::CompareExchange {
            expected,
            replacement,
        } if enabled.sole_blocked_value() == Some(expected) => replacement,
        _ => return None,
    };
    if cell.while_value.matches(held) != Some(true) {
        return None;
    }
    Some((subject, cell.while_value))
}

/// Compose ordered signal waits, signal writes, and exclusive lock acquisitions
/// across concurrently prepared workers via `ProtocolComposition::check()` so
/// mutual circular completion promises, reversed wait/release protocols, and
/// wait-while-holding-lock deadlocks reject automatically regardless of worker order.
pub(super) fn check_worker_protocols<S: AsRef<[ProtocolEvent<LockResource>]>>(
    worker_protocols: &[S],
    initial_stores: &[(LockResource, Scalar)],
) -> Option<PrivateWaitFailure> {
    // The events own the resource paths and conditions for the whole check.
    // Keep rows in first-use order and index lookups in inline-first open tables.
    let mut signals: Vec<SignalEntry<'_>> = Vec::new();
    let mut signal_index_table = SignalIndexTable::default();
    let mut locks: Vec<LockEntry<'_>> = Vec::new();
    let mut lock_index_table = LockIndexTable::default();
    for events in worker_protocols {
        for event in events.as_ref() {
            match event {
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    ..
                } => {
                    if signal_index_table
                        .lookup(&signals, subject, while_value)
                        .is_none()
                    {
                        let signal_index = signals.len();
                        signals.push(SignalEntry {
                            resource: subject,
                            condition: while_value,
                            resettable: false,
                            initially_enabled: false,
                        });
                        signal_index_table.record(&signals, signal_index);
                    }
                }
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => match lock_index_table.lookup(&locks, subject) {
                    Some(lock_index) => {
                        if locks[lock_index].condition != while_value {
                            return Some(PrivateWaitFailure {
                                machine: *machine,
                                operation: *operation,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                    }
                    None => {
                        let lock_index = locks.len();
                        locks.push(LockEntry {
                            resource: subject,
                            condition: while_value,
                            machine: *machine,
                            operation: *operation,
                        });
                        lock_index_table.record(&locks, lock_index);
                    }
                },
                _ => {}
            }
        }
    }
    // Reject any lock cell initialized to a blocking state (including unmodified
    // zero-initialized locals whose wait condition blocks on zero) or mutated by
    // a raw blocking store / non-spin atomic RMW.
    for &LockEntry {
        resource,
        condition,
        machine,
        operation,
    } in &locks
    {
        let initially_blocked =
            if let Some((_, value)) = initial_stores.iter().find(|(cell, _)| cell == resource) {
                condition.matches(*value) == Some(true)
            } else if matches!(resource, LockResource::Local { .. })
                && condition.matches_zero() == Some(true)
            {
                // A zero-initialized local lock with a zero-blocking condition is
                // initially blocked unless every participant that acquires it
                // definitely initializes it to a non-blocking value first.
                worker_protocols.iter().any(|events| {
                    let mut initialized = false;
                    for event in events.as_ref() {
                        match event {
                            ProtocolEvent::WriteSignal {
                                subject,
                                value,
                                guaranteed: true,
                            } if lock_resource_must_equal(subject, resource)
                                && condition.matches(*value) == Some(false) =>
                            {
                                initialized = true;
                            }
                            ProtocolEvent::AcquireLock { subject, .. } if subject == resource => {
                                return !initialized;
                            }
                            _ => {}
                        }
                    }
                    false
                })
            } else {
                false
            };
        if initially_blocked {
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Deadlock,
            });
        }
        for events in worker_protocols {
            for event in events.as_ref() {
                match event {
                    ProtocolEvent::WriteSignal { subject, value, .. }
                        if subject.conflicts_with(resource)
                            && condition.matches(*value) != Some(false) =>
                    {
                        return Some(PrivateWaitFailure {
                            machine,
                            operation,
                            cause: ProgressFailure::Unproved,
                        });
                    }
                    ProtocolEvent::MayResetSignal { subject }
                        if subject.conflicts_with(resource) =>
                    {
                        return Some(PrivateWaitFailure {
                            machine,
                            operation,
                            cause: ProgressFailure::Unproved,
                        });
                    }
                    _ => {}
                }
            }
        }
    }
    if signals.is_empty() && locks.is_empty() {
        return None;
    }

    // A signal is non-monotonic (resettable) if ANY worker can write a value that
    // might re-enable its wait condition, even
    // conditionally, OR executes a non-literal atomic store / RMW (`MayResetSignal`).
    // An adversarial scheduler can run that reset before a waiter observes the
    // signal, so resettable signals cannot be relied upon as latched in
    // `initial_signals` or via `EnableSignal`.
    for events in worker_protocols {
        for event in events.as_ref() {
            match event {
                ProtocolEvent::WriteSignal { subject, value, .. } => {
                    for signal in &mut signals {
                        if signal.resource.conflicts_with(subject)
                            && signal.condition.matches(*value) != Some(false)
                        {
                            signal.resettable = true;
                        }
                    }
                }
                ProtocolEvent::AcquireLock { subject, .. }
                | ProtocolEvent::MayResetSignal { subject } => {
                    for signal in &mut signals {
                        if signal.resource.conflicts_with(subject) {
                            signal.resettable = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut initial_signals = Vec::new();
    for (index, signal) in signals.iter_mut().enumerate() {
        if signal.resettable {
            continue;
        }
        signal.initially_enabled = if let Some((cell, initial_value)) = initial_stores
            .iter()
            .find(|(cell, _)| cell == signal.resource)
        {
            lock_resource_must_equal(cell, signal.resource)
                && signal.condition.matches(*initial_value) == Some(false)
        } else if matches!(signal.resource, LockResource::Local { .. }) {
            // Zero-initialized local atomic storage starts at 0.
            signal.condition.matches_zero() == Some(false)
        } else {
            false
        };
        if signal.initially_enabled {
            initial_signals.push(SignalId(index as u32));
        }
    }

    let pools: Vec<CapacityPool> = (0..locks.len())
        .map(|index| CapacityPool {
            id: PoolId(index as u32),
            capacity: 1,
        })
        .collect();

    let mut participants = Vec::with_capacity(worker_protocols.len());
    // Each wait keeps a range in one shared list of held pool indices.
    struct HeldLockWait {
        worker: usize,
        held_pools: std::ops::Range<usize>,
        signal: SignalId,
        machine: MachineId,
        operation: OperationId,
    }
    let mut held_lock_waits = Vec::new();
    let mut held_pools = Vec::new();
    let pool_word_count = locks.len().div_ceil(64);
    let mut held_pool_bits = vec![0u64; pool_word_count];
    let mut wait_pool_bits = Vec::new();
    for (worker_index, events) in worker_protocols.iter().enumerate() {
        let events = events.as_ref();
        let mut steps = Vec::with_capacity(events.len());
        held_pool_bits.fill(0);
        for event in events {
            match event {
                ProtocolEvent::AcquireLock {
                    subject,
                    machine,
                    operation,
                    ..
                } => {
                    for (pool_index, pool) in locks.iter().enumerate() {
                        if pool.resource.conflicts_with(subject) {
                            steps.push(ProtocolStep::AcquireCapacity {
                                pool: PoolId(pool_index as u32),
                                permits: 1,
                                machine: *machine,
                                operation: *operation,
                            });
                            held_pool_bits[pool_index >> 6] |= 1u64 << (pool_index & 63);
                        }
                    }
                }
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => {
                    if let Some(signal_index) =
                        signal_index_table.lookup(&signals, subject, while_value)
                    {
                        let signal = SignalId(signal_index as u32);
                        if !signals[signal_index].initially_enabled && pool_word_count > 0 {
                            let pool_bits = if held_locks.is_empty() {
                                &held_pool_bits
                            } else {
                                // Merge locks from other control-flow paths for this wait only.
                                wait_pool_bits.clear();
                                wait_pool_bits.extend_from_slice(&held_pool_bits);
                                for lock in held_locks {
                                    for (pool_index, pool) in locks.iter().enumerate() {
                                        if pool.resource.conflicts_with(lock) {
                                            wait_pool_bits[pool_index >> 6] |=
                                                1u64 << (pool_index & 63);
                                        }
                                    }
                                }
                                &wait_pool_bits
                            };
                            let start = held_pools.len();
                            for (word_index, &word) in pool_bits.iter().enumerate() {
                                let mut remaining = word;
                                let base_pool = word_index << 6;
                                while remaining != 0 {
                                    let bit_offset = remaining.trailing_zeros() as usize;
                                    held_pools.push(base_pool + bit_offset);
                                    remaining &= remaining - 1;
                                }
                            }
                            if start < held_pools.len() {
                                held_lock_waits.push(HeldLockWait {
                                    worker: worker_index,
                                    held_pools: start..held_pools.len(),
                                    signal,
                                    machine: *machine,
                                    operation: *operation,
                                });
                            }
                        }
                        steps.push(ProtocolStep::WaitSignal {
                            signal,
                            machine: *machine,
                            operation: *operation,
                        });
                    }
                }
                ProtocolEvent::WriteSignal {
                    subject,
                    value,
                    guaranteed,
                } => {
                    if *guaranteed {
                        for (signal_index, signal) in signals.iter().enumerate() {
                            if !signal.resettable
                                && lock_resource_must_equal(signal.resource, subject)
                                && signal.condition.matches(*value) == Some(false)
                            {
                                steps.push(ProtocolStep::EnableSignal(SignalId(
                                    signal_index as u32,
                                )));
                            }
                        }
                        for (pool_index, lock) in locks.iter().enumerate() {
                            let word_index = pool_index >> 6;
                            let pool_mask = 1u64 << (pool_index & 63);
                            if (held_pool_bits[word_index] & pool_mask) != 0
                                && lock_resource_must_equal(lock.resource, subject)
                                && lock.condition.matches(*value) == Some(false)
                            {
                                steps.push(ProtocolStep::ReleaseCapacity {
                                    pool: PoolId(pool_index as u32),
                                    permits: 1,
                                });
                                held_pool_bits[word_index] &= !pool_mask;
                            }
                        }
                    }
                }
                ProtocolEvent::MayResetSignal { .. } => {}
            }
        }
        participants.push(ParticipantProtocol { steps });
    }

    let mut composition = ProtocolComposition {
        initial_signals,
        pools,
        participants,
    };
    let failure = composition.check();
    if failure.is_some() || held_lock_waits.is_empty() {
        return failure;
    }

    // Park one worker at its wait. Its exclusive locks stay unavailable
    // while the other workers try to publish the signal. Restore the
    // original protocol and unit capacities before testing the next wait.
    let mut parked = ParticipantProtocol {
        steps: Vec::with_capacity(1),
    };
    for wait in held_lock_waits {
        let restricted = &held_pools[wait.held_pools];
        for &pool in restricted {
            composition.pools[pool].capacity = 0;
        }
        parked.steps.clear();
        parked.steps.push(ProtocolStep::WaitSignal {
            signal: wait.signal,
            machine: wait.machine,
            operation: wait.operation,
        });
        std::mem::swap(&mut composition.participants[wait.worker], &mut parked);
        if let Some(failure) = composition.check() {
            return Some(failure);
        }
        std::mem::swap(&mut composition.participants[wait.worker], &mut parked);
        for &pool in restricted {
            composition.pools[pool].capacity = 1;
        }
    }
    None
}

pub(super) fn find_machine_by_reach_arg(
    module: &TerminalModule,
    arg: &ClosedReachArgument,
) -> Option<MachineId> {
    module
        .machines
        .iter()
        .find_map(|m| arg.checked_body(module, m.id).map(|_| m.id))
}

pub(super) fn find_machine_by_callable(
    module: &TerminalModule,
    callable: terminal_psi::TerminalIdentityIndex,
) -> Option<MachineId> {
    let target = module.identities.text(callable)?;
    module.machines.iter().find_map(|m| {
        let decl = m.declaration.as_ref()?;
        (decl.callable == callable || module.identities.text(decl.callable) == Some(target))
            .then_some(m.id)
    })
}

pub(super) fn substitute_resource(
    subject: &LockSubject,
    actuals: &[Option<LockResource>],
) -> Option<LockResource> {
    let base = actuals.get(subject.parameter)?.as_ref()?;
    base.extended(&subject.path)
}

/// Append resolved ordering obligations without per-call sorting/deduplication.
/// Batch callers finalize with [`dedup_edges`] once all constraints are gathered.
pub(super) fn push_bound_constraints(
    combined: &mut Vec<LockOrderEdge<LockResource>>,
    constraints: &[LockOrderEdge],
    resolve: impl Fn(&LockSubject) -> Option<LockTargets>,
) -> Result<(), PrivateWaitFailure> {
    for edge in constraints {
        let unresolved = PrivateWaitFailure {
            machine: edge.machine,
            operation: edge.operation,
            cause: ProgressFailure::Unproved,
        };
        let before = resolve(&edge.before).ok_or(unresolved)?;
        let after = resolve(&edge.after).ok_or(unresolved)?;
        for first in before.resources() {
            for second in after.resources() {
                if !before.can_pair(first, &after, second) {
                    continue;
                }
                combined.push(LockOrderEdge {
                    before: first.clone(),
                    after: second.clone(),
                    machine: edge.machine,
                    operation: edge.operation,
                });
            }
        }
    }
    Ok(())
}

/// An ordering obligation survives composition only when both locks have known identities.
pub(super) fn bind_constraints(
    combined: &mut Vec<LockOrderEdge<LockResource>>,
    constraints: &[LockOrderEdge],
    resolve: impl Fn(&LockSubject) -> Option<LockTargets>,
) -> Result<(), PrivateWaitFailure> {
    push_bound_constraints(combined, constraints, resolve)?;
    dedup_edges(combined);
    Ok(())
}

/// Check a directed constraint graph for self-loops (`Deadlock`) or multi-node
/// cycles (`LockOrderCycle`) via the unified synchronization kernel.
pub fn find_cycle<R: Ord + ConflictCheck>(
    edges: &[LockOrderEdge<R>],
) -> Option<PrivateWaitFailure> {
    crate::storage::synchronization::sync_model::check_lock_order_acyclic(edges)
}

pub(super) fn dedup_edges<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>) {
    if edges.len() > 1
        && edges
            .windows(2)
            .any(|pair| (&pair[0].before, &pair[0].after) >= (&pair[1].before, &pair[1].after))
    {
        if !edges.is_sorted_by(|a, b| (&a.before, &a.after) <= (&b.before, &b.after)) {
            edges.sort_by(|a, b| a.before.cmp(&b.before).then_with(|| a.after.cmp(&b.after)));
        }
        edges.dedup_by(|a, b| a.before == b.before && a.after == b.after);
    }
}

pub(super) fn dedup_unmasked<R: Ord>(entries: &mut Vec<(R, MachineId, OperationId)>) {
    if entries.len() > 1 && entries.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
        if !entries.is_sorted_by(|a, b| a.0 <= b.0) {
            entries.sort_by(|a, b| a.0.cmp(&b.0));
        }
        entries.dedup_by(|a, b| a.0 == b.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synchronization::spin::Comparison;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    fn scalar_u64(raw: u64) -> Scalar {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        Scalar::Integer {
            scalar_type: integer,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(raw)),
        }
    }

    fn spin_while_nonzero() -> SpinCondition {
        SpinCondition {
            comparison: Comparison::equal(scalar_u64(0)),
            positive: false,
        }
    }

    fn spin_while_zero() -> SpinCondition {
        SpinCondition {
            comparison: Comparison::equal(scalar_u64(0)),
            positive: true,
        }
    }

    #[test]
    fn signal_keys_include_conditions_but_each_lock_has_one_condition() {
        let machine = MachineId::new(1).unwrap();
        let first = OperationId::new(1).unwrap();
        let second = OperationId::new(2).unwrap();
        let resource = || LockResource::local(0, Vec::new());
        let wait = |operation, while_value| ProtocolEvent::WaitSignal {
            subject: resource(),
            while_value,
            held_locks: Vec::new(),
            machine,
            operation,
        };
        let waits = [vec![
            wait(first, spin_while_zero()),
            wait(second, spin_while_nonzero()),
        ]];
        let initial = [(resource(), scalar_u64(1))];
        assert_eq!(
            check_worker_protocols(&waits, &initial),
            Some(PrivateWaitFailure {
                machine,
                operation: second,
                cause: ProgressFailure::CircularCompletion
            })
        );

        let acquire = |operation, while_value| ProtocolEvent::AcquireLock {
            subject: resource(),
            while_value,
            machine,
            operation,
        };
        let mut locks = [vec![
            acquire(first, spin_while_nonzero()),
            acquire(second, spin_while_zero()),
        ]];
        assert_eq!(
            check_worker_protocols(&locks, &initial),
            Some(PrivateWaitFailure {
                machine,
                operation: second,
                cause: ProgressFailure::Unproved
            })
        );
        locks[0][1] = acquire(second, spin_while_nonzero());
        assert_eq!(
            check_worker_protocols(&locks, &initial),
            Some(PrivateWaitFailure {
                machine,
                operation: first,
                cause: ProgressFailure::Deadlock
            })
        );
    }

    #[test]
    fn each_parked_worker_starts_with_the_original_lock_capacities() {
        let resource = |index| LockResource::local(index, Vec::new());
        let acquire = |worker, lock| ProtocolEvent::AcquireLock {
            subject: resource(lock),
            while_value: spin_while_nonzero(),
            machine: MachineId::new(worker).unwrap(),
            operation: OperationId::new(1).unwrap(),
        };
        let wait = |worker, signal, held_locks| ProtocolEvent::WaitSignal {
            subject: resource(signal),
            while_value: spin_while_zero(),
            held_locks,
            machine: MachineId::new(worker).unwrap(),
            operation: OperationId::new(2).unwrap(),
        };
        let write = |index, value| ProtocolEvent::WriteSignal {
            subject: resource(index),
            value: scalar_u64(value),
            guaranteed: true,
        };
        let mut workers = [
            vec![acquire(1, 1), wait(1, 10, Vec::new()), write(1, 0)],
            vec![acquire(2, 2), wait(2, 11, Vec::new()), write(2, 0)],
            vec![write(10, 1), write(11, 1)],
        ];
        // Parking worker two must leave worker one free to acquire lock one.
        assert_eq!(check_worker_protocols(&workers, &[]), None);

        // Publishing the second signal now needs the lock its waiter holds.
        workers[2] = vec![write(10, 1), acquire(3, 2), write(11, 1), write(2, 0)];
        assert!(check_worker_protocols(&workers, &[]).is_some());

        // The second wait also carries locks from other control-flow paths.
        // Only its restricted simulation can block the publisher on lock 3.
        workers[2] = vec![write(10, 1), acquire(3, 3), write(11, 1), write(3, 0)];
        assert_eq!(check_worker_protocols(&workers, &[]), None);
        workers[1][1] = wait(2, 11, vec![resource(3)]);
        assert_eq!(
            check_worker_protocols(&workers, &[]),
            Some(PrivateWaitFailure {
                machine: MachineId::new(3).unwrap(),
                operation: OperationId::new(1).unwrap(),
                cause: ProgressFailure::CapacityExhausted,
            })
        );
    }

    #[test]
    fn check_worker_protocols_tracks_held_locks_across_bitset_word_boundary() {
        let machine_a = MachineId::new(1).unwrap();
        let machine_b = MachineId::new(2).unwrap();
        let lock_cond = spin_while_nonzero();
        let signal_cond = spin_while_zero();
        let signal_resource = LockResource::local(1000, Vec::new());

        // Create 70 distinct locks so pool indices span two u64 bitset words (0..64 and 64..70).
        let mut worker_zero = Vec::new();
        for lock_index in 0..70usize {
            let lock = LockResource::local(lock_index, Vec::new());
            worker_zero.push(ProtocolEvent::AcquireLock {
                subject: lock.clone(),
                while_value: lock_cond,
                machine: machine_a,
                operation: OperationId::new((lock_index + 1) as u64).unwrap(),
            });
            // Release all locks except lock 67 (in the second bitset word).
            if lock_index != 67 {
                worker_zero.push(ProtocolEvent::WriteSignal {
                    subject: lock,
                    value: scalar_u64(0),
                    guaranteed: true,
                });
            }
        }
        // Worker 0 waits on `signal_resource` while still holding lock 67.
        worker_zero.push(ProtocolEvent::WaitSignal {
            subject: signal_resource.clone(),
            while_value: signal_cond,
            held_locks: Vec::new(),
            machine: machine_a,
            operation: OperationId::new(200).unwrap(),
        });
        worker_zero.push(ProtocolEvent::WriteSignal {
            subject: LockResource::local(67, Vec::new()),
            value: scalar_u64(0),
            guaranteed: true,
        });

        // Worker 1 needs lock 67 before it can enable `signal_resource` -> deadlock!
        let worker_one = vec![
            ProtocolEvent::AcquireLock {
                subject: LockResource::local(67, Vec::new()),
                while_value: lock_cond,
                machine: machine_b,
                operation: OperationId::new(300).unwrap(),
            },
            ProtocolEvent::WriteSignal {
                subject: signal_resource.clone(),
                value: scalar_u64(1),
                guaranteed: true,
            },
            ProtocolEvent::WriteSignal {
                subject: LockResource::local(67, Vec::new()),
                value: scalar_u64(0),
                guaranteed: true,
            },
        ];

        let failure = check_worker_protocols(&[worker_zero.clone(), worker_one], &[]);
        assert!(
            failure.is_some(),
            "holding lock 67 across wait must detect deadlock with worker needing lock 67"
        );

        // Positive twin: if Worker 1 needs already-released lock 2 instead of lock 67,
        // both workers make progress cleanly.
        let worker_one_ok = vec![
            ProtocolEvent::AcquireLock {
                subject: LockResource::local(2, Vec::new()),
                while_value: lock_cond,
                machine: machine_b,
                operation: OperationId::new(301).unwrap(),
            },
            ProtocolEvent::WriteSignal {
                subject: signal_resource,
                value: scalar_u64(1),
                guaranteed: true,
            },
            ProtocolEvent::WriteSignal {
                subject: LockResource::local(2, Vec::new()),
                value: scalar_u64(0),
                guaranteed: true,
            },
        ];
        assert!(
            check_worker_protocols(&[worker_zero, worker_one_ok], &[]).is_none(),
            "released lock 2 must not block worker 1 from enabling the signal"
        );
    }

    #[test]
    fn check_worker_protocols_promotes_signal_and_lock_tables_past_inline_limit() {
        let machine_a = MachineId::new(1).unwrap();
        let wait_zero = SpinCondition {
            comparison: Comparison::equal(scalar_u64(0)),
            positive: true,
        };
        let lock_held = SpinCondition {
            comparison: Comparison::equal(scalar_u64(1)),
            positive: true,
        };

        // 24 distinct signals and 24 distinct locks exceed the inline-16 table threshold.
        let mut worker_zero = Vec::new();
        let mut worker_one = Vec::new();
        for index in 0..24usize {
            let lock_resource = LockResource::local(index, Vec::new());
            let signal_resource = LockResource::local(100 + index, Vec::new());
            worker_zero.push(ProtocolEvent::AcquireLock {
                subject: lock_resource.clone(),
                while_value: lock_held,
                machine: machine_a,
                operation: OperationId::new((index + 1) as u64).unwrap(),
            });
            worker_zero.push(ProtocolEvent::WriteSignal {
                subject: lock_resource,
                value: scalar_u64(0),
                guaranteed: true,
            });
            worker_zero.push(ProtocolEvent::WaitSignal {
                subject: signal_resource.clone(),
                while_value: wait_zero,
                held_locks: Vec::new(),
                machine: machine_a,
                operation: OperationId::new((100 + index) as u64).unwrap(),
            });
            worker_one.push(ProtocolEvent::WriteSignal {
                subject: signal_resource,
                value: scalar_u64(1),
                guaranteed: true,
            });
        }
        assert!(check_worker_protocols(&[worker_zero, worker_one], &[]).is_none());
    }
}
