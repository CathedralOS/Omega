use super::super::sync_model::lock_resource_must_equal;
use super::*;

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
pub(super) fn check_worker_protocols(
    worker_protocols: &[Vec<ProtocolEvent<LockResource>>],
    initial_stores: &[(LockResource, Scalar)],
) -> Option<PrivateWaitFailure> {
    let mut signals: Vec<(LockResource, SpinCondition)> = Vec::new();
    let mut locks: Vec<(LockResource, SpinCondition)> = Vec::new();
    let mut lock_sites: Vec<(MachineId, OperationId)> = Vec::new();
    for events in worker_protocols {
        for event in events {
            match event {
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    ..
                } if !signals
                    .iter()
                    .any(|(r, c)| r == subject && c == while_value) =>
                {
                    signals.push((subject.clone(), *while_value));
                }
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => {
                    if let Some((_, existing_cond)) = locks.iter().find(|(r, _)| r == subject) {
                        if existing_cond != while_value {
                            return Some(PrivateWaitFailure {
                                machine: *machine,
                                operation: *operation,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                    } else {
                        locks.push((subject.clone(), *while_value));
                        lock_sites.push((*machine, *operation));
                    }
                }
                _ => {}
            }
        }
    }
    // Reject any lock cell initialized to a blocking state (including unmodified
    // zero-initialized locals whose wait condition blocks on zero) or mutated by
    // a raw blocking store / non-spin atomic RMW.
    for (idx, (lock_res, cond)) in locks.iter().enumerate() {
        let (machine, operation) = lock_sites[idx];
        let initially_blocked =
            if let Some((_, val)) = initial_stores.iter().find(|(r, _)| r == lock_res) {
                cond.matches(*val) == Some(true)
            } else if matches!(lock_res, LockResource::Local { .. })
                && cond.matches_zero() == Some(true)
            {
                // A zero-initialized local lock with a zero-blocking condition is
                // initially blocked unless every participant that acquires it
                // definitely initializes it to a non-blocking value first.
                worker_protocols.iter().any(|events| {
                    let mut initialized = false;
                    for ev in events {
                        match ev {
                            ProtocolEvent::WriteSignal {
                                subject,
                                value,
                                guaranteed: true,
                            } if lock_resource_must_equal(subject, lock_res)
                                && cond.matches(*value) == Some(false) =>
                            {
                                initialized = true;
                            }
                            ProtocolEvent::AcquireLock { subject, .. } if subject == lock_res => {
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
            for event in events {
                match event {
                    ProtocolEvent::WriteSignal { subject, value, .. }
                        if subject.conflicts_with(lock_res)
                            && cond.matches(*value) != Some(false) =>
                    {
                        return Some(PrivateWaitFailure {
                            machine,
                            operation,
                            cause: ProgressFailure::Unproved,
                        });
                    }
                    ProtocolEvent::MayResetSignal { subject }
                        if subject.conflicts_with(lock_res) =>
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
    let mut signal_resettable = vec![false; signals.len()];
    for events in worker_protocols {
        for event in events {
            match event {
                ProtocolEvent::WriteSignal { subject, value, .. } => {
                    for (idx, (res, cond)) in signals.iter().enumerate() {
                        if res.conflicts_with(subject) && cond.matches(*value) != Some(false) {
                            signal_resettable[idx] = true;
                        }
                    }
                }
                ProtocolEvent::AcquireLock { subject, .. }
                | ProtocolEvent::MayResetSignal { subject } => {
                    for (idx, (res, _)) in signals.iter().enumerate() {
                        if res.conflicts_with(subject) {
                            signal_resettable[idx] = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut initial_signals = Vec::new();
    let mut signal_initially_enabled = vec![false; signals.len()];
    for (idx, (resource, cond)) in signals.iter().enumerate() {
        if signal_resettable[idx] {
            continue;
        }
        let enabled_initially = if let Some((cell, initial_val)) =
            initial_stores.iter().find(|(r, _)| r == resource)
        {
            lock_resource_must_equal(cell, resource) && cond.matches(*initial_val) == Some(false)
        } else if matches!(resource, LockResource::Local { .. }) {
            // Zero-initialized local atomic storage starts at 0.
            cond.matches_zero() == Some(false)
        } else {
            false
        };
        if enabled_initially {
            signal_initially_enabled[idx] = true;
            initial_signals.push(SignalId(idx as u32));
        }
    }

    let pools: Vec<CapacityPool> = (0..locks.len())
        .map(|idx| CapacityPool {
            id: PoolId(idx as u32),
            capacity: 1,
        })
        .collect();

    let mut participants = Vec::with_capacity(worker_protocols.len());
    // Track `(participant_idx, held_lock_pools)` for every wait that occurs while
    // holding one or more exclusive locks, to detect scheduler-dependent
    // wait-while-holding-lock deadlocks regardless of worker ordering.
    let mut held_lock_waits: Vec<(usize, Vec<usize>, SignalId, MachineId, OperationId)> =
        Vec::new();
    for (w_idx, events) in worker_protocols.iter().enumerate() {
        let mut steps = Vec::with_capacity(events.len());
        let mut held_pools: Vec<usize> = Vec::new();
        for event in events {
            match event {
                ProtocolEvent::AcquireLock {
                    subject,
                    machine,
                    operation,
                    ..
                } => {
                    for (pool_idx, (r, _)) in locks.iter().enumerate() {
                        if r.conflicts_with(subject) {
                            steps.push(ProtocolStep::AcquireCapacity {
                                pool: PoolId(pool_idx as u32),
                                permits: 1,
                                machine: *machine,
                                operation: *operation,
                            });
                            if !held_pools.contains(&pool_idx) {
                                held_pools.push(pool_idx);
                            }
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
                    if let Some(idx) = signals
                        .iter()
                        .position(|(r, c)| r == subject && c == while_value)
                    {
                        let signal = SignalId(idx as u32);
                        let mut wait_held_pools = held_pools.clone();
                        for lock in held_locks {
                            for (pool_idx, (r, _)) in locks.iter().enumerate() {
                                if r.conflicts_with(lock) && !wait_held_pools.contains(&pool_idx) {
                                    wait_held_pools.push(pool_idx);
                                }
                            }
                        }
                        if !wait_held_pools.is_empty() && !signal_initially_enabled[idx] {
                            held_lock_waits.push((
                                w_idx,
                                wait_held_pools,
                                signal,
                                *machine,
                                *operation,
                            ));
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
                        for (idx, (res, cond)) in signals.iter().enumerate() {
                            if !signal_resettable[idx]
                                && lock_resource_must_equal(res, subject)
                                && cond.matches(*value) == Some(false)
                            {
                                steps.push(ProtocolStep::EnableSignal(SignalId(idx as u32)));
                            }
                        }
                        for (pool_idx, (res, cond)) in locks.iter().enumerate() {
                            if lock_resource_must_equal(res, subject)
                                && cond.matches(*value) == Some(false)
                                && held_pools.contains(&pool_idx)
                            {
                                steps.push(ProtocolStep::ReleaseCapacity {
                                    pool: PoolId(pool_idx as u32),
                                    permits: 1,
                                });
                                held_pools.retain(|&p| p != pool_idx);
                            }
                        }
                    }
                }
                ProtocolEvent::MayResetSignal { .. } => {}
            }
        }
        participants.push(ParticipantProtocol { steps });
    }

    let base = ProtocolComposition {
        initial_signals,
        pools,
        participants,
    };
    if let Some(failure) = base.check() {
        return Some(failure);
    }
    if held_lock_waits.is_empty() {
        return None;
    }
    let ProtocolComposition {
        initial_signals,
        pools,
        participants,
    } = base;

    // Scheduler-adversarial lock-signal check: if participant `w_idx` can reach
    // `WaitSignal(signal)` while holding locks `held_pools`, simulate those locks
    // being held (capacity 0) while all other participants try to enable `signal`.
    // If `signal` cannot become enabled while `held_pools` are held, that
    // scheduling order deadlocks.
    let Some(last_wait) = held_lock_waits.pop() else {
        unreachable!("held_lock_waits is non-empty");
    };
    let check_wait = |w_idx: usize,
                      held_pools: Vec<usize>,
                      signal: SignalId,
                      machine: MachineId,
                      operation: OperationId,
                      mut restricted_pools: Vec<CapacityPool>,
                      mut restricted_participants: Vec<ParticipantProtocol>,
                      wait_initial_signals: Vec<SignalId>| {
        for &p in &held_pools {
            restricted_pools[p].capacity = 0;
        }
        // Park `w_idx` at `WaitSignal(signal)` (cannot release `held_pools` until `signal` fires).
        restricted_participants[w_idx] = ParticipantProtocol {
            steps: vec![ProtocolStep::WaitSignal {
                signal,
                machine,
                operation,
            }],
        };
        (ProtocolComposition {
            initial_signals: wait_initial_signals,
            pools: restricted_pools,
            participants: restricted_participants,
        })
        .check()
    };
    for (w_idx, held_pools, signal, machine, operation) in held_lock_waits {
        if let Some(failure) = check_wait(
            w_idx,
            held_pools,
            signal,
            machine,
            operation,
            pools.clone(),
            participants.clone(),
            initial_signals.clone(),
        ) {
            return Some(failure);
        }
    }
    let (w_idx, held_pools, signal, machine, operation) = last_wait;
    check_wait(
        w_idx,
        held_pools,
        signal,
        machine,
        operation,
        pools,
        participants,
        initial_signals,
    )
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

/// An ordering obligation survives composition only when both locks have known identities.
pub(super) fn bind_constraints(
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
                if let Err(pos) = find_sorted_edge_slot(combined, first, second) {
                    let item = LockOrderEdge {
                        before: first.clone(),
                        after: second.clone(),
                        machine: edge.machine,
                        operation: edge.operation,
                    };
                    if pos == combined.len() {
                        combined.push(item);
                    } else {
                        combined.insert(pos, item);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Check a directed constraint graph for self-loops (`Deadlock`) or multi-node
/// cycles (`LockOrderCycle`) via the unified synchronization kernel.
pub fn find_cycle<R: Ord + ConflictCheck>(
    edges: &[LockOrderEdge<R>],
) -> Option<PrivateWaitFailure> {
    crate::storage::synchronization::sync_model::check_lock_order_acyclic(edges)
}

fn find_sorted_edge_slot<R: Ord>(
    edges: &[LockOrderEdge<R>],
    before: &R,
    after: &R,
) -> Result<usize, usize> {
    let Some(last) = edges.last() else {
        return Err(0);
    };
    let last_index = edges.len() - 1;
    match (&last.before, &last.after).cmp(&(before, after)) {
        std::cmp::Ordering::Less => return Err(edges.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    let first = &edges[0];
    match (before, after).cmp(&(&first.before, &first.after)) {
        std::cmp::Ordering::Less => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match edges[1..last_index].binary_search_by(|existing| {
        existing
            .before
            .cmp(before)
            .then_with(|| existing.after.cmp(after))
    }) {
        Ok(pos) => Ok(1 + pos),
        Err(pos) => Err(1 + pos),
    }
}

pub(super) fn insert_edge<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>, edge: LockOrderEdge<R>) {
    match find_sorted_edge_slot(edges, &edge.before, &edge.after) {
        Ok(_) => {}
        Err(pos) if pos == edges.len() => edges.push(edge),
        Err(pos) => edges.insert(pos, edge),
    }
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

pub(super) fn insert_unmasked<R: Ord>(
    entries: &mut Vec<(R, MachineId, OperationId)>,
    resource: R,
    machine: MachineId,
    operation: OperationId,
) {
    let Some((last, _, _)) = entries.last() else {
        entries.push((resource, machine, operation));
        return;
    };
    match last.cmp(&resource) {
        std::cmp::Ordering::Less => {
            entries.push((resource, machine, operation));
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    match resource.cmp(&entries[0].0) {
        std::cmp::Ordering::Less => {
            entries.insert(0, (resource, machine, operation));
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = entries.len() - 1;
    if last_index <= 1 {
        entries.insert(1, (resource, machine, operation));
        return;
    }
    if let Err(pos) =
        entries[1..last_index].binary_search_by(|(existing, _, _)| existing.cmp(&resource))
    {
        entries.insert(1 + pos, (resource, machine, operation));
    }
}
