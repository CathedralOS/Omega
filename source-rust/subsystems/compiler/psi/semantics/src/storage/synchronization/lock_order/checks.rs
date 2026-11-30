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

/// Compute the normalized lock-order summary for `entry` and its reachable callees.
pub fn lock_order_summary(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<LockOrderSummary> {
    let mut analyzer = Analyzer::new(module, &boundary);
    analyzer
        .summarize_machine(entry, MaskState::MayUnmasked)
        .map(|body| body.summary)
}

/// Compute the lock-order summary for a `StaticInterruptWork` entry that starts
/// with maskable interrupts disabled (matching `X86StaticInterruptScope::run`).
pub fn lock_order_summary_masked(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<LockOrderSummary> {
    let mut analyzer = Analyzer::new(module, &boundary);
    analyzer
        .summarize_machine(entry, MaskState::Masked)
        .map(|body| body.summary)
}

/// Check preemption safety between `StaticInterruptWork` and its installed
/// interrupt handlers on the same CPU.
///
/// Any lock held by `work` while maskable interrupts may be enabled cannot also
/// be acquired by a preempting handler on the same CPU (single-CPU preemption
/// deadlock). Cross-context nested acquisitions (`work` holds `A` unmasked while
/// `handler` acquires `B`) also contribute `A < B` to the lock-order graph.
pub fn check_interrupt_preemption(
    work: &LockOrderSummary,
    handlers: &[&LockOrderSummary],
) -> Option<PrivateWaitFailure> {
    let mut combined: Vec<LockOrderEdge<LockSubject>> = Vec::new();
    for edge in &work.constraints {
        insert_edge(&mut combined, edge.clone());
    }
    for handler in handlers {
        for edge in &handler.constraints {
            insert_edge(&mut combined, edge.clone());
        }
        for (held_lock, machine, operation) in &work.held_while_unmasked {
            for handler_lock in &handler.acquires {
                if handler_lock == held_lock {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Deadlock,
                    });
                }
                insert_edge(
                    &mut combined,
                    LockOrderEdge {
                        before: held_lock.clone(),
                        after: handler_lock.clone(),
                        machine: *machine,
                        operation: *operation,
                    },
                );
            }
        }
    }
    if !handlers.is_empty()
        && let Some((machine, operation)) = work.unknown_while_holding
    {
        return Some(PrivateWaitFailure {
            machine,
            operation,
            cause: ProgressFailure::Unproved,
        });
    }
    find_cycle(&combined)
}

/// Check `entry` and any concurrently prepared activations (`OwnedActivation::Prepare`)
/// for lock-order violations.
///
/// - When `check_entry_self_loops` is true, any self-reacquisition (`A < A`) in `entry`
///   reports `Deadlock` (used when path-exact `private_cells` bailed out on large branching).
/// - Any multi-lock acquisition cycle (`A < B < ... < A`) across concurrent prepared
///   activations reports `LockOrderCycle`, and any self-loop in a worker reports `Deadlock`.
pub fn check_lock_order(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    check_entry_self_loops: bool,
) -> Option<PrivateWaitFailure> {
    let mut analyzer = Analyzer::new(module, &boundary);
    let body = analyzer.summarize_machine(entry, MaskState::MayUnmasked)?;

    // 1. Definite self-reacquisition (`A < A`) when path-exact analysis did not cover entry.
    if check_entry_self_loops
        && let Some(self_loop) = body.all_constraints.iter().find(|e| e.before == e.after)
    {
        return Some(PrivateWaitFailure {
            machine: self_loop.machine,
            operation: self_loop.operation,
            cause: ProgressFailure::Deadlock,
        });
    }

    // 2. If `entry` prepares concurrent activations, compose all participants'
    //    lock-order constraints and ordered signal protocols over their actual
    //    shared arguments, and check both acyclicity and fixed-point progress.
    let mut concurrent_worker_ids: Vec<MachineId> = Vec::new();
    if !body.prepared_workers.is_empty() {
        let mut combined = Vec::new();
        let mut worker_protocols: Vec<Vec<ProtocolEvent<LockResource>>> = Vec::new();
        let mut initial_stores: Vec<(LockResource, Scalar)> = Vec::new();
        for prepared in &body.prepared_workers {
            if !concurrent_worker_ids.contains(&prepared.entry_machine) {
                concurrent_worker_ids.push(prepared.entry_machine);
            }
            for (res, val) in &prepared.initial_stores {
                if let Some(existing) = initial_stores.iter_mut().find(|(r, _)| r == res) {
                    existing.1 = *val;
                } else {
                    initial_stores.push((res.clone(), *val));
                }
            }
            let Some(worker) =
                analyzer.summarize_machine(prepared.entry_machine, MaskState::MayUnmasked)
            else {
                continue;
            };
            if let Some(self_loop) = worker.all_constraints.iter().find(|e| e.before == e.after) {
                return Some(PrivateWaitFailure {
                    machine: self_loop.machine,
                    operation: self_loop.operation,
                    cause: ProgressFailure::Deadlock,
                });
            }
            // Fail closed if a concurrent worker invokes an unresolved runtime callback
            // when multiple concurrent workers exist (it could acquire locks or wait on
            // signals in an unproved order).
            if body.prepared_workers.len() >= 2
                && let Some((machine, operation)) = worker.summary.unknown_call
            {
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Unproved,
                });
            }
            for edge in &worker.summary.constraints {
                if let (Some(before), Some(after)) = (
                    substitute_in_bindings(&edge.before, &prepared.arguments),
                    substitute_in_bindings(&edge.after, &prepared.arguments),
                ) {
                    insert_edge(
                        &mut combined,
                        LockOrderEdge {
                            before,
                            after,
                            machine: edge.machine,
                            operation: edge.operation,
                        },
                    );
                }
            }
            let events: Vec<ProtocolEvent<LockResource>> = worker
                .summary
                .protocol_events
                .iter()
                .filter_map(|event| match event {
                    ProtocolEvent::AcquireLock {
                        subject,
                        while_value,
                        machine,
                        operation,
                    } => Some(ProtocolEvent::AcquireLock {
                        subject: substitute_in_bindings(subject, &prepared.arguments)?,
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
                        subject: substitute_in_bindings(subject, &prepared.arguments)?,
                        while_value: *while_value,
                        held_locks: held_locks
                            .iter()
                            .filter_map(|l| substitute_in_bindings(l, &prepared.arguments))
                            .collect(),
                        machine: *machine,
                        operation: *operation,
                    }),
                    ProtocolEvent::WriteSignal {
                        subject,
                        value,
                        guaranteed,
                    } => Some(ProtocolEvent::WriteSignal {
                        subject: substitute_in_bindings(subject, &prepared.arguments)?,
                        value: *value,
                        guaranteed: *guaranteed,
                    }),
                    ProtocolEvent::MayResetSignal { subject } => {
                        Some(ProtocolEvent::MayResetSignal {
                            subject: substitute_in_bindings(subject, &prepared.arguments)?,
                        })
                    }
                })
                .collect();
            worker_protocols.push(events);
        }
        // Include entry's own constraints if entry also acquires locks while workers exist.
        for edge in &body.all_constraints {
            insert_edge(&mut combined, edge.clone());
        }
        if let Some(failure) = find_cycle(&combined) {
            return Some(failure);
        }
        if let Some(failure) = check_worker_protocols(&worker_protocols, &initial_stores) {
            return Some(failure);
        }
    }

    // 3. If the module installs static interrupt handlers, check preemption safety
    //    between each scope's StaticInterruptWork (and any concurrent prepared workers)
    //    and its installed handler callbacks.
    for registration in &module.interfaces.installed_interrupt_registrations {
        let Some(installer_decl) = module
            .boundary_machine(registration.installer)
            .and_then(|row| row.declaration.as_ref())
        else {
            continue;
        };
        // X86StaticInterruptScope::run method arguments carry StaticInterruptWork::run
        // as a ClosedReachArgument::Machine whose body matches a module machine.
        let mut handler_ids = Vec::new();
        for cb in &registration.callbacks {
            if let Some(id) = find_machine_by_callable(module, cb.body.callable)
                && !handler_ids.contains(&id)
            {
                handler_ids.push(id);
            }
        }
        if handler_ids.is_empty() {
            continue;
        }
        let mut handler_summaries: Vec<LockOrderSummary> = Vec::with_capacity(handler_ids.len());
        let mut any_unsummarized_handler = false;
        for &id in &handler_ids {
            if let Some(body) = analyzer.summarize_machine(id, MaskState::Masked) {
                handler_summaries.push(body.summary);
            } else {
                any_unsummarized_handler = true;
            }
        }
        let handler_refs: Vec<&LockOrderSummary> = handler_summaries.iter().collect();
        let mut check_work_against_handlers =
            |work_id: MachineId, entry_mask: MaskState| -> Option<PrivateWaitFailure> {
                let Some(work) = analyzer.summarize_machine(work_id, entry_mask) else {
                    let op = module
                        .machine(work_id)
                        .and_then(|m| m.operations().next())
                        .map(|o| o.id)
                        .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                    return Some(PrivateWaitFailure {
                        machine: work_id,
                        operation: op,
                        cause: ProgressFailure::Unproved,
                    });
                };
                if let Some(failure) = check_interrupt_preemption(&work.summary, &handler_refs) {
                    return Some(failure);
                }
                if any_unsummarized_handler
                    && let Some((_, machine, operation)) = work.summary.held_while_unmasked.first()
                {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                if let Some((machine, operation)) = work.summary.unknown_while_holding {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                None
            };
        for arg in &installer_decl.method_arguments {
            if let Some(work_id) = find_machine_by_reach_arg(module, arg)
                && !handler_ids.contains(&work_id)
                && let Some(failure) = check_work_against_handlers(work_id, MaskState::Masked)
            {
                return Some(failure);
            }
        }
        for &worker_id in &concurrent_worker_ids {
            if !handler_ids.contains(&worker_id)
                && let Some(failure) =
                    check_work_against_handlers(worker_id, MaskState::MayUnmasked)
            {
                return Some(failure);
            }
        }
    }

    None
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
                    ..
                } if !locks.iter().any(|(r, _)| r == subject) => {
                    locks.push((subject.clone(), *while_value));
                }
                _ => {}
            }
        }
    }
    if signals.is_empty() {
        return None;
    }

    // A signal is non-monotonic (resettable) if ANY worker can write a value that
    // re-enables its wait condition (`cond.matches(value) == Some(true)`), even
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
                        if res == subject && cond.matches(*value) == Some(true) {
                            signal_resettable[idx] = true;
                        }
                    }
                }
                ProtocolEvent::MayResetSignal { subject } => {
                    for (idx, (res, _)) in signals.iter().enumerate() {
                        if res == subject {
                            signal_resettable[idx] = true;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut initial_signals = Vec::new();
    for (idx, (resource, cond)) in signals.iter().enumerate() {
        if signal_resettable[idx] {
            continue;
        }
        let enabled_initially =
            if let Some((_, initial_val)) = initial_stores.iter().find(|(r, _)| r == resource) {
                cond.matches(*initial_val) == Some(false)
            } else if matches!(resource, LockResource::Local { .. }) {
                // Zero-initialized local atomic storage starts at 0.
                cond.matches_zero() == Some(false)
            } else {
                false
            };
        if enabled_initially {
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
        let mut steps = Vec::new();
        let mut held_pools: Vec<usize> = Vec::new();
        for event in events {
            match event {
                ProtocolEvent::AcquireLock {
                    subject,
                    machine,
                    operation,
                    ..
                } => {
                    if let Some(pool_idx) = locks.iter().position(|(r, _)| r == subject) {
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
                            if let Some(pool_idx) = locks.iter().position(|(r, _)| r == lock)
                                && !wait_held_pools.contains(&pool_idx)
                            {
                                wait_held_pools.push(pool_idx);
                            }
                        }
                        if !wait_held_pools.is_empty() && !initial_signals.contains(&signal) {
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
                                && res == subject
                                && cond.matches(*value) == Some(false)
                            {
                                steps.push(ProtocolStep::EnableSignal(SignalId(idx as u32)));
                            }
                        }
                        for (pool_idx, (res, cond)) in locks.iter().enumerate() {
                            if res == subject && cond.matches(*value) == Some(false) {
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

    if let Some(failure) = (ProtocolComposition {
        initial_signals: initial_signals.clone(),
        pools: pools.clone(),
        participants: participants.clone(),
    })
    .check()
    {
        return Some(failure);
    }

    // Scheduler-adversarial lock-signal check: if participant `w_idx` can reach
    // `WaitSignal(signal)` while holding locks `held_pools`, simulate those locks
    // being held (capacity 0) while all other participants try to enable `signal`.
    // If `signal` cannot become enabled while `held_pools` are held, that
    // scheduling order deadlocks.
    for (w_idx, held_pools, signal, machine, operation) in held_lock_waits {
        let mut restricted_pools = pools.clone();
        for &p in &held_pools {
            restricted_pools[p].capacity = 0;
        }
        let mut restricted_participants = participants.clone();
        // Park `w_idx` at `WaitSignal(signal)` (cannot release `held_pools` until `signal` fires).
        restricted_participants[w_idx] = ParticipantProtocol {
            steps: vec![ProtocolStep::WaitSignal {
                signal,
                machine,
                operation,
            }],
        };
        if let Some(failure) = (ProtocolComposition {
            initial_signals: initial_signals.clone(),
            pools: restricted_pools,
            participants: restricted_participants,
        })
        .check()
        {
            return Some(failure);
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
        (module.identities.text(decl.callable) == Some(target)).then_some(m.id)
    })
}

/// Compose any set of concurrent participants' lock-order summaries over their
/// shared actual `LockResource` bindings and check for self-loops or cycles.
pub fn check_concurrent_lock_order(
    participants: &[(&LockOrderSummary, &[Option<LockResource>])],
) -> Option<PrivateWaitFailure> {
    let mut combined: Vec<LockOrderEdge<LockResource>> = Vec::new();
    for (summary, actuals) in participants {
        for edge in &summary.constraints {
            if let (Some(before), Some(after)) = (
                substitute_resource(&edge.before, actuals),
                substitute_resource(&edge.after, actuals),
            ) {
                insert_edge(
                    &mut combined,
                    LockOrderEdge {
                        before,
                        after,
                        machine: edge.machine,
                        operation: edge.operation,
                    },
                );
            }
        }
    }
    find_cycle(&combined)
}

pub(super) fn substitute_resource(
    subject: &LockSubject,
    actuals: &[Option<LockResource>],
) -> Option<LockResource> {
    let base = actuals.get(subject.parameter)?.as_ref()?;
    base.extended(&subject.path)
}

/// Check a directed constraint graph for self-loops (`Deadlock`) or multi-node
/// cycles (`LockOrderCycle`) in O(V + E) time.
pub fn find_cycle<R: Ord>(edges: &[LockOrderEdge<R>]) -> Option<PrivateWaitFailure> {
    // Check self-loops first: reacquiring a nonrecursive lock is an immediate deadlock.
    for edge in edges {
        if edge.before == edge.after {
            return Some(PrivateWaitFailure {
                machine: edge.machine,
                operation: edge.operation,
                cause: ProgressFailure::Deadlock,
            });
        }
    }
    if edges.len() < 2 {
        return None;
    }

    // Collect dense node table (sorted unique resources).
    let mut nodes: Vec<&R> = Vec::with_capacity(edges.len() * 2);
    for edge in edges {
        nodes.push(&edge.before);
        nodes.push(&edge.after);
    }
    nodes.sort_unstable();
    nodes.dedup();

    let node_index = |r: &R| nodes.binary_search(&r).expect("node indexed");
    let mut adj: Vec<Vec<(usize, MachineId, OperationId)>> = vec![Vec::new(); nodes.len()];
    for edge in edges {
        let u = node_index(&edge.before);
        let v = node_index(&edge.after);
        adj[u].push((v, edge.machine, edge.operation));
    }

    // Iterative 3-color DFS: 0 = unvisited, 1 = on stack, 2 = done.
    let mut color = vec![0u8; nodes.len()];
    for start in 0..nodes.len() {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        let mut stack = vec![(start, 0usize)];
        while let Some((u, next_idx)) = stack.last_mut() {
            let u = *u;
            if *next_idx < adj[u].len() {
                let (v, machine, operation) = adj[u][*next_idx];
                *next_idx += 1;
                if color[v] == 1 {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::LockOrderCycle,
                    });
                }
                if color[v] == 0 {
                    color[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                color[u] = 2;
                stack.pop();
            }
        }
    }
    None
}

pub(super) fn insert_edge<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>, edge: LockOrderEdge<R>) {
    match edges.binary_search_by(|existing| {
        existing
            .before
            .cmp(&edge.before)
            .then_with(|| existing.after.cmp(&edge.after))
    }) {
        Ok(_) => {}
        Err(pos) => edges.insert(pos, edge),
    }
}

pub(super) fn dedup_edges<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>) {
    edges.sort_by(|a, b| a.before.cmp(&b.before).then_with(|| a.after.cmp(&b.after)));
    edges.dedup_by(|a, b| a.before == b.before && a.after == b.after);
}

pub(super) fn dedup_unmasked<R: Ord>(entries: &mut Vec<(R, MachineId, OperationId)>) {
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries.dedup_by(|a, b| a.0 == b.0);
}

pub(super) fn insert_unmasked<R: Ord>(
    entries: &mut Vec<(R, MachineId, OperationId)>,
    resource: R,
    machine: MachineId,
    operation: OperationId,
) {
    if let Err(pos) = entries.binary_search_by(|(existing, _, _)| existing.cmp(&resource)) {
        entries.insert(pos, (resource, machine, operation));
    }
}
