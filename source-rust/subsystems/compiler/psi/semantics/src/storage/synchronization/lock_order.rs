//! First-floor exclusive lock-order summaries and cycle checking.
//!
//! Each machine body is summarized once, callee-first, by a forward dataflow
//! pass that joins possibly-held locks by union and definitely-written release
//! stores by intersection. Work is polynomial in the size of the body and the
//! locks it touches, with no path-count or lock-count cutoff.

use super::composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolComposition, ProtocolStep, SignalId,
};
use super::facts::Facts;
use super::progress::{PrivateWaitFailure, ProgressFailure};
use super::selected::{SelectedCall, Summaries};
use super::spin::{CellUpdate, SpinCondition, SpinWait, constant};
use crate::synchronization::Scalar;
use language_core::inline_assembly::AsmInterruptControlKind;
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId, ValueId};
use terminal_psi::{
    AtomicAccessEvent, CheckedBoundaryExecution, ClosedReachArgument, Operation, OperationKind,
    RegisterAccessEvent, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TargetMachineCallable, TerminalActivationOrigin, TerminalAffineCleanupAction, TerminalMachine,
    TerminalModule, Terminator,
};

/// A fixed-path lock subject relative to one structural parameter of a machine.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LockSubject {
    pub parameter: usize,
    pub path: Vec<StructuralPathSegment>,
}

impl LockSubject {
    pub(in crate::storage::synchronization) fn from_spin_subject(
        subject: &super::spin::Subject,
    ) -> Option<Self> {
        let path = subject.fixed_path()?;
        Some(Self {
            parameter: subject.parameter,
            path,
        })
    }

    pub(in crate::storage::synchronization) fn to_spin_subject(
        &self,
    ) -> Option<super::spin::Subject> {
        super::spin::Subject::from_fixed(self.parameter, &self.path)
    }

    pub fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if !suffix.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Referent
            )
        }) {
            return None;
        }
        let mut path = self.path.clone();
        path.extend_from_slice(suffix);
        Some(Self {
            parameter: self.parameter,
            path,
        })
    }
}

/// Resolved lock identity within a machine body or concurrent composition.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LockResource {
    Formal(LockSubject),
    Local {
        allocation: usize,
        path: Vec<StructuralPathSegment>,
    },
}

impl LockResource {
    pub fn formal(parameter: usize, path: Vec<StructuralPathSegment>) -> Self {
        Self::Formal(LockSubject { parameter, path })
    }

    pub fn local(allocation: usize, path: Vec<StructuralPathSegment>) -> Self {
        Self::Local { allocation, path }
    }

    fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if !suffix.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Referent
            )
        }) {
            return None;
        }
        Some(match self {
            Self::Formal(subject) => Self::Formal(subject.extended(suffix)?),
            Self::Local { allocation, path } => {
                let mut extended = path.clone();
                extended.extend_from_slice(suffix);
                Self::Local {
                    allocation: *allocation,
                    path: extended,
                }
            }
        })
    }

    fn as_formal(&self) -> Option<&LockSubject> {
        match self {
            Self::Formal(subject) => Some(subject),
            Self::Local { .. } => None,
        }
    }
}

/// Strict lock-ordering constraint: `before` may be held while waiting to acquire `after`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockOrderEdge<R = LockSubject> {
    pub before: R,
    pub after: R,
    pub machine: MachineId,
    pub operation: OperationId,
}

/// One ordered synchronization event performed by a machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) enum ProtocolEvent<R = LockSubject> {
    /// Exclusive lock acquisition on `subject` (blocking while `while_value` matches).
    AcquireLock {
        subject: R,
        while_value: SpinCondition,
        machine: MachineId,
        operation: OperationId,
    },
    /// Read-only spin-wait on `subject` while `while_value` matches.
    /// `held_locks` records every lock that may be held in the CFG at this wait point.
    WaitSignal {
        subject: R,
        while_value: SpinCondition,
        held_locks: Vec<R>,
        machine: MachineId,
        operation: OperationId,
    },
    /// Atomic store publishing a literal `value` to `subject` (signal publish, reset, or lock release).
    /// `guaranteed` is `true` only when every crash-free path from entry must execute this write.
    WriteSignal {
        subject: R,
        value: Scalar,
        guaranteed: bool,
    },
    /// Non-literal atomic store or read-modify-write (`Swap`/`CompareExchange`/`Fetch*`)
    /// that may reset a signal back into its wait state.
    MayResetSignal { subject: R },
}

/// Returned owned guard whose cleanup releases one or more formal locks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct ReturnedGuardLock {
    pub(in crate::storage::synchronization) cleanup: MachineId,
    pub(in crate::storage::synchronization) references: Vec<ReturnedGuardReference>,
    pub(in crate::storage::synchronization) cleanup_stores: Vec<(LockSubject, Scalar)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnedGuardReference {
    pub field: Vec<StructuralPathSegment>,
    pub source: LockSubject,
}

/// Compact, normalized lock-order summary for one machine body.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockOrderSummary {
    /// Formal lock subjects that this machine may wait to acquire.
    pub acquires: Vec<LockSubject>,
    /// Formal lock subjects that may still be held when this machine returns normally,
    /// paired with their blocking spin condition when known.
    pub(in crate::storage::synchronization) holds_on_return: Vec<(LockSubject, SpinCondition)>,
    /// Formal lock subjects definitely written with a literal scalar on every normal return.
    pub(in crate::storage::synchronization) definite_stores: Vec<(LockSubject, Scalar)>,
    /// Strict ordering constraints `before < after` among formal lock subjects.
    pub constraints: Vec<LockOrderEdge<LockSubject>>,
    /// Formal lock subjects that may be held while maskable interrupts are enabled,
    /// paired with the witnessing `(machine, operation)`.
    pub held_while_unmasked: Vec<(LockSubject, MachineId, OperationId)>,
    /// Whether this machine may enable maskable interrupts (directly or via callees).
    pub enables_interrupts: bool,
    /// Whether this machine definitely leaves maskable interrupts disabled on normal return.
    pub masks_on_return: bool,
    /// If this machine returns an owned guard, the locks its cleanup releases.
    pub(in crate::storage::synchronization) returned_guard: Option<ReturnedGuardLock>,
    /// Ordered read-only signal waits and literal atomic signal publications.
    pub(in crate::storage::synchronization) protocol_events: Vec<ProtocolEvent<LockSubject>>,
    /// First unresolved call encountered while a lock may be held.
    pub unknown_while_holding: Option<(MachineId, OperationId)>,
    /// First unresolved runtime callback encountered anywhere in this machine
    /// (even when no lock is held at the call site).
    pub(in crate::storage::synchronization) unknown_call: Option<(MachineId, OperationId)>,
}

impl LockOrderSummary {
    /// Whether this summary acquires, waits on, or constrains any formal lock or signal.
    pub fn has_lock_behavior(&self) -> bool {
        !self.acquires.is_empty()
            || !self.holds_on_return.is_empty()
            || !self.constraints.is_empty()
            || !self.held_while_unmasked.is_empty()
            || self.returned_guard.is_some()
            || !self.protocol_events.is_empty()
    }

    pub(in crate::storage::synchronization) fn map_subjects(
        &mut self,
        mut translate: impl FnMut(&mut super::spin::Subject) -> Option<()>,
    ) -> Option<()> {
        let mut map_one = |subject: &mut LockSubject| -> Option<()> {
            let mut spin_subject = subject.to_spin_subject()?;
            translate(&mut spin_subject)?;
            *subject = LockSubject::from_spin_subject(&spin_subject)?;
            Some(())
        };
        for subject in &mut self.acquires {
            map_one(subject)?;
        }
        self.acquires.sort();
        self.acquires.dedup();

        for (subject, _) in &mut self.holds_on_return {
            map_one(subject)?;
        }
        self.holds_on_return.sort_by(|a, b| a.0.cmp(&b.0));

        for (subject, _) in &mut self.definite_stores {
            map_one(subject)?;
        }
        self.definite_stores.sort_by(|a, b| a.0.cmp(&b.0));

        for edge in &mut self.constraints {
            map_one(&mut edge.before)?;
            map_one(&mut edge.after)?;
        }
        dedup_edges(&mut self.constraints);

        for (subject, _, _) in &mut self.held_while_unmasked {
            map_one(subject)?;
        }
        dedup_unmasked(&mut self.held_while_unmasked);

        if let Some(guard) = &mut self.returned_guard {
            for (subject, _) in &mut guard.cleanup_stores {
                map_one(subject)?;
            }
            guard.cleanup_stores.sort_by(|a, b| a.0.cmp(&b.0));
        }

        for event in &mut self.protocol_events {
            match event {
                ProtocolEvent::AcquireLock { subject, .. }
                | ProtocolEvent::WriteSignal { subject, .. }
                | ProtocolEvent::MayResetSignal { subject } => map_one(subject)?,
                ProtocolEvent::WaitSignal {
                    subject,
                    held_locks,
                    ..
                } => {
                    map_one(subject)?;
                    for lock in held_locks {
                        map_one(lock)?;
                    }
                }
            }
        }
        Some(())
    }
}

/// Extract a read-only observation wait (completion/signal wait) from a single-cell `SpinWait`.
fn signal_wait(wait: &SpinWait) -> Option<(LockSubject, SpinCondition)> {
    let cell = wait.single_cell()?;
    if !matches!(cell.update, CellUpdate::Observe) {
        return None;
    }
    let subject = LockSubject::from_spin_subject(&cell.subject)?;
    Some((subject, cell.while_value))
}

/// Extract a nonrecursive exclusive lock acquisition from a single-cell `SpinWait`.
fn exclusive_acquisition(wait: &SpinWait) -> Option<(LockSubject, SpinCondition)> {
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
fn check_worker_protocols(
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

fn find_machine_by_reach_arg(
    module: &TerminalModule,
    arg: &ClosedReachArgument,
) -> Option<MachineId> {
    module
        .machines
        .iter()
        .find_map(|m| arg.checked_body(module, m.id).map(|_| m.id))
}

fn find_machine_by_callable(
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

fn substitute_resource(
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

fn insert_edge<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>, edge: LockOrderEdge<R>) {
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

fn dedup_edges<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>) {
    edges.sort_by(|a, b| a.before.cmp(&b.before).then_with(|| a.after.cmp(&b.after)));
    edges.dedup_by(|a, b| a.before == b.before && a.after == b.after);
}

fn dedup_unmasked<R: Ord>(entries: &mut Vec<(R, MachineId, OperationId)>) {
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries.dedup_by(|a, b| a.0 == b.0);
}

fn insert_unmasked<R: Ord>(
    entries: &mut Vec<(R, MachineId, OperationId)>,
    resource: R,
    machine: MachineId,
    operation: OperationId,
) {
    if let Err(pos) = entries.binary_search_by(|(existing, _, _)| existing.cmp(&resource)) {
        entries.insert(pos, (resource, machine, operation));
    }
}

/// Maskable-interrupt state at a CFG point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum MaskState {
    /// Maskable interrupts are disabled on every path reaching this point.
    Masked,
    /// Maskable interrupts may be enabled on at least one path reaching this point.
    MayUnmasked,
}

impl MaskState {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Masked, Self::Masked) => Self::Masked,
            _ => Self::MayUnmasked,
        }
    }
}

#[derive(Clone)]
struct PreparedWorker {
    entry_machine: MachineId,
    arguments: Vec<Option<LockBinding>>,
    initial_stores: Vec<(LockResource, Scalar)>,
}

#[derive(Clone)]
struct BodyAnalysis {
    summary: LockOrderSummary,
    all_constraints: Vec<LockOrderEdge<LockResource>>,
    prepared_workers: Vec<PreparedWorker>,
}

/// Value of a local place during polynomial-time lock-order dataflow.
#[derive(Clone, PartialEq, Eq)]
enum LockBinding {
    /// Direct storage (a formal parameter or local allocation).
    Resource(LockResource),
    /// A reference/borrow pointing to `LockResource` (dereferenced via `Segment::Referent`).
    Reference(LockResource),
    /// A struct/record holding field-level reference bindings and optional guard cleanup.
    Record {
        fields: Vec<(Vec<StructuralPathSegment>, LockResource)>,
        guard: Option<GuardBinding>,
    },
}

#[derive(Clone, PartialEq, Eq)]
struct GuardBinding {
    cleanup: MachineId,
    cleanup_stores: Vec<(LockResource, Scalar)>,
}

struct Analyzer<'m, 'b, B> {
    module: &'m TerminalModule,
    boundary: &'b B,
    spins: Summaries,
    completed: Facts<(MachineId, MaskState), Option<BodyAnalysis>>,
    visiting: Facts<(MachineId, MaskState), ()>,
    prepared_by_boundary: Facts<BoundaryMachineId, MachineId>,
}

impl<'m, 'b, B: Fn(BoundaryMachineId) -> Option<SelectedCall>> Analyzer<'m, 'b, B> {
    fn new(module: &'m TerminalModule, boundary: &'b B) -> Self {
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
            boundary,
            spins: Summaries::default(),
            completed: Facts::default(),
            visiting: Facts::default(),
            prepared_by_boundary,
        }
    }

    fn summarize_machine(&mut self, id: MachineId, entry_mask: MaskState) -> Option<BodyAnalysis> {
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

    fn compute_machine(&mut self, id: MachineId, entry_mask: MaskState) -> Option<BodyAnalysis> {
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
                let held_while_unmasked = if entry_mask == MaskState::MayUnmasked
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
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject, condition)],
                        held_while_unmasked,
                        protocol_events,
                        masks_on_return: entry_mask == MaskState::Masked,
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    prepared_workers: Vec::new(),
                });
            }
            if let Some((subject, while_value)) = signal_wait(&wait)
                && let Some(op_id) = first_op
            {
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject,
                            while_value,
                            held_locks: Vec::new(),
                            machine: id,
                            operation: op_id,
                        }],
                        masks_on_return: entry_mask == MaskState::Masked,
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    prepared_workers: Vec::new(),
                });
            }
        }

        let block_count = machine.blocks.len();
        if block_count == 0 {
            return None;
        }

        // Map BlockId -> dense block index for flat Vec storage.
        let mut block_indices: Facts<BlockId, usize> = Facts::default();
        for (idx, block) in machine.blocks.iter().enumerate() {
            block_indices.insert(block.id, idx);
        }
        let entry_idx = *block_indices.get(&machine.entry)?;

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
                LockBinding::Resource(LockResource::formal(param_idx, Vec::new())),
            );
        }

        let mut reachable = vec![false; block_count];
        let mut block_held: Vec<Vec<(LockResource, SpinCondition)>> = vec![Vec::new(); block_count];
        let mut block_stores: Vec<Option<Vec<(LockResource, Scalar)>>> = vec![None; block_count];
        let mut block_mask: Vec<Option<MaskState>> = vec![None; block_count];
        let mut block_places: Vec<Facts<PlaceId, LockBinding>> =
            vec![Facts::default(); block_count];
        let mut block_events: Vec<Vec<ProtocolEvent<LockResource>>> = vec![Vec::new(); block_count];

        reachable[entry_idx] = true;
        block_stores[entry_idx] = Some(Vec::new());
        block_mask[entry_idx] = Some(entry_mask);
        block_places[entry_idx] = entry_places;

        let mut worklist = vec![entry_idx];
        let mut in_queue = vec![false; block_count];
        in_queue[entry_idx] = true;

        let mut all_acquires: Vec<LockResource> = Vec::new();
        let mut all_constraints: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut all_unmasked: Vec<(LockResource, MachineId, OperationId)> = Vec::new();
        let mut enables_interrupts = false;
        let mut exit_held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut exit_stores: Option<Vec<(LockResource, Scalar)>> = None;
        let mut exit_mask: Option<MaskState> = None;
        let mut unknown_while_holding: Option<(MachineId, OperationId)> = None;
        let mut unknown_call: Option<(MachineId, OperationId)> = None;
        let mut prepared_workers: Vec<PreparedWorker> = Vec::new();
        let mut returned_place: Option<LockBinding> = None;
        let mut block_may_crash = vec![false; block_count];

        while let Some(b_idx) = worklist.pop() {
            in_queue[b_idx] = false;
            let block = &machine.blocks[b_idx];
            let mut held = block_held[b_idx].clone();
            let mut def_stores = block_stores[b_idx].clone().unwrap_or_default();
            let mut mask = block_mask[b_idx].unwrap_or(entry_mask);
            let mut places = block_places[b_idx].clone();
            let mut scalars: Facts<ValueId, Scalar> = Facts::default();
            let mut events: Vec<ProtocolEvent<LockResource>> = Vec::new();
            let mut may_have_crashed = false;
            let alloc_base = next_alloc_base[b_idx];

            for (op_idx, op) in block.operations.iter().enumerate() {
                if let Some(value) = constant(op) {
                    if let Some(res) = op.result.scalar() {
                        scalars.insert(res.id, value);
                    }
                    continue;
                }

                if let Some(call) = op.declared_invocation() {
                    let prev_len = events.len();
                    self.step_declared_call(
                        machine,
                        op,
                        &call,
                        &mut places,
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
                        &mut prepared_workers,
                    );
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    if declared_callee_may_crash(self.module, call.callee) {
                        may_have_crashed = true;
                        block_may_crash[b_idx] = true;
                    }
                    continue;
                }

                if let Some(call) = op.kind.callable_invocation() {
                    may_have_crashed = true;
                    block_may_crash[b_idx] = true;
                    // Always resolve runtime callback targets even when `held` is empty so
                    // callbacks cannot hide AB-BA lock-order edges, interrupt-unmasked locks,
                    // or signal waits/resets. Only record `unknown_while_holding` if targets
                    // cannot be resolved while a lock is held.
                    let resolved = resolve_callback_targets(self.module, machine, &call);
                    if let Some(targets) = resolved {
                        let mut merged_held = held.clone();
                        let mut merged_stores: Option<Vec<(LockResource, Scalar)>> = None;
                        let mut merged_mask = mask;
                        for target in targets {
                            if let Some(callee) = self.summarize_machine(target, mask) {
                                let mut arm_held = held.clone();
                                let mut arm_stores = def_stores.clone();
                                let mut arm_mask = mask;
                                let prev_len = events.len();
                                apply_callee_summary(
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
                                );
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
                                }
                                union_held(&mut merged_held, &arm_held);
                                intersect_stores(&mut merged_stores, &arm_stores);
                                merged_mask = merged_mask.join(arm_mask);
                            } else {
                                unknown_call.get_or_insert((machine.id, op.id));
                                if !held.is_empty() {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                }
                            }
                        }
                        held = merged_held;
                        mask = merged_mask;
                        if let Some(s) = merged_stores {
                            def_stores = s;
                        }
                    } else {
                        unknown_call.get_or_insert((machine.id, op.id));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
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
                            mask = MaskState::MayUnmasked;
                            enables_interrupts = true;
                            for (resource, _) in &held {
                                insert_unmasked(
                                    &mut all_unmasked,
                                    resource.clone(),
                                    machine.id,
                                    op.id,
                                );
                            }
                        }
                    },
                    OperationKind::EstablishZeroedStructural {}
                    | OperationKind::EstablishStructuralLocal {} => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Resource(LockResource::local(
                                    alloc_base + op_idx,
                                    Vec::new(),
                                )),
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
                                        && let Some(target) = resolve_reference_or_resource(
                                            &places, src.place, &src.path,
                                        )
                                    {
                                        field_refs.push((
                                            vec![StructuralPathSegment::Field(field_decl.identity)],
                                            target,
                                        ));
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
                            }
                        }
                    }
                    OperationKind::MoveStructuralValue { source } => {
                        if let Some(res) = op.result.structural()
                            && source.path.is_empty()
                            && let Some(binding) = places.get(&source.place).cloned()
                        {
                            places.insert(res.place, binding);
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        let mut full_path = path.clone();
                        if let Some(field_id) = field
                            && let Some(root_ty) = machine.structural_place_type(*destination)
                            && let Some(decl) = crate::projected_field_declaration(
                                self.module.types.structural_types.iter(),
                                root_ty,
                                path,
                                *field_id,
                            )
                        {
                            full_path.push(StructuralPathSegment::Field(decl.identity));
                        }
                        if full_path.is_empty() {
                            if value.path.is_empty()
                                && let Some(binding) = places.get(&value.place).cloned()
                            {
                                places.insert(*destination, binding);
                            }
                        } else if let Some(target) =
                            resolve_reference_or_resource(&places, value.place, &value.path)
                        {
                            match places.get_mut(destination) {
                                Some(LockBinding::Record { fields, .. }) => {
                                    if let Some(entry) =
                                        fields.iter_mut().find(|(p, _)| *p == full_path)
                                    {
                                        entry.1 = target;
                                    } else {
                                        fields.push((full_path, target));
                                    }
                                }
                                _ => {
                                    places.insert(
                                        *destination,
                                        LockBinding::Record {
                                            fields: vec![(full_path, target)],
                                            guard: None,
                                        },
                                    );
                                }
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
                                    self.module.types.structural_types.iter(),
                                    root_ty,
                                    path,
                                    *field_id,
                                )
                            {
                                full_path.push(StructuralPathSegment::Field(decl.identity));
                            }
                            if let Some(target) =
                                resolve_reference_or_resource(&places, *source, &full_path)
                            {
                                places.insert(res.place, LockBinding::Reference(target));
                            }
                        }
                    }
                    OperationKind::StructuralLeafCopy { source, path } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) =
                                resolve_reference_or_resource(&places, *source, path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event: AtomicAccessEvent::Store { value, .. },
                        resident_obligation: None,
                    } => {
                        if let Some(target) = resolve_resource(&places, *place, path) {
                            if let Some(&scalar) = scalars.get(value) {
                                apply_atomic_store(&target, scalar, &mut held, &mut def_stores);
                                events.push(ProtocolEvent::WriteSignal {
                                    subject: target,
                                    value: scalar,
                                    guaranteed: !may_have_crashed,
                                });
                            } else {
                                // Non-literal store: could write any value (including a signal's
                                // wait value), so mark the target as potentially resettable.
                                events.push(ProtocolEvent::MayResetSignal { subject: target });
                            }
                        }
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event,
                        resident_obligation: None,
                    } if !matches!(event, AtomicAccessEvent::Load { .. }) => {
                        if let Some(target) = resolve_resource(&places, *place, path) {
                            events.push(ProtocolEvent::MayResetSignal { subject: target });
                        }
                    }
                    _ => {}
                }
            }
            block_events[b_idx] = events;

            // Apply owned cleanup actions on the block's terminator edges.
            match &block.terminator {
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::Return {
                    cleanup_actions, ..
                } => {
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => {
                    if let Some(binding) = places.get(source).cloned() {
                        returned_place = Some(binding);
                    }
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::Jump {
                    target,
                    structural_arguments,
                    cleanup_actions,
                    ..
                } => {
                    let mut edge_held = held;
                    let mut edge_stores = def_stores;
                    self.apply_cleanups(cleanup_actions, &places, &mut edge_held, &mut edge_stores);
                    propagate_edge(
                        machine,
                        *target,
                        structural_arguments,
                        &places,
                        &edge_held,
                        &edge_stores,
                        mask,
                        &block_indices,
                        &mut reachable,
                        &mut block_held,
                        &mut block_stores,
                        &mut block_mask,
                        &mut block_places,
                        &mut worklist,
                        &mut in_queue,
                    );
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        let mut edge_held = held.clone();
                        let mut edge_stores = def_stores.clone();
                        self.apply_cleanups(
                            &edge.cleanup_actions,
                            &places,
                            &mut edge_held,
                            &mut edge_stores,
                        );
                        propagate_edge(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &places,
                            &edge_held,
                            &edge_stores,
                            mask,
                            &block_indices,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_mask,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                    }
                }
                Terminator::StructuralCase { cases, .. } => {
                    for edge in cases {
                        let mut edge_held = held.clone();
                        let mut edge_stores = def_stores.clone();
                        self.apply_cleanups(
                            &edge.cleanup_actions,
                            &places,
                            &mut edge_held,
                            &mut edge_stores,
                        );
                        propagate_edge(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &places,
                            &edge_held,
                            &edge_stores,
                            mask,
                            &block_indices,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_mask,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                    }
                }
                Terminator::Crash { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::InvokeNoNormal { .. } => {}
            }
        }

        // Check if this machine constructs an owned guard whose cleanup releases formal locks.
        let returned_guard = self.extract_returned_guard(machine, returned_place.as_ref());

        // Project formal-only facts into the published LockOrderSummary.
        let mut formal_acquires: Vec<LockSubject> = all_acquires
            .iter()
            .filter_map(|r| r.as_formal().cloned())
            .collect();
        formal_acquires.sort();
        formal_acquires.dedup();

        let formal_holds: Vec<(LockSubject, SpinCondition)> = exit_held
            .into_iter()
            .filter_map(|(r, c)| Some((r.as_formal()?.clone(), c)))
            .collect();

        let formal_stores: Vec<(LockSubject, Scalar)> = exit_stores
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(r, s)| Some((r.as_formal()?.clone(), s)))
            .collect();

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
            .filter_map(|(r, m, o)| Some((r.as_formal()?.clone(), m, o)))
            .collect();
        dedup_unmasked(&mut formal_unmasked);

        let must_execute = must_execute_without_crash(
            machine,
            entry_idx,
            &reachable,
            &block_may_crash,
            &block_indices,
        );
        let rpo_order = rpo_reachable_blocks(machine, entry_idx, &block_indices);
        let formal_protocol_events: Vec<ProtocolEvent<LockSubject>> = rpo_order
            .into_iter()
            .filter(|&idx| reachable[idx])
            .flat_map(|idx| {
                let is_must = must_execute[idx];
                std::mem::take(&mut block_events[idx])
                    .into_iter()
                    .map(move |ev| (is_must, ev))
            })
            .filter_map(|(is_must, ev)| match ev {
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => Some(ProtocolEvent::AcquireLock {
                    subject: subject.as_formal()?.clone(),
                    while_value,
                    machine,
                    operation,
                }),
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => Some(ProtocolEvent::WaitSignal {
                    subject: subject.as_formal()?.clone(),
                    while_value,
                    held_locks: held_locks
                        .into_iter()
                        .filter_map(|l| l.as_formal().cloned())
                        .collect(),
                    machine,
                    operation,
                }),
                ProtocolEvent::WriteSignal {
                    subject,
                    value,
                    guaranteed,
                } => Some(ProtocolEvent::WriteSignal {
                    subject: subject.as_formal()?.clone(),
                    value,
                    guaranteed: guaranteed && is_must,
                }),
                ProtocolEvent::MayResetSignal { subject } => Some(ProtocolEvent::MayResetSignal {
                    subject: subject.as_formal()?.clone(),
                }),
            })
            .collect();

        Some(BodyAnalysis {
            summary: LockOrderSummary {
                acquires: formal_acquires,
                holds_on_return: formal_holds,
                definite_stores: formal_stores,
                constraints: formal_constraints,
                held_while_unmasked: formal_unmasked,
                enables_interrupts,
                masks_on_return: exit_mask == Some(MaskState::Masked),
                returned_guard,
                protocol_events: formal_protocol_events,
                unknown_while_holding,
                unknown_call,
            },
            all_constraints,
            prepared_workers,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn step_declared_call(
        &mut self,
        machine: &TerminalMachine,
        op: &Operation,
        call: &terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>,
        places: &mut Facts<PlaceId, LockBinding>,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
        mask: &mut MaskState,
        enables_interrupts: &mut bool,
        all_acquires: &mut Vec<LockResource>,
        all_constraints: &mut Vec<LockOrderEdge<LockResource>>,
        all_unmasked: &mut Vec<(LockResource, MachineId, OperationId)>,
        events: &mut Vec<ProtocolEvent<LockResource>>,
        unknown_while_holding: &mut Option<(MachineId, OperationId)>,
        unknown_call: &mut Option<(MachineId, OperationId)>,
        prepared_workers: &mut Vec<PreparedWorker>,
    ) {
        if let TargetMachineCallable::Boundary(slot) = call.callee {
            // `OwnedActivation::Prepare`: record worker entry and actual structural arguments.
            if let Some(&worker_entry) = self.prepared_by_boundary.get(&slot) {
                let arguments: Vec<Option<LockBinding>> = call
                    .structural_arguments
                    .iter()
                    .map(|arg| capture_argument_binding(places, arg))
                    .collect();
                prepared_workers.push(PreparedWorker {
                    entry_machine: worker_entry,
                    arguments,
                    initial_stores: def_stores.clone(),
                });
                return;
            }
            // `view_static_interrupt_context`: binds the handler's returned `@Context`
            // borrow to parameter 0 (the installation's shared `@Context`).
            if self
                .module
                .boundary_machine(slot)
                .and_then(|row| row.declaration.as_ref())
                .is_some_and(|decl| {
                    decl.execution == CheckedBoundaryExecution::StaticInterruptContext
                })
            {
                if let Some(res) = op.result.structural() {
                    places.insert(
                        res.place,
                        LockBinding::Reference(LockResource::formal(0, Vec::new())),
                    );
                }
                return;
            }
        }

        let resolved = SelectedCall::resolve(call.callee, self.boundary);
        match resolved {
            Some(SelectedCall::Local(callee_id)) => {
                if let Some(callee) = self.summarize_machine(callee_id, *mask) {
                    apply_callee_summary(
                        &callee.summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    );
                    if callee.summary.unknown_call.is_some() {
                        unknown_call.get_or_insert((machine.id, op.id));
                    }
                    bind_returned_guard(&callee.summary, op, call.structural_arguments, places);
                    if !callee.prepared_workers.is_empty() {
                        let caller_args: Vec<Option<LockBinding>> = call
                            .structural_arguments
                            .iter()
                            .map(|arg| capture_argument_binding(places, arg))
                            .collect();
                        for worker in &callee.prepared_workers {
                            let remapped = worker
                                .arguments
                                .iter()
                                .map(|arg| {
                                    arg.as_ref()
                                        .and_then(|b| substitute_binding(b, &caller_args))
                                })
                                .collect();
                            let mut remapped_stores = def_stores.clone();
                            for (res, val) in &worker.initial_stores {
                                if let Some(formal) = res.as_formal()
                                    && let Some(mapped) =
                                        substitute_in_bindings(formal, &caller_args)
                                {
                                    if let Some(existing) =
                                        remapped_stores.iter_mut().find(|(r, _)| r == &mapped)
                                    {
                                        existing.1 = *val;
                                    } else {
                                        remapped_stores.push((mapped, *val));
                                    }
                                }
                            }
                            prepared_workers.push(PreparedWorker {
                                entry_machine: worker.entry_machine,
                                arguments: remapped,
                                initial_stores: remapped_stores,
                            });
                        }
                    }
                } else if !held.is_empty() {
                    unknown_while_holding.get_or_insert((machine.id, op.id));
                }
            }
            Some(SelectedCall::ImportedWait(wait)) => {
                if let Some((subject, condition)) = exclusive_acquisition(&wait) {
                    let summary = LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject.clone(), condition)],
                        protocol_events: vec![ProtocolEvent::AcquireLock {
                            subject,
                            while_value: condition,
                            machine: machine.id,
                            operation: op.id,
                        }],
                        ..LockOrderSummary::default()
                    };
                    apply_callee_summary(
                        &summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    );
                } else if let Some((subject, while_value)) = signal_wait(&wait) {
                    let summary = LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject,
                            while_value,
                            held_locks: Vec::new(),
                            machine: machine.id,
                            operation: op.id,
                        }],
                        ..LockOrderSummary::default()
                    };
                    apply_callee_summary(
                        &summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    );
                }
            }
            Some(SelectedCall::ImportedLockOrder(summary))
            | Some(SelectedCall::ImportedEffects(_, Some(summary))) => {
                apply_callee_summary(
                    &summary,
                    call.structural_arguments,
                    places,
                    machine.id,
                    op.id,
                    held,
                    def_stores,
                    mask,
                    enables_interrupts,
                    all_acquires,
                    all_constraints,
                    all_unmasked,
                    events,
                );
                if summary.unknown_call.is_some() {
                    unknown_call.get_or_insert((machine.id, op.id));
                }
                bind_returned_guard(&summary, op, call.structural_arguments, places);
            }
            Some(SelectedCall::ImportedEffects(_, None)) => {
                // Imported NormalEffects without lock-order or protocol events.
            }
            Some(SelectedCall::PendingProvider) => {}
            Some(SelectedCall::UnresolvedImport) | None => {
                if !held.is_empty() {
                    // Ignore inert boundary calls that cannot touch any lock.
                    let is_inert = match call.callee {
                        TargetMachineCallable::Boundary(slot) => {
                            self.module.boundary_machine(slot).is_some_and(|row| {
                                call.structural_arguments.is_empty()
                                    && row.published_service_ceiling.is_empty()
                                    && row.published_synchronous_entries.is_empty()
                            })
                        }
                        TargetMachineCallable::Machine(_) => false,
                    };
                    if !is_inert {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                }
            }
        }
    }

    fn apply_cleanups(
        &mut self,
        actions: &[TerminalAffineCleanupAction],
        places: &Facts<PlaceId, LockBinding>,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
    ) {
        for action in actions {
            let TerminalAffineCleanupAction::InvokeOwned(invocation) = action else {
                continue;
            };
            let Some(binding) = places.get(&invocation.subject.place) else {
                continue;
            };
            if let LockBinding::Record {
                guard: Some(guard), ..
            } = binding
                && guard.cleanup == invocation.cleanup_machine
            {
                for (resource, scalar) in &guard.cleanup_stores {
                    apply_atomic_store(resource, *scalar, held, def_stores);
                }
            } else if let LockBinding::Record {
                fields,
                guard: None,
            } = binding
                && let Some(destructor) =
                    self.summarize_machine(invocation.cleanup_machine, MaskState::MayUnmasked)
            {
                for (store_subj, scalar) in &destructor.summary.definite_stores {
                    if store_subj.parameter == 0
                        && let Some(target) = match_record_field(fields, &store_subj.path)
                    {
                        apply_atomic_store(&target, *scalar, held, def_stores);
                    }
                }
            }
        }
    }

    fn extract_returned_guard(
        &mut self,
        machine: &TerminalMachine,
        returned: Option<&LockBinding>,
    ) -> Option<ReturnedGuardLock> {
        let guard = super::private_cells::guard_locks(self.module, machine.id, self.boundary)?;
        let cleanup_stores: Vec<(LockSubject, Scalar)> = guard
            .cleanup_writes
            .iter()
            .filter_map(|write| {
                let subject = LockSubject::from_spin_subject(&write.subject)?;
                let scalar = write.value.literal()?;
                Some((subject, scalar))
            })
            .collect();
        if cleanup_stores.is_empty() {
            return None;
        }
        let references = match returned {
            Some(LockBinding::Record { fields, .. }) => fields
                .iter()
                .filter_map(|(field_path, target)| {
                    Some(ReturnedGuardReference {
                        field: field_path.clone(),
                        source: target.as_formal()?.clone(),
                    })
                })
                .collect(),
            _ => Vec::new(),
        };
        Some(ReturnedGuardLock {
            cleanup: guard.cleanup,
            references,
            cleanup_stores,
        })
    }
}

fn match_record_field(
    fields: &[(Vec<StructuralPathSegment>, LockResource)],
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    for (prefix, target) in fields {
        if let Some(rest) = path.strip_prefix(prefix.as_slice()) {
            let rest = rest
                .strip_prefix(&[StructuralPathSegment::Referent])
                .unwrap_or(rest);
            return target.extended(rest);
        }
    }
    None
}

fn resolve_resource(
    places: &Facts<PlaceId, LockBinding>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    match places.get(&place)? {
        LockBinding::Resource(base) => base.extended(path),
        LockBinding::Reference(target) => {
            let rest = path
                .strip_prefix(&[StructuralPathSegment::Referent])
                .unwrap_or(path);
            target.extended(rest)
        }
        LockBinding::Record { fields, .. } => match_record_field(fields, path),
    }
}

fn resolve_reference_or_resource(
    places: &Facts<PlaceId, LockBinding>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    if path.is_empty()
        && let Some(LockBinding::Reference(target)) = places.get(&place)
    {
        return Some(target.clone());
    }
    resolve_resource(places, place, path)
}

fn capture_argument_binding(
    places: &Facts<PlaceId, LockBinding>,
    arg: &StructuralArgument,
) -> Option<LockBinding> {
    if arg.path.is_empty() {
        return places.get(&arg.place).cloned();
    }
    resolve_reference_or_resource(places, arg.place, &arg.path).map(LockBinding::Resource)
}

fn substitute_in_bindings(
    subject: &LockSubject,
    actuals: &[Option<LockBinding>],
) -> Option<LockResource> {
    let binding = actuals.get(subject.parameter)?.as_ref()?;
    match binding {
        LockBinding::Resource(base) => base.extended(&subject.path),
        LockBinding::Reference(target) => {
            let rest = subject
                .path
                .strip_prefix(&[StructuralPathSegment::Referent])
                .unwrap_or(&subject.path);
            target.extended(rest)
        }
        LockBinding::Record { fields, .. } => match_record_field(fields, &subject.path),
    }
}

fn substitute_binding(
    binding: &LockBinding,
    caller_actuals: &[Option<LockBinding>],
) -> Option<LockBinding> {
    Some(match binding {
        LockBinding::Resource(LockResource::Formal(subject)) => {
            LockBinding::Resource(substitute_in_bindings(subject, caller_actuals)?)
        }
        LockBinding::Resource(local @ LockResource::Local { .. }) => {
            LockBinding::Resource(local.clone())
        }
        LockBinding::Reference(LockResource::Formal(subject)) => {
            LockBinding::Reference(substitute_in_bindings(subject, caller_actuals)?)
        }
        LockBinding::Reference(local @ LockResource::Local { .. }) => {
            LockBinding::Reference(local.clone())
        }
        LockBinding::Record { fields, guard } => {
            let remapped_fields = fields
                .iter()
                .filter_map(|(path, target)| {
                    let next = match target {
                        LockResource::Formal(subject) => {
                            substitute_in_bindings(subject, caller_actuals)?
                        }
                        local @ LockResource::Local { .. } => local.clone(),
                    };
                    Some((path.clone(), next))
                })
                .collect();
            LockBinding::Record {
                fields: remapped_fields,
                guard: guard.clone(),
            }
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn apply_callee_summary(
    callee: &LockOrderSummary,
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    caller_machine: MachineId,
    call_op: OperationId,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
    mask: &mut MaskState,
    enables_interrupts: &mut bool,
    all_acquires: &mut Vec<LockResource>,
    all_constraints: &mut Vec<LockOrderEdge<LockResource>>,
    all_unmasked: &mut Vec<(LockResource, MachineId, OperationId)>,
    events: &mut Vec<ProtocolEvent<LockResource>>,
) {
    let held_before_call: Vec<LockResource> = held.iter().map(|(r, _)| r.clone()).collect();
    let resolved_actuals: Vec<Option<LockResource>> = actuals
        .iter()
        .map(|arg| {
            if !matches!(arg.access, terminal_psi::reading_borrow_pair_pattern!())
                && arg.access != StructuralAccess::Owned
            {
                return None;
            }
            resolve_reference_or_resource(places, arg.place, &arg.path)
        })
        .collect();

    // If the callee may enable interrupts, every lock currently held by the caller
    // becomes exposed to preemption.
    if callee.enables_interrupts {
        *enables_interrupts = true;
        for (resource, _) in held.iter() {
            insert_unmasked(all_unmasked, resource.clone(), caller_machine, call_op);
        }
    }

    // Substitute locks the callee itself held while unmasked.
    for (subject, m, o) in &callee.held_while_unmasked {
        if let Some(target) = substitute_resource(subject, &resolved_actuals) {
            insert_unmasked(all_unmasked, target, *m, *o);
        }
    }

    // Every lock currently held in the caller must strictly precede every lock the callee acquires.
    for acq in &callee.acquires {
        let Some(after) = substitute_resource(acq, &resolved_actuals) else {
            continue;
        };
        if !all_acquires.contains(&after) {
            all_acquires.push(after.clone());
        }
        if *mask == MaskState::MayUnmasked {
            insert_unmasked(all_unmasked, after.clone(), caller_machine, call_op);
        }
        for (before, _) in held.iter() {
            insert_edge(
                all_constraints,
                LockOrderEdge {
                    before: before.clone(),
                    after: after.clone(),
                    machine: caller_machine,
                    operation: call_op,
                },
            );
        }
    }

    // Substitute callee's internal strict ordering constraints into the caller's coordinates.
    for edge in &callee.constraints {
        if let (Some(before), Some(after)) = (
            substitute_resource(&edge.before, &resolved_actuals),
            substitute_resource(&edge.after, &resolved_actuals),
        ) {
            insert_edge(
                all_constraints,
                LockOrderEdge {
                    before,
                    after,
                    machine: edge.machine,
                    operation: edge.operation,
                },
            );
        }
    }

    // Apply callee's definite release stores first (a release helper clears held locks).
    for (subject, scalar) in &callee.definite_stores {
        if let Some(target) = substitute_resource(subject, &resolved_actuals) {
            apply_atomic_store(&target, *scalar, held, def_stores);
        }
    }

    // Update caller's interrupt mask state from the callee's effect.
    if callee.masks_on_return && !callee.enables_interrupts {
        *mask = MaskState::Masked;
    } else if callee.enables_interrupts {
        *mask = MaskState::MayUnmasked;
    }

    // Add locks that remain held when the callee returns normally.
    for (subject, condition) in &callee.holds_on_return {
        if let Some(target) = substitute_resource(subject, &resolved_actuals) {
            if *mask == MaskState::MayUnmasked {
                insert_unmasked(all_unmasked, target.clone(), caller_machine, call_op);
            }
            insert_held(held, target.clone(), *condition);
            def_stores.retain(|(r, _)| r != &target);
        }
    }

    // Substitute ordered protocol signal events into the caller's coordinates.
    if !callee.protocol_events.is_empty() {
        let caller_bindings: Vec<Option<LockBinding>> = actuals
            .iter()
            .map(|arg| capture_argument_binding(places, arg))
            .collect();
        for event in &callee.protocol_events {
            match event {
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => {
                    if let Some(target) = substitute_resource(subject, &resolved_actuals)
                        .or_else(|| substitute_in_bindings(subject, &caller_bindings))
                    {
                        events.push(ProtocolEvent::AcquireLock {
                            subject: target,
                            while_value: *while_value,
                            machine: *machine,
                            operation: *operation,
                        });
                    }
                }
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => {
                    if let Some(target) = substitute_resource(subject, &resolved_actuals)
                        .or_else(|| substitute_in_bindings(subject, &caller_bindings))
                    {
                        let mut combined_held = held_before_call.clone();
                        for lock in held_locks {
                            if let Some(mapped) = substitute_resource(lock, &resolved_actuals)
                                .or_else(|| substitute_in_bindings(lock, &caller_bindings))
                                && !combined_held.contains(&mapped)
                            {
                                combined_held.push(mapped);
                            }
                        }
                        events.push(ProtocolEvent::WaitSignal {
                            subject: target,
                            while_value: *while_value,
                            held_locks: combined_held,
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
                    if let Some(target) = substitute_resource(subject, &resolved_actuals)
                        .or_else(|| substitute_in_bindings(subject, &caller_bindings))
                    {
                        events.push(ProtocolEvent::WriteSignal {
                            subject: target,
                            value: *value,
                            guaranteed: *guaranteed,
                        });
                    }
                }
                ProtocolEvent::MayResetSignal { subject } => {
                    if let Some(target) = substitute_resource(subject, &resolved_actuals)
                        .or_else(|| substitute_in_bindings(subject, &caller_bindings))
                    {
                        events.push(ProtocolEvent::MayResetSignal { subject: target });
                    }
                }
            }
        }
    }
}

fn bind_returned_guard(
    callee: &LockOrderSummary,
    op: &Operation,
    actuals: &[StructuralArgument],
    places: &mut Facts<PlaceId, LockBinding>,
) {
    let Some(guard) = &callee.returned_guard else {
        return;
    };
    let Some(res) = op.result.structural() else {
        return;
    };
    let resolved_actuals: Vec<Option<LockResource>> = actuals
        .iter()
        .map(|arg| resolve_reference_or_resource(places, arg.place, &arg.path))
        .collect();
    let fields: Vec<(Vec<StructuralPathSegment>, LockResource)> = guard
        .references
        .iter()
        .filter_map(|r| {
            let target = substitute_resource(&r.source, &resolved_actuals)?;
            Some((r.field.clone(), target))
        })
        .collect();
    let cleanup_stores: Vec<(LockResource, Scalar)> = guard
        .cleanup_stores
        .iter()
        .filter_map(|(subj, scalar)| {
            let target = substitute_resource(subj, &resolved_actuals)?;
            Some((target, *scalar))
        })
        .collect();
    places.insert(
        res.place,
        LockBinding::Record {
            fields,
            guard: Some(GuardBinding {
                cleanup: guard.cleanup,
                cleanup_stores,
            }),
        },
    );
}

fn apply_atomic_store(
    target: &LockResource,
    scalar: Scalar,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
) {
    // Release `target` if the written literal satisfies the lock's non-blocking condition.
    held.retain(|(resource, cond)| {
        if resource != target {
            return true;
        }
        cond.matches(scalar) != Some(false)
    });
    match def_stores.binary_search_by(|(r, _)| r.cmp(target)) {
        Ok(i) => def_stores[i].1 = scalar,
        Err(i) => def_stores.insert(i, (target.clone(), scalar)),
    }
}

fn insert_held(
    held: &mut Vec<(LockResource, SpinCondition)>,
    resource: LockResource,
    condition: SpinCondition,
) -> bool {
    match held.binary_search_by(|(r, _)| r.cmp(&resource)) {
        Ok(_) => false,
        Err(i) => {
            held.insert(i, (resource, condition));
            true
        }
    }
}

fn union_held(
    dst: &mut Vec<(LockResource, SpinCondition)>,
    src: &[(LockResource, SpinCondition)],
) -> bool {
    let mut changed = false;
    for (resource, condition) in src {
        if insert_held(dst, resource.clone(), *condition) {
            changed = true;
        }
    }
    changed
}

fn intersect_stores(
    dst: &mut Option<Vec<(LockResource, Scalar)>>,
    src: &[(LockResource, Scalar)],
) -> bool {
    match dst {
        None => {
            *dst = Some(src.to_vec());
            true
        }
        Some(existing) => {
            let before = existing.len();
            existing.retain(|entry| src.contains(entry));
            existing.len() != before
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn propagate_edge(
    machine: &TerminalMachine,
    target: BlockId,
    structural_arguments: &[StructuralArgument],
    caller_places: &Facts<PlaceId, LockBinding>,
    edge_held: &[(LockResource, SpinCondition)],
    edge_stores: &[(LockResource, Scalar)],
    edge_mask: MaskState,
    block_indices: &Facts<BlockId, usize>,
    reachable: &mut [bool],
    block_held: &mut [Vec<(LockResource, SpinCondition)>],
    block_stores: &mut [Option<Vec<(LockResource, Scalar)>>],
    block_mask: &mut [Option<MaskState>],
    block_places: &mut [Facts<PlaceId, LockBinding>],
    worklist: &mut Vec<usize>,
    in_queue: &mut [bool],
) {
    let Some(&succ_idx) = block_indices.get(&target) else {
        return;
    };
    let mut changed = false;
    if !reachable[succ_idx] {
        reachable[succ_idx] = true;
        changed = true;
        // Propagate ambient places + block structural parameters on first visit.
        let mut succ_places = caller_places.clone();
        if let Some(succ_block) = machine.blocks.get(succ_idx) {
            for (formal, actual) in succ_block
                .structural_parameters
                .iter()
                .zip(structural_arguments)
            {
                if actual.path.is_empty()
                    && let Some(binding) = caller_places.get(&actual.place).cloned()
                {
                    succ_places.insert(formal.place, binding);
                } else if let Some(res) =
                    resolve_reference_or_resource(caller_places, actual.place, &actual.path)
                {
                    succ_places.insert(formal.place, LockBinding::Resource(res));
                }
            }
        }
        block_places[succ_idx] = succ_places;
    }
    if union_held(&mut block_held[succ_idx], edge_held) {
        changed = true;
    }
    if intersect_stores(&mut block_stores[succ_idx], edge_stores) {
        changed = true;
    }
    let joined_mask = block_mask[succ_idx].map_or(edge_mask, |prev| prev.join(edge_mask));
    if block_mask[succ_idx] != Some(joined_mask) {
        block_mask[succ_idx] = Some(joined_mask);
        changed = true;
    }
    if changed && !in_queue[succ_idx] {
        in_queue[succ_idx] = true;
        worklist.push(succ_idx);
    }
}

/// Resolve direct `SelectMachine` descriptors for a runtime callback parameter
/// when all possible values are statically visible in the machine's operations.
fn resolve_callback_targets(
    module: &TerminalModule,
    machine: &TerminalMachine,
    call: &terminal_psi::CallableInvocationInputs<'_>,
) -> Option<Vec<MachineId>> {
    let mut targets = Vec::new();
    for op in machine.operations() {
        if let OperationKind::SelectMachine { descriptor } = op.kind
            && op.result.scalar().is_some_and(|r| r.id == call.callee)
        {
            let row = module.execution.callables.descriptor(descriptor)?;
            let id = row.machine;
            if !targets.contains(&id) {
                targets.push(id);
            }
        }
    }
    (!targets.is_empty()).then_some(targets)
}

/// Returns `true` if invoking `callee` may crash (abort/trap) without returning
/// normally, so any subsequent signal publish or lock release cannot be treated
/// as guaranteed to execute.
fn declared_callee_may_crash(module: &TerminalModule, callee: TargetMachineCallable) -> bool {
    let TargetMachineCallable::Machine(id) = callee else {
        return true;
    };
    let Some(machine) = module.machine(id) else {
        return true;
    };
    if !machine.contract.crash_routes.is_empty() {
        return true;
    }
    if machine
        .contract
        .declared_crash_routes
        .as_ref()
        .is_some_and(|routes| !routes.is_empty())
    {
        return true;
    }
    machine.blocks.iter().any(|block| {
        matches!(
            block.terminator,
            Terminator::Crash { .. } | Terminator::InvokeNoNormal { .. }
        )
    })
}

/// Computes, for each block `b_idx`, whether every execution from `entry_idx`
/// is guaranteed to reach `b_idx` without bypassing it via a branch, returning
/// early, or hitting a crashing operation/terminator first.
///
/// Only blocks with `must_execute[b_idx] == true` may promote `WriteSignal`
/// events into unconditional `EnableSignal` / `ReleaseCapacity` steps.
fn must_execute_without_crash(
    machine: &TerminalMachine,
    entry_idx: usize,
    reachable: &[bool],
    block_may_crash: &[bool],
    block_indices: &Facts<BlockId, usize>,
) -> Vec<bool> {
    let n = machine.blocks.len();
    let mut must = vec![false; n];
    let mut visited = vec![false; n];
    let mut stack = Vec::with_capacity(n);

    for target_idx in 0..n {
        if !reachable[target_idx] {
            continue;
        }
        if target_idx == entry_idx {
            must[target_idx] = true;
            continue;
        }
        visited.fill(false);
        stack.clear();
        visited[entry_idx] = true;
        stack.push(entry_idx);
        let mut bypassed = false;
        while let Some(u) = stack.pop() {
            if block_may_crash[u] {
                bypassed = true;
                break;
            }
            match &machine.blocks[u].terminator {
                Terminator::ReturnUnit { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::InvokeNoNormal { .. } => {
                    bypassed = true;
                    break;
                }
                Terminator::EliminateEmpty { .. } => {}
                Terminator::Jump { target, .. } => {
                    if let Some(&next) = block_indices.get(target)
                        && next != target_idx
                        && !visited[next]
                    {
                        visited[next] = true;
                        stack.push(next);
                    }
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        if let Some(&next) = block_indices.get(&edge.target)
                            && next != target_idx
                            && !visited[next]
                        {
                            visited[next] = true;
                            stack.push(next);
                        }
                    }
                }
                Terminator::StructuralCase { cases, .. } => {
                    for edge in cases {
                        if let Some(&next) = block_indices.get(&edge.target)
                            && next != target_idx
                            && !visited[next]
                        {
                            visited[next] = true;
                            stack.push(next);
                        }
                    }
                }
            }
        }
        must[target_idx] = !bypassed;
    }
    must
}

/// Computes a reverse-postorder (RPO) traversal of CFG blocks reachable from
/// `entry_idx`, ensuring that any block `A` that dominates `B` appears before `B`
/// when flattening `block_events` into `formal_protocol_events`.
fn rpo_reachable_blocks(
    machine: &TerminalMachine,
    entry_idx: usize,
    block_indices: &Facts<BlockId, usize>,
) -> Vec<usize> {
    let n = machine.blocks.len();
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    // Iterative DFS with `(block_idx, expanded)` frames to avoid stack overflow on large CFGs.
    let mut stack = vec![(entry_idx, false)];
    while let Some((u, expanded)) = stack.pop() {
        if expanded {
            postorder.push(u);
            continue;
        }
        if visited[u] {
            continue;
        }
        visited[u] = true;
        stack.push((u, true));
        match &machine.blocks[u].terminator {
            Terminator::Jump { target, .. } => {
                if let Some(&next) = block_indices.get(target)
                    && !visited[next]
                {
                    stack.push((next, false));
                }
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for edge in [when_false, when_true] {
                    if let Some(&next) = block_indices.get(&edge.target)
                        && !visited[next]
                    {
                        stack.push((next, false));
                    }
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases.iter().rev() {
                    if let Some(&next) = block_indices.get(&edge.target)
                        && !visited[next]
                    {
                        stack.push((next, false));
                    }
                }
            }
            _ => {}
        }
    }
    postorder.reverse();
    postorder
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(n: u64) -> (MachineId, OperationId) {
        (MachineId::new(n).unwrap(), OperationId::new(n).unwrap())
    }

    fn lock(n: usize) -> LockResource {
        LockResource::local(n, Vec::new())
    }

    fn edge(a: usize, b: usize, witness: u64) -> LockOrderEdge<LockResource> {
        let (machine, operation) = id(witness);
        LockOrderEdge {
            before: lock(a),
            after: lock(b),
            machine,
            operation,
        }
    }

    #[test]
    fn acyclic_lock_order_passes_and_cycles_are_classified() {
        // Linear chain 0 < 1 < 2 < 3 is acyclic.
        let chain = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 3, 3)];
        assert_eq!(find_cycle(&chain), None);

        // AB-BA 2-cycle reports LockOrderCycle.
        let ab_ba = vec![edge(0, 1, 1), edge(1, 0, 2)];
        let failure = find_cycle(&ab_ba).expect("expected cycle");
        assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

        // 3-cycle 0 < 1 < 2 < 0 reports LockOrderCycle.
        let three_cycle = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 0, 3)];
        let failure = find_cycle(&three_cycle).expect("expected 3-cycle");
        assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

        // Self-loop 0 < 0 reports Deadlock.
        let self_loop = vec![edge(0, 1, 1), edge(1, 1, 2)];
        let failure = find_cycle(&self_loop).expect("expected self-loop deadlock");
        assert_eq!(failure.cause, ProgressFailure::Deadlock);
    }

    #[test]
    fn concurrent_composition_detects_cross_participant_inversion_and_aliasing() {
        let (m1, o1) = id(1);
        let (m2, o2) = id(2);
        let worker_ab = LockOrderSummary {
            acquires: vec![
                LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                LockSubject {
                    parameter: 1,
                    path: vec![],
                },
            ],
            constraints: vec![LockOrderEdge {
                before: LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                after: LockSubject {
                    parameter: 1,
                    path: vec![],
                },
                machine: m1,
                operation: o1,
            }],
            ..LockOrderSummary::default()
        };
        let worker_ba = LockOrderSummary {
            acquires: vec![
                LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                LockSubject {
                    parameter: 1,
                    path: vec![],
                },
            ],
            constraints: vec![LockOrderEdge {
                before: LockSubject {
                    parameter: 1,
                    path: vec![],
                },
                after: LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                machine: m2,
                operation: o2,
            }],
            ..LockOrderSummary::default()
        };

        // Consistent order: worker_ab(A, B) + worker_ba(B, A) -> both A < B -> passes.
        assert_eq!(
            check_concurrent_lock_order(&[
                (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
                (&worker_ba, &[Some(lock(1)), Some(lock(0))]),
            ]),
            None
        );

        // Inverted order: worker_ab(A, B) + worker_ba(A, B) -> A < B and B < A -> LockOrderCycle.
        let inverted = check_concurrent_lock_order(&[
            (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
            (&worker_ba, &[Some(lock(0)), Some(lock(1))]),
        ])
        .expect("expected lock-order cycle");
        assert_eq!(inverted.cause, ProgressFailure::LockOrderCycle);

        // Aliased arguments: worker_ab(A, A) -> A < A -> Deadlock.
        let aliased = check_concurrent_lock_order(&[(&worker_ab, &[Some(lock(0)), Some(lock(0))])])
            .expect("expected alias self-deadlock");
        assert_eq!(aliased.cause, ProgressFailure::Deadlock);
    }

    #[test]
    fn interrupt_preemption_rejects_unmasked_shared_lock_and_accepts_masked_lock() {
        let (m1, o1) = id(1);
        let (m2, o2) = id(2);
        let lock_a = LockSubject {
            parameter: 0,
            path: vec![StructuralPathSegment::FixedIndex(0)],
        };
        let lock_b = LockSubject {
            parameter: 0,
            path: vec![StructuralPathSegment::FixedIndex(1)],
        };

        let handler = LockOrderSummary {
            acquires: vec![lock_a.clone()],
            ..LockOrderSummary::default()
        };

        // Masked work holds lock_a only while masked -> safe against handler preemption.
        let masked_work = LockOrderSummary {
            acquires: vec![lock_a.clone()],
            held_while_unmasked: Vec::new(),
            ..LockOrderSummary::default()
        };
        assert_eq!(check_interrupt_preemption(&masked_work, &[&handler]), None);

        // Unmasked work holds lock_a while interrupts may fire -> single-CPU preemption deadlock.
        let unmasked_work = LockOrderSummary {
            acquires: vec![lock_a.clone()],
            held_while_unmasked: vec![(lock_a.clone(), m1, o1)],
            enables_interrupts: true,
            ..LockOrderSummary::default()
        };
        let deadlock = check_interrupt_preemption(&unmasked_work, &[&handler])
            .expect("expected preemption deadlock");
        assert_eq!(deadlock.cause, ProgressFailure::Deadlock);

        // Cross-context cycle: work has B < A and holds A unmasked, handler acquires B -> A < B < A.
        let cross_work = LockOrderSummary {
            acquires: vec![lock_b.clone(), lock_a.clone()],
            constraints: vec![LockOrderEdge {
                before: lock_b.clone(),
                after: lock_a.clone(),
                machine: m1,
                operation: o1,
            }],
            held_while_unmasked: vec![(lock_a.clone(), m1, o1)],
            enables_interrupts: true,
            ..LockOrderSummary::default()
        };
        let handler_b = LockOrderSummary {
            acquires: vec![lock_b],
            constraints: vec![],
            ..LockOrderSummary::default()
        };
        let _ = (m2, o2);
        let cycle = check_interrupt_preemption(&cross_work, &[&handler_b])
            .expect("expected cross-context lock-order cycle");
        assert_eq!(cycle.cause, ProgressFailure::LockOrderCycle);

        // Unknown/opaque call while holding a lock fails closed when handlers are installed.
        let unknown_work = LockOrderSummary {
            acquires: vec![lock_a],
            unknown_while_holding: Some((m1, o1)),
            ..LockOrderSummary::default()
        };
        let unproved = check_interrupt_preemption(&unknown_work, &[&handler_b])
            .expect("expected unproved progress on unknown call while holding lock");
        assert_eq!(unproved.cause, ProgressFailure::Unproved);
    }

    #[test]
    fn mixed_lock_and_signal_wait_while_holding_lock_rejects_in_either_worker_order() {
        use super::super::spin::Comparison;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let zero = Scalar::Integer {
            scalar_type: u32_ty,
            value: IntegerValue::Unsigned(0),
        };
        let one = Scalar::Integer {
            scalar_type: u32_ty,
            value: IntegerValue::Unsigned(1),
        };
        let eq_one = SpinCondition {
            comparison: Comparison {
                mask: None,
                order: std::cmp::Ordering::Equal,
                pivot: super::super::spin::Operand::Literal(one),
            },
            positive: true,
        };
        let eq_zero = SpinCondition {
            comparison: Comparison {
                mask: None,
                order: std::cmp::Ordering::Equal,
                pivot: super::super::spin::Operand::Literal(zero),
            },
            positive: true,
        };

        let lock_a = LockResource::local(1, Vec::new());
        let lock_b = LockResource::local(2, Vec::new());
        let signal_done = LockResource::local(3, Vec::new());
        let m1 = MachineId::new(1).unwrap();
        let m2 = MachineId::new(2).unwrap();
        let o1 = OperationId::new(1).unwrap();
        let o2 = OperationId::new(2).unwrap();

        // Waiter: acquire(lock_a); wait(done == 0); release(lock_a);
        let waiter = vec![
            ProtocolEvent::AcquireLock {
                subject: lock_a.clone(),
                while_value: eq_one,
                machine: m1,
                operation: o1,
            },
            ProtocolEvent::WaitSignal {
                subject: signal_done.clone(),
                while_value: eq_zero,
                held_locks: Vec::new(),
                machine: m1,
                operation: o2,
            },
            ProtocolEvent::WriteSignal {
                subject: lock_a.clone(),
                value: zero,
                guaranteed: true,
            },
        ];
        // Notifier: acquire(lock_a); publish(done = 1); release(lock_a);
        let notifier = vec![
            ProtocolEvent::AcquireLock {
                subject: lock_a.clone(),
                while_value: eq_one,
                machine: m2,
                operation: o1,
            },
            ProtocolEvent::WriteSignal {
                subject: signal_done.clone(),
                value: one,
                guaranteed: true,
            },
            ProtocolEvent::WriteSignal {
                subject: lock_a.clone(),
                value: zero,
                guaranteed: true,
            },
        ];

        // Deadlock must reject in BOTH [waiter, notifier] AND [notifier, waiter] orders!
        assert!(
            check_worker_protocols(&[waiter.clone(), notifier.clone()], &[]).is_some(),
            "[waiter, notifier] lock-signal deadlock must reject"
        );
        assert!(
            check_worker_protocols(&[notifier, waiter.clone()], &[]).is_some(),
            "[notifier, waiter] scheduler-dependent lock-signal deadlock must also reject"
        );

        // Safe twin 1: notifier uses a disjoint lock_b -> passes.
        let notifier_disjoint = vec![
            ProtocolEvent::AcquireLock {
                subject: lock_b.clone(),
                while_value: eq_one,
                machine: m2,
                operation: o1,
            },
            ProtocolEvent::WriteSignal {
                subject: signal_done.clone(),
                value: one,
                guaranteed: true,
            },
            ProtocolEvent::WriteSignal {
                subject: lock_b,
                value: zero,
                guaranteed: true,
            },
        ];
        assert_eq!(
            check_worker_protocols(&[waiter.clone(), notifier_disjoint], &[]),
            None
        );

        // Safe twin 2: signal_done is pre-initialized to 1 before workers start -> passes.
        assert_eq!(
            check_worker_protocols(&[waiter], &[(signal_done, one)]),
            None
        );
    }

    #[test]
    fn differential_randomized_protocol_soundness_against_explicit_state_model_checker() {
        use super::super::spin::Comparison;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        use std::collections::{HashSet, VecDeque};

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let zero = Scalar::Integer {
            scalar_type: u32_ty,
            value: IntegerValue::Unsigned(0),
        };
        let one = Scalar::Integer {
            scalar_type: u32_ty,
            value: IntegerValue::Unsigned(1),
        };
        let eq_one = SpinCondition {
            comparison: Comparison {
                mask: None,
                order: std::cmp::Ordering::Equal,
                pivot: super::super::spin::Operand::Literal(one),
            },
            positive: true,
        };
        let eq_zero = SpinCondition {
            comparison: Comparison {
                mask: None,
                order: std::cmp::Ordering::Equal,
                pivot: super::super::spin::Operand::Literal(zero),
            },
            positive: true,
        };

        let lock_res = [
            LockResource::local(1, Vec::new()),
            LockResource::local(2, Vec::new()),
        ];
        let sig_res = [
            LockResource::local(3, Vec::new()),
            LockResource::local(4, Vec::new()),
        ];

        #[derive(Clone, Copy, Debug)]
        enum Op {
            Acq(usize),
            Rel(usize, bool), // (lock_idx, guaranteed)
            Wait(usize),
            Pub(usize, bool), // (sig_idx, guaranteed)
            Reset(usize),
            MayReset(usize),
        }

        // Explicit-state BFS over all scheduler interleavings + nondeterministic conditional
        // skips / resets. Returns `true` iff a reachable deadlock state exists.
        fn has_reachable_deadlock(ops: &[Vec<Op>], init_sigs: [bool; 2]) -> bool {
            let n = ops.len();
            let mut visited: HashSet<([u8; 3], [u8; 2], [bool; 2])> = HashSet::new();
            let mut queue: VecDeque<([u8; 3], [u8; 2], [bool; 2])> = VecDeque::new();
            let start = ([0u8; 3], [0u8; 2], init_sigs);
            visited.insert(start);
            queue.push_back(start);

            while let Some((pc, locks, sigs)) = queue.pop_front() {
                let mut any_unfinished = false;
                let mut any_enabled = false;
                for i in 0..n {
                    let step_idx = pc[i] as usize;
                    if step_idx >= ops[i].len() {
                        continue;
                    }
                    any_unfinished = true;
                    let mut push = |next_pc: [u8; 3], next_locks: [u8; 2], next_sigs: [bool; 2]| {
                        let st = (next_pc, next_locks, next_sigs);
                        if visited.insert(st) {
                            queue.push_back(st);
                        }
                    };
                    match ops[i][step_idx] {
                        Op::Acq(l) => {
                            if locks[l] == 0 {
                                any_enabled = true;
                                let mut npc = pc;
                                npc[i] += 1;
                                let mut nl = locks;
                                nl[l] = (i as u8) + 1;
                                push(npc, nl, sigs);
                            }
                        }
                        Op::Rel(l, guaranteed) => {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            let mut nl = locks;
                            nl[l] = 0;
                            push(npc, nl, sigs);
                            if !guaranteed {
                                // Conditional release skipped: lock stays held.
                                push(npc, locks, sigs);
                            }
                        }
                        Op::Wait(s) => {
                            if sigs[s] {
                                any_enabled = true;
                                let mut npc = pc;
                                npc[i] += 1;
                                push(npc, locks, sigs);
                            }
                        }
                        Op::Pub(s, guaranteed) => {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            let mut ns = sigs;
                            ns[s] = true;
                            push(npc, locks, ns);
                            if !guaranteed {
                                // Conditional publish skipped.
                                push(npc, locks, sigs);
                            }
                        }
                        Op::Reset(s) => {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            let mut ns = sigs;
                            ns[s] = false;
                            push(npc, locks, ns);
                        }
                        Op::MayReset(s) => {
                            any_enabled = true;
                            let mut npc = pc;
                            npc[i] += 1;
                            let mut ns = sigs;
                            ns[s] = false;
                            push(npc, locks, ns);
                            push(npc, locks, sigs);
                        }
                    }
                }
                if any_unfinished && !any_enabled {
                    return true;
                }
            }
            false
        }

        // Deterministic xorshift64 PRNG.
        let mut seed: u64 = 0xDEAD_10C4_CAFE_BABEu64;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let mut deadlocks_tested = 0usize;
        let mut safe_accepted = 0usize;
        for case_idx in 0..2000usize {
            let num_workers = if next_u64() % 3 == 0 { 3 } else { 2 };
            let init_sigs = [next_u64() % 4 == 0, next_u64() % 4 == 0];
            let mut worker_ops: Vec<Vec<Op>> = Vec::with_capacity(num_workers);

            for _ in 0..num_workers {
                let len = 1 + (next_u64() % 4) as usize;
                let mut ops = Vec::with_capacity(len + 2);
                let mut held = [false; 2];
                for _ in 0..len {
                    match next_u64() % 7 {
                        0 | 1 => {
                            let l = (next_u64() % 2) as usize;
                            if !held[l] {
                                ops.push(Op::Acq(l));
                                held[l] = true;
                            }
                        }
                        2 => {
                            let l = (next_u64() % 2) as usize;
                            if held[l] {
                                let guaranteed = next_u64() % 3 != 0;
                                ops.push(Op::Rel(l, guaranteed));
                                if guaranteed {
                                    held[l] = false;
                                }
                            }
                        }
                        3 => ops.push(Op::Wait((next_u64() % 2) as usize)),
                        4 => ops.push(Op::Pub((next_u64() % 2) as usize, next_u64() % 3 != 0)),
                        5 => ops.push(Op::Reset((next_u64() % 2) as usize)),
                        _ => ops.push(Op::MayReset((next_u64() % 2) as usize)),
                    }
                }
                for (l, &is_held) in held.iter().enumerate() {
                    if is_held {
                        ops.push(Op::Rel(l, true));
                    }
                }
                worker_ops.push(ops);
            }

            // Translate into LockOrderEdges + ProtocolEvents (exact mirror of summarize_machine).
            let mut combined_edges: Vec<LockOrderEdge<LockResource>> = Vec::new();
            let mut worker_protocols: Vec<Vec<ProtocolEvent<LockResource>>> = Vec::new();
            for (w_idx, ops) in worker_ops.iter().enumerate() {
                let m = MachineId::new((w_idx + 1) as u64).unwrap();
                let mut held: Vec<usize> = Vec::new();
                let mut events = Vec::new();
                for (op_idx, &op) in ops.iter().enumerate() {
                    let o = OperationId::new((op_idx + 1) as u64).unwrap();
                    match op {
                        Op::Acq(l) => {
                            for &h in &held {
                                insert_edge(
                                    &mut combined_edges,
                                    LockOrderEdge {
                                        before: lock_res[h].clone(),
                                        after: lock_res[l].clone(),
                                        machine: m,
                                        operation: o,
                                    },
                                );
                            }
                            if !held.contains(&l) {
                                held.push(l);
                            }
                            events.push(ProtocolEvent::AcquireLock {
                                subject: lock_res[l].clone(),
                                while_value: eq_one,
                                machine: m,
                                operation: o,
                            });
                        }
                        Op::Rel(l, guaranteed) => {
                            if guaranteed {
                                held.retain(|&h| h != l);
                            }
                            events.push(ProtocolEvent::WriteSignal {
                                subject: lock_res[l].clone(),
                                value: zero,
                                guaranteed,
                            });
                        }
                        Op::Wait(s) => {
                            events.push(ProtocolEvent::WaitSignal {
                                subject: sig_res[s].clone(),
                                while_value: eq_zero,
                                held_locks: held.iter().map(|&h| lock_res[h].clone()).collect(),
                                machine: m,
                                operation: o,
                            });
                        }
                        Op::Pub(s, guaranteed) => {
                            events.push(ProtocolEvent::WriteSignal {
                                subject: sig_res[s].clone(),
                                value: one,
                                guaranteed,
                            });
                        }
                        Op::Reset(s) => {
                            events.push(ProtocolEvent::WriteSignal {
                                subject: sig_res[s].clone(),
                                value: zero,
                                guaranteed: true,
                            });
                        }
                        Op::MayReset(s) => {
                            events.push(ProtocolEvent::MayResetSignal {
                                subject: sig_res[s].clone(),
                            });
                        }
                    }
                }
                worker_protocols.push(events);
            }

            let mut initial_stores = Vec::new();
            for s in 0..2 {
                initial_stores.push((sig_res[s].clone(), if init_sigs[s] { one } else { zero }));
            }

            let checker_rejected = find_cycle(&combined_edges).is_some()
                || check_worker_protocols(&worker_protocols, &initial_stores).is_some();
            let model_deadlocks = has_reachable_deadlock(&worker_ops, init_sigs);

            if model_deadlocks {
                deadlocks_tested += 1;
                assert!(
                    checker_rejected,
                    "SOUNDNESS ESCAPE on randomized case #{case_idx}!\ninit_sigs={init_sigs:?}\nworker_ops={worker_ops:#?}"
                );
            } else if !checker_rejected {
                safe_accepted += 1;
            }
        }
        assert!(
            deadlocks_tested > 500,
            "fuzzer must exercise many deadlocks: {deadlocks_tested}"
        );
        assert!(
            safe_accepted > 50,
            "checker must also accept safe protocols: {safe_accepted}"
        );
    }
}
