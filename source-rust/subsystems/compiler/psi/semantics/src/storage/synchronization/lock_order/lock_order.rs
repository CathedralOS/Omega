//! First-floor exclusive lock-order summaries and cycle checking.
//!
//! Each machine body is summarized once, callee-first, by a forward dataflow
//! pass that joins possibly-held locks by union and definitely-written release
//! stores by intersection. Work is polynomial in the size of the body and the
//! locks it touches, with no path-count or lock-count cutoff.

mod analyzer;
mod checks;
#[cfg(test)]
mod tests;
mod transfer;
mod types;

pub use types::{LockOrderEdge, LockOrderSummary, LockResource, LockSubject};
pub(in crate::storage::synchronization) use types::{
    ProtocolEvent, ReturnedGuardLock, ReturnedLockReference,
};

use analyzer::{Analyzer, GuardBinding, LockBinding, MaskState};
use checks::{
    bind_constraints, check_worker_protocols, dedup_edges, dedup_unmasked, exclusive_acquisition,
    find_cycle, find_machine_by_callable, find_machine_by_reach_arg, insert_edge, insert_unmasked,
    signal_wait, substitute_resource,
};
use transfer::{
    JoinEdge, apply_callee_summary, apply_store_to_targets, bind_returned_value,
    capture_argument_binding, declared_callee_may_crash, intersect_stores, match_record_field,
    must_execute_without_crash, propagate_edge, resolve_callback_targets, resolve_resource,
    rpo_reachable_blocks, substitute_binding, substitute_in_bindings, union_held,
};
use types::{IncomingEdge, LockTargets};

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
    RegisterAccessEvent, StructuralArgument, StructuralPathSegment, TargetMachineCallable,
    TerminalActivationOrigin, TerminalAffineCleanupAction, TerminalMachine, TerminalModule,
    Terminator,
};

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
    check_execution_order(module, entry, boundary, check_entry_self_loops, false)
}

pub(super) fn check_execution_order(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    check_entry_self_loops: bool,
    serial: bool,
) -> Option<PrivateWaitFailure> {
    let mut analyzer = Analyzer::new(module, &boundary);
    let body = analyzer.summarize_machine(entry, MaskState::MayUnmasked)?;

    if (check_entry_self_loops || !body.prepared_workers.is_empty())
        && let Some(failure) = body.summary.unresolved_binding
    {
        return Some(failure);
    }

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
            // The interrupt checks below also need workers stepped by the caller.
            // Their acquisition orders can form a cross-worker cycle only if
            // the synchronous traversal did not establish their progress.
            if serial {
                continue;
            }
            for (res, val) in &prepared.initial_stores {
                if let Some(existing) = initial_stores.iter_mut().find(|(r, _)| r == res) {
                    existing.1 = *val;
                } else {
                    initial_stores.push((res.clone(), *val));
                }
            }
            let unresolved_preparation = PrivateWaitFailure {
                machine: prepared.preparation.0,
                operation: prepared.preparation.1,
                cause: ProgressFailure::Unproved,
            };
            let Some(worker) =
                analyzer.summarize_machine(prepared.entry_machine, MaskState::MayUnmasked)
            else {
                return Some(unresolved_preparation);
            };
            if let Some(failure) = worker.summary.unresolved_binding {
                return Some(failure);
            }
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
            if let Err(failure) =
                bind_constraints(&mut combined, &worker.summary.constraints, |subject| {
                    substitute_in_bindings(subject, &prepared.arguments)
                })
            {
                return Some(failure);
            }
            let mut events = Vec::new();
            for event in &worker.summary.protocol_events {
                if event
                    .bind_targets(
                        |subject| substitute_in_bindings(subject, &prepared.arguments),
                        &[],
                        &mut events,
                    )
                    .is_none()
                {
                    return Some(unresolved_preparation);
                }
            }
            worker_protocols.push(events);
        }
        if !serial {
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
    if let Some(failure) = work.unresolved_binding.or_else(|| {
        handlers
            .iter()
            .find_map(|handler| handler.unresolved_binding)
    }) {
        return Some(failure);
    }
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

/// Compose any set of concurrent participants' lock-order summaries over their
/// shared actual `LockResource` bindings and check for self-loops or cycles.
pub fn check_concurrent_lock_order(
    participants: &[(&LockOrderSummary, &[Option<LockResource>])],
) -> Option<PrivateWaitFailure> {
    let mut combined: Vec<LockOrderEdge<LockResource>> = Vec::new();
    for (summary, actuals) in participants {
        if let Some(failure) = summary.unresolved_binding {
            return Some(failure);
        }
        if let Err(failure) = bind_constraints(&mut combined, &summary.constraints, |subject| {
            substitute_resource(subject, actuals).map(LockTargets::One)
        }) {
            return Some(failure);
        }
    }
    find_cycle(&combined)
}
