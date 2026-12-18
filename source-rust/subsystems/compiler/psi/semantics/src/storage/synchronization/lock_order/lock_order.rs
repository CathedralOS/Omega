// First-floor exclusive lock-order summaries, concurrent worker protocol
// composition, and static interrupt preemption checking.
//
// Each machine body is summarized once, callee-first, by a forward dataflow
// pass in `analyzer.rs` that joins possibly-held locks by union and
// definitely-written release stores by intersection. Work is polynomial in the
// size of the body and the locks it touches, with no path-count or lock-count
// cutoff. `check_execution_order` then runs three checks over those summaries:
// 1. Single-body self-reacquisition (`A < A`) and multi-edge cycles (`A < B < A`),
//    including constraints composed from spawned asynchronous callbacks.
// 2. Concurrent `OwnedActivation::Prepare` worker composition: remaps each
//    worker's constraints and ordered signal events into the caller's actual
//    `LockResource` coordinates and verifies both lock-order acyclicity and
//    fixed-point protocol progress (`checks::check_worker_protocols`).
// 3. Static interrupt preemption safety: verifies that no lock held while
//    maskable interrupts may be enabled can be acquired by an installed handler
//    on the same CPU, and that cross-context acquisitions remain acyclic.
//
// Scope boundary: we model single-cell exclusive lock acquisitions and
// read-only signal waits. Unmodeled loops, opaque calls while holding a lock,
// or unresolved aliases fail closed via `unresolved_binding` /
// `unknown_while_holding` rather than guessing progress.
//
// Tests live in `tests.rs` (including randomized differential verification
// against an explicit-state BFS model checker), `analyzer/path_write_tests.rs`,
// and `checks.rs`.

mod analyzer;
mod checks;
#[cfg(test)]
mod tests;
mod transfer;
mod types;

pub(in crate::storage::synchronization) use types::{
    AsyncBackedField, ProtocolEvent, ReturnedGuardLock, ReturnedLockReference,
};
pub use types::{ConflictCheck, LockOrderEdge, LockOrderSummary, LockResource, LockSubject};

use analyzer::{Analyzer, GuardBinding, LockBinding, MaskState};
use checks::{
    bind_constraints, check_worker_protocols, dedup_edges, dedup_unmasked, exclusive_acquisition,
    find_cycle, find_machine_by_callable, find_machine_by_reach_arg, push_bound_constraints,
    signal_wait, substitute_resource,
};
use transfer::{
    BLOCK_IN_QUEUE, BLOCK_LOOP_HEADER, BLOCK_MAY_BLOCK, BLOCK_MAY_CRASH, BLOCK_MAY_HAVE_CRASHED,
    BLOCK_PRECEDED_BY_LATER_RPO_WAIT, BLOCK_REACHABLE, BLOCK_SAW_UNMASKED_SET,
    BLOCK_SAW_UNMASKED_VAL, JoinEdge, apply_callee_summary, apply_store_to_targets,
    bind_returned_value, capture_argument_binding, declared_callee_may_crash, intersect_stores,
    must_execute_without_crash, propagate_edge, resolve_callback_targets, resolve_resource,
    rpo_reachable_blocks, substitute_binding, substitute_in_bindings, union_held,
};
use types::{IncomingEdge, LockTargets};

use super::composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolComposition, ProtocolStep, SignalId,
};
use super::facts::Facts;
use super::progress::{PrivateWaitFailure, ProgressFailure};
use super::selected::{BoundaryResolver, SelectedCall, Summaries};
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

pub(super) fn check_execution_order(
    module: &TerminalModule,
    entry: MachineId,
    boundary: BoundaryResolver<'_>,
    check_entry_self_loops: bool,
    check_entry_protocols: bool,
    open_interface: bool,
    serial: bool,
) -> Option<PrivateWaitFailure> {
    let mut analyzer = Analyzer::new(module, boundary);
    let Some(body) = analyzer.summarize_machine(entry, MaskState::MayUnmasked) else {
        let op = module
            .machine(entry)
            .and_then(|m| m.operations().next())
            .map(|o| o.id)
            .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
        return Some(PrivateWaitFailure {
            machine: entry,
            operation: op,
            cause: ProgressFailure::Unproved,
        });
    };

    if check_entry_self_loops
        || !body.prepared_workers.is_empty()
        || (body.summary.prepares_workers && !serial)
        || body.spawns_async_callbacks
    {
        if let Some(failure) = body.summary.unresolved_binding {
            return Some(failure);
        }
        if !open_interface && !body.summary.cycle_wait_formals.is_empty() {
            let op = module
                .machine(entry)
                .and_then(|m| m.operations().next())
                .map(|o| o.id)
                .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
            return Some(PrivateWaitFailure {
                machine: entry,
                operation: op,
                cause: ProgressFailure::Unproved,
            });
        }
        if let Some((machine, operation)) = body.summary.unknown_while_holding {
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Unproved,
            });
        }
        if (check_entry_self_loops || !serial || body.spawns_async_callbacks)
            && let Some((machine, operation)) = body.summary.unknown_call
        {
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Unproved,
            });
        }
    } else if open_interface && let Some((machine, operation)) = body.summary.unknown_while_holding
    {
        return Some(PrivateWaitFailure {
            machine,
            operation,
            cause: ProgressFailure::Unproved,
        });
    }

    // 1. Self-reacquisition (`A < A`) and multi-edge lock-order cycles (`A < B < A`,
    //    including constraints composed from spawned asynchronous callbacks).
    if (check_entry_self_loops || open_interface || body.spawns_async_callbacks)
        && let Some(failure) = find_cycle(&body.all_constraints)
    {
        return Some(failure);
    }
    if check_entry_protocols
        && body.prepared_workers.is_empty()
        && !body.all_protocol_events.is_empty()
    {
        if open_interface {
            let events: Vec<_> = body
                .all_protocol_events
                .iter()
                .filter(|ev| match ev {
                    ProtocolEvent::AcquireLock { subject, .. }
                    | ProtocolEvent::WaitSignal { subject, .. }
                    | ProtocolEvent::WriteSignal { subject, .. }
                    | ProtocolEvent::MayResetSignal { subject } => subject.as_formal().is_none(),
                })
                .cloned()
                .collect();
            if !events.is_empty()
                && let Some(failure) = check_worker_protocols(&[events], &[])
            {
                return Some(failure);
            }
        } else if let Some(failure) =
            check_worker_protocols(std::slice::from_ref(&body.all_protocol_events), &[])
        {
            return Some(failure);
        }
    }

    // 2. If `entry` prepares concurrent activations, compose all participants'
    //    lock-order constraints and ordered signal protocols over their actual
    //    shared arguments, and check both acyclicity and fixed-point progress.
    let mut concurrent_workers: Vec<(MachineId, analyzer::PreparedWorker)> = Vec::new();
    if let Some(failure) = check_concurrent_workers_with_analyzer(
        module,
        &mut analyzer,
        entry,
        &body,
        serial,
        &mut concurrent_workers,
    ) {
        return Some(failure);
    }

    check_installed_interrupts_with_analyzer(module, &mut analyzer, &concurrent_workers)
}

fn check_concurrent_workers_with_analyzer<'m>(
    module: &'m TerminalModule,
    analyzer: &mut Analyzer<'m, '_>,
    root_machine: MachineId,
    body: &analyzer::BodyAnalysis,
    serial: bool,
    concurrent_workers: &mut Vec<(MachineId, analyzer::PreparedWorker)>,
) -> Option<PrivateWaitFailure> {
    if body.prepared_workers.is_empty() {
        return None;
    }
    // The interrupt checks below also need workers stepped by the caller.
    // Their acquisition orders can form a cross-worker cycle only if
    // the synchronous traversal did not establish their progress.
    if serial {
        concurrent_workers.extend(
            body.prepared_workers
                .iter()
                .cloned()
                .map(|prepared| (root_machine, prepared)),
        );
        return None;
    }
    let mut combined = Vec::new();
    let mut worker_event_offsets: Vec<u32> = vec![0u32];
    let mut worker_events: Vec<ProtocolEvent<LockResource>> = Vec::new();
    // Only stores holding before EVERY worker is prepared can be treated as
    // initial signals at time 0; a store written after an earlier worker was
    // prepared cannot rescue a circular wait with that earlier worker.
    let mut initial_stores: Option<Vec<(LockResource, Scalar)>> = None;
    let top_level_count = body.prepared_workers.len();
    let mut pending_workers: std::collections::VecDeque<_> =
        body.prepared_workers.iter().cloned().collect();
    let mut total_enqueued = top_level_count;
    let mut cursor = 0usize;
    while let Some(prepared) = pending_workers.pop_front() {
        let is_top_level = cursor < top_level_count;
        cursor += 1;
        concurrent_workers.push((root_machine, prepared));
        let prepared = &concurrent_workers[concurrent_workers.len() - 1].1;
        if is_top_level {
            match &mut initial_stores {
                None => initial_stores = Some(prepared.initial_stores.clone()),
                Some(common) => {
                    common.retain(|(res, val)| {
                        prepared
                            .initial_stores
                            .iter()
                            .any(|(r, v)| r == res && v == val)
                    });
                }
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
        if !worker.summary.cycle_wait_formals.is_empty() {
            let op = module
                .machine(prepared.entry_machine)
                .and_then(|m| m.operations().next())
                .map(|o| o.id)
                .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
            return Some(PrivateWaitFailure {
                machine: prepared.entry_machine,
                operation: op,
                cause: ProgressFailure::Unproved,
            });
        }
        if let Some(self_loop) = worker
            .all_constraints
            .iter()
            .find(|e| e.before.conflicts_with(&e.after))
        {
            return Some(PrivateWaitFailure {
                machine: self_loop.machine,
                operation: self_loop.operation,
                cause: ProgressFailure::Deadlock,
            });
        }
        // A concurrent worker that returns without releasing an acquired exclusive
        // lock permanently leaks it, deadlocking any other participant acquiring it.
        if !worker.summary.holds_on_return.is_empty() {
            let (machine, operation) = worker
                .summary
                .protocol_events
                .iter()
                .find_map(|ev| match ev {
                    ProtocolEvent::AcquireLock {
                        machine, operation, ..
                    } => Some((*machine, *operation)),
                    _ => None,
                })
                .unwrap_or(prepared.preparation);
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Deadlock,
            });
        }
        // Fail closed if a concurrent worker waits on a non-formal (local or
        // provider-result) signal or invokes an unresolved call.
        if let Some((machine, operation)) = worker
            .summary
            .nonformal_wait
            .or(worker.summary.unknown_call)
            .or(worker.summary.unknown_while_holding)
        {
            return Some(PrivateWaitFailure {
                machine,
                operation,
                cause: ProgressFailure::Unproved,
            });
        }
        // Also traverse workers prepared inside this worker (bounded to prevent
        // self-spawning cycles from looping).
        for nested in &worker.prepared_workers {
            if total_enqueued >= 1024
                || nested
                    .arguments
                    .iter()
                    .flatten()
                    .any(analyzer::binding_has_local)
            {
                return Some(PrivateWaitFailure {
                    machine: nested.preparation.0,
                    operation: nested.preparation.1,
                    cause: ProgressFailure::Unproved,
                });
            }
            let remapped_args = nested
                .arguments
                .iter()
                .map(|arg| {
                    arg.as_ref()
                        .and_then(|b| substitute_binding(b, &prepared.arguments))
                })
                .collect();
            pending_workers.push_back(analyzer::PreparedWorker {
                preparation: nested.preparation,
                entry_machine: nested.entry_machine,
                arguments: remapped_args,
                initial_stores: Vec::new(),
                guaranteed: prepared.guaranteed && nested.guaranteed,
            });
            total_enqueued += 1;
        }
        if let Err(failure) =
            push_bound_constraints(&mut combined, &worker.summary.constraints, |subject| {
                substitute_in_bindings(subject, &prepared.arguments)
            })
        {
            return Some(failure);
        }
        let worker_events_start = worker_events.len();
        for event in &worker.summary.protocol_events {
            if event
                .bind_targets(
                    |subject| substitute_in_bindings(subject, &prepared.arguments),
                    &[],
                    &mut worker_events,
                )
                .is_none()
            {
                return Some(unresolved_preparation);
            }
        }
        if !prepared.guaranteed {
            for ev in &mut worker_events[worker_events_start..] {
                if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                    *guaranteed = false;
                }
            }
        }
        worker_event_offsets.push(
            u32::try_from(worker_events.len()).expect("worker protocol event count fits in u32"),
        );
    }
    // If `root_machine` returns while holding an exclusive lock while concurrent
    // workers exist, it permanently leaks that lock.
    if !body.exit_held.is_empty() {
        let (machine, operation) = body
            .all_protocol_events
            .iter()
            .find_map(|ev| match ev {
                ProtocolEvent::AcquireLock {
                    machine, operation, ..
                } => Some((*machine, *operation)),
                _ => None,
            })
            .unwrap_or_else(|| {
                let op = module
                    .machine(root_machine)
                    .and_then(|m| m.operations().next())
                    .map(|o| o.id)
                    .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                (root_machine, op)
            });
        return Some(PrivateWaitFailure {
            machine,
            operation,
            cause: ProgressFailure::Deadlock,
        });
    }
    // Include root's own constraints and protocol events while workers exist.
    combined.extend(body.all_constraints.iter().cloned());
    dedup_edges(&mut combined);
    if let Some(failure) = find_cycle(&combined) {
        return Some(failure);
    }
    let initial_stores = initial_stores.unwrap_or_default();
    let mut protocol_slices: Vec<&[ProtocolEvent<LockResource>]> =
        Vec::with_capacity(worker_event_offsets.len());
    for span in worker_event_offsets.windows(2) {
        protocol_slices.push(&worker_events[span[0] as usize..span[1] as usize]);
    }
    if !body.all_protocol_events.is_empty() {
        protocol_slices.push(&body.all_protocol_events);
    }
    if let Some(failure) = check_worker_protocols(&protocol_slices, &initial_stores) {
        return Some(failure);
    }
    None
}

/// Check preemption safety for all installed static interrupt registrations in
/// `module` (used for entryless modules that still install interrupt handlers).
pub fn check_installed_interrupts(
    module: &TerminalModule,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<PrivateWaitFailure> {
    if module
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        return None;
    }
    let mut analyzer = Analyzer::new(module, &boundary);
    check_installed_interrupts_with_analyzer(module, &mut analyzer, &[])
}

fn check_installed_interrupts_with_analyzer<'m>(
    module: &'m TerminalModule,
    analyzer: &mut Analyzer<'m, '_>,
    concurrent_workers: &[(MachineId, analyzer::PreparedWorker)],
) -> Option<PrivateWaitFailure> {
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
        let mut any_unsummarized_handler = false;
        for cb in &registration.callbacks {
            if let Some(id) = find_machine_by_callable(module, cb.body.callable) {
                if !handler_ids.contains(&id) {
                    handler_ids.push(id);
                }
            } else {
                any_unsummarized_handler = true;
            }
        }
        if handler_ids.is_empty() && !any_unsummarized_handler {
            continue;
        }
        let mut handler_summaries: Vec<LockOrderSummary> = Vec::with_capacity(handler_ids.len());
        for &id in &handler_ids {
            if let Some(body) = analyzer.summarize_machine(id, MaskState::Masked) {
                if let Some(failure) = body.summary.unresolved_binding {
                    return Some(failure);
                }
                if let Some(self_loop) = body
                    .all_constraints
                    .iter()
                    .find(|e| e.before.conflicts_with(&e.after))
                {
                    return Some(PrivateWaitFailure {
                        machine: self_loop.machine,
                        operation: self_loop.operation,
                        cause: ProgressFailure::Deadlock,
                    });
                }
                // An interrupt handler returning while holding an exclusive lock
                // permanently leaks it, deadlocking the next interrupt or caller.
                if !body.summary.holds_on_return.is_empty() {
                    let (machine, operation) = body
                        .summary
                        .protocol_events
                        .iter()
                        .find_map(|ev| match ev {
                            ProtocolEvent::AcquireLock {
                                machine, operation, ..
                            } => Some((*machine, *operation)),
                            _ => None,
                        })
                        .unwrap_or_else(|| {
                            let op = module
                                .machine(id)
                                .and_then(|m| m.operations().next())
                                .map(|o| o.id)
                                .unwrap_or_else(|| {
                                    OperationId::new(1).expect("non-zero operation id")
                                });
                            (id, op)
                        });
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Deadlock,
                    });
                }
                if let Some((machine, operation)) = body.summary.nonformal_wait {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                // A preempting interrupt handler cannot safely spin-wait on a signal
                // (formal or local) that it did not enable itself.
                if !body.all_protocol_events.is_empty()
                    && let Some(failure) =
                        check_worker_protocols(std::slice::from_ref(&body.all_protocol_events), &[])
                {
                    return Some(failure);
                }
                if !body.prepared_workers.is_empty() || body.summary.prepares_workers {
                    let (machine, operation) = body
                        .prepared_workers
                        .first()
                        .map(|w| w.preparation)
                        .unwrap_or_else(|| {
                            let op = module
                                .machine(id)
                                .and_then(|m| m.operations().next())
                                .map(|o| o.id)
                                .unwrap_or_else(|| {
                                    OperationId::new(1).expect("non-zero operation id")
                                });
                            (id, op)
                        });
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                if let Some((machine, operation)) = body.summary.unknown_while_holding {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                if body.summary.unknown_call.is_some() {
                    any_unsummarized_handler = true;
                }
                handler_summaries.push(body.summary);
            } else {
                let op = module
                    .machine(id)
                    .and_then(|m| m.operations().next())
                    .map(|o| o.id)
                    .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                return Some(PrivateWaitFailure {
                    machine: id,
                    operation: op,
                    cause: ProgressFailure::Unproved,
                });
            }
        }
        let handler_refs: Vec<&LockOrderSummary> = handler_summaries.iter().collect();
        let any_handler_acquires = handler_summaries
            .iter()
            .any(|handler| !handler.acquires.is_empty());
        let any_handler_writes = handler_summaries.iter().any(|handler| {
            handler.protocol_events.iter().any(|ev| {
                matches!(
                    ev,
                    ProtocolEvent::WriteSignal { .. } | ProtocolEvent::MayResetSignal { .. }
                )
            })
        });
        let any_handler_waits = handler_summaries.iter().any(|handler| {
            handler
                .protocol_events
                .iter()
                .any(|ev| matches!(ev, ProtocolEvent::WaitSignal { .. }))
        });
        // Even non-re-enabling handlers execute sequentially across interrupts:
        // a raw blocking store or non-spin RMW in one handler wedges any lock
        // acquired by another handler on the shared `@Context`.
        for handler in &handler_summaries {
            if any_unsummarized_handler
                && let Some((machine, operation)) =
                    handler.protocol_events.iter().find_map(|ev| match ev {
                        ProtocolEvent::AcquireLock {
                            machine, operation, ..
                        }
                        | ProtocolEvent::WaitSignal {
                            machine, operation, ..
                        } => Some((*machine, *operation)),
                        _ => None,
                    })
            {
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Unproved,
                });
            }
            for ev in &handler.protocol_events {
                if let ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } = ev
                {
                    for other in &handler_summaries {
                        let blocks = other.protocol_events.iter().any(|oev| match oev {
                            ProtocolEvent::WriteSignal {
                                subject: osubj,
                                value,
                                ..
                            } => osubj == subject && while_value.matches(*value) == Some(true),
                            ProtocolEvent::MayResetSignal { subject: osubj } => osubj == subject,
                            _ => false,
                        });
                        if blocks {
                            return Some(PrivateWaitFailure {
                                machine: *machine,
                                operation: *operation,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                    }
                }
            }
        }
        let mut combined_interrupt_edges: Vec<LockOrderEdge<LockSubject>> = Vec::new();
        for handler in &handler_summaries {
            for edge in &handler.constraints {
                if edge.before.parameter == 0 && edge.after.parameter == 0 {
                    combined_interrupt_edges.push(edge.clone());
                }
            }
        }
        // If any interrupt handler re-enables interrupts, it can itself be preempted
        // by installed handlers while holding locks unmasked.
        for handler in &handler_summaries {
            if !handler.enables_interrupts {
                continue;
            }
            if let Some(failure) = collect_interrupt_preemption_edges(
                handler,
                &handler_refs,
                &mut combined_interrupt_edges,
            ) {
                return Some(failure);
            }
            if any_unsummarized_handler
                && let Some((_, machine, operation)) = handler.held_while_unmasked.first()
            {
                return Some(PrivateWaitFailure {
                    machine: *machine,
                    operation: *operation,
                    cause: ProgressFailure::Unproved,
                });
            }
            if let Some((machine, operation)) = handler.unknown_while_holding {
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Unproved,
                });
            }
            if (any_handler_acquires || any_unsummarized_handler)
                && let Some((machine, operation)) = handler.unknown_call
            {
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Unproved,
                });
            }
        }
        // Determine the interrupt `@Context` structural type from `StaticInterruptWork`
        // parameter 0 so concurrent workers receiving `@Context` at parameter `k != 0`
        // are checked against the handler's parameter-0 `LockSubject`s too.
        let mut context_types = Vec::new();
        for arg in &installer_decl.method_arguments {
            if let Some(work_id) = find_machine_by_reach_arg(module, arg)
                && !handler_ids.contains(&work_id)
                && let Some(work_machine) = module.machine(work_id)
                && let Some(param0) = work_machine.structural_parameters.first()
                && !context_types.contains(&param0.structural_type)
            {
                context_types.push(param0.structural_type);
            }
        }
        let mut extra_workers: std::collections::VecDeque<(MachineId, analyzer::PreparedWorker)> =
            std::collections::VecDeque::new();
        let mut total_extra_workers = 0usize;
        let mut check_work_against_handlers = |work_id: MachineId,
                                               entry_mask: MaskState,
                                               is_interrupt_work: bool,
                                               prepared_context: Option<(
            MachineId,
            &[Option<LockBinding>],
        )>,
                                               extra: &mut std::collections::VecDeque<(
            MachineId,
            analyzer::PreparedWorker,
        )>,
                                               total_extra: &mut usize,
                                               shared_edges: &mut Vec<
            LockOrderEdge<LockSubject>,
        >|
         -> Option<PrivateWaitFailure> {
            let Some(mut work) = analyzer.summarize_machine(work_id, entry_mask) else {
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
            let cycle_failure = work.summary.unresolved_binding.or_else(|| {
                (!work.summary.cycle_wait_formals.is_empty()).then(|| {
                    let op = module
                        .machine(work_id)
                        .and_then(|m| m.operations().next())
                        .map(|o| o.id)
                        .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                    PrivateWaitFailure {
                        machine: work_id,
                        operation: op,
                        cause: ProgressFailure::Unproved,
                    }
                })
            });
            if let Some(failure) = cycle_failure {
                let enabled_by_handler = is_interrupt_work
                    && !any_unsummarized_handler
                    && work.summary.enables_interrupts
                    && work.summary.acquires.is_empty()
                    && work.summary.holds_on_return.is_empty()
                    && work.summary.unknown_while_holding.is_none()
                    && work.summary.unknown_call.is_none()
                    && work.summary.nonformal_wait.is_none()
                    && work.summary.opaque_boundary_call.is_none()
                    && work.all_constraints.is_empty()
                    && work.prepared_workers.is_empty()
                    && !work.summary.prepares_workers
                    && work
                        .summary
                        .interrupt_wait_subjects
                        .as_ref()
                        .is_some_and(|subjects| {
                            let handler_enables_subject = |handler: &LockOrderSummary,
                                                           subject: &LockSubject|
                             -> bool {
                                if handler.may_diverge {
                                    return false;
                                }
                                let has_required_preds = work
                                    .summary
                                    .interrupt_wait_predicates
                                    .iter()
                                    .any(|(s, _)| s == subject);
                                if has_required_preds {
                                    return work
                                        .summary
                                        .interrupt_wait_predicates
                                        .iter()
                                        .filter(|(s, _)| s == subject)
                                        .all(|(_, pred)| {
                                            handler
                                                .guaranteed_write_effects
                                                .iter()
                                                .any(|(w, eff)| w == subject && eff.implies(*pred))
                                        });
                                }
                                if handler.guaranteed_write_effects.iter().any(|(w, eff)| {
                                    w == subject
                                        && !matches!(
                                            eff,
                                            crate::storage::synchronization::sync_model::WriteEffect::StoreConst(0)
                                                | crate::storage::synchronization::sync_model::WriteEffect::FetchAndConst(0)
                                        )
                                }) {
                                    return true;
                                }
                                handler.protocol_events.iter().any(|ev| {
                                    let ProtocolEvent::WriteSignal {
                                        subject: w,
                                        value,
                                        guaranteed,
                                    } = ev
                                    else {
                                        return false;
                                    };
                                    if !*guaranteed || w != subject {
                                        return false;
                                    }
                                    let is_zero = matches!(
                                        value,
                                        Scalar::Integer {
                                            value: semantic_vocabulary::IntegerValue::Unsigned(0)
                                                | semantic_vocabulary::IntegerValue::Signed(0),
                                            ..
                                        } | Scalar::Boolean(false)
                                    );
                                    if !is_zero {
                                        return true;
                                    }
                                    work.summary.protocol_events.iter().any(|wev| {
                                        matches!(
                                            wev,
                                            ProtocolEvent::WriteSignal {
                                                subject: ww,
                                                value: wv,
                                                ..
                                            } if ww == subject && wv != value
                                        )
                                    })
                                })
                            };
                            !subjects.is_empty()
                                && subjects.iter().all(|subject| {
                                    subject.parameter == 0
                                        && handler_summaries.iter().any(|handler| {
                                            handler_enables_subject(handler, subject)
                                        })
                                })
                        });
                if !enabled_by_handler {
                    return Some(failure);
                }
                work.summary.unresolved_binding = None;
                work.summary.cycle_wait_formals.clear();
            }
            // Check local/formal self-reacquisition (`A < A`) inside interrupt
            // work or workers prepared inside it.
            if let Some(self_loop) = work
                .all_constraints
                .iter()
                .find(|e| e.before.conflicts_with(&e.after))
            {
                return Some(PrivateWaitFailure {
                    machine: self_loop.machine,
                    operation: self_loop.operation,
                    cause: ProgressFailure::Deadlock,
                });
            }
            if is_interrupt_work {
                if !work.prepared_workers.is_empty() {
                    let mut work_concurrent_workers = Vec::new();
                    if let Some(failure) = check_concurrent_workers_with_analyzer(
                        module,
                        analyzer,
                        work_id,
                        &work,
                        false,
                        &mut work_concurrent_workers,
                    ) {
                        return Some(failure);
                    }
                } else if !work.all_protocol_events.is_empty()
                    && let Some(failure) =
                        check_worker_protocols(std::slice::from_ref(&work.all_protocol_events), &[])
                {
                    return Some(failure);
                }
            }
            if (is_interrupt_work || prepared_context.is_some())
                && !work.summary.holds_on_return.is_empty()
            {
                let (machine, operation) = work
                    .summary
                    .protocol_events
                    .iter()
                    .find_map(|ev| match ev {
                        ProtocolEvent::AcquireLock {
                            machine, operation, ..
                        } => Some((*machine, *operation)),
                        _ => None,
                    })
                    .unwrap_or_else(|| {
                        let op = module
                            .machine(work_id)
                            .and_then(|m| m.operations().next())
                            .map(|o| o.id)
                            .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                        (work_id, op)
                    });
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Deadlock,
                });
            }
            let root_machine = prepared_context.map_or(work_id, |(root, _)| root);
            for prepared in &work.prepared_workers {
                if *total_extra >= 1024 {
                    return Some(PrivateWaitFailure {
                        machine: prepared.preparation.0,
                        operation: prepared.preparation.1,
                        cause: ProgressFailure::Unproved,
                    });
                }
                let remapped_args = if let Some((_, parent_args)) = prepared_context {
                    prepared
                        .arguments
                        .iter()
                        .map(|arg| {
                            arg.as_ref()
                                .and_then(|b| substitute_binding(b, parent_args))
                        })
                        .collect()
                } else {
                    prepared.arguments.clone()
                };
                extra.push_back((
                    root_machine,
                    analyzer::PreparedWorker {
                        preparation: prepared.preparation,
                        entry_machine: prepared.entry_machine,
                        arguments: remapped_args,
                        initial_stores: Vec::new(),
                        guaranteed: false,
                    },
                ));
                *total_extra += 1;
            }
            let has_shared_edges = !shared_edges.is_empty();
            let mut check_summary_in_machine_coords =
                |coord_machine: MachineId, summary: &LockOrderSummary| {
                    let param0_matches_context = context_types.is_empty()
                        || module
                            .machine(coord_machine)
                            .and_then(|m| m.structural_parameters.first())
                            .is_some_and(|p| context_types.contains(&p.structural_type));
                    if param0_matches_context
                        && let Some(failure) =
                            collect_interrupt_preemption_edges(summary, &handler_refs, shared_edges)
                    {
                        return Some(failure);
                    }
                    // If `coord_machine` takes `@Context` at parameter `p != 0`, swap
                    // parameter `0 <-> p` so distinct parameters never collide on `0`.
                    if let Some(coord) = module.machine(coord_machine) {
                        for (param_idx, param) in coord.structural_parameters.iter().enumerate() {
                            if param_idx == 0 || !context_types.contains(&param.structural_type) {
                                continue;
                            }
                            let swap_param = |p: usize| -> usize {
                                if p == param_idx {
                                    0
                                } else if p == 0 {
                                    param_idx
                                } else {
                                    p
                                }
                            };
                            let mut remapped = summary.clone();
                            for (subj, _, _) in &mut remapped.held_while_unmasked {
                                subj.parameter = swap_param(subj.parameter);
                            }
                            for edge in &mut remapped.constraints {
                                edge.before.parameter = swap_param(edge.before.parameter);
                                edge.after.parameter = swap_param(edge.after.parameter);
                            }
                            for ev in &mut remapped.protocol_events {
                                match ev {
                                    ProtocolEvent::AcquireLock { subject, .. }
                                    | ProtocolEvent::WaitSignal { subject, .. }
                                    | ProtocolEvent::WriteSignal { subject, .. }
                                    | ProtocolEvent::MayResetSignal { subject } => {
                                        subject.parameter = swap_param(subject.parameter);
                                    }
                                }
                            }
                            if let Some(failure) = collect_interrupt_preemption_edges(
                                &remapped,
                                &handler_refs,
                                shared_edges,
                            ) {
                                return Some(failure);
                            }
                        }
                    }
                    None
                };
            if let Some((coord_machine, args)) = prepared_context {
                // Substitute the worker's formal lock subjects back into the
                // root caller's coordinates (catching sub-fields such as
                // `&ctx.lock` passed to a worker), then normalize `@Context`
                // parameter `p != 0` to `0` if needed.
                let coord_machine_decl = module.machine(coord_machine);
                let param_matches_context = |param: usize| -> bool {
                    context_types.is_empty()
                        || coord_machine_decl
                            .and_then(|m| m.structural_parameters.get(param))
                            .is_some_and(|p| context_types.contains(&p.structural_type))
                };
                let mut substituted = LockOrderSummary {
                    unresolved_binding: work.summary.unresolved_binding,
                    unknown_while_holding: work.summary.unknown_while_holding,
                    ..LockOrderSummary::default()
                };
                for (subj, m, op) in &work.summary.held_while_unmasked {
                    let Some(targets) = substitute_in_bindings(subj, args) else {
                        return Some(PrivateWaitFailure {
                            machine: *m,
                            operation: *op,
                            cause: ProgressFailure::Unproved,
                        });
                    };
                    for res in targets.resources() {
                        if let Some(formal) = res.as_formal()
                            && param_matches_context(formal.parameter)
                        {
                            substituted
                                .held_while_unmasked
                                .push((formal.clone(), *m, *op));
                        } else if any_handler_acquires || any_unsummarized_handler {
                            // A concurrent worker holding an unmasked lock on a
                            // caller-local or wrapper-typed parameter may alias the
                            // interrupt scope's `@Context` storage; fail closed.
                            return Some(PrivateWaitFailure {
                                machine: *m,
                                operation: *op,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                    }
                }
                let mut sub_edges = Vec::new();
                if let Err(failure) =
                    bind_constraints(&mut sub_edges, &work.summary.constraints, |subject| {
                        substitute_in_bindings(subject, args)
                    })
                {
                    return Some(failure);
                }
                let mut formal_constraints = Vec::with_capacity(sub_edges.len());
                for e in sub_edges {
                    match (e.before, e.after) {
                        (LockResource::Formal(before), LockResource::Formal(after))
                            if before.parameter == after.parameter
                                && param_matches_context(before.parameter) =>
                        {
                            formal_constraints.push(LockOrderEdge {
                                before,
                                after,
                                machine: e.machine,
                                operation: e.operation,
                            });
                        }
                        _ if has_shared_edges
                            || any_handler_acquires
                            || any_unsummarized_handler =>
                        {
                            // A concurrent worker's lock-order edge on a caller-local,
                            // wrapper-typed, or cross-parameter target may alias the
                            // interrupt scope's `@Context` storage; fail closed.
                            return Some(PrivateWaitFailure {
                                machine: e.machine,
                                operation: e.operation,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                        _ => {}
                    }
                }
                substituted.constraints = formal_constraints;
                let worker_fallback_site = || {
                    let op = module
                        .machine(work_id)
                        .and_then(|m| m.operations().next())
                        .map(|o| o.id)
                        .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                    (work_id, op)
                };
                let mut sub_events = Vec::new();
                for event in &work.summary.protocol_events {
                    if event
                        .bind_targets(
                            |subject| substitute_in_bindings(subject, args),
                            &[],
                            &mut sub_events,
                        )
                        .is_none()
                        && (any_handler_acquires
                            || any_handler_writes
                            || any_handler_waits
                            || any_unsummarized_handler)
                    {
                        let (machine, operation) = worker_fallback_site();
                        return Some(PrivateWaitFailure {
                            machine,
                            operation,
                            cause: ProgressFailure::Unproved,
                        });
                    }
                }
                for ev in sub_events {
                    match ev {
                        ProtocolEvent::AcquireLock {
                            subject,
                            while_value,
                            machine,
                            operation,
                        } => {
                            if let LockResource::Formal(formal) = subject
                                && param_matches_context(formal.parameter)
                            {
                                substituted
                                    .protocol_events
                                    .push(ProtocolEvent::AcquireLock {
                                        subject: formal,
                                        while_value,
                                        machine,
                                        operation,
                                    });
                            } else if any_handler_writes || any_unsummarized_handler {
                                return Some(PrivateWaitFailure {
                                    machine,
                                    operation,
                                    cause: ProgressFailure::Unproved,
                                });
                            }
                        }
                        ProtocolEvent::WriteSignal {
                            subject,
                            value,
                            guaranteed,
                        } => {
                            if let LockResource::Formal(formal) = subject
                                && param_matches_context(formal.parameter)
                            {
                                substituted
                                    .protocol_events
                                    .push(ProtocolEvent::WriteSignal {
                                        subject: formal,
                                        value,
                                        guaranteed,
                                    });
                            } else if any_unsummarized_handler
                                || handler_summaries.iter().any(|h| {
                                    h.protocol_events.iter().any(|hev| {
                                        matches!(
                                            hev,
                                            ProtocolEvent::AcquireLock { while_value, .. }
                                                | ProtocolEvent::WaitSignal { while_value, .. }
                                                if while_value.matches(value) == Some(true)
                                        )
                                    })
                                })
                            {
                                let (machine, operation) = worker_fallback_site();
                                return Some(PrivateWaitFailure {
                                    machine,
                                    operation,
                                    cause: ProgressFailure::Unproved,
                                });
                            }
                        }
                        ProtocolEvent::MayResetSignal { subject } => {
                            if let LockResource::Formal(formal) = subject
                                && param_matches_context(formal.parameter)
                            {
                                substituted
                                    .protocol_events
                                    .push(ProtocolEvent::MayResetSignal { subject: formal });
                            } else if any_handler_acquires
                                || any_handler_waits
                                || any_unsummarized_handler
                            {
                                let (machine, operation) = worker_fallback_site();
                                return Some(PrivateWaitFailure {
                                    machine,
                                    operation,
                                    cause: ProgressFailure::Unproved,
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
                            if let LockResource::Formal(formal) = subject
                                && param_matches_context(formal.parameter)
                            {
                                let formal_held = held_locks
                                    .into_iter()
                                    .filter_map(|h| match h {
                                        LockResource::Formal(s) => Some(s),
                                        _ => None,
                                    })
                                    .collect();
                                substituted.protocol_events.push(ProtocolEvent::WaitSignal {
                                    subject: formal,
                                    while_value,
                                    held_locks: formal_held,
                                    machine,
                                    operation,
                                });
                            } else if any_handler_writes || any_unsummarized_handler {
                                return Some(PrivateWaitFailure {
                                    machine,
                                    operation,
                                    cause: ProgressFailure::Unproved,
                                });
                            }
                        }
                    }
                }
                if let Some(failure) = check_summary_in_machine_coords(coord_machine, &substituted)
                {
                    return Some(failure);
                }
            } else if let Some(failure) = check_summary_in_machine_coords(work_id, &work.summary) {
                return Some(failure);
            }
            if any_unsummarized_handler {
                if let Some((_, machine, operation)) = work.summary.held_while_unmasked.first() {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
                if let Some((machine, operation)) =
                    work.all_protocol_events.iter().find_map(|ev| match ev {
                        ProtocolEvent::AcquireLock {
                            machine, operation, ..
                        }
                        | ProtocolEvent::WaitSignal {
                            machine, operation, ..
                        } => Some((*machine, *operation)),
                        _ => None,
                    })
                {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
            }
            if let Some((machine, operation)) = work.summary.unknown_while_holding {
                return Some(PrivateWaitFailure {
                    machine,
                    operation,
                    cause: ProgressFailure::Unproved,
                });
            }
            if (any_handler_acquires
                || any_handler_writes
                || any_handler_waits
                || any_unsummarized_handler)
                && let Some((machine, operation)) = work.summary.unknown_call
            {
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
                && let Some(failure) = check_work_against_handlers(
                    work_id,
                    MaskState::Masked,
                    true,
                    None,
                    &mut extra_workers,
                    &mut total_extra_workers,
                    &mut combined_interrupt_edges,
                )
            {
                return Some(failure);
            }
        }
        extra_workers.extend(concurrent_workers.iter().cloned());
        total_extra_workers += concurrent_workers.len();
        while let Some((root_machine, prepared)) = extra_workers.pop_front() {
            if let Some(failure) = check_work_against_handlers(
                prepared.entry_machine,
                MaskState::MayUnmasked,
                false,
                Some((root_machine, &prepared.arguments)),
                &mut extra_workers,
                &mut total_extra_workers,
                &mut combined_interrupt_edges,
            ) {
                return Some(failure);
            }
        }
        dedup_edges(&mut combined_interrupt_edges);
        if let Some(failure) = find_cycle(&combined_interrupt_edges) {
            return Some(failure);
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
    let mut shared_edges: Vec<LockOrderEdge<LockSubject>> = Vec::new();
    collect_interrupt_preemption_edges(work, handlers, &mut shared_edges)
}

fn collect_interrupt_preemption_edges(
    work: &LockOrderSummary,
    handlers: &[&LockOrderSummary],
    shared_context_edges: &mut Vec<LockOrderEdge<LockSubject>>,
) -> Option<PrivateWaitFailure> {
    if let Some(failure) = work.unresolved_binding.or_else(|| {
        handlers
            .iter()
            .find_map(|handler| handler.unresolved_binding)
    }) {
        return Some(failure);
    }
    let mut combined: Vec<LockOrderEdge<LockSubject>> = Vec::with_capacity(work.constraints.len());
    combined.extend(work.constraints.iter().cloned());
    for handler in handlers {
        combined.extend(handler.constraints.iter().cloned());
        for (held_lock, machine, operation) in &work.held_while_unmasked {
            for handler_lock in &handler.acquires {
                if handler_lock.conflicts_with(held_lock) {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Deadlock,
                    });
                }
                combined.push(LockOrderEdge {
                    before: held_lock.clone(),
                    after: handler_lock.clone(),
                    machine: *machine,
                    operation: *operation,
                });
            }
        }
        // A raw blocking store (e.g. `ctx.L.store(1)`) or non-spin atomic RMW
        // on a lock/signal cell waited on by the other context can wedge the
        // wait without appearing in `held_while_unmasked`; fail closed.
        let has_blocking_write = |events: &[ProtocolEvent<LockSubject>],
                                  lock: &LockSubject,
                                  while_value: SpinCondition| {
            events.iter().any(|ev| match ev {
                ProtocolEvent::WriteSignal { subject, value, .. } => {
                    subject.conflicts_with(lock) && while_value.matches(*value) == Some(true)
                }
                ProtocolEvent::MayResetSignal { subject } => subject.conflicts_with(lock),
                _ => false,
            })
        };
        if !work.protocol_events.is_empty() {
            for ev in &handler.protocol_events {
                if let ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                }
                | ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    machine,
                    operation,
                    ..
                } = ev
                    && has_blocking_write(&work.protocol_events, subject, *while_value)
                {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
            }
        }
        if !handler.protocol_events.is_empty() {
            for ev in &work.protocol_events {
                if let ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                }
                | ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    machine,
                    operation,
                    ..
                } = ev
                    && has_blocking_write(&handler.protocol_events, subject, *while_value)
                {
                    return Some(PrivateWaitFailure {
                        machine: *machine,
                        operation: *operation,
                        cause: ProgressFailure::Unproved,
                    });
                }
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
    dedup_edges(&mut combined);
    if let Some(failure) = find_cycle(&combined) {
        return Some(failure);
    }
    // Contribute `@Context` (parameter 0) edges into the registration-wide graph
    // so cross-participant cycles (e.g. StaticInterruptWork + Worker + Handler)
    // are caught without colliding unrelated non-zero parameters across machines.
    for edge in combined {
        if edge.before.parameter == 0 && edge.after.parameter == 0 {
            shared_context_edges.push(edge);
        }
    }
    None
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
        if let Err(failure) =
            push_bound_constraints(&mut combined, &summary.constraints, |subject| {
                substitute_resource(subject, actuals).map(LockTargets::One)
            })
        {
            return Some(failure);
        }
    }
    dedup_edges(&mut combined);
    find_cycle(&combined)
}
