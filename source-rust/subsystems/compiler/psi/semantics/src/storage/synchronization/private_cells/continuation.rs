//! An opaque call can obscure storage needed by a later checked wait. Locate
//! obligations only in the unfinished suffix of the selected call stack.

use super::super::facts::Facts;
use super::super::progress::{PrivateWaitFailure, ProgressFailure};
use super::super::selected::{SelectedCall, Summaries};

use super::activation::Frame;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::{TargetMachineCallable, TerminalAffineCleanupAction, TerminalModule};

pub(super) fn unproved(
    module: &TerminalModule,
    frames: &[std::rc::Rc<Frame<'_>>],
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    computed: &super::computed::Invocations,
    summaries: &mut Summaries,
    imported_obligations: bool,
    from_readiness: bool,
) -> Option<PrivateWaitFailure> {
    let mut pending = frames
        .iter()
        .map(|frame| (frame.machine.id, frame.block.id, frame.position))
        .collect::<Vec<_>>();
    let mut visited = Facts::default();
    while let Some((machine_id, block_id, first)) = pending.pop() {
        // A prior visit starting earlier also inspected this suffix.
        let start = visited.get_or_insert_with((machine_id, block_id), || usize::MAX);
        if *start <= first {
            continue;
        }
        *start = first;
        let machine = module.machine(machine_id)?;
        let block = machine.block(&block_id)?;
        if let Some((site, wait)) = summaries.leading_retry(module, machine)
            && block.operations.iter().skip(first).any(|op| op.id == *site)
            && (from_readiness || wait.can_block_without_inputs())
        {
            return Some(PrivateWaitFailure {
                machine: machine_id,
                operation: *site,
                cause: ProgressFailure::UnprovedContinuation,
            });
        }
        let mut enter = |callee: MachineId| {
            if let Some(body) = module.machine(callee) {
                pending.push((body.id, body.entry, 0));
            }
        };
        let mut visit = |id: MachineId, site| {
            if let Some(wait) = summaries.get(module, id, boundary) {
                return (from_readiness || wait.can_block_without_inputs()).then_some(
                    PrivateWaitFailure {
                        machine: machine_id,
                        operation: site,
                        cause: ProgressFailure::UnprovedContinuation,
                    },
                );
            }
            if let Some(body) = module.machine(id)
                && super::super::spin::has_atomic_dependent_same_arg_cycle(module, body, boundary)
            {
                return Some(PrivateWaitFailure {
                    machine: machine_id,
                    operation: site,
                    cause: ProgressFailure::UnprovedContinuation,
                });
            }
            enter(id);
            None
        };
        for op in block.operations.iter().skip(first) {
            if let Some(call) = op.kind.callable_invocation() {
                let targets = computed.site(module, boundary, machine_id, op.id);
                if let Some(row) = targets
                    && let Some(failure) = row
                        .selected_machines
                        .iter()
                        .find_map(|&id| visit(id, op.id))
                {
                    return Some(failure);
                }
                if (imported_obligations || from_readiness)
                    && !targets.is_some_and(|row| row.targets_are_resolved())
                {
                    let envelope = module
                        .execution
                        .callables
                        .contract(call.contract)
                        .map(|c| &c.envelope);
                    if from_readiness
                        || envelope.is_none_or(|e| {
                            !e.invocations.is_empty() || !e.service_reach.is_empty()
                        })
                    {
                        return Some(PrivateWaitFailure {
                            machine: machine_id,
                            operation: op.id,
                            cause: ProgressFailure::UnprovedImport,
                        });
                    }
                }
                continue;
            }
            let Some(call) = op.declared_invocation() else {
                continue;
            };
            // Losing a caller's storage before a step also loses the proof that
            // its worker can finish. A later prepared worker cannot supply it.
            if let TargetMachineCallable::Boundary(id) = call.callee
                && let Some(row) = module.boundary_machine(id)
                && super::owned_steps::is_step(row)
            {
                use crate::calls::owned_activation::{preparation_for, step_shape};
                let selected =
                    preparation_for(module, row).and_then(|origin| step_shape(module, row, origin));
                let Ok(step) = selected else {
                    return Some(PrivateWaitFailure {
                        machine: machine_id,
                        operation: op.id,
                        cause: ProgressFailure::UnprovedContinuation,
                    });
                };
                if let Some(failure) = visit(step.selected.entry_machine, op.id) {
                    return Some(failure);
                }
                continue;
            }
            match SelectedCall::resolve(call.callee, boundary) {
                Some(call) if call.owes_import_progress() => {
                    return Some(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::UnprovedImport,
                    });
                }
                Some(SelectedCall::Local(id)) => {
                    if let Some(failure) = visit(id, op.id) {
                        return Some(failure);
                    }
                }
                _ => {}
            }
        }
        let terminator_site = block.operations.last().map(|op| op.id).unwrap_or_else(|| {
            semantic_vocabulary::OperationId::new(1).expect("non-zero operation id")
        });
        if let Some((_, call)) = block.terminator.declared_invocation() {
            match SelectedCall::resolve(call.callee, boundary) {
                Some(resolved) if resolved.owes_import_progress() => {
                    return Some(PrivateWaitFailure {
                        machine: machine.id,
                        operation: terminator_site,
                        cause: ProgressFailure::UnprovedImport,
                    });
                }
                Some(SelectedCall::Local(id)) => {
                    if let Some(failure) = visit(id, terminator_site) {
                        return Some(failure);
                    }
                }
                _ => {}
            }
        }
        for (_, actions) in block.terminator.cleanup_rosters() {
            for action in actions {
                if let TerminalAffineCleanupAction::InvokeOwned(invocation) = action {
                    let site = block.operations.last().map(|op| op.id).unwrap_or_else(|| {
                        semantic_vocabulary::OperationId::new(1).expect("non-zero operation id")
                    });
                    if let Some(failure) = visit(invocation.cleanup_machine, site) {
                        return Some(failure);
                    }
                }
            }
        }
        pending.extend(
            block
                .terminator
                .successor_targets()
                .into_iter()
                .map(|target| (machine_id, target, 0)),
        );
    }
    None
}
