//! An opaque call can obscure storage needed by a later checked wait. Locate
//! obligations only in the unfinished suffix of the selected call stack.

use super::super::facts::Facts;
use super::super::progress::{PrivateWaitFailure, ProgressFailure, ProgressScope};
use super::super::selected::{SelectedCall, Summaries};
use super::super::spin::AtomicCycleStatus;

use super::activation::Frame;
use semantic_vocabulary::{BoundaryMachineId, MachineId, PlaceId};
use terminal_psi::{
    StructuralArgument, TargetMachineCallable, TerminalAffineCleanupAction, TerminalModule,
    Terminator,
};

pub(super) fn unproved(
    module: &TerminalModule,
    frames: &[std::rc::Rc<Frame<'_>>],
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    computed: &super::computed::Invocations,
    summaries: &mut Summaries,
    imported_obligations: bool,
    from_readiness: bool,
    async_shared_allocations: &[usize],
    scope: ProgressScope,
) -> Option<PrivateWaitFailure> {
    let mut pending: Vec<(
        MachineId,
        semantic_vocabulary::BlockId,
        usize,
        Facts<PlaceId, ()>,
    )> = frames
        .iter()
        .map(|frame| {
            let mut shared_places = Facts::default();
            for &place in &frame.async_shared_places {
                shared_places.insert(place, ());
            }
            for (place, location) in frame.bindings.places.entries() {
                if location.is_async_shared(async_shared_allocations)
                    || (scope == ProgressScope::OpenInterface && location.includes_shared())
                {
                    shared_places.insert(*place, ());
                }
            }
            (
                frame.machine.id,
                frame.block.id,
                frame.position,
                shared_places,
            )
        })
        .collect();
    let mut visited: Facts<(MachineId, semantic_vocabulary::BlockId), (usize, Facts<PlaceId, ()>)> =
        Facts::default();
    let mut definite_async_by_machine: Facts<MachineId, Vec<usize>> = Facts::default();
    let mut whole_parents_by_machine: Facts<MachineId, Facts<PlaceId, Vec<PlaceId>>> =
        Facts::default();
    while let Some((machine_id, block_id, first, mut shared_places)) = pending.pop() {
        let should_skip =
            if let Some((prev_first, prev_shared)) = visited.get(&(machine_id, block_id)) {
                *prev_first <= first
                    && prev_shared
                        .entries()
                        .all(|(place, _)| shared_places.get(place).is_some())
            } else {
                false
            };
        if should_skip {
            continue;
        }
        let next_shared =
            if let Some((prev_first, prev_shared)) = visited.get(&(machine_id, block_id)) {
                let merged_first = (*prev_first).min(first);
                let mut intersected = Facts::default();
                for (place, _) in prev_shared.entries() {
                    if shared_places.get(place).is_some() {
                        intersected.insert(*place, ());
                    }
                }
                shared_places = intersected.clone();
                visited.insert((machine_id, block_id), (merged_first, intersected));
                shared_places
            } else {
                visited.insert((machine_id, block_id), (first, shared_places.clone()));
                shared_places
            };
        let mut shared_places = next_shared;
        let machine = module.machine(machine_id)?;
        let block = machine.block(&block_id)?;
        // Propagate shared-root status across intra-block derived places (borrows/projections).
        propagate_block_shared(block, &mut shared_places);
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
        let mut enter =
            |callee: MachineId, args: &[StructuralArgument], shared: &Facts<PlaceId, ()>| {
                if let Some(body) = module.machine(callee) {
                    let mut callee_shared = Facts::default();
                    for (formal, arg) in body.structural_parameters.iter().zip(args) {
                        if shared.get(&arg.place).is_some() {
                            callee_shared.insert(formal.place, ());
                        }
                    }
                    pending.push((body.id, body.entry, 0, callee_shared));
                }
            };
        let mut visit = |id: MachineId,
                         site: semantic_vocabulary::OperationId,
                         args: &[StructuralArgument],
                         shared: &Facts<PlaceId, ()>| {
            if let Some(wait) = summaries.get(module, id, boundary) {
                return (from_readiness || wait.can_block_without_inputs()).then_some(
                    PrivateWaitFailure {
                        machine: machine_id,
                        operation: site,
                        cause: ProgressFailure::UnprovedContinuation,
                    },
                );
            }
            if let Some(body) = module.machine(id) {
                match super::super::spin::atomic_dependent_cycle_status(module, body, boundary) {
                    AtomicCycleStatus::None => {}
                    AtomicCycleStatus::PrivateOrUnresolved => {
                        return Some(PrivateWaitFailure {
                            machine: machine_id,
                            operation: site,
                            cause: ProgressFailure::UnprovedContinuation,
                        });
                    }
                    AtomicCycleStatus::SharedParameters(params) => {
                        let all_shared = params.iter().all(|&param_idx| {
                            args.get(param_idx)
                                .is_some_and(|arg| shared.get(&arg.place).is_some())
                        });
                        if !all_shared {
                            return Some(PrivateWaitFailure {
                                machine: machine_id,
                                operation: site,
                                cause: ProgressFailure::UnprovedContinuation,
                            });
                        }
                    }
                }
            }
            enter(id, args, shared);
            None
        };
        for op in block.operations.iter().skip(first) {
            if let Some(call) = op.kind.callable_invocation() {
                let targets = computed.site(module, boundary, machine_id, op.id);
                if let Some(row) = targets
                    && let Some(failure) = row
                        .selected_machines
                        .iter()
                        .find_map(|&id| visit(id, op.id, call.structural_arguments, &shared_places))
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
                if let Some(failure) = visit(
                    step.selected.entry_machine,
                    op.id,
                    call.structural_arguments,
                    &shared_places,
                ) {
                    return Some(failure);
                }
                continue;
            }
            match SelectedCall::resolve(call.callee, boundary) {
                Some(call_resolved) if call_resolved.owes_import_progress() => {
                    return Some(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::UnprovedImport,
                    });
                }
                Some(SelectedCall::Local(id)) => {
                    if id != machine_id {
                        let definite =
                            if let Some(known) = definite_async_by_machine.get(&id).cloned() {
                                known
                            } else {
                                let mut sub_summaries = Summaries::default();
                                let computed_params = super::definite_async_callback_params(
                                    module,
                                    id,
                                    boundary,
                                    &mut sub_summaries,
                                    scope,
                                );
                                definite_async_by_machine.insert(id, computed_params.clone());
                                computed_params
                            };
                        if !definite.is_empty() {
                            let parents = whole_parents_by_machine
                                .get_or_insert_with(machine_id, || build_whole_parents(machine));
                            let mut marked = false;
                            for &param_idx in definite.iter() {
                                if let Some(arg) = call.structural_arguments.get(param_idx) {
                                    mark_with_whole_parents(arg.place, parents, &mut shared_places);
                                    marked = true;
                                }
                            }
                            if marked {
                                propagate_block_shared(block, &mut shared_places);
                            }
                        }
                    }
                    if let Some(failure) =
                        visit(id, op.id, call.structural_arguments, &shared_places)
                    {
                        return Some(failure);
                    }
                }
                None | Some(SelectedCall::PendingProvider) => {
                    if let TargetMachineCallable::Boundary(slot) = call.callee {
                        let async_args = super::super::async_workers::async_mutating_callback_args(
                            module,
                            machine_id,
                            op.id,
                            slot,
                            call.structural_arguments,
                            boundary,
                        );
                        if !async_args.is_empty() {
                            let parents = whole_parents_by_machine
                                .get_or_insert_with(machine_id, || build_whole_parents(machine));
                            let mut marked = false;
                            for (_, arg_indices) in async_args {
                                for idx in arg_indices {
                                    if let Some(arg) = call.structural_arguments.get(idx) {
                                        mark_with_whole_parents(
                                            arg.place,
                                            parents,
                                            &mut shared_places,
                                        );
                                        marked = true;
                                    }
                                }
                            }
                            if marked {
                                propagate_block_shared(block, &mut shared_places);
                            }
                        }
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
                    if let Some(failure) = visit(
                        id,
                        terminator_site,
                        call.structural_arguments,
                        &shared_places,
                    ) {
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
                    if let Some(failure) = visit(
                        invocation.cleanup_machine,
                        site,
                        std::slice::from_ref(&invocation.subject),
                        &shared_places,
                    ) {
                        return Some(failure);
                    }
                }
            }
        }
        let mut queue_edge = |target, structural_arguments: &[StructuralArgument]| {
            let mut target_shared = shared_places.clone();
            if let Some(dest) = machine.block(&target) {
                for formal in &dest.structural_parameters {
                    target_shared.remove(&formal.place);
                }
                for (formal, arg) in dest.structural_parameters.iter().zip(structural_arguments) {
                    if shared_places.get(&arg.place).is_some() {
                        target_shared.insert(formal.place, ());
                    }
                }
            }
            pending.push((machine_id, target, 0, target_shared));
        };
        match &block.terminator {
            Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => queue_edge(*target, structural_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                queue_edge(when_true.target, &when_true.structural_arguments);
                queue_edge(when_false.target, &when_false.structural_arguments);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    queue_edge(edge.target, &edge.structural_arguments);
                }
            }
            _ => {
                for target in block.terminator.successor_targets() {
                    pending.push((machine_id, target, 0, shared_places.clone()));
                }
            }
        }
    }
    None
}

fn propagate_block_shared(block: &terminal_psi::Block, shared_places: &mut Facts<PlaceId, ()>) {
    for op in &block.operations {
        if let Some(res) = op.result.as_structural() {
            let mut from_shared = false;
            op.kind.clone().map_structural_uses(&mut |p| {
                if shared_places.get(&p).is_some() {
                    from_shared = true;
                }
                p
            });
            if from_shared {
                shared_places.insert(res.place, ());
            }
        }
    }
}

fn build_whole_parents(machine: &terminal_psi::TerminalMachine) -> Facts<PlaceId, Vec<PlaceId>> {
    let mut parents = Facts::<PlaceId, Vec<PlaceId>>::default();
    let mut add_parent = |child: PlaceId, parent: PlaceId| {
        if child != parent {
            let entry = parents.get_or_insert_with(child, Vec::new);
            if !entry.contains(&parent) {
                entry.push(parent);
            }
        }
    };
    for block in &machine.blocks {
        for op in &block.operations {
            if let Some(res) = op.result.as_structural() {
                match &op.kind {
                    terminal_psi::OperationKind::EstablishReference { source, .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { source, .. }
                    | terminal_psi::OperationKind::UpgradeMutability { source }
                        if source.path.is_empty() =>
                    {
                        add_parent(res.place, source.place);
                    }
                    _ => {}
                }
            }
        }
        let mut add_edge = |target: &semantic_vocabulary::BlockId, args: &[StructuralArgument]| {
            if let Some(dest) = machine.block(target) {
                for (formal, arg) in dest.structural_parameters.iter().zip(args) {
                    if arg.path.is_empty() {
                        add_parent(formal.place, arg.place);
                    }
                }
            }
        };
        match &block.terminator {
            Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => add_edge(target, structural_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add_edge(&when_true.target, &when_true.structural_arguments);
                add_edge(&when_false.target, &when_false.structural_arguments);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    add_edge(&edge.target, &edge.structural_arguments);
                }
            }
            _ => {}
        }
    }
    parents
}

fn mark_with_whole_parents(
    root: PlaceId,
    parents: &Facts<PlaceId, Vec<PlaceId>>,
    shared_places: &mut Facts<PlaceId, ()>,
) {
    let mut stack = vec![root];
    while let Some(place) = stack.pop() {
        if shared_places.insert(place, ()).is_none()
            && let Some(list) = parents.get(&place)
        {
            stack.extend(list.iter().copied());
        }
    }
}
