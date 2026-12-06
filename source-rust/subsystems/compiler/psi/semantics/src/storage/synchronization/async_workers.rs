//! Identify asynchronous native callback boundaries (such as OS thread
//! spawners) whose spawned entry machines atomically mutate shared state passed
//! from the caller.

use super::facts::Facts;
use super::selected::SelectedCall;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId};
use terminal_psi::{
    AtomicAccessEvent, OperationKind, StructuralAccess, StructuralArgument, TargetMachineCallable,
    TerminalMachine, TerminalModule, Terminator,
};

/// A field-level atomic mutation performed by a spawned asynchronous callback on
/// a uniquely matched borrowed argument of the spawning boundary call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AsyncMutation {
    pub arg_index: usize,
    pub callback_param: usize,
    pub path: Vec<terminal_psi::StructuralPathSegment>,
    /// `None` when the write is reachable from the callback entry without first
    /// traversing a non-`Terminates` control cycle or blocking call. Otherwise
    /// `Some(wait_paths)` lists the normalized field paths on `callback_param`
    /// atomically observed inside the callback's blocking cycles/callees.
    pub blocked_on: Option<Vec<Vec<terminal_psi::StructuralPathSegment>>>,
}

/// Returns the `(callback_machine, mutations)` pairs spawned by calling
/// `boundary_slot` at `(caller_machine, caller_operation)` when the boundary has
/// an asynchronous native callback binder (`!invokes_synchronously`) whose entry
/// body atomically writes or RMWs uniquely type-matched borrowed argument(s).
pub(super) fn async_mutating_callback_fields(
    module: &TerminalModule,
    caller_machine: MachineId,
    caller_operation: OperationId,
    boundary_slot: BoundaryMachineId,
    structural_arguments: &[StructuralArgument],
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Vec<(MachineId, Vec<AsyncMutation>)> {
    if structural_arguments.is_empty() {
        return Vec::new();
    }
    let Some(caller) = module.machine(caller_machine) else {
        return Vec::new();
    };
    let binders = async_binders_for_boundary(module, boundary_slot);
    if binders.is_empty() {
        return Vec::new();
    }

    let mut result = Vec::new();
    for app in &module.interfaces.callback_applications {
        if app.registrar_machine != caller_machine || app.registrar != caller_operation {
            continue;
        }
        if !binders.contains(&app.static_machine_ordinal) {
            continue;
        }
        let Some(cb_id) = find_callback_machine(module, &app.body) else {
            continue;
        };
        let Some(cb_machine) = module.machine(cb_id) else {
            continue;
        };
        let (mutated_fields, blocked_wait_fields) =
            mutated_atomic_fields(module, cb_machine, boundary);
        if mutated_fields.is_empty() {
            continue;
        }
        let unwrap_reference = |ty| match module.structural_type(ty).map(|row| &row.shape) {
            Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) => *referent,
            _ => ty,
        };
        let mut mutations = Vec::new();
        for &(param_idx, ref path, unblocked) in &mutated_fields {
            let Some(formal) = cb_machine.structural_parameters.get(param_idx) else {
                continue;
            };
            let formal_ty = unwrap_reference(formal.structural_type);
            let matching_actuals: Vec<usize> = structural_arguments
                .iter()
                .enumerate()
                .filter_map(|(arg_idx, actual)| {
                    if actual.access == StructuralAccess::Owned {
                        return None;
                    }
                    let actual_ty = structural_argument_type(module, caller, actual)?;
                    (unwrap_reference(actual_ty) == formal_ty).then_some(arg_idx)
                })
                .collect();
            // Fail closed when zero or multiple borrowed actuals share `formal_ty`,
            // avoiding cross-producting mutated fields across distinct arguments.
            if matching_actuals.len() != 1 {
                continue;
            }
            let blocked_on = if unblocked {
                None
            } else {
                // Fail closed if the callback blocks on a different parameter
                // whose writes we cannot match against `arg_index`.
                if blocked_wait_fields.iter().any(|(p, _)| *p != param_idx) {
                    continue;
                }
                let mut wait_paths: Vec<Vec<terminal_psi::StructuralPathSegment>> =
                    blocked_wait_fields
                        .iter()
                        .filter(|(p, _)| *p == param_idx)
                        .map(|(_, wp)| wp.clone())
                        .collect();
                wait_paths.sort();
                wait_paths.dedup();
                Some(wait_paths)
            };
            for arg_index in matching_actuals {
                if let Some(existing) = mutations.iter_mut().find(|m: &&mut AsyncMutation| {
                    m.arg_index == arg_index && m.callback_param == param_idx && m.path == *path
                }) {
                    match (&mut existing.blocked_on, &blocked_on) {
                        (_, None) => existing.blocked_on = None,
                        (None, _) => {}
                        (Some(existing_waits), Some(new_waits)) => {
                            for w in new_waits {
                                if !existing_waits.contains(w) {
                                    existing_waits.push(w.clone());
                                }
                            }
                        }
                    }
                } else {
                    mutations.push(AsyncMutation {
                        arg_index,
                        callback_param: param_idx,
                        path: path.clone(),
                        blocked_on: blocked_on.clone(),
                    });
                }
            }
        }
        if !mutations.is_empty() {
            result.push((cb_id, mutations));
        }
    }
    result
}

/// Returns the `(callback_machine, argument_indices)` pairs spawned by calling
/// `boundary_slot` at `(caller_machine, caller_operation)` when the boundary has
/// an asynchronous native callback binder (`!invokes_synchronously`) whose entry
/// body atomically writes or RMWs uniquely type-matched shared argument(s).
pub(super) fn async_mutating_callback_args(
    module: &TerminalModule,
    caller_machine: MachineId,
    caller_operation: OperationId,
    boundary_slot: BoundaryMachineId,
    structural_arguments: &[StructuralArgument],
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Vec<(MachineId, Vec<usize>)> {
    async_mutating_callback_fields(
        module,
        caller_machine,
        caller_operation,
        boundary_slot,
        structural_arguments,
        boundary,
    )
    .into_iter()
    .map(|(cb_id, mutations)| {
        let mut arg_indices: Vec<usize> = mutations.into_iter().map(|m| m.arg_index).collect();
        arg_indices.sort_unstable();
        arg_indices.dedup();
        (cb_id, arg_indices)
    })
    .collect()
}

fn async_binders_for_boundary(
    module: &TerminalModule,
    boundary_slot: BoundaryMachineId,
) -> Vec<u32> {
    let mut ordinals = Vec::new();
    for sig_decl in &module.interfaces.calling_signatures {
        if sig_decl.boundary != boundary_slot {
            continue;
        }
        let Ok(sig_id) = sig_decl.application else {
            continue;
        };
        let Some(abi_decl) = module.calling_abi_signature(sig_id) else {
            continue;
        };
        let Ok(storage) = &abi_decl.storage else {
            continue;
        };
        for binder in &storage.telescope.binders {
            if !binder.invokes_synchronously && !ordinals.contains(&binder.static_machine_ordinal) {
                ordinals.push(binder.static_machine_ordinal);
            }
        }
    }
    ordinals
}

fn find_callback_machine(
    module: &TerminalModule,
    target: &terminal_psi::CheckedMachineDeclaration,
) -> Option<MachineId> {
    module.machines.iter().find_map(|m| {
        let decl = m.declaration.as_ref()?;
        decl.same_identity_as(&module.identities, target, &module.identities)
            .then_some(m.id)
    })
}

fn structural_argument_type(
    module: &TerminalModule,
    machine: &TerminalMachine,
    arg: &StructuralArgument,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    let mut ty = machine.structural_place_type(arg.place)?;
    for segment in &arg.path {
        let row = module.structural_type(ty)?;
        ty = match segment {
            terminal_psi::StructuralPathSegment::Referent => match row.shape {
                terminal_psi::StructuralTypeShape::Reference { referent, .. } => referent,
                _ => return None,
            },
            terminal_psi::StructuralPathSegment::Field(identity) => row
                .shape
                .fields()
                .find(|f| f.identity == *identity)?
                .field_type
                .as_structural()?,
            terminal_psi::StructuralPathSegment::FixedRange { .. }
            | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            | terminal_psi::StructuralPathSegment::FixedIndex(_)
            | terminal_psi::StructuralPathSegment::AllElements => match row.shape {
                terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                _ => return None,
            },
            terminal_psi::StructuralPathSegment::RepresentationView {
                structural_type, ..
            } => *structural_type,
            terminal_psi::StructuralPathSegment::Case(_) => return None,
        };
    }
    Some(ty)
}

type ParamPath = (usize, Vec<terminal_psi::StructuralPathSegment>);

fn normalize_path(
    segments: &[terminal_psi::StructuralPathSegment],
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let mut out = Vec::with_capacity(segments.len());
    for seg in segments {
        match seg {
            terminal_psi::StructuralPathSegment::Field(id) => {
                out.push(terminal_psi::StructuralPathSegment::Field(*id));
            }
            terminal_psi::StructuralPathSegment::FixedIndex(idx) => {
                out.push(terminal_psi::StructuralPathSegment::FixedIndex(*idx));
            }
            terminal_psi::StructuralPathSegment::Referent => {}
            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            | terminal_psi::StructuralPathSegment::FixedRange { .. }
            | terminal_psi::StructuralPathSegment::AllElements
            | terminal_psi::StructuralPathSegment::RepresentationView { .. }
            | terminal_psi::StructuralPathSegment::Case(_) => return None,
        }
    }
    Some(out)
}

fn append_path(
    prefix: &[terminal_psi::StructuralPathSegment],
    suffix: &[terminal_psi::StructuralPathSegment],
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let mut out = prefix.to_vec();
    out.extend(normalize_path(suffix)?);
    Some(out)
}

fn op_may_block(
    module: &TerminalModule,
    op: &terminal_psi::Operation,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> bool {
    if op.kind.callable_invocation().is_some() {
        return true;
    }
    if let Some(call) = op.declared_invocation() {
        return match SelectedCall::resolve(call.callee, boundary) {
            Some(SelectedCall::Local(callee_id)) => module.machine(callee_id).is_none_or(|m| {
                m.contract.termination != semantic_vocabulary::Termination::Terminates
            }),
            _ => match call.callee {
                TargetMachineCallable::Boundary(slot) => module
                    .boundary_machine(slot)
                    .is_none_or(|row| !row.unconditional_termination),
                TargetMachineCallable::Machine(_) => true,
            },
        };
    }
    false
}

fn reachable_and_unblocked_blocks(
    module: &TerminalModule,
    machine: &TerminalMachine,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> (Facts<BlockId, ()>, Facts<BlockId, ()>) {
    let mut reachable = Facts::<BlockId, ()>::default();
    let mut stack = vec![machine.entry];
    while let Some(id) = stack.pop() {
        if reachable.insert(id, ()).is_some() {
            continue;
        }
        if let Some(block) = machine.block(&id) {
            for (_, target) in block.terminator.successor_edges() {
                if reachable.get(&target).is_none() {
                    stack.push(target);
                }
            }
        }
    }
    if machine.contract.termination == semantic_vocabulary::Termination::Terminates {
        return (reachable.clone(), reachable);
    }
    let mut cycle_blocks = Facts::<BlockId, ()>::default();
    if let Ok(cycles) = crate::control_graph::control_cycle_members(machine) {
        for scc in cycles {
            for id in scc {
                cycle_blocks.insert(id, ());
            }
        }
    }
    // Blocks reachable from `machine.entry` without entering any non-Terminates
    // control cycle or passing through a blocking call can execute their atomic
    // writes before blocking on a spin.
    let mut unblocked = Facts::<BlockId, ()>::default();
    let mut u_stack = vec![machine.entry];
    while let Some(id) = u_stack.pop() {
        if cycle_blocks.get(&id).is_some() || unblocked.insert(id, ()).is_some() {
            continue;
        }
        if let Some(block) = machine.block(&id) {
            // If this block contains a blocking call, operations before that
            // call in `block` remain unblocked, but successor blocks do not.
            if block
                .operations
                .iter()
                .any(|op| op_may_block(module, op, boundary))
            {
                continue;
            }
            for (_, target) in block.terminator.successor_edges() {
                if cycle_blocks.get(&target).is_none() && unblocked.get(&target).is_none() {
                    u_stack.push(target);
                }
            }
        }
    }
    (reachable, unblocked)
}

/// Returns `(mutated_fields, blocked_wait_fields)`:
/// - `mutated_fields`: `(param_idx, field_path, unblocked)` triples for entry
///   structural parameters of `entry` on which `entry` (or a reachable `Local`
///   callee) performs a reachable non-load atomic write/RMW.
/// - `blocked_wait_fields`: `(param_idx, field_path)` pairs atomically observed
///   inside blocking cycles or blocking callees of `entry`.
fn mutated_atomic_fields(
    module: &TerminalModule,
    entry: &TerminalMachine,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> (
    Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, bool)>,
    Vec<ParamPath>,
) {
    let mut visited = Facts::<(MachineId, bool), Vec<(usize, Vec<ParamPath>)>>::default();
    let initial_map: Vec<(usize, Vec<ParamPath>)> = (0..entry.structural_parameters.len())
        .map(|i| (i, vec![(i, Vec::new())]))
        .collect();
    let mut worklist: Vec<(MachineId, bool, Vec<(usize, Vec<ParamPath>)>)> =
        vec![(entry.id, true, initial_map)];
    let mut mutated: Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, bool)> = Vec::new();
    let mut blocked_wait_fields: Vec<ParamPath> = Vec::new();
    while let Some((machine_id, caller_unblocked, param_map)) = worklist.pop() {
        if param_map.is_empty() {
            continue;
        }
        let seen = visited.get_or_insert_with((machine_id, caller_unblocked), Vec::new);
        let mut new_origins = false;
        for (callee_p, roots) in &param_map {
            if let Some((_, existing)) = seen.iter_mut().find(|(p, _)| p == callee_p) {
                for r in roots {
                    if !existing.contains(r) {
                        existing.push(r.clone());
                        new_origins = true;
                    }
                }
            } else {
                seen.push((*callee_p, roots.clone()));
                new_origins = true;
            }
        }
        if !new_origins {
            continue;
        }
        let active_map = seen.clone();
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        let (reachable, unblocked_blocks) =
            reachable_and_unblocked_blocks(module, machine, boundary);
        let mut place_origin: Facts<PlaceId, Vec<ParamPath>> = Facts::default();
        for (callee_p, roots) in &active_map {
            if let Some(formal) = machine.structural_parameters.get(*callee_p) {
                place_origin.insert(formal.place, roots.clone());
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for block in &machine.blocks {
                if reachable.get(&block.id).is_none() {
                    continue;
                }
                for op in &block.operations {
                    if let Some(res) = op.result.as_structural() {
                        match &op.kind {
                            OperationKind::EstablishReference { source, .. }
                            | OperationKind::EstablishAccessReference { source, .. } => {
                                if let Some(origins) = place_origin.get(&source.place).cloned() {
                                    let projected: Vec<ParamPath> = origins
                                        .into_iter()
                                        .filter_map(|(p, pref)| {
                                            Some((p, append_path(&pref, &source.path)?))
                                        })
                                        .collect();
                                    record_origins(
                                        &mut place_origin,
                                        res.place,
                                        &projected,
                                        &mut changed,
                                    );
                                }
                            }
                            OperationKind::StructuralLeafCopy { source, path } => {
                                if let Some(origins) = place_origin.get(source).cloned() {
                                    let projected: Vec<ParamPath> = origins
                                        .into_iter()
                                        .filter_map(|(p, pref)| {
                                            Some((p, append_path(&pref, path)?))
                                        })
                                        .collect();
                                    record_origins(
                                        &mut place_origin,
                                        res.place,
                                        &projected,
                                        &mut changed,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
                match &block.terminator {
                    Terminator::Jump {
                        target,
                        structural_arguments,
                        ..
                    } => propagate_edge_origins(
                        machine,
                        &mut place_origin,
                        target,
                        structural_arguments,
                        &mut changed,
                    ),
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        propagate_edge_origins(
                            machine,
                            &mut place_origin,
                            &when_true.target,
                            &when_true.structural_arguments,
                            &mut changed,
                        );
                        propagate_edge_origins(
                            machine,
                            &mut place_origin,
                            &when_false.target,
                            &when_false.structural_arguments,
                            &mut changed,
                        );
                    }
                    Terminator::StructuralCase { cases, .. } => {
                        for edge in cases {
                            propagate_edge_origins(
                                machine,
                                &mut place_origin,
                                &edge.target,
                                &edge.structural_arguments,
                                &mut changed,
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut queue_call = |callee: TargetMachineCallable,
                              args: &[StructuralArgument],
                              call_unblocked: bool| {
            if let Some(SelectedCall::Local(callee_id)) = SelectedCall::resolve(callee, boundary)
                && let Some(callee) = module.machine(callee_id)
            {
                let mut callee_params = Vec::new();
                for (idx, actual) in args.iter().enumerate() {
                    if actual.access != StructuralAccess::Owned
                        && let Some(origins) = place_origin.get(&actual.place)
                        && idx < callee.structural_parameters.len()
                    {
                        let projected: Vec<ParamPath> = origins
                            .iter()
                            .filter_map(|(p, pref)| Some((*p, append_path(pref, &actual.path)?)))
                            .collect();
                        if !projected.is_empty() {
                            callee_params.push((idx, projected));
                        }
                    }
                }
                if !callee_params.is_empty() {
                    let callee_unblocked = call_unblocked
                        && callee.contract.termination
                            == semantic_vocabulary::Termination::Terminates;
                    worklist.push((callee_id, callee_unblocked, callee_params));
                }
            }
        };
        for block in &machine.blocks {
            if reachable.get(&block.id).is_none() {
                continue;
            }
            let mut op_unblocked = caller_unblocked && unblocked_blocks.get(&block.id).is_some();
            let mut block_scalars: Facts<semantic_vocabulary::ValueId, super::Scalar> =
                Facts::default();
            for op in &block.operations {
                if let Some(value) = super::spin::constant(op) {
                    if let Some(res) = op.result.scalar() {
                        block_scalars.insert(res.id, value);
                    }
                    continue;
                }
                if let OperationKind::AtomicAccess {
                    place, path, event, ..
                } = &op.kind
                    && let Some(origins) = place_origin.get(place)
                {
                    let is_enabling_write = match event {
                        AtomicAccessEvent::Store { .. } | AtomicAccessEvent::Swap { .. } => true,
                        AtomicAccessEvent::ReadModifyWrite {
                            operation:
                                terminal_psi::AtomicReadModifyWrite::FetchAdd
                                | terminal_psi::AtomicReadModifyWrite::FetchSub
                                | terminal_psi::AtomicReadModifyWrite::FetchOr
                                | terminal_psi::AtomicReadModifyWrite::FetchXor,
                            operand,
                            ..
                        } => block_scalars.get(operand).is_some_and(|s| {
                            !matches!(
                                s,
                                super::Scalar::Integer {
                                    value: semantic_vocabulary::IntegerValue::Unsigned(0)
                                        | semantic_vocabulary::IntegerValue::Signed(0),
                                    ..
                                } | super::Scalar::Boolean(false)
                            )
                        }),
                        _ => false,
                    };
                    if is_enabling_write {
                        for (p, pref) in origins {
                            let Some(full_path) = append_path(pref, path) else {
                                continue;
                            };
                            if let Some(existing) = mutated
                                .iter_mut()
                                .find(|(ep, epath, _)| ep == p && *epath == full_path)
                            {
                                existing.2 |= op_unblocked;
                            } else {
                                mutated.push((*p, full_path, op_unblocked));
                            }
                        }
                    }
                    if !op_unblocked
                        && matches!(
                            event,
                            AtomicAccessEvent::Load { .. }
                                | AtomicAccessEvent::CompareExchange { .. }
                                | AtomicAccessEvent::CompareExchangeOnce { .. }
                        )
                    {
                        for (p, pref) in origins {
                            let Some(full_path) = append_path(pref, path) else {
                                continue;
                            };
                            let entry_path = (*p, full_path);
                            if !blocked_wait_fields.contains(&entry_path) {
                                blocked_wait_fields.push(entry_path);
                            }
                        }
                    }
                }
                if let Some(call) = op.declared_invocation() {
                    queue_call(call.callee, call.structural_arguments, op_unblocked);
                }
                if op_may_block(module, op, boundary) {
                    op_unblocked = false;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                queue_call(call.callee, call.structural_arguments, op_unblocked);
            }
        }
    }
    (mutated, blocked_wait_fields)
}

fn record_origins(
    place_origin: &mut Facts<PlaceId, Vec<ParamPath>>,
    place: PlaceId,
    incoming: &[ParamPath],
    changed: &mut bool,
) {
    let entry = place_origin.get_or_insert_with(place, Vec::new);
    for p in incoming {
        if !entry.contains(p) {
            entry.push(p.clone());
            *changed = true;
        }
    }
}

fn propagate_edge_origins(
    machine: &TerminalMachine,
    place_origin: &mut Facts<PlaceId, Vec<ParamPath>>,
    target: &BlockId,
    structural_arguments: &[StructuralArgument],
    changed: &mut bool,
) {
    let Some(dest) = machine.block(target) else {
        return;
    };
    for (formal, arg) in dest.structural_parameters.iter().zip(structural_arguments) {
        if arg.access != StructuralAccess::Owned
            && let Some(origins) = place_origin.get(&arg.place).cloned()
        {
            let projected: Vec<ParamPath> = origins
                .into_iter()
                .filter_map(|(p, pref)| Some((p, append_path(&pref, &arg.path)?)))
                .collect();
            record_origins(place_origin, formal.place, &projected, changed);
        }
    }
}
