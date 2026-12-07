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
        for &(param_idx, ref path, reach) in &mutated_fields {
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
            let blocked_on = match reach {
                ReachState::EntryMust => None,
                ReachState::WaitGated => {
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
                }
                // Conditional writes outside an unconditionally entered wait loop
                // carry an empty wait list so they fail closed unless
                // `LockOrderSummary::guaranteed_writes` proves every return path
                // writes the field.
                ReachState::Conditional => Some(Vec::new()),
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

fn is_in_call_cycle(
    module: &TerminalModule,
    target: MachineId,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> bool {
    let mut visited = Facts::<MachineId, ()>::default();
    let mut stack = vec![target];
    while let Some(current) = stack.pop() {
        let Some(machine) = module.machine(current) else {
            continue;
        };
        let mut visit_call = |callee: TargetMachineCallable| {
            if let Some(SelectedCall::Local(callee_id)) = SelectedCall::resolve(callee, boundary) {
                if callee_id == target {
                    return true;
                }
                if visited.insert(callee_id, ()).is_none() {
                    stack.push(callee_id);
                }
            }
            false
        };
        for block in &machine.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
                    && visit_call(call.callee)
                {
                    return true;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation()
                && visit_call(call.callee)
            {
                return true;
            }
        }
    }
    false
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ReachState {
    /// Reached only past a conditional branch or trapping op before entering any
    /// blocking region. Never backs a wait on its own; only
    /// `LockOrderSummary::guaranteed_writes` can prove all return paths write it.
    Conditional,
    /// Reached inside a blocking cycle or post-blocking region entered
    /// unconditionally from the callback entry prefix (such as a worker pool's
    /// dispatch loop). Admitted only when the caller guarantees writes to every
    /// observed wait field.
    WaitGated,
    /// Unconditionally executed on the straight-line, non-blocking, non-trapping
    /// entry prefix before any branch or cycle.
    EntryMust,
}

fn block_reach_states(
    module: &TerminalModule,
    machine: &TerminalMachine,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    caller_state: ReachState,
) -> (Facts<BlockId, ()>, Facts<BlockId, ReachState>) {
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
    let mut states = Facts::<BlockId, ReachState>::default();
    if caller_state != ReachState::EntryMust {
        for (id, _) in reachable.entries() {
            states.insert(*id, caller_state);
        }
        return (reachable, states);
    }
    let mut cycle_blocks = Facts::<BlockId, ()>::default();
    if let Ok(cycles) = crate::control_graph::control_cycle_members(machine) {
        for scc in cycles {
            for id in scc {
                cycle_blocks.insert(id, ());
            }
        }
    }
    // Strict Must entry prefix: only blocks unconditionally executed on EVERY
    // path from `machine.entry` before any multi-arm branch, control cycle,
    // blocking call, or trapping operation. When the prefix enters a control
    // cycle or passes a blocking call (without a preceding trap or branch),
    // blocks reachable from that point enter `WaitGated`. Blocks reached only
    // past a pre-wait multi-arm branch or trap remain `Conditional`.
    let mut wait_gated_seeds = Vec::new();
    let mut current = Some(machine.entry);
    while let Some(id) = current {
        if cycle_blocks.get(&id).is_some() {
            wait_gated_seeds.push(id);
            break;
        }
        if states.get(&id).is_some() {
            break;
        }
        states.insert(id, ReachState::EntryMust);
        let Some(block) = machine.block(&id) else {
            break;
        };
        let mut exit_state = ReachState::EntryMust;
        for op in &block.operations {
            if matches!(op.kind, OperationKind::TrappingInteger { .. }) {
                if exit_state == ReachState::EntryMust {
                    exit_state = ReachState::Conditional;
                }
                break;
            }
            if op_may_block(module, op, boundary) {
                exit_state = ReachState::WaitGated;
                break;
            }
        }
        match exit_state {
            ReachState::EntryMust => {
                current = match &block.terminator {
                    Terminator::Jump { target, .. } => {
                        if cycle_blocks.get(target).is_some() {
                            wait_gated_seeds.push(*target);
                            None
                        } else {
                            Some(*target)
                        }
                    }
                    _ => None,
                };
            }
            ReachState::WaitGated => {
                for (_, target) in block.terminator.successor_edges() {
                    if states.get(&target).is_none() {
                        wait_gated_seeds.push(target);
                    }
                }
                break;
            }
            ReachState::Conditional => break,
        }
    }
    while let Some(id) = wait_gated_seeds.pop() {
        if states.get(&id).is_some() {
            continue;
        }
        states.insert(id, ReachState::WaitGated);
        if let Some(block) = machine.block(&id) {
            for (_, target) in block.terminator.successor_edges() {
                if states.get(&target).is_none() {
                    wait_gated_seeds.push(target);
                }
            }
        }
    }
    for (id, _) in reachable.entries() {
        if states.get(id).is_none() {
            states.insert(*id, ReachState::Conditional);
        }
    }
    (reachable, states)
}

/// Returns `(mutated_fields, blocked_wait_fields)`:
/// - `mutated_fields`: `(param_idx, field_path, reach)` triples for entry
///   structural parameters of `entry` on which `entry` (or a reachable `Local`
///   callee) performs a reachable non-load atomic write/RMW.
/// - `blocked_wait_fields`: `(param_idx, field_path)` pairs atomically observed
///   inside unconditionally entered blocking cycles or post-blocking regions of
///   `entry`.
fn mutated_atomic_fields(
    module: &TerminalModule,
    entry: &TerminalMachine,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> (
    Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, ReachState)>,
    Vec<ParamPath>,
) {
    let mut visited = Facts::<(MachineId, ReachState), Vec<(usize, Vec<ParamPath>)>>::default();
    let initial_map: Vec<(usize, Vec<ParamPath>)> = (0..entry.structural_parameters.len())
        .map(|i| (i, vec![(i, Vec::new())]))
        .collect();
    let mut worklist: Vec<(MachineId, ReachState, Vec<(usize, Vec<ParamPath>)>)> =
        vec![(entry.id, ReachState::EntryMust, initial_map)];
    let mut mutated: Vec<(usize, Vec<terminal_psi::StructuralPathSegment>, ReachState)> =
        Vec::new();
    let mut blocked_wait_fields: Vec<ParamPath> = Vec::new();
    while let Some((machine_id, caller_state, param_map)) = worklist.pop() {
        if param_map.is_empty() {
            continue;
        }
        let seen = visited.get_or_insert_with((machine_id, caller_state), Vec::new);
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
        let (reachable, block_states) = block_reach_states(module, machine, boundary, caller_state);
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
                              call_state: ReachState| {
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
                    // A non-`Terminates` callee outside any call-graph cycle
                    // keeps its `EntryMust` entry prefix while its internal
                    // cycles and post-blocking blocks transition to `WaitGated`.
                    // A callee inside a call-graph cycle enters `WaitGated`
                    // directly when reached from `EntryMust`.
                    let callee_state = match call_state {
                        ReachState::EntryMust => {
                            if callee.contract.termination
                                == semantic_vocabulary::Termination::Terminates
                                || !is_in_call_cycle(module, callee_id, boundary)
                            {
                                ReachState::EntryMust
                            } else {
                                ReachState::WaitGated
                            }
                        }
                        other => other,
                    };
                    worklist.push((callee_id, callee_state, callee_params));
                }
            }
        };
        for block in &machine.blocks {
            if reachable.get(&block.id).is_none() {
                continue;
            }
            let mut op_state = block_states
                .get(&block.id)
                .copied()
                .unwrap_or(ReachState::Conditional);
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
                                existing.2 = existing.2.max(op_state);
                            } else {
                                mutated.push((*p, full_path, op_state));
                            }
                        }
                    }
                    if op_state == ReachState::WaitGated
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
                    queue_call(call.callee, call.structural_arguments, op_state);
                }
                if matches!(op.kind, OperationKind::TrappingInteger { .. }) {
                    if op_state == ReachState::EntryMust {
                        op_state = ReachState::Conditional;
                    }
                } else if op_state == ReachState::EntryMust && op_may_block(module, op, boundary) {
                    op_state = ReachState::WaitGated;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                queue_call(call.callee, call.structural_arguments, op_state);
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

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{
        ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarType,
        StructuralPlaceKind, StructuralTypeId, Termination, ValueId,
    };
    use terminal_psi::{
        Block, MachineContract, Operation, OperationResult, RegisterTargetApplicability,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
        StructuralPlaceDeclaration, TerminalIdentityIndex, TerminalMachineResult, ValueDeclaration,
    };

    fn non_terminating_wrapper_module(cyclic_callee: bool) -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let helper_id = MachineId::new(2).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));

        let shared_param = |place: PlaceId| StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let shared_arg = |place: PlaceId| StructuralArgument {
            place,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };

        // Entry machine: delegates straight to `helper(&shared)`.
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: helper_id,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: vec![shared_arg(p_entry)],
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
        let mut entry_contract = MachineContract::empty(ContractId::new(1).unwrap());
        entry_contract.termination = Termination::NoGuarantee;
        entry_contract.result = TerminalMachineResult::Unit;
        entry_contract.structural_parameters = vec![shared_param(p_entry)];
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract: entry_contract,
        };

        // Helper machine: writes field 1 before entering a spin loop loading field 2.
        // When `cyclic_callee` is true, it also calls itself, forming a call-graph cycle.
        let p_helper = PlaceId::new(2).unwrap();
        let b_start = BlockId::new(2).unwrap();
        let b_spin = BlockId::new(3).unwrap();
        let v_one = ValueId::new(1).unwrap();
        let v_loaded = ValueId::new(2).unwrap();

        let mut start_block = Block::plain(
            b_start,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(2).unwrap(),
                target: b_spin,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_helper,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut spin_block = Block::plain(
            b_spin,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(3).unwrap(),
                target: b_spin,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        spin_block.operations.push(Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_helper,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        if cyclic_callee {
            spin_block.operations.push(Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: helper_id,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: vec![shared_arg(p_helper)],
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            ));
        }

        let mut helper_contract = MachineContract::empty(ContractId::new(2).unwrap());
        helper_contract.termination = Termination::NoGuarantee;
        helper_contract.result = TerminalMachineResult::Unit;
        helper_contract.structural_parameters = vec![shared_param(p_helper)];
        let helper_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: helper_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_helper,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_start,
            blocks: vec![start_block, spin_block],
            contract: helper_contract,
        };

        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![entry_machine, helper_machine];
        module
    }

    #[test]
    fn acyclic_non_terminating_callee_keeps_unblocked_startup_write_while_call_cycle_stays_blocked()
    {
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let no_boundary = |_: BoundaryMachineId| None;

        let acyclic = non_terminating_wrapper_module(false);
        let (mutated, waits) = mutated_atomic_fields(&acyclic, &acyclic.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::EntryMust)]);
        assert_eq!(waits, vec![(0, vec![field(2)])]);

        let cyclic = non_terminating_wrapper_module(true);
        let (mutated, waits) = mutated_atomic_fields(&cyclic, &cyclic.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::WaitGated)]);
        assert_eq!(waits, vec![(0, vec![field(2)])]);
    }

    #[test]
    fn conditional_write_in_async_callback_is_not_unblocked_must_write() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let b_write = BlockId::new(2).unwrap();
        let b_skip = BlockId::new(3).unwrap();
        let v_cond = ValueId::new(1).unwrap();
        let v_one = ValueId::new(2).unwrap();

        let entry_block = Block::plain(
            b_entry,
            vec![ValueDeclaration {
                id: v_cond,
                scalar_type: ScalarType::Boolean,
                qualifications: Default::default(),
            }],
            Terminator::Conditional {
                condition: v_cond,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: b_write,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: b_skip,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        );
        let mut write_block = Block::plain(
            b_write,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(3).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        write_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        write_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let skip_block = Block::plain(
            b_skip,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::Terminates;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block, write_block, skip_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        // Conditional write is reachable (May), never an EntryMust or WaitGated write.
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::Conditional)]);
        assert!(waits.is_empty());
    }

    #[test]
    fn conditional_branch_with_load_or_wait_loop_stays_conditional_with_empty_waits() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let b_loop = BlockId::new(2).unwrap();
        let b_skip = BlockId::new(3).unwrap();
        let v_cond = ValueId::new(1).unwrap();
        let v_one = ValueId::new(2).unwrap();
        let v_loaded = ValueId::new(3).unwrap();

        let entry_block = Block::plain(
            b_entry,
            vec![ValueDeclaration {
                id: v_cond,
                scalar_type: ScalarType::Boolean,
                qualifications: Default::default(),
            }],
            Terminator::Conditional {
                condition: v_cond,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: b_loop,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: b_skip,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            },
        );
        // Even a spin cycle guarded by a pre-wait conditional branch must stay
        // `Conditional` with no recorded wait fields so it cannot back a caller wait.
        let mut loop_block = Block::plain(
            b_loop,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(3).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let skip_block = Block::plain(
            b_skip,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(4).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block, loop_block, skip_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        assert_eq!(mutated, vec![(0, vec![field(1)], ReachState::Conditional)]);
        assert!(waits.is_empty());
    }

    #[test]
    fn unconditionally_entered_wait_loop_records_wait_gated_mutation_and_entry_must_write() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let entry_id = MachineId::new(1).unwrap();
        let p_entry = PlaceId::new(1).unwrap();
        let b_start = BlockId::new(1).unwrap();
        let b_loop = BlockId::new(2).unwrap();
        let v_one = ValueId::new(1).unwrap();
        let v_loaded = ValueId::new(2).unwrap();

        let mut start_block = Block::plain(
            b_start,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        start_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));
        let mut loop_block = Block::plain(
            b_loop,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(2).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        );
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_loaded,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(2)],
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        ));
        loop_block.operations.push(Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_entry,
                path: vec![field(3)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_entry,
            position: 0,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_entry,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_start,
            blocks: vec![start_block, loop_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];
        let no_boundary = |_: BoundaryMachineId| None;
        let (mutated, waits) = mutated_atomic_fields(&module, &module.machines[0], &no_boundary);
        assert_eq!(
            mutated,
            vec![
                (0, vec![field(1)], ReachState::EntryMust),
                (0, vec![field(3)], ReachState::WaitGated),
            ]
        );
        assert_eq!(waits, vec![(0, vec![field(2)])]);
    }
}
