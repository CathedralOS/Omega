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

/// Returns the `(callback_machine, argument_indices)` pairs spawned by calling
/// `boundary_slot` at `(caller_machine, caller_operation)` when the boundary has
/// an asynchronous native callback binder (`!invokes_synchronously`) whose entry
/// body atomically writes or RMWs the shared argument(s).
pub(super) fn async_mutating_callback_args(
    module: &TerminalModule,
    caller_machine: MachineId,
    caller_operation: OperationId,
    boundary_slot: BoundaryMachineId,
    structural_arguments: &[StructuralArgument],
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Vec<(MachineId, Vec<usize>)> {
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
        let mutated_params = mutated_atomic_parameter_indices(module, cb_machine, boundary);
        if mutated_params.is_empty() {
            continue;
        }
        let unwrap_reference = |ty| match module.structural_type(ty).map(|row| &row.shape) {
            Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) => *referent,
            _ => ty,
        };
        let mut arg_indices = Vec::new();
        for param_idx in mutated_params {
            let Some(formal) = cb_machine.structural_parameters.get(param_idx) else {
                continue;
            };
            let formal_ty = unwrap_reference(formal.structural_type);
            for (arg_idx, actual) in structural_arguments.iter().enumerate() {
                if actual.access == StructuralAccess::Owned {
                    continue;
                }
                if let Some(actual_ty) = structural_argument_type(module, caller, actual)
                    && unwrap_reference(actual_ty) == formal_ty
                    && !arg_indices.contains(&arg_idx)
                {
                    arg_indices.push(arg_idx);
                }
            }
        }
        if !arg_indices.is_empty() {
            result.push((cb_id, arg_indices));
        }
    }
    result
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

/// Returns entry structural parameter indices of `entry` on which `entry` (or a
/// reachable `Local` callee) performs at least one non-load atomic write/RMW.
fn mutated_atomic_parameter_indices(
    module: &TerminalModule,
    entry: &TerminalMachine,
    boundary: &impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Vec<usize> {
    let mut visited = Facts::<MachineId, Vec<(usize, Vec<usize>)>>::default();
    let initial_map: Vec<(usize, Vec<usize>)> = (0..entry.structural_parameters.len())
        .map(|i| (i, vec![i]))
        .collect();
    let mut worklist: Vec<(MachineId, Vec<(usize, Vec<usize>)>)> = vec![(entry.id, initial_map)];
    let mut mutated = Vec::new();
    while let Some((machine_id, param_map)) = worklist.pop() {
        if param_map.is_empty() {
            continue;
        }
        let seen = visited.get_or_insert_with(machine_id, Vec::new);
        let mut new_origins = false;
        for (callee_p, roots) in &param_map {
            if let Some((_, existing)) = seen.iter_mut().find(|(p, _)| p == callee_p) {
                for &r in roots {
                    if !existing.contains(&r) {
                        existing.push(r);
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
        let mut place_origin: Facts<PlaceId, Vec<usize>> = Facts::default();
        for (callee_p, roots) in &active_map {
            if let Some(formal) = machine.structural_parameters.get(*callee_p) {
                place_origin.insert(formal.place, roots.clone());
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for block in &machine.blocks {
                for op in &block.operations {
                    if let Some(res) = op.result.as_structural() {
                        let mut uses = Vec::new();
                        op.kind.clone().map_structural_uses(&mut |p| {
                            if let Some(origins) = place_origin.get(&p) {
                                uses.extend_from_slice(origins);
                            }
                            p
                        });
                        if !uses.is_empty() {
                            record_origins(&mut place_origin, res.place, &uses, &mut changed);
                        }
                    }
                    if let OperationKind::StoreStructuralField {
                        destination, value, ..
                    } = &op.kind
                        && let Some(origins) = place_origin.get(&value.place).cloned()
                    {
                        record_origins(&mut place_origin, *destination, &origins, &mut changed);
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
        let mut queue_call = |callee: TargetMachineCallable, args: &[StructuralArgument]| {
            if let Some(SelectedCall::Local(callee_id)) = SelectedCall::resolve(callee, boundary)
                && let Some(callee) = module.machine(callee_id)
            {
                let mut callee_params = Vec::new();
                for (idx, actual) in args.iter().enumerate() {
                    if actual.access != StructuralAccess::Owned
                        && let Some(origins) = place_origin.get(&actual.place)
                        && idx < callee.structural_parameters.len()
                    {
                        callee_params.push((idx, origins.clone()));
                    }
                }
                if !callee_params.is_empty() {
                    worklist.push((callee_id, callee_params));
                }
            }
        };
        for block in &machine.blocks {
            for op in &block.operations {
                if let OperationKind::AtomicAccess { place, event, .. } = &op.kind
                    && !matches!(event, AtomicAccessEvent::Load { .. })
                    && let Some(origins) = place_origin.get(place)
                {
                    for &p in origins {
                        if !mutated.contains(&p) {
                            mutated.push(p);
                        }
                    }
                }
                if let Some(call) = op.declared_invocation() {
                    queue_call(call.callee, call.structural_arguments);
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                queue_call(call.callee, call.structural_arguments);
            }
        }
    }
    mutated
}

fn record_origins(
    place_origin: &mut Facts<PlaceId, Vec<usize>>,
    place: PlaceId,
    incoming: &[usize],
    changed: &mut bool,
) {
    let entry = place_origin.get_or_insert_with(place, Vec::new);
    for &p in incoming {
        if !entry.contains(&p) {
            entry.push(p);
            *changed = true;
        }
    }
}

fn propagate_edge_origins(
    machine: &TerminalMachine,
    place_origin: &mut Facts<PlaceId, Vec<usize>>,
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
            record_origins(place_origin, formal.place, &origins, changed);
        }
    }
}
