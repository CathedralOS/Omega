// Module-level operation permission validation, governed-scalar discovery, and closed-caller collection.

use super::*;

pub(super) fn has_operation_rules(module: &TerminalModule, id: StructuralDomainId) -> bool {
    !matches!(
        domain(module, id),
        Some(entry)
            if !entry
                .access_policy
                .as_ref()
                .is_some_and(|policy| policy.has_operation_rules())
    )
}

pub(super) fn scalar_has_operation_rules(
    module: &TerminalModule,
    id: semantic_vocabulary::ScalarDomainId,
) -> bool {
    !matches!(
        crate::scalar_qualifications::scalar_domain(module, id),
        Some(entry)
            if !entry
                .access_policy
                .as_ref()
                .is_some_and(|policy| policy.has_operation_rules())
    )
}

pub(super) fn push_scalar_set(
    module: &TerminalModule,
    set: semantic_vocabulary::ScalarQualificationSetId,
    requirements: &mut Vec<PolicyRequirement>,
) {
    if set.is_empty() {
        return;
    }
    let Some(domains) = crate::scalar_qualifications::qualification_domains(module, set) else {
        return;
    };
    for id in domains {
        if scalar_has_operation_rules(module, *id) {
            requirements.push(PolicyRequirement::Scalar(*id));
        }
    }
}

pub(super) fn collect_governed_scalar_requirements(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    requirements: &mut Vec<PolicyRequirement>,
) {
    let mut pending = vec![root];
    let mut visited = Vec::new();
    while let Some(ty_id) = pending.pop() {
        if visited.contains(&ty_id) {
            continue;
        }
        visited.push(ty_id);
        let Some(ty) = types.find(ty_id) else {
            continue;
        };
        match &ty.shape {
            StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => {
                push_scalar_set(
                    module,
                    crate::scalar_qualifications::primitive_qualifications(module, ty.id),
                    requirements,
                );
            }
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => {
                pending.push(*element);
            }
            StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                for (_, field) in ty.shape.fields_with_case() {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    if let terminal_psi::StructuralFieldType::Structural(next) = field.field_type {
                        pending.push(next);
                    } else {
                        push_scalar_set(
                            module,
                            crate::scalar_qualifications::field_qualifications(module, field.id),
                            requirements,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

// Inlining can leave a body with no remaining invocation. A closed product
// has its installed entry points; a source conformance witness has its one
// authenticated forwarding entry. Open declarations keep every caller.
pub(super) fn closed_callers(
    rows: &DescriptorRowSource<'_, '_>,
    has_routed_providers: bool,
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
) -> Option<Vec<MachineId>> {
    let module = rows.module();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        return None;
    };
    match source_witnesses {
        [] if has_routed_providers && !module.interfaces.program_entry_contracts.is_empty() => {}
        [witness] => {
            boundary_accesses::witnessed_requirement(
                module,
                source_witnesses,
                entry,
                witness.owner,
            )?;
        }
        _ => return None,
    }
    if !module.interfaces.provider_exports.is_empty()
        || !module.interfaces.callback_applications.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        || !module.interfaces.boundary_application_candidates.is_empty()
        || !module.execution.task_activation_demands.is_empty()
        || !module.execution.suspension_call_sites.is_empty()
        || !module.execution.suspension_call_plans.is_empty()
        || !module.execution.packages.openings.is_empty()
        || module.interfaces.boundary_machines.iter().any(|header| {
            !header.program_local_root_introductions.is_empty()
                || header.declaration.as_ref().is_some_and(|declaration| {
                    matches!(
                        declaration.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    )
                })
        })
    {
        return None;
    }

    // Include all candidate bodies, every declared target entry, and every
    // function available by address, whether or not the current target uses it.
    let addresses = module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter_map(|op| match op.kind {
            OperationKind::MachineAddress { machine } => Some(machine),
            _ => None,
        });
    let roots = std::iter::once(entry)
        .chain(
            module
                .interfaces
                .program_entry_contracts
                .iter()
                .map(|row| row.entry),
        )
        .chain(
            module
                .interfaces
                .provider_candidates
                .iter()
                .map(|row| row.candidate),
        )
        .chain(
            module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|row| row.machine),
        )
        .chain(addresses);
    let has_dynamic_call = module.machines.iter().any(|machine| {
        machine
            .operations()
            .any(|op| matches!(op.kind, OperationKind::CallMachine { .. }))
    });
    if !has_dynamic_call {
        let analyses = rows.analyses().ok()?;
        let machine_slots = analyses.machine_slots();
        let mut visited = vec![false; module.machines.len()];
        let mut worklist = Vec::new();
        for root in roots {
            let slot = machine_slots.slot(root)?;
            if !visited[slot] {
                visited[slot] = true;
                worklist.push(slot);
            }
        }
        let mut block_visited = Vec::new();
        let mut block_queue = Vec::new();
        while let Some(slot) = worklist.pop() {
            let machine = &module.machines[slot];
            if machine.blocks.is_empty() {
                continue;
            }
            let find_block = |target_block: BlockId| -> Option<usize> {
                let dense = usize::try_from(target_block.get().wrapping_sub(1)).ok();
                if let Some(idx) = dense
                    && machine
                        .blocks
                        .get(idx)
                        .is_some_and(|b| b.id == target_block)
                {
                    return Some(idx);
                }
                machine.blocks.iter().position(|b| b.id == target_block)
            };
            let entry_index = find_block(machine.entry)?;
            block_visited.clear();
            block_visited.resize(machine.blocks.len(), false);
            block_queue.clear();
            block_visited[entry_index] = true;
            block_queue.push(entry_index);
            while let Some(block_idx) = block_queue.pop() {
                let block = &machine.blocks[block_idx];
                for op in &block.operations {
                    if let Some(call) = op.module_invocation() {
                        let callee_slot = machine_slots.slot(call.callee)?;
                        if !visited[callee_slot] {
                            visited[callee_slot] = true;
                            worklist.push(callee_slot);
                        }
                    }
                }
                if let Some(call) = block.terminator.module_invocation() {
                    let callee_slot = machine_slots.slot(call.callee)?;
                    if !visited[callee_slot] {
                        visited[callee_slot] = true;
                        worklist.push(callee_slot);
                    }
                }
                for (_, actions) in block.terminator.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            let callee_slot = machine_slots.slot(cleanup.cleanup_machine)?;
                            if !visited[callee_slot] {
                                visited[callee_slot] = true;
                                worklist.push(callee_slot);
                            }
                        }
                    }
                }
                for (_, target_block) in block.terminator.successor_edges() {
                    if let Some(next_idx) = find_block(target_block)
                        && !block_visited[next_idx]
                    {
                        block_visited[next_idx] = true;
                        block_queue.push(next_idx);
                    }
                }
            }
        }
        let mut reached: Vec<MachineId> = visited
            .iter()
            .enumerate()
            .filter_map(|(slot, &seen)| seen.then_some(module.machines[slot].id))
            .collect();
        if !reached.is_sorted() {
            reached.sort_unstable();
        }
        return Some(reached);
    }
    let values = rows.analyses().ok()?.callable_values().ok()?;
    let summary = crate::callable_values::reachable_callable_invocations(values, roots).ok()?;
    if summary
        .invocations
        .iter()
        .any(|row| row.invocation.boundary.is_none() && !row.targets_are_resolved())
    {
        return None;
    }
    Some(summary.reached_machines)
}

pub(in crate::structural::structural_qualifications) fn validate(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
) -> Judged<()> {
    validate_all(
        permissions,
        rows,
        static_parameters,
        source_witnesses,
        private_helpers,
        &[],
    )
    .map_err(|mut errors| errors.remove(0))
}

pub(in crate::structural::structural_qualifications) fn validate_all(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Result<(), Vec<StructuralQualificationError>> {
    let mut errors = Vec::new();
    if let Err(error) = validate_collecting(
        permissions,
        rows,
        static_parameters,
        source_witnesses,
        private_helpers,
        review_members,
        &mut errors,
    ) {
        errors.push(error);
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

pub(super) fn validate_collecting(
    permissions: PermissionRoots<'_>,
    rows: &DescriptorRowSource<'_, '_>,
    static_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    private_helpers: &[MachineId],
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    errors: &mut Vec<StructuralQualificationError>,
) -> Judged<()> {
    let module = rows.module();
    #[cfg(feature = "publication-profile")]
    let setup = crate::publication_profile::PERMISSION_SETUP.start(module.machines.len());
    let PermissionRoots {
        governed_scalars,
        any_scalar_rules,
        selected,
        ..
    } = permissions;
    let mut roots = selected?;
    if roots.is_empty() {
        return Ok(());
    }
    // An opaque ready owner can be prepared and stepped by disjoint callers.
    // Include their sites even when only the preparation's actual backing
    // carries a subject policy. Each row below authenticates the operation.
    use language_core::sealed_intrinsics::ActivationOperation::{
        Prepare, StepFixed, StepFixedProgress, StepSplit, StepSplitProgress,
    };
    let mut activation_boundaries: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|boundary| {
            matches!(
                boundary.declaration.as_ref()?.execution,
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    Prepare | StepFixed | StepFixedProgress | StepSplit | StepSplitProgress
                )
            )
            .then_some(boundary.id)
        })
        .collect();
    if !activation_boundaries.is_empty() {
        activation_boundaries.sort_unstable();
        activation_boundaries.dedup();
        roots.extend(module.machines.iter().filter_map(|body| {
            body.operations()
                .any(|operation| {
                    matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                        if sorted_index_by_u64_id(&activation_boundaries, boundary.get(), |id| id.get()).is_some())
                })
                .then_some(body.id)
        }));
    }
    if matches!(module.entry, Some(TargetMachineCallable::Boundary(_))) {
        return malformed(
            None,
            "the compiler cannot check access through this public entry yet",
        );
    }
    let (routed_providers, review_members) =
        boundary_accesses::routed_provider_bodies(module, review_members);
    let live = closed_callers(rows, !routed_providers.is_empty(), source_witnesses);
    if !routed_providers.is_empty() || !review_members.is_empty() {
        let mut bodies: Vec<_> = routed_providers
            .iter()
            .chain(&review_members)
            .map(|(_, body)| *body)
            .collect();
        bodies.sort_unstable();
        bodies.dedup();
        roots.extend(bodies.iter().copied());
        // Include public dispatches and direct callers even when the caller's
        // own places have no qualification. Only the former carry authority.
        for machine in &module.machines {
            let routed = machine.operations().any(|operation| {
                matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                    if boundary_accesses::routed_bodies(&routed_providers, *boundary).is_some())
            });
            let calls_body = || {
                machine.module_invocations().any(|call| {
                    sorted_index_by_u64_id(&bodies, call.inputs.callee.get(), |id| id.get())
                        .is_some()
                })
            };
            if routed || calls_body() {
                roots.push(machine.id);
            }
        }
    }
    if let Some(live) = &live {
        roots.retain(|id| sorted_index_by_u64_id(live, id.get(), |row| row.get()).is_some());
    }
    let analyses = rows
        .analyses()
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: error
                .detail()
                .unwrap_or("memory access storage history cannot be reconstructed"),
        })?;
    #[cfg(feature = "publication-profile")]
    let closure = crate::publication_profile::CLOSURE.start(roots.len());
    let graph = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, roots.iter().copied())
        .map_err(|error| StructuralQualificationError {
            violation: None,
            machine: Some(error.machine()),
            detail: error
                .detail()
                .unwrap_or("memory access storage history cannot be reconstructed"),
        })?;
    #[cfg(feature = "publication-profile")]
    drop(closure);
    let mut by_id = graph.iter().collect::<Vec<_>>();
    if !by_id.is_sorted_by_key(|row| row.id) {
        by_id.sort_unstable_by_key(|row| row.id);
    }
    let mut declarations = module
        .machines
        .iter()
        .filter(|body| sorted_index_by_u64_id(&by_id, body.id.get(), |row| row.id.get()).is_some())
        .map(|body| {
            let mut blocks = body.blocks.iter().collect::<Vec<_>>();
            if !blocks.is_sorted_by_key(|block| block.id) {
                blocks.sort_unstable_by_key(|block| block.id);
            }
            if blocks.windows(2).any(|rows| rows[0].id == rows[1].id) {
                return Err(failure(
                    body.id,
                    "memory access function repeats a block identity",
                ));
            }
            Ok((body, blocks))
        })
        .collect::<Judged<Vec<_>>>()?;
    if !declarations.is_sorted_by_key(|(body, _)| body.id) {
        declarations.sort_unstable_by_key(|(body, _)| body.id);
    }
    if let Some(rows) = declarations
        .windows(2)
        .find(|rows| rows[0].0.id == rows[1].0.id)
    {
        return Err(failure(
            rows[0].0.id,
            "memory access repeats a function identity",
        ));
    }
    let mut private_helpers = private_helpers.to_vec();
    if !private_helpers.is_empty() {
        let mut separately_callable: Vec<_> = module
            .execution
            .callables
            .descriptors
            .iter()
            .map(|descriptor| descriptor.machine)
            .collect();
        for machine in &module.machines {
            separately_callable.extend(machine.operations().filter_map(|operation| {
                match &operation.kind {
                    OperationKind::MachineAddress { machine } => Some(*machine),
                    _ => None,
                }
            }));
        }
        separately_callable.sort_unstable();
        separately_callable.dedup();
        private_helpers.retain(|id| {
            sorted_index_by_u64_id(&separately_callable, id.get(), |row| row.get()).is_none()
        });
        private_helpers.sort_unstable();
        private_helpers.dedup();
    }
    let mut ctx = PermissionsContext {
        shared_callers: (0..256).map(|_| std::cell::RefCell::default()).collect(),
        unrestricted: UnrestrictedBranches::new(module.machines.len()),
        module,
        checked_boundaries: std::cell::OnceCell::new(),
        any_scalar_rules,
        governed_scalars,
        routed_providers,
        review_members,
        private_helpers,
        graph: graph.view(),
        by_id: by_id.clone(),
        declarations,
        incoming: Vec::new(),
    };
    let applications = std::cell::OnceCell::new();
    for caller in &by_id {
        for (position, call) in caller.known_invocations() {
            let original = ctx.original_call(caller.id, *position, call.owner);
            // A public result is described by its requirement, but a selected
            // call still executes one concrete body on these actual arguments.
            let selected = original
                .as_ref()
                .ok()
                .filter(|call| call.required_contract.is_some());
            if let Some(callee) = call.callee().or_else(|| selected.map(|call| call.callee)) {
                let invocation = original.and_then(|invocation| {
                    if invocation.callee != callee {
                        return Err(failure(
                            caller.id,
                            "memory access call has a different source target",
                        ));
                    }
                    let Some(id) = invocation.required_contract else {
                        let witness = boundary_accesses::witnessed_requirement(
                            module,
                            source_witnesses,
                            caller.id,
                            callee,
                        );
                        return Ok(witness);
                    };
                    let public = module
                        .invocation_machine_contract(callee, Some(id))
                        .ok_or_else(|| {
                            failure(
                                caller.id,
                                "selected access has no public contract for this realization",
                            )
                        })?;
                    let dispatch = public.selected_application.as_ref().ok_or_else(|| {
                        failure(caller.id, "the selected access has no public application")
                    })?;
                    crate::calls::closed_conformances::dispatch_application(
                        applications.get_or_init(|| {
                            crate::calls::closed_conformances::dispatch_applications(module)
                        }),
                        caller.id,
                        dispatch,
                        callee,
                    )
                    .map_err(|detail| failure(caller.id, detail))?;
                    Ok(Some(PublicRequirement::Checked(public.id)))
                });
                ctx.incoming.push((
                    callee,
                    caller.id,
                    *position,
                    call.owner,
                    IncomingAccess::Direct(invocation, call.actual_inputs()),
                ));
            } else if let Some(op) = ctx
                .block(caller.id, position.0)?
                .operations
                .get(position.1 as usize)
                && call.owner == terminal_psi::InvocationOwner::Operation(op.id)
                && let OperationKind::BoundaryCall { boundary, .. } = &op.kind
                && let Some(bodies) =
                    boundary_accesses::routed_bodies(&ctx.routed_providers, *boundary)
            {
                for &(_, callee) in bodies {
                    ctx.incoming.push((
                        callee,
                        caller.id,
                        *position,
                        call.owner,
                        IncomingAccess::Direct(
                            Ok(Some(PublicRequirement::Boundary(*boundary))),
                            call.actual_inputs(),
                        ),
                    ));
                }
            } else if let Some(ActivationAccess::Prepare(worker)) =
                caller.activation_access(*position, call.owner)
            {
                // prepare(A, backing) captures only A for the selected worker.
                // Scalar A has no structural actual; the final view is always
                // stack storage, never an argument passed to worker code.
                let mut inputs = call.actual_inputs();
                inputs.arguments = inputs
                    .arguments
                    .split_last()
                    .ok_or_else(|| failure(caller.id, "preparation has no retained stack"))?
                    .1;
                inputs.argument_contents = inputs
                    .argument_contents
                    .split_last()
                    .ok_or_else(|| {
                        failure(caller.id, "preparation has no retained stack contents")
                    })?
                    .1;
                ctx.incoming.push((
                    worker,
                    caller.id,
                    *position,
                    call.owner,
                    IncomingAccess::Prepared(inputs),
                ));
            }
        }
    }
    if let Some(live) = &live {
        ctx.incoming.retain(|(callee, caller, ..)| {
            sorted_index_by_u64_id(live, callee.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(live, caller.get(), |row| row.get()).is_some()
        });
    } else if !ctx.private_helpers.is_empty() {
        // A private helper folded into an enclosing SCC can leave an uncalled
        // body whose stale calls would otherwise look like unauthorized callers
        // of the SCC entry (both in package mode and in entry/witness closures
        // when `closed_callers` returns `None`). Keep only private helpers
        // reachable from an entry, provider, callback, or separately callable root.
        let mut edges: Vec<(MachineId, MachineId)> = ctx
            .incoming
            .iter()
            .map(|&(callee, caller, ..)| (caller, callee))
            .chain(module.machines.iter().flat_map(|machine| {
                machine
                    .module_invocations()
                    .map(move |call| (machine.id, call.inputs.callee))
            }))
            .collect();
        edges.sort_unstable();
        edges.dedup();
        let mut machine_ids: Vec<MachineId> = module
            .machines
            .iter()
            .map(|machine| machine.id)
            .chain(edges.iter().flat_map(|&(caller, callee)| [caller, callee]))
            .collect();
        machine_ids.sort_unstable();
        machine_ids.dedup();
        let mut reachable_machines = vec![false; machine_ids.len()];
        let mut worklist: Vec<MachineId> = Vec::new();
        for machine in &module.machines {
            if sorted_index_by_u64_id(&ctx.private_helpers, machine.id.get(), |row| row.get())
                .is_none()
                && let Some(machine_index) =
                    sorted_index_by_u64_id(&machine_ids, machine.id.get(), |row| row.get())
                && !reachable_machines[machine_index]
            {
                reachable_machines[machine_index] = true;
                worklist.push(machine.id);
            }
        }
        while let Some(caller) = worklist.pop() {
            let range = equal_range_bounds_by_key(&edges, &caller, |&(from, _)| from);
            for &(_, callee) in &edges[range] {
                if let Some(callee_index) =
                    sorted_index_by_u64_id(&machine_ids, callee.get(), |row| row.get())
                    && !reachable_machines[callee_index]
                {
                    reachable_machines[callee_index] = true;
                    worklist.push(callee);
                }
            }
        }
        ctx.incoming.retain(|(_, caller, ..)| {
            sorted_index_by_u64_id(&ctx.private_helpers, caller.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(&machine_ids, caller.get(), |row| row.get())
                    .is_some_and(|machine_index| reachable_machines[machine_index])
        });
        roots.retain(|id| {
            sorted_index_by_u64_id(&ctx.private_helpers, id.get(), |row| row.get()).is_none()
                || sorted_index_by_u64_id(&machine_ids, id.get(), |row| row.get())
                    .is_some_and(|machine_index| reachable_machines[machine_index])
        });
    }
    if !ctx
        .incoming
        .is_sorted_by_key(|row| (row.0, row.1, row.2, row.3))
    {
        ctx.incoming.sort_by_key(|row| (row.0, row.1, row.2, row.3));
    }
    // A dependency used only to recover the worker's eventual result is not
    // an executing helper. Charge the worker's own accesses only when stepped.
    let mut policies = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| domain.access_policy.as_ref())
        .chain(
            module
                .types
                .scalar_qualifications
                .domains
                .iter()
                .filter_map(|domain| domain.access_policy.as_ref()),
        );
    let check_reads = policies.clone().any(|policy| !policy.readers.is_empty());
    let only_memory_rules =
        policies.all(|policy| policy.observations.is_empty() && policy.reach.services().len() == 0);

    let passes_storage_or_handle =
        |callee: MachineId, call: &crate::descriptor_results::DescriptorInvocation| -> bool {
            !call.arguments.is_empty()
                || !matches!(
                    module.machine(callee),
                    Some(target)
                        if target
                            .parameters
                            .iter()
                            .all(|param| boundary_accesses::non_address_scalar(param.scalar_type))
                )
        };
    let mut checked_declarations = vec![false; ctx.declarations.len()];
    let mut checked_missing: Vec<MachineId> = Vec::new();
    let mut work = Vec::new();
    while let Some(identity) = roots.pop() {
        match ctx.declaration(identity) {
            Ok(declaration_index) => {
                if checked_declarations[declaration_index] {
                    continue;
                }
                checked_declarations[declaration_index] = true;
                if ctx.declarations[declaration_index].0.blocks.is_empty() {
                    continue;
                }
            }
            Err(error) => {
                if !insert_sorted_unique(&mut checked_missing, identity) {
                    continue;
                }
                work.push(Err(error));
                continue;
            }
        }
        work.push(Ok(identity));
        let Ok(machine) = ctx.descriptor(identity) else {
            continue;
        };
        for (position, call) in machine.known_invocations() {
            if let Some(ActivationAccess::Step(worker)) =
                machine.activation_access(*position, call.owner)
            {
                roots.push(worker);
            } else if let Some(callee) = call.callee() {
                if passes_storage_or_handle(callee, call) {
                    roots.push(callee);
                }
            } else if let Ok(source) = ctx.original_call(identity, *position, call.owner)
                && source.required_contract.is_some()
                && passes_storage_or_handle(source.callee, call)
            {
                roots.push(source.callee);
            }
        }
    }
    ctx.unrestricted.parameters = BareParameters::new(&ctx);
    let ctx = &ctx;
    #[cfg(feature = "publication-profile")]
    drop(setup);
    let new_analysis = || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
    let states = crate::descriptors::dataflow::engine::PermissionStates::new(&new_analysis());
    let new_permissions = || Permissions::new(ctx, new_analysis().with_permission_states(&states));
    {
        let mut permissions = new_permissions();
        for entry in work {
            let identity = match entry {
                Ok(identity) => identity,
                Err(error) => {
                    errors.push(error);
                    continue;
                }
            };
            if let Err(error) = permissions.check_machine(
                identity,
                check_reads,
                only_memory_rules,
                static_parameters,
            ) {
                errors.push(error);
            }
            permissions.subject_callers.clear();
            permissions.analysis.release_storage_snapshots();
        }
    }
    Ok(())
}

pub(super) fn atomic_permissions_permit(
    permissions: access_vocabulary::AtomicPermissions,
    operation: access_vocabulary::AtomicAccessOperation,
) -> bool {
    use access_vocabulary::AtomicAccessOperation;
    match operation {
        AtomicAccessOperation::Load(_) => permissions.load,
        AtomicAccessOperation::Store(_) => permissions.store,
        AtomicAccessOperation::FetchAdd(_) => permissions.fetch_add,
        AtomicAccessOperation::FetchSub(_) => permissions.fetch_sub,
        AtomicAccessOperation::FetchXor(_) => permissions.fetch_xor,
        AtomicAccessOperation::FetchOr(_) => permissions.fetch_or,
        AtomicAccessOperation::FetchAnd(_) => permissions.fetch_and,
        AtomicAccessOperation::Swap(_) => permissions.swap,
        AtomicAccessOperation::CompareExchange { .. } => permissions.compare_exchange,
        AtomicAccessOperation::CompareExchangeOnce { .. } => permissions.compare_exchange_once,
        AtomicAccessOperation::TryExchangeOnce { .. } => permissions.try_exchange_once,
    }
}
