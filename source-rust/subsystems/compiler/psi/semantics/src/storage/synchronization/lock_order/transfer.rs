use super::*;

pub(super) fn match_record_field(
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

pub(super) fn resolve_resource(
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

pub(super) fn resolve_reference_or_resource(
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

pub(super) fn capture_argument_binding(
    places: &Facts<PlaceId, LockBinding>,
    arg: &StructuralArgument,
) -> Option<LockBinding> {
    if arg.path.is_empty() {
        return places.get(&arg.place).cloned();
    }
    resolve_reference_or_resource(places, arg.place, &arg.path).map(LockBinding::Resource)
}

pub(super) fn substitute_in_bindings(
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

pub(super) fn substitute_binding(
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
pub(super) fn apply_callee_summary(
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

pub(super) fn bind_returned_guard(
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

pub(super) fn apply_atomic_store(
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

pub(super) fn insert_held(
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

pub(super) fn union_held(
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

pub(super) fn intersect_stores(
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
pub(super) fn propagate_edge(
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
pub(super) fn resolve_callback_targets(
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
pub(super) fn declared_callee_may_crash(
    module: &TerminalModule,
    callee: TargetMachineCallable,
) -> bool {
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
pub(super) fn must_execute_without_crash(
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
pub(super) fn rpo_reachable_blocks(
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
