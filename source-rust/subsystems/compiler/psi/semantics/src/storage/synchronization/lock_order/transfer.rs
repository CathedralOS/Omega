use super::*;

pub(super) fn match_record_field(
    fields: &[(Vec<StructuralPathSegment>, LockTargets)],
    path: &[StructuralPathSegment],
) -> Option<LockTargets> {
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
) -> Option<LockTargets> {
    places.get(&place)?.targets_at(path)
}

impl LockBinding {
    pub(super) fn targets_at(&self, path: &[StructuralPathSegment]) -> Option<LockTargets> {
        match self {
            Self::Resource(base) => base.extended(path),
            Self::Reference(target) => target.extended(
                path.strip_prefix(&[StructuralPathSegment::Referent])
                    .unwrap_or(path),
            ),
            Self::Record { fields, .. } => match_record_field(fields, path),
        }
    }

    pub(super) fn project(&self, path: &[StructuralPathSegment]) -> Option<Self> {
        if path.is_empty() {
            return Some(self.clone());
        }
        match self {
            Self::Resource(base) => base.extended(path).map(Self::Resource),
            Self::Reference(target) => target
                .extended(
                    path.strip_prefix(&[StructuralPathSegment::Referent])
                        .unwrap_or(path),
                )
                .map(Self::Reference),
            Self::Record { fields, .. } => {
                if let Some(target) = match_record_field(fields, path) {
                    return Some(Self::Reference(target));
                }
                let nested: Vec<_> = fields
                    .iter()
                    .filter_map(|(prefix, target)| {
                        let rest = prefix.strip_prefix(path)?;
                        Some((rest.to_vec(), target.clone()))
                    })
                    .collect();
                (!nested.is_empty()).then_some(Self::Record {
                    fields: nested,
                    guard: None,
                })
            }
        }
    }
}

pub(super) fn capture_argument_binding(
    places: &Facts<PlaceId, LockBinding>,
    arg: &StructuralArgument,
) -> Option<LockBinding> {
    places.get(&arg.place)?.project(&arg.path)
}

pub(super) fn substitute_in_bindings(
    subject: &LockSubject,
    actuals: &[Option<LockBinding>],
) -> Option<LockTargets> {
    actuals
        .get(subject.parameter)?
        .as_ref()?
        .targets_at(&subject.path)
}

/// Keep the possible backing regions flat when one provider receives another
/// provider's result, or when a worker passes through a helper.
fn input_regions(
    targets: impl IntoIterator<Item = Option<LockTargets>>,
) -> Option<std::sync::Arc<[LockResource]>> {
    let mut regions = Vec::new();
    for target in targets {
        for resource in target?.resources() {
            regions.extend_from_slice(resource.input_regions());
        }
    }
    if regions.len() > 1 && !regions.windows(2).all(|pair| pair[0] < pair[1]) {
        if !regions.is_sorted() {
            regions.sort_unstable();
        }
        regions.dedup();
    }
    (!regions.is_empty()).then(|| regions.into())
}

pub(super) fn bind_pending_result(
    machine: MachineId,
    op: &Operation,
    actuals: &[StructuralArgument],
    groups: &[terminal_psi::DeclaredResultLifetime],
    places: &mut Facts<PlaceId, LockBinding>,
) {
    let Some(result) = op.result.structural() else {
        return;
    };
    let mut fields = Vec::new();
    for group in groups {
        let regions = input_regions(group.inputs.iter().map(|dependency| {
            let (index, path) = match dependency {
                terminal_psi::BoundaryLifetimeDependency::Referent { argument_index, .. } => {
                    (*argument_index, &[][..])
                }
                terminal_psi::BoundaryLifetimeDependency::Stored {
                    argument_index,
                    path,
                    ..
                } => (*argument_index, path.as_slice()),
            };
            let binding = capture_argument_binding(places, actuals.get(index as usize)?)?;
            binding.targets_at(path)
        }));
        let Some(regions) = regions else { continue };
        for field in &group.results {
            let resource = LockResource::ProviderResult {
                machine,
                operation: op.id,
                path: field.clone(),
                input_regions: regions.clone(),
            };
            fields.push((field.clone(), LockTargets::One(resource)));
        }
    }
    places.insert(
        result.place,
        LockBinding::Record {
            fields,
            guard: None,
        },
    );
}

pub(super) fn substitute_binding(
    binding: &LockBinding,
    caller_actuals: &[Option<LockBinding>],
) -> Option<LockBinding> {
    if let LockBinding::Resource(LockTargets::One(LockResource::Formal(subject))) = binding {
        return caller_actuals
            .get(subject.parameter)?
            .as_ref()?
            .project(&subject.path);
    }
    let concrete = |target: &LockResource| match target {
        LockResource::Formal(subject) => substitute_in_bindings(subject, caller_actuals),
        LockResource::Local { .. } | LockResource::ProviderResult { .. } => None,
    };
    let resolve = |target: &LockResource| {
        if let LockResource::ProviderResult {
            machine,
            operation,
            path,
            input_regions: regions,
        } = target
        {
            Some(LockTargets::One(LockResource::ProviderResult {
                machine: *machine,
                operation: *operation,
                path: path.clone(),
                input_regions: input_regions(regions.iter().map(concrete))?,
            }))
        } else {
            concrete(target)
        }
    };
    Some(match binding {
        LockBinding::Resource(targets) => LockBinding::Resource(targets.remap(resolve)?),
        LockBinding::Reference(targets) => LockBinding::Reference(targets.remap(resolve)?),
        LockBinding::Record { fields, guard } => LockBinding::Record {
            fields: fields
                .iter()
                .filter_map(|(path, targets)| Some((path.clone(), targets.remap(resolve)?)))
                .collect(),
            guard: guard.as_ref().map(|guard| GuardBinding {
                cleanup: guard.cleanup,
                cleanup_stores: guard
                    .cleanup_stores
                    .iter()
                    .filter_map(|(targets, scalar)| Some((targets.remap(resolve)?, *scalar)))
                    .collect(),
            }),
        },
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
) -> Result<(), PrivateWaitFailure> {
    let unresolved = PrivateWaitFailure {
        machine: caller_machine,
        operation: call_op,
        cause: ProgressFailure::Unproved,
    };
    let interrupt_wait_only = callee.unresolved_binding.is_some()
        && callee.interrupt_wait_subjects.is_some()
        && callee.nonformal_wait.is_none();
    if (callee.unresolved_binding.is_some() && !interrupt_wait_only)
        || callee.nonformal_wait.is_some()
    {
        return Err(unresolved);
    }
    let held_before_call: Vec<LockResource> = if callee.protocol_events.is_empty() {
        Vec::new()
    } else {
        held.iter().map(|(r, _)| r.clone()).collect()
    };
    let bindings: Vec<_> = actuals
        .iter()
        .map(|arg| capture_argument_binding(places, arg))
        .collect();
    let resolve = |subject: &LockSubject| substitute_in_bindings(subject, &bindings);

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
        let target = resolve(subject).ok_or(unresolved)?;
        for lock in target.resources() {
            insert_unmasked(all_unmasked, lock.clone(), *m, *o);
        }
    }

    // Every lock currently held in the caller must strictly precede every lock the callee acquires.
    for acq in &callee.acquires {
        let targets = resolve(acq).ok_or(unresolved)?;
        for after in targets.resources() {
            if !all_acquires.contains(after) {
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
    }

    // Substitute callee's internal strict ordering constraints into the caller's coordinates.
    bind_constraints(all_constraints, &callee.constraints, resolve).map_err(|_| unresolved)?;

    // A possible write invalidates the caller's earlier value on that target.
    // The callee's definite return stores below can establish a new value.
    let first_event = events.len();
    for event in &callee.protocol_events {
        event
            .bind_targets(resolve, &held_before_call, events)
            .ok_or(unresolved)?;
    }
    for event in &events[first_event..] {
        match event {
            ProtocolEvent::WriteSignal { subject, value, .. } => {
                def_stores.retain(|(lock, prior)| lock != subject || prior == value);
            }
            ProtocolEvent::AcquireLock { subject, .. }
            | ProtocolEvent::MayResetSignal { subject } => {
                def_stores.retain(|(lock, _)| lock != subject);
            }
            ProtocolEvent::WaitSignal { .. } => {}
        }
    }

    // A definite store can release only the actual lock named by this formal.
    for (subject, scalar) in &callee.definite_stores {
        let target = resolve(subject).ok_or(unresolved)?;
        apply_store_to_targets(&target, *scalar, held, def_stores);
    }

    // Update caller's interrupt mask state from the callee's effect.
    if callee.masks_on_return && !callee.enables_interrupts {
        *mask = MaskState::Masked;
    } else if callee.enables_interrupts {
        *mask = MaskState::MayUnmasked;
    }

    // Add locks that remain held when the callee returns normally.
    for (subject, condition) in &callee.holds_on_return {
        let targets = resolve(subject).ok_or(unresolved)?;
        for target in targets.resources() {
            if *mask == MaskState::MayUnmasked {
                insert_unmasked(all_unmasked, target.clone(), caller_machine, call_op);
            }
            insert_held(held, target.clone(), *condition);
            def_stores.retain(|(r, _)| r != target);
        }
    }

    if interrupt_wait_only {
        return Err(unresolved);
    }

    Ok(())
}

pub(super) fn structural_type_is_purely_owned(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
) -> bool {
    use arena::IdSet;
    use terminal_psi::{ByteSequenceCarrier, StructuralFieldType, StructuralTypeShape};
    let mut pending = vec![root];
    let mut visited: IdSet<semantic_vocabulary::StructuralTypeId> = IdSet::new();
    while let Some(current) = pending.pop() {
        let Some(decl) = module.structural_type(current) else {
            return false;
        };
        if !visited.insert(current) {
            continue;
        }
        if decl.has_erased_lifetimes {
            return false;
        }
        let mut queue_fields = |fields: &[terminal_psi::StructuralFieldDeclaration]| -> bool {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                match &field.field_type {
                    StructuralFieldType::Structural(nested) => pending.push(*nested),
                    StructuralFieldType::ByteSequence(
                        ByteSequenceCarrier::BorrowedView { .. }
                        | ByteSequenceCarrier::BoundedView { .. },
                    )
                    | StructuralFieldType::PredicateByteSequence {
                        carrier:
                            ByteSequenceCarrier::BorrowedView { .. }
                            | ByteSequenceCarrier::BoundedView { .. },
                        ..
                    } => return false,
                    _ => {}
                }
            }
            true
        };
        match &decl.shape {
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {}
            StructuralTypeShape::FixedArray { element, .. } => pending.push(*element),
            StructuralTypeShape::Record { fields, .. } => {
                if !queue_fields(fields) {
                    return false;
                }
            }
            StructuralTypeShape::Sum { cases } => {
                if !cases.iter().all(|case| queue_fields(&case.fields)) {
                    return false;
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                if !queue_fields(fields) || !cases.iter().all(|case| queue_fields(&case.fields)) {
                    return false;
                }
            }
            StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
            )
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter => return false,
        }
    }
    true
}

pub(super) fn bind_returned_value(
    module: &TerminalModule,
    callee: &LockOrderSummary,
    op: &Operation,
    alloc_id: usize,
    actuals: &[StructuralArgument],
    places: &mut Facts<PlaceId, LockBinding>,
) {
    let Some(result) = op.result.structural() else {
        return;
    };
    if callee.returned_references.is_empty() && callee.returned_guard.is_none() {
        if structural_type_is_purely_owned(module, result.structural_type) {
            places.insert(
                result.place,
                LockBinding::Resource(LockTargets::One(LockResource::local(alloc_id, Vec::new()))),
            );
        }
        return;
    }
    let bindings: Vec<_> = actuals
        .iter()
        .map(|arg| capture_argument_binding(places, arg))
        .collect();
    let fields = callee
        .returned_references
        .iter()
        .filter_map(|reference| {
            let (first, rest) = reference.sources.split_first()?;
            let mut targets = substitute_in_bindings(first, &bindings)?;
            for source in rest {
                targets.include(&substitute_in_bindings(source, &bindings)?);
            }
            Some((reference.field.clone(), targets))
        })
        .collect();
    let guard = callee.returned_guard.as_ref().map(|guard| GuardBinding {
        cleanup: guard.cleanup,
        cleanup_stores: guard
            .cleanup_stores
            .iter()
            .filter_map(|(subject, scalar)| {
                Some((substitute_in_bindings(subject, &bindings)?, *scalar))
            })
            .collect(),
    });
    places.insert(result.place, LockBinding::Record { fields, guard });
}

pub(super) fn apply_store_to_targets(
    targets: &LockTargets,
    scalar: Scalar,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
) {
    if let Some(target) = targets.exact() {
        apply_atomic_store(target, scalar, held, def_stores);
    } else {
        def_stores
            .retain(|(target, prior)| *prior == scalar || !targets.resources().contains(target));
    }
}

fn apply_atomic_store(
    target: &LockResource,
    scalar: Scalar,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
) {
    // Release `target` if the written literal satisfies the lock's non-blocking condition.
    held.retain(|(resource, cond)| {
        // A cycle that depends on this store missing a provider's borrow is
        // an obligation for composition. Once selected, only exact equality
        // can remove a hold, and a disjoint release still witnesses the cycle.
        if resource != target && !resource.alias_needs_provider(target) {
            return true;
        }
        cond.matches(scalar) != Some(false)
    });
    if matches!(target, LockResource::ProviderResult { .. }) {
        def_stores
            .retain(|(resource, prior)| *prior == scalar || !resource.alias_needs_provider(target));
        return;
    }
    if let Some((last_resource, last_scalar)) = def_stores.last_mut() {
        match (*last_resource).cmp(target) {
            std::cmp::Ordering::Less => {
                def_stores.push((target.clone(), scalar));
                return;
            }
            std::cmp::Ordering::Equal => {
                *last_scalar = scalar;
                return;
            }
            std::cmp::Ordering::Greater => {}
        }
    } else {
        def_stores.push((target.clone(), scalar));
        return;
    }
    match target.cmp(&def_stores[0].0) {
        std::cmp::Ordering::Less => {
            def_stores.insert(0, (target.clone(), scalar));
            return;
        }
        std::cmp::Ordering::Equal => {
            def_stores[0].1 = scalar;
            return;
        }
        std::cmp::Ordering::Greater => {}
    }
    let last_index = def_stores.len() - 1;
    if last_index <= 1 {
        def_stores.insert(1, (target.clone(), scalar));
        return;
    }
    match def_stores[1..last_index].binary_search_by(|(r, _)| r.cmp(target)) {
        Ok(existing_index) => def_stores[1 + existing_index].1 = scalar,
        Err(insert_index) => def_stores.insert(1 + insert_index, (target.clone(), scalar)),
    }
}

pub(super) fn insert_held(
    held: &mut Vec<(LockResource, SpinCondition)>,
    resource: LockResource,
    condition: SpinCondition,
) -> bool {
    if let Some((last_resource, _)) = held.last() {
        match (*last_resource).cmp(&resource) {
            std::cmp::Ordering::Less => {
                held.push((resource, condition));
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {}
        }
    } else {
        held.push((resource, condition));
        return true;
    }
    match resource.cmp(&held[0].0) {
        std::cmp::Ordering::Less => {
            held.insert(0, (resource, condition));
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = held.len() - 1;
    if last_index <= 1 {
        held.insert(1, (resource, condition));
        return true;
    }
    match held[1..last_index].binary_search_by(|(r, _)| r.cmp(&resource)) {
        Ok(_) => false,
        Err(insert_index) => {
            held.insert(1 + insert_index, (resource, condition));
            true
        }
    }
}

pub(super) fn union_held(
    dst: &mut Vec<(LockResource, SpinCondition)>,
    src: &[(LockResource, SpinCondition)],
) -> bool {
    if src.is_empty() {
        return false;
    }
    if dst.is_empty() && src.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        dst.extend_from_slice(src);
        return true;
    }
    if src.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        // Two-pointer scan to check whether any entry in `src` is missing from `dst`.
        let mut dst_cursor = 0usize;
        let mut src_cursor = 0usize;
        let mut missing_count = 0usize;
        while src_cursor < src.len() {
            while dst_cursor < dst.len() && dst[dst_cursor].0 < src[src_cursor].0 {
                dst_cursor += 1;
            }
            if dst_cursor < dst.len() && dst[dst_cursor].0 == src[src_cursor].0 {
                dst_cursor += 1;
            } else {
                missing_count += 1;
            }
            src_cursor += 1;
        }
        if missing_count == 0 {
            return false;
        }
        // Fast path: all incoming entries are strictly greater than `dst`'s tail.
        if dst.last().is_none_or(|(last, _)| *last < src[0].0) {
            dst.extend_from_slice(src);
            return true;
        }
        // Single O(N + M) two-pointer merge keeping `dst`'s existing condition on equal keys.
        let mut merged = Vec::with_capacity(dst.len() + missing_count);
        let existing = std::mem::take(dst);
        let mut existing_iter = existing.into_iter().peekable();
        let mut src_index = 0usize;
        while src_index < src.len() {
            match existing_iter.peek() {
                Some((existing_resource, _)) => match existing_resource.cmp(&src[src_index].0) {
                    std::cmp::Ordering::Less => {
                        merged.push(existing_iter.next().expect("peeked existing entry"));
                    }
                    std::cmp::Ordering::Equal => {
                        merged.push(existing_iter.next().expect("peeked existing entry"));
                        src_index += 1;
                    }
                    std::cmp::Ordering::Greater => {
                        let (resource, condition) = &src[src_index];
                        merged.push((resource.clone(), *condition));
                        src_index += 1;
                    }
                },
                None => {
                    for (resource, condition) in &src[src_index..] {
                        merged.push((resource.clone(), *condition));
                    }
                    break;
                }
            }
        }
        merged.extend(existing_iter);
        *dst = merged;
        return true;
    }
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
            if src.is_empty() {
                let changed = !existing.is_empty();
                existing.clear();
                return changed;
            }
            let before = existing.len();
            let mut src_cursor = 0usize;
            existing.retain(|entry| {
                while src_cursor < src.len() && src[src_cursor].0 < entry.0 {
                    src_cursor += 1;
                }
                src.get(src_cursor)
                    .is_some_and(|(r, val)| *r == entry.0 && *val == entry.1)
            });
            existing.len() != before
        }
    }
}

pub(super) struct JoinEdge<'a> {
    pub(super) block: (MachineId, BlockId),
    pub(super) previous: &'a [IncomingEdge],
    pub(super) incoming: IncomingEdge,
    pub(super) loop_header: bool,
    pub(super) back_edge: bool,
}

/// Every predecessor must identify the field. Keep each possible target so later
/// acquisitions cover either branch and definite releases require agreement.
fn join_places(
    existing: &mut Facts<PlaceId, LockBinding>,
    incoming: &Facts<PlaceId, LockBinding>,
    edge: &JoinEdge,
) -> bool {
    let mut changed = false;
    // A loop can extend a carried reference by another field on each trip.
    // Without an iteration summary, forget that field when its targets grow
    // across a back edge. A stable set needs no widening.
    let join_targets = |targets: &mut LockTargets, others: &LockTargets| {
        if edge.back_edge
            && others
                .resources()
                .iter()
                .any(|lock| !targets.resources().contains(lock))
        {
            return None;
        }
        if edge.loop_header {
            let forgot = targets.forget_edges();
            return Some(targets.include(others) || forgot);
        }
        Some(targets.join_edge(others, edge.block, edge.previous, edge.incoming))
    };
    existing.retain(|place, binding| {
        let Some(other) = incoming.get(place) else {
            changed = true;
            return false;
        };
        match (binding, other) {
            (
                LockBinding::Record { fields, guard },
                LockBinding::Record {
                    fields: incoming_fields,
                    guard: incoming_guard,
                },
            ) => {
                let before = fields.len();
                fields.retain_mut(|(path, targets)| {
                    if let Some((_, others)) = incoming_fields.iter().find(|(p, _)| p == path) {
                        if let Some(grew) = join_targets(targets, others) {
                            changed |= grew;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                });
                changed |= fields.len() != before;
                if guard.is_some() && guard != incoming_guard {
                    *guard = None;
                    changed = true;
                }
                true
            }
            (LockBinding::Resource(left), LockBinding::Resource(right))
            | (LockBinding::Reference(left), LockBinding::Reference(right)) => {
                if let Some(grew) = join_targets(left, right) {
                    changed |= grew;
                    true
                } else {
                    changed = true;
                    false
                }
            }
            _ => {
                changed = true;
                false
            }
        }
    });
    changed
}

#[allow(clippy::too_many_arguments)]
pub(super) fn propagate_edge(
    successor: &terminal_psi::Block,
    succ_idx: usize,
    edge: &JoinEdge,
    structural_arguments: &[StructuralArgument],
    caller_places: &Facts<PlaceId, LockBinding>,
    edge_held: &[(LockResource, SpinCondition)],
    edge_stores: &[(LockResource, Scalar)],
    edge_mask: MaskState,
    reachable: &mut [bool],
    block_held: &mut [Vec<(LockResource, SpinCondition)>],
    block_stores: &mut [Option<Vec<(LockResource, Scalar)>>],
    block_mask: &mut [Option<MaskState>],
    block_places: &mut [Facts<PlaceId, LockBinding>],
    worklist: &mut Vec<usize>,
    in_queue: &mut [bool],
) {
    let mut incoming = std::borrow::Cow::Borrowed(caller_places);
    for (position, formal) in successor.structural_parameters.iter().enumerate() {
        let binding = structural_arguments
            .get(position)
            .and_then(|arg| capture_argument_binding(caller_places, arg));
        let places = incoming.to_mut();
        if let Some(binding) = binding {
            places.insert(formal.place, binding);
        } else {
            places.remove(&formal.place);
        }
    }
    let mut changed =
        if reachable[succ_idx] && !edge.loop_header && edge.previous == [edge.incoming] {
            // Revisiting the only incoming edge replaces that edge's earlier result.
            // Treating the two visits as separate arms loses the choice made upstream.
            if block_places[succ_idx].entries().eq(incoming.entries()) {
                false
            } else {
                block_places[succ_idx] = incoming.into_owned();
                true
            }
        } else if reachable[succ_idx] {
            join_places(&mut block_places[succ_idx], &incoming, edge)
        } else {
            reachable[succ_idx] = true;
            block_places[succ_idx] = incoming.into_owned();
            true
        };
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
    let id = match callee {
        TargetMachineCallable::Machine(id) => id,
        TargetMachineCallable::Boundary(slot) => {
            return !module
                .boundary_machine(slot)
                .and_then(|row| row.declaration.as_ref())
                .is_some_and(|decl| {
                    matches!(
                        decl.execution,
                        terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
                            | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
                    )
                });
        }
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
        ) || block
            .operations
            .iter()
            .any(|op| matches!(op.kind, OperationKind::TrappingInteger { .. }))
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
    conditions: &[Option<bool>],
    block_indices: &Facts<BlockId, usize>,
) -> Vec<bool> {
    let n = machine.blocks.len();
    let mut must = vec![false; n];
    if n == 0 || entry_idx >= n || !reachable[entry_idx] {
        return must;
    }
    must[entry_idx] = true;

    // Precompute flat CSR successor ranges and bypass-exit flags once across all
    // targets, avoiding repeated `feasible_bindings(...).nth(...)` and `BTreeMap`
    // lookups inside the per-target DFS.
    let mut bypass_exit = vec![false; n];
    let mut succ_offsets = Vec::with_capacity(n + 1);
    let mut succ_targets = Vec::new();
    succ_offsets.push(0);
    for (u, block) in machine.blocks.iter().enumerate() {
        let is_exit = block_may_crash[u]
            || matches!(
                &block.terminator,
                Terminator::ReturnUnit { .. }
                    | Terminator::Return { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::Crash { .. }
                    | Terminator::ExternalCompletion { .. }
                    | Terminator::InvokeNoNormal { .. }
            );
        bypass_exit[u] = is_exit;
        if !is_exit
            && matches!(
                &block.terminator,
                Terminator::Jump { .. }
                    | Terminator::Conditional { .. }
                    | Terminator::StructuralCase { .. }
            )
        {
            for edge in crate::control_graph::feasible_bindings(block, conditions[u]) {
                if let Some(&next) = block_indices.get(&edge.target) {
                    succ_targets.push(next);
                }
            }
        }
        succ_offsets.push(succ_targets.len());
    }
    if bypass_exit[entry_idx] {
        return must;
    }

    let may_loop_forever =
        machine.contract.termination != semantic_vocabulary::Termination::Terminates;
    // 0 = unvisited, 1 = on DFS stack, 2 = finished
    let mut color = vec![0u8; n];
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n);

    for target_idx in 0..n {
        if !reachable[target_idx] || target_idx == entry_idx {
            continue;
        }
        color.fill(0);
        stack.clear();
        color[entry_idx] = 1;
        stack.push((entry_idx, succ_offsets[entry_idx]));
        let mut bypassed = false;
        while let Some((u, edge_cursor)) = stack.last_mut() {
            let u = *u;
            let end = succ_offsets[u + 1];
            if *edge_cursor >= end {
                color[u] = 2;
                stack.pop();
                continue;
            }
            let next = succ_targets[*edge_cursor];
            *edge_cursor += 1;
            if next == target_idx {
                continue;
            }
            if bypass_exit[next] {
                bypassed = true;
                break;
            }
            if may_loop_forever && color[next] == 1 {
                // A cycle reachable before `target_idx` in a machine without
                // proved termination can diverge without ever reaching `target_idx`.
                bypassed = true;
                break;
            }
            if color[next] == 0 {
                color[next] = 1;
                stack.push((next, succ_offsets[next]));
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
    conditions: &[Option<bool>],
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
        for edge in crate::control_graph::feasible_bindings(&machine.blocks[u], conditions[u]).rev()
        {
            if let Some(&next) = block_indices.get(&edge.target)
                && !visited[next]
            {
                stack.push((next, false));
            }
        }
    }
    postorder.reverse();
    postorder
}

#[cfg(test)]
mod nested_record_tests {
    use super::*;
    use terminal_psi::TerminalIdentityIndex;

    #[test]
    fn project_and_substitute_preserve_nested_record_fields() {
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let endpoint = LockTargets::One(LockResource::formal(2, vec![field(9)]));
        let audit = LockTargets::One(LockResource::formal(3, Vec::new()));
        let pair = LockBinding::Record {
            fields: vec![
                (vec![field(1), field(2)], endpoint.clone()),
                (vec![field(4)], audit.clone()),
            ],
            guard: None,
        };

        // Projecting a nested sub-record keeps its relative fields intact.
        assert!(
            pair.project(&[field(1)])
                == Some(LockBinding::Record {
                    fields: vec![(vec![field(2)], endpoint.clone())],
                    guard: None,
                })
        );
        // Projecting a leaf reference returns that reference target.
        assert!(pair.project(&[field(4)]) == Some(LockBinding::Reference(audit.clone())));
        // Forwarding a whole formal parameter through a helper preserves the caller's record.
        let formal_zero = LockBinding::Resource(LockTargets::One(LockResource::formal(0, vec![])));
        assert!(substitute_binding(&formal_zero, &[Some(pair.clone())]) == Some(pair.clone()));
        // Forwarding a nested field of a formal parameter projects into the caller's record.
        let formal_sub =
            LockBinding::Resource(LockTargets::One(LockResource::formal(0, vec![field(1)])));
        assert!(
            substitute_binding(&formal_sub, &[Some(pair)])
                == Some(LockBinding::Record {
                    fields: vec![(vec![field(2)], endpoint)],
                    guard: None,
                })
        );
    }
}
