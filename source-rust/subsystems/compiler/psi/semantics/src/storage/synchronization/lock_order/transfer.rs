// Per-operation and per-edge transfer functions, place-binding joins, callee
// summary application, RPO traversal, and crash-free must-execute reachability
// for `lock_order`.

use super::*;
use crate::storage::synchronization::sync_model::MaskedCfgEdge;
use std::ops::Range;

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
            all_unmasked.push((resource.clone(), caller_machine, call_op));
        }
    }

    // Substitute locks the callee itself held while unmasked.
    for (subject, m, o) in &callee.held_while_unmasked {
        let target = resolve(subject).ok_or(unresolved)?;
        for lock in target.resources() {
            all_unmasked.push((lock.clone(), *m, *o));
        }
    }

    // Every lock currently held in the caller must strictly precede every lock the callee acquires.
    for acq in &callee.acquires {
        let targets = resolve(acq).ok_or(unresolved)?;
        for after in targets.resources() {
            if !all_acquires.contains(after) {
                all_acquires.push(after.clone());
            }
            if *mask != MaskState::Masked {
                all_unmasked.push((after.clone(), caller_machine, call_op));
            }
            for (before, _) in held.iter() {
                all_constraints.push(LockOrderEdge {
                    before: before.clone(),
                    after: after.clone(),
                    machine: caller_machine,
                    operation: call_op,
                });
            }
        }
    }

    // Substitute callee's internal strict ordering constraints into the caller's coordinates.
    push_bound_constraints(all_constraints, &callee.constraints, resolve)
        .map_err(|_| unresolved)?;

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
                def_stores.retain(|(lock, prior)| !lock.conflicts_with(subject) || prior == value);
            }
            ProtocolEvent::AcquireLock { subject, .. }
            | ProtocolEvent::MayResetSignal { subject } => {
                def_stores.retain(|(lock, _)| !lock.conflicts_with(subject));
            }
            ProtocolEvent::WaitSignal { .. } => {}
        }
    }

    // A definite store can release only the actual lock named by this formal.
    for (subject, scalar) in &callee.definite_stores {
        let target = resolve(subject).ok_or(unresolved)?;
        apply_store_to_targets(&target, *scalar, held, def_stores);
    }

    // A callee can expose the caller's locks transiently and still mask
    // interrupts before returning. Only the exit guarantee flows onward.
    *mask = MaskState::on_return(callee.masks_on_return, callee.unmasked_on_return);

    // Add locks that remain held when the callee returns normally.
    for (subject, condition) in &callee.holds_on_return {
        let targets = resolve(subject).ok_or(unresolved)?;
        for target in targets.resources() {
            if *mask != MaskState::Masked {
                all_unmasked.push((target.clone(), caller_machine, call_op));
            }
            insert_held(held, target.clone(), *condition);
            def_stores.retain(|(resource, _)| !resource.conflicts_with(target));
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
    use crate::slot_worklist::SlotWorklist;
    use terminal_psi::{ByteSequenceCarrier, StructuralFieldType, StructuralTypeShape};
    let catalog = &module.types.structural_types;
    let mut worklist = SlotWorklist::default();
    if !worklist.enqueue_type(catalog, root) {
        return false;
    }
    while let Some(slot) = worklist.pop() {
        let declaration = &catalog[slot];
        if declaration.has_erased_lifetimes {
            return false;
        }
        let mut queue_fields = |fields: &[terminal_psi::StructuralFieldDeclaration]| -> bool {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                match &field.field_type {
                    StructuralFieldType::Structural(nested) => {
                        if !worklist.enqueue_type(catalog, *nested) {
                            return false;
                        }
                    }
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
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {}
            StructuralTypeShape::FixedArray { element, .. } => {
                if !worklist.enqueue_type(catalog, *element) {
                    return false;
                }
            }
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

#[test]
fn repeated_owned_fields_do_not_hide_a_sparse_borrowed_type() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let root = StructuralTypeId::new(1).unwrap();
    let leaf = StructuralTypeId::new(2).unwrap();
    let last = StructuralTypeId::new(1u64 << 48).unwrap();
    let fields = (1..=33)
        .map(|ordinal| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(ordinal)).unwrap(),
            identity: TerminalIdentityIndex(ordinal),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(if ordinal == 33 { last } else { leaf }),
            storage: None,
        })
        .collect();
    let declaration = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex(1),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    };
    let mut module = TerminalModule::declarations();
    module.types.structural_types.extend([
        declaration(
            root,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            leaf,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
        ),
        declaration(last, StructuralTypeShape::Opaque),
    ]);
    assert!(!structural_type_is_purely_owned(&module, root));
    module.types.structural_types[2].shape = StructuralTypeShape::FixedArray {
        element: leaf,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    assert!(structural_type_is_purely_owned(&module, root));
    module.types.structural_types.pop();
    assert!(!structural_type_is_purely_owned(&module, root));
    let StructuralTypeShape::Record { fields, .. } = &mut module.types.structural_types[0].shape
    else {
        unreachable!();
    };
    fields[32].relevance = BindingRelevance::Erased;
    assert!(structural_type_is_purely_owned(&module, root));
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
        def_stores.retain(|(target, prior)| *prior == scalar || !targets.may_write(target));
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

// Two paths can hold the same cell under different blocking predicates.
// A later store can discharge one without releasing the other. Keep each
// pair until apply_atomic_store has tested its own condition.
pub(super) fn insert_held(
    held: &mut Vec<(LockResource, SpinCondition)>,
    resource: LockResource,
    condition: SpinCondition,
) -> bool {
    let incoming = (resource, condition);
    if held.last().is_none_or(|last| last < &incoming) {
        held.push(incoming);
        return true;
    }
    match held.binary_search(&incoming) {
        Ok(_) => false,
        Err(index) => {
            held.insert(index, incoming);
            true
        }
    }
}

pub(super) fn union_held(
    dst: &mut Vec<(LockResource, SpinCondition)>,
    src: &[(LockResource, SpinCondition)],
) -> bool {
    if src.is_sorted_by(|a, b| a < b) {
        return types::merge_sorted_set(dst, src);
    }
    let mut changed = false;
    for (resource, condition) in src {
        changed |= insert_held(dst, resource.clone(), *condition);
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
    pub(super) previous: &'a [IncomingEdge], // Edges already merged into `block` before this visit.
    pub(super) incoming: IncomingEdge,       // `(source_block_idx, arm_idx)` currently arriving.
    pub(super) loop_header: bool,            // True when `block` is the target of an RPO back edge.
    pub(super) back_edge: bool, // True when `visit_order[target] <= visit_order[source]`.
}

/// Every predecessor must identify the field. Keep each possible target so later
/// acquisitions cover either branch and definite releases require agreement.
pub(super) fn join_places(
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

pub(super) const BLOCK_LOOP_HEADER: u16 = 1 << 0;
pub(super) const BLOCK_REACHABLE: u16 = 1 << 1;
pub(super) const BLOCK_MAY_HAVE_CRASHED: u16 = 1 << 2;
pub(super) const BLOCK_SAW_UNMASKED_SET: u16 = 1 << 3;
pub(super) const BLOCK_SAW_UNMASKED_VAL: u16 = 1 << 4;
pub(super) const BLOCK_IN_QUEUE: u16 = 1 << 5;
pub(super) const BLOCK_MAY_CRASH: u16 = 1 << 6;
pub(super) const BLOCK_MAY_BLOCK: u16 = 1 << 7;
pub(super) const BLOCK_PRECEDED_BY_LATER_RPO_WAIT: u16 = 1 << 8;

pub(super) trait BlockHeldStore {
    fn union_held_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, SpinCondition)],
    ) -> bool;
}

impl BlockHeldStore for [Vec<(LockResource, SpinCondition)>] {
    fn union_held_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, SpinCondition)],
    ) -> bool {
        union_held(&mut self[block], incoming)
    }
}

impl<const N: usize> BlockHeldStore for [Vec<(LockResource, SpinCondition)>; N] {
    fn union_held_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, SpinCondition)],
    ) -> bool {
        union_held(&mut self[block], incoming)
    }
}

impl BlockHeldStore for Vec<Vec<(LockResource, SpinCondition)>> {
    fn union_held_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, SpinCondition)],
    ) -> bool {
        union_held(&mut self[block], incoming)
    }
}

pub(super) trait BlockStoresTable {
    fn intersect_store_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, Scalar)],
    ) -> bool;
}

impl BlockStoresTable for [Option<Vec<(LockResource, Scalar)>>] {
    fn intersect_store_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, Scalar)],
    ) -> bool {
        intersect_stores(&mut self[block], incoming)
    }
}

impl<const N: usize> BlockStoresTable for [Option<Vec<(LockResource, Scalar)>>; N] {
    fn intersect_store_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, Scalar)],
    ) -> bool {
        intersect_stores(&mut self[block], incoming)
    }
}

impl BlockStoresTable for Vec<Option<Vec<(LockResource, Scalar)>>> {
    fn intersect_store_entries(
        &mut self,
        block: usize,
        incoming: &[(LockResource, Scalar)],
    ) -> bool {
        intersect_stores(&mut self[block], incoming)
    }
}

pub(super) trait BlockBindingsTable {
    fn set_bindings(&mut self, block: usize, incoming: &Facts<PlaceId, LockBinding>);
    fn replace_bindings_if_changed(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
    ) -> bool;
    fn join_bindings_with(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
        edge: &JoinEdge,
    ) -> bool;
}

impl BlockBindingsTable for [Facts<PlaceId, LockBinding>] {
    fn set_bindings(&mut self, block: usize, incoming: &Facts<PlaceId, LockBinding>) {
        self[block] = incoming.clone();
    }

    fn replace_bindings_if_changed(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
    ) -> bool {
        if self[block].entries().eq(incoming.entries()) {
            false
        } else {
            self[block] = incoming.clone();
            true
        }
    }

    fn join_bindings_with(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
        edge: &JoinEdge,
    ) -> bool {
        join_places(&mut self[block], incoming, edge)
    }
}

impl<const N: usize> BlockBindingsTable for [Facts<PlaceId, LockBinding>; N] {
    fn set_bindings(&mut self, block: usize, incoming: &Facts<PlaceId, LockBinding>) {
        self.as_mut_slice().set_bindings(block, incoming);
    }

    fn replace_bindings_if_changed(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
    ) -> bool {
        self.as_mut_slice()
            .replace_bindings_if_changed(block, incoming)
    }

    fn join_bindings_with(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
        edge: &JoinEdge,
    ) -> bool {
        self.as_mut_slice()
            .join_bindings_with(block, incoming, edge)
    }
}

impl BlockBindingsTable for Vec<Facts<PlaceId, LockBinding>> {
    fn set_bindings(&mut self, block: usize, incoming: &Facts<PlaceId, LockBinding>) {
        self.as_mut_slice().set_bindings(block, incoming);
    }

    fn replace_bindings_if_changed(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
    ) -> bool {
        self.as_mut_slice()
            .replace_bindings_if_changed(block, incoming)
    }

    fn join_bindings_with(
        &mut self,
        block: usize,
        incoming: &Facts<PlaceId, LockBinding>,
        edge: &JoinEdge,
    ) -> bool {
        self.as_mut_slice()
            .join_bindings_with(block, incoming, edge)
    }
}

pub(super) fn propagate_edge<
    H: BlockHeldStore + ?Sized,
    S: BlockStoresTable + ?Sized,
    B: BlockBindingsTable + ?Sized,
>(
    successor: &terminal_psi::Block,
    succ_idx: usize,
    edge: &JoinEdge,
    structural_arguments: &[StructuralArgument],
    caller_places: &Facts<PlaceId, LockBinding>,
    edge_held: &[(LockResource, SpinCondition)],
    edge_stores: &[(LockResource, Scalar)],
    edge_mask: MaskState,
    block_flags: &mut [u16],
    block_held: &mut H,
    block_stores: &mut S,
    block_mask: &mut [Option<MaskState>],
    block_places: &mut B,
    worklist: &mut Vec<u32>,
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
    let was_reachable = (block_flags[succ_idx] & BLOCK_REACHABLE) != 0;
    let mut changed = if was_reachable && !edge.loop_header && edge.previous == [edge.incoming] {
        // Revisiting the only incoming edge replaces that edge's earlier result.
        // Treating the two visits as separate arms loses the choice made upstream.
        block_places.replace_bindings_if_changed(succ_idx, &incoming)
    } else if was_reachable {
        block_places.join_bindings_with(succ_idx, &incoming, edge)
    } else {
        block_flags[succ_idx] |= BLOCK_REACHABLE;
        block_places.set_bindings(succ_idx, &incoming);
        true
    };
    if block_held.union_held_entries(succ_idx, edge_held) {
        changed = true;
    }
    if block_stores.intersect_store_entries(succ_idx, edge_stores) {
        changed = true;
    }
    let joined_mask = block_mask[succ_idx].map_or(edge_mask, |prev| prev.join(edge_mask));
    if block_mask[succ_idx] != Some(joined_mask) {
        block_mask[succ_idx] = Some(joined_mask);
        changed = true;
    }
    if changed && (block_flags[succ_idx] & BLOCK_IN_QUEUE) == 0 {
        block_flags[succ_idx] |= BLOCK_IN_QUEUE;
        worklist.push(succ_idx as u32);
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
    block_flags: &[u16],
    bypass_mask: u16,
    successor_ranges: &[Range<usize>],
    successors: &[MaskedCfgEdge],
    needs_target: impl Fn(usize) -> bool,
) -> Vec<bool> {
    const BYPASS_BIT: u8 = 0x80;
    const COLOR_MASK: u8 = 0x03;

    let n = machine.blocks.len();
    let mut must = vec![false; n];
    if n == 0 || entry_idx >= n || (block_flags[entry_idx] & BLOCK_REACHABLE) == 0 {
        return must;
    }
    must[entry_idx] = true;

    // Bit 0x80 caches whether the block can exit/crash/block; bits 0..2 hold
    // the DFS color (0 = unvisited, 1 = on stack, 2 = finished).
    let mut state = vec![0u8; n];
    for (index, block) in machine.blocks.iter().enumerate() {
        let bypass = (block_flags[index] & bypass_mask) != 0
            || matches!(
                &block.terminator,
                Terminator::ReturnUnit { .. }
                    | Terminator::Return { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::Crash { .. }
                    | Terminator::ExternalCompletion { .. }
                    | Terminator::InvokeNoNormal { .. }
            );
        if bypass {
            state[index] = BYPASS_BIT;
        }
    }
    if (state[entry_idx] & BYPASS_BIT) != 0 {
        return must;
    }

    let may_loop_forever =
        machine.contract.termination != semantic_vocabulary::Termination::Terminates;
    let mut stack: Vec<(usize, usize)> = Vec::new();

    for target_idx in 0..n {
        if (block_flags[target_idx] & BLOCK_REACHABLE) == 0
            || target_idx == entry_idx
            || !needs_target(target_idx)
        {
            continue;
        }
        for cell in &mut state {
            *cell &= BYPASS_BIT;
        }
        stack.clear();
        state[entry_idx] |= 1;
        stack.push((entry_idx, successor_ranges[entry_idx].start));
        let mut bypassed = false;
        while let Some((source, edge_cursor)) = stack.last_mut() {
            let end = successor_ranges[*source].end;
            if *edge_cursor >= end {
                state[*source] = (state[*source] & BYPASS_BIT) | 2;
                stack.pop();
                continue;
            }
            let edge = &successors[*edge_cursor];
            *edge_cursor += 1;
            let Some(next) = edge.target() else {
                continue;
            };
            if next == target_idx {
                continue;
            }
            let next_state = state[next];
            if (next_state & BYPASS_BIT) != 0 {
                bypassed = true;
                break;
            }
            let next_color = next_state & COLOR_MASK;
            if may_loop_forever && next_color == 1 {
                // A cycle reachable before `target_idx` in a machine without
                // proved termination can diverge without ever reaching `target_idx`.
                bypassed = true;
                break;
            }
            if next_color == 0 {
                state[next] = (next_state & BYPASS_BIT) | 1;
                stack.push((next, successor_ranges[next].start));
            }
        }
        must[target_idx] = !bypassed;
    }
    must
}

pub(super) struct ReachableCfg {
    pub order: Vec<usize>, // Reachable block ordinals in reverse postorder.
    pub successor_ranges: Vec<Range<usize>>, // Per-block slice range into `successors` (`0..0` if unreachable).
    pub successors: Vec<MaskedCfgEdge>, // Flat outgoing edge pool preserving feasible-arm order.
}

/// Record each feasible arm once, including missing targets so the indices
/// match the transfer pass. A frame resumes at the next arm after its child
/// finishes. Only the active path occupies the stack, even for parallel edges.
pub(super) fn rpo_reachable_blocks<Targets: Iterator<Item = Option<usize>>>(
    block_count: usize,
    entry: usize,
    mut targets: impl FnMut(usize) -> Targets,
) -> ReachableCfg {
    let mut successor_ranges = vec![0..0; block_count];
    let mut successors = Vec::with_capacity(block_count.saturating_sub(1));
    let mut visited = vec![false; block_count];
    let mut order = Vec::with_capacity(block_count);
    let mut stack = Vec::with_capacity(block_count);
    let mut block = entry;
    'discover: loop {
        visited[block] = true;
        let start = successors.len();
        successors.extend(targets(block).map(MaskedCfgEdge::new));
        successor_ranges[block] = start..successors.len();
        stack.push((block, start));

        while let Some((source, cursor)) = stack.last_mut() {
            while *cursor < successor_ranges[*source].end {
                let edge = &successors[*cursor];
                *cursor += 1;
                if let Some(next) = edge.target()
                    && !visited[next]
                {
                    block = next;
                    continue 'discover;
                }
            }
            order.push(*source);
            stack.pop();
        }
        break;
    }
    order.reverse();
    ReachableCfg {
        order,
        successor_ranges,
        successors,
    }
}

#[test]
fn rpo_keeps_parallel_arms_and_resumes_after_cross_edges() {
    let mut parallel = [Some(0); 33];
    parallel[0] = Some(2);
    let leaves: &[Option<usize>] = &[];
    let graph = [leaves, &parallel, leaves];
    let cfg = rpo_reachable_blocks(graph.len(), 1, |source| graph[source].iter().copied());
    assert_eq!(cfg.order, [1, 0, 2]);
    assert_eq!(cfg.successors.len(), parallel.len());

    // The first child reaches a pending sibling, then loops to the root.
    let graph = [
        &[Some(1), None, Some(2)][..],
        &[Some(2), Some(0)],
        leaves,
        leaves,
    ];
    let cfg = rpo_reachable_blocks(graph.len(), 0, |source| graph[source].iter().copied());
    assert_eq!(cfg.order, [0, 1, 2]);
    assert_eq!(cfg.successor_ranges[0], 0..3);
    assert_eq!(cfg.successors[1].target(), None);
    assert_eq!(cfg.successors[2].target(), Some(2));
    assert_eq!(cfg.successor_ranges[3], 0..0);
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
