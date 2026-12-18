// Sorted-set insertion/intersection and callee-summary projection helpers for
// guaranteed writes, write effects, returned case predicates, and async-backed
// fields.

use super::*;

pub(super) fn is_zero_scalar(scalar: Scalar) -> bool {
    matches!(
        scalar,
        Scalar::Integer {
            value: semantic_vocabulary::IntegerValue::Unsigned(0)
                | semantic_vocabulary::IntegerValue::Signed(0),
            ..
        } | Scalar::Boolean(false)
    )
}

pub(super) fn insert_resource(list: &mut Vec<LockResource>, resource: LockResource) {
    match list.last() {
        None => list.push(resource),
        Some(last) => match resource.cmp(last) {
            std::cmp::Ordering::Greater => list.push(resource),
            std::cmp::Ordering::Equal => {}
            std::cmp::Ordering::Less => {
                if let Err(insert_index) = list.binary_search(&resource) {
                    list.insert(insert_index, resource);
                }
            }
        },
    }
}

fn intersect_resource_slices_in_place(
    existing: &mut Vec<LockResource>,
    incoming: &[LockResource],
) -> bool {
    if existing.is_empty() {
        return false;
    }
    if incoming.is_empty() {
        existing.clear();
        return true;
    }
    let before = existing.len();
    if existing.is_sorted_by(|left, right| left < right)
        && incoming.is_sorted_by(|left, right| left < right)
    {
        let mut incoming_cursor = 0usize;
        let mut write_cursor = 0usize;
        for read_cursor in 0..existing.len() {
            while incoming_cursor < incoming.len()
                && incoming[incoming_cursor] < existing[read_cursor]
            {
                incoming_cursor += 1;
            }
            if incoming_cursor < incoming.len()
                && incoming[incoming_cursor] == existing[read_cursor]
            {
                if write_cursor != read_cursor {
                    existing.swap(write_cursor, read_cursor);
                }
                write_cursor += 1;
                incoming_cursor += 1;
            }
        }
        existing.truncate(write_cursor);
    } else {
        existing.retain(|resource| incoming.contains(resource));
    }
    existing.len() != before
}
pub(super) fn intersect_resources(
    slot: &mut Option<Vec<LockResource>>,
    incoming: &[LockResource],
) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.to_vec());
            true
        }
        Some(existing) => intersect_resource_slices_in_place(existing, incoming),
    }
}

pub(super) fn record_guaranteed_writes_from_summary(
    subjects: &[LockSubject],
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    dest: &mut Vec<LockResource>,
) {
    for subject in subjects {
        let Some(arg) = actuals.get(subject.parameter) else {
            continue;
        };
        let Some(binding) = capture_argument_binding(places, arg) else {
            continue;
        };
        let Some(targets) = binding.targets_at(&[]) else {
            continue;
        };
        let Some(exact) = targets.exact() else {
            continue;
        };
        if let Some(extended) = exact.extended(&subject.path) {
            insert_resource(dest, extended);
        }
    }
}

fn merge_write_effect(existing: &mut WriteEffect, effect: WriteEffect) {
    *existing = match (*existing, effect) {
        (WriteEffect::FetchOrConst(a), WriteEffect::FetchOrConst(b)) => {
            WriteEffect::FetchOrConst(a | b)
        }
        _ => effect,
    };
}

pub(super) fn insert_write_effect(
    dest: &mut Vec<(LockResource, WriteEffect)>,
    resource: LockResource,
    effect: WriteEffect,
) {
    match dest.last_mut() {
        None => dest.push((resource, effect)),
        Some((last_resource, last_effect)) => match resource.cmp(last_resource) {
            std::cmp::Ordering::Greater => dest.push((resource, effect)),
            std::cmp::Ordering::Equal => merge_write_effect(last_effect, effect),
            std::cmp::Ordering::Less => {
                match dest
                    .binary_search_by(|(existing_resource, _)| existing_resource.cmp(&resource))
                {
                    Ok(hit_index) => merge_write_effect(&mut dest[hit_index].1, effect),
                    Err(insert_index) => dest.insert(insert_index, (resource, effect)),
                }
            }
        },
    }
}

pub(super) fn intersect_write_effects(
    slot: &mut Option<Vec<(LockResource, WriteEffect)>>,
    incoming: &[(LockResource, WriteEffect)],
) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.to_vec());
            true
        }
        Some(existing) => {
            if existing.is_empty() {
                return false;
            }
            if incoming.is_empty() {
                existing.clear();
                return true;
            }
            let mut changed = false;
            if existing.is_sorted_by(|left, right| left.0 < right.0)
                && incoming.is_sorted_by(|left, right| left.0 < right.0)
            {
                let mut incoming_cursor = 0usize;
                let mut write_cursor = 0usize;
                for read_cursor in 0..existing.len() {
                    while incoming_cursor < incoming.len()
                        && incoming[incoming_cursor].0 < existing[read_cursor].0
                    {
                        incoming_cursor += 1;
                    }
                    if incoming_cursor < incoming.len()
                        && incoming[incoming_cursor].0 == existing[read_cursor].0
                    {
                        let next_effect = existing[read_cursor].1.meet(incoming[incoming_cursor].1);
                        if next_effect != existing[read_cursor].1 {
                            existing[read_cursor].1 = next_effect;
                            changed = true;
                        }
                        if write_cursor != read_cursor {
                            existing.swap(write_cursor, read_cursor);
                        }
                        write_cursor += 1;
                        incoming_cursor += 1;
                    } else {
                        changed = true;
                    }
                }
                existing.truncate(write_cursor);
            } else {
                existing.retain_mut(|(res, eff)| {
                    if let Some((_, inc_eff)) = incoming.iter().find(|(r, _)| r == res) {
                        let next = eff.meet(*inc_eff);
                        if next != *eff {
                            *eff = next;
                            changed = true;
                        }
                        true
                    } else {
                        changed = true;
                        false
                    }
                });
            }
            changed
        }
    }
}

pub(super) fn record_write_effects_from_summary(
    effects: &[(LockSubject, WriteEffect)],
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    dest: &mut Vec<(LockResource, WriteEffect)>,
) {
    for (subject, effect) in effects {
        let Some(arg) = actuals.get(subject.parameter) else {
            continue;
        };
        let Some(binding) = capture_argument_binding(places, arg) else {
            continue;
        };
        let Some(targets) = binding.targets_at(&[]) else {
            continue;
        };
        let Some(exact) = targets.exact() else {
            continue;
        };
        if let Some(extended) = exact.extended(&subject.path) {
            insert_write_effect(dest, extended, *effect);
        }
    }
}

pub(super) fn record_returned_case_predicates_from_summary(
    preds: &[ReturnedCasePredicate<LockSubject>],
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    dest_place: PlaceId,
    dest: &mut Facts<PlaceId, Vec<ReturnedCasePredicate<LockResource>>>,
) {
    let mut mapped = Vec::new();
    for entry in preds {
        let Some(arg) = actuals.get(entry.subject.parameter) else {
            continue;
        };
        let Some(binding) = capture_argument_binding(places, arg) else {
            continue;
        };
        let Some(targets) = binding.targets_at(&[]) else {
            continue;
        };
        let Some(exact) = targets.exact() else {
            continue;
        };
        if let Some(extended) = exact.extended(&entry.subject.path) {
            mapped.push(ReturnedCasePredicate {
                case: entry.case,
                subject: extended,
                predicate: entry.predicate,
                consumed_to_zero: entry.consumed_to_zero,
            });
        }
    }
    if !mapped.is_empty() {
        dest.insert(dest_place, mapped);
    }
}

fn merge_async_backed_waits(
    existing: &mut AsyncBackedField<LockResource>,
    blocked_on: Option<Vec<LockResource>>,
) {
    match (&mut existing.blocked_on, blocked_on) {
        (_, None) => existing.blocked_on = None,
        (None, _) => {}
        (Some(existing_waits), Some(new_waits)) => {
            for wait in new_waits {
                insert_resource(existing_waits, wait);
            }
        }
    }
}

pub(super) fn insert_async_backed(
    async_backed: &mut Vec<AsyncBackedField<LockResource>>,
    mutated: LockResource,
    mut blocked_on: Option<Vec<LockResource>>,
) {
    if let Some(waits) = &mut blocked_on
        && waits.len() > 1
        && !waits.is_sorted_by(|left, right| left < right)
    {
        waits.sort_unstable();
        waits.dedup();
    }
    match async_backed.last_mut() {
        None => async_backed.push(AsyncBackedField {
            mutated,
            blocked_on,
        }),
        Some(last) => match mutated.cmp(&last.mutated) {
            std::cmp::Ordering::Greater => async_backed.push(AsyncBackedField {
                mutated,
                blocked_on,
            }),
            std::cmp::Ordering::Equal => merge_async_backed_waits(last, blocked_on),
            std::cmp::Ordering::Less => {
                match async_backed.binary_search_by(|entry| entry.mutated.cmp(&mutated)) {
                    Ok(hit_index) => {
                        merge_async_backed_waits(&mut async_backed[hit_index], blocked_on)
                    }
                    Err(insert_index) => async_backed.insert(
                        insert_index,
                        AsyncBackedField {
                            mutated,
                            blocked_on,
                        },
                    ),
                }
            }
        },
    }
}

fn intersect_async_backed_entry(
    entry: &mut AsyncBackedField<LockResource>,
    incoming: &AsyncBackedField<LockResource>,
) -> bool {
    match (&mut entry.blocked_on, &incoming.blocked_on) {
        (None, None) | (Some(_), None) => false,
        (None, Some(waits)) => {
            entry.blocked_on = Some(waits.clone());
            true
        }
        (Some(existing_waits), Some(incoming_waits)) => {
            intersect_resource_slices_in_place(existing_waits, incoming_waits)
        }
    }
}

pub(super) fn intersect_async_backed(
    slot: &mut Option<Vec<AsyncBackedField<LockResource>>>,
    incoming: &[AsyncBackedField<LockResource>],
) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.to_vec());
            true
        }
        Some(existing) => {
            if existing.is_empty() {
                return false;
            }
            if incoming.is_empty() {
                existing.clear();
                return true;
            }
            let mut changed = false;
            if existing.is_sorted_by(|left, right| left.mutated < right.mutated)
                && incoming.is_sorted_by(|left, right| left.mutated < right.mutated)
            {
                let mut incoming_cursor = 0usize;
                let mut write_cursor = 0usize;
                for read_cursor in 0..existing.len() {
                    while incoming_cursor < incoming.len()
                        && incoming[incoming_cursor].mutated < existing[read_cursor].mutated
                    {
                        incoming_cursor += 1;
                    }
                    if incoming_cursor < incoming.len()
                        && incoming[incoming_cursor].mutated == existing[read_cursor].mutated
                    {
                        if intersect_async_backed_entry(
                            &mut existing[read_cursor],
                            &incoming[incoming_cursor],
                        ) {
                            changed = true;
                        }
                        if write_cursor != read_cursor {
                            existing.swap(write_cursor, read_cursor);
                        }
                        write_cursor += 1;
                        incoming_cursor += 1;
                    } else {
                        changed = true;
                    }
                }
                existing.truncate(write_cursor);
            } else {
                existing.retain_mut(|entry| {
                    let Some(inc) = incoming.iter().find(|e| e.mutated == entry.mutated) else {
                        changed = true;
                        return false;
                    };
                    if intersect_async_backed_entry(entry, inc) {
                        changed = true;
                    }
                    true
                });
            }
            changed
        }
    }
}

pub(super) fn record_async_worker_mutations(
    mutations: &[crate::synchronization::async_workers::AsyncMutation],
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    async_backed: &mut Vec<AsyncBackedField<LockResource>>,
) {
    for mutation in mutations {
        let Some(arg) = actuals.get(mutation.arg_index) else {
            continue;
        };
        let Some(binding) = capture_argument_binding(places, arg) else {
            continue;
        };
        if let Some(targets) = binding.targets_at(&[]) {
            for resource in targets.resources() {
                let mutated = resource
                    .extended(&mutation.path)
                    .unwrap_or_else(|| resource.clone());
                let blocked_on = mutation.blocked_on.as_ref().map(|wait_paths| {
                    let mut waits = Vec::with_capacity(wait_paths.len());
                    for wp in wait_paths.iter() {
                        let wait_res = resource.extended(wp).unwrap_or_else(|| resource.clone());
                        insert_resource(&mut waits, wait_res);
                    }
                    waits
                });
                insert_async_backed(async_backed, mutated, blocked_on);
            }
        }
    }
}

pub(super) fn record_async_worker_subjects(
    subjects: &[AsyncBackedField<LockSubject>],
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    async_backed: &mut Vec<AsyncBackedField<LockResource>>,
) {
    for entry in subjects {
        let Some(arg) = actuals.get(entry.mutated.parameter) else {
            continue;
        };
        let Some(binding) = capture_argument_binding(places, arg) else {
            continue;
        };
        let Some(targets) = binding.targets_at(&[]) else {
            continue;
        };
        let resources = targets.resources();
        if resources.is_empty() {
            continue;
        }
        let mut mapped_waits = entry.blocked_on.as_ref().map(|waits| {
            let mut resolved = Vec::with_capacity(waits.len());
            for w in waits {
                let Some(w_arg) = actuals.get(w.parameter) else {
                    continue;
                };
                let Some(w_binding) = capture_argument_binding(places, w_arg) else {
                    continue;
                };
                if let Some(w_targets) = w_binding.targets_at(&[]) {
                    for w_res in w_targets.resources() {
                        let extended = w_res.extended(&w.path).unwrap_or_else(|| w_res.clone());
                        insert_resource(&mut resolved, extended);
                    }
                }
            }
            resolved
        });
        let last = resources.len() - 1;
        for (idx, resource) in resources.iter().enumerate() {
            let mutated = resource
                .extended(&entry.mutated.path)
                .unwrap_or_else(|| resource.clone());
            let waits = if idx == last {
                mapped_waits.take()
            } else {
                mapped_waits.clone()
            };
            insert_async_backed(async_backed, mutated, waits);
        }
    }
}

pub(super) fn async_entry_is_enabled(
    entry: &AsyncBackedField<LockResource>,
    guaranteed_writes: &[LockResource],
) -> bool {
    crate::storage::synchronization::sync_model::async_entry_is_enabled(entry, guaranteed_writes)
}

pub(super) fn resource_is_async_backed(
    resource: &LockResource,
    async_backed: &[AsyncBackedField<LockResource>],
    guaranteed_writes: &[LockResource],
) -> bool {
    crate::storage::synchronization::sync_model::resource_is_async_backed(
        resource,
        async_backed,
        guaranteed_writes,
    )
}

pub(super) fn propagate_cycle_wait_formals(
    callee_formals: &[usize],
    callee_observed: Option<&[LockSubject]>,
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    caller_machine: MachineId,
    call_op: OperationId,
    async_backed: &[AsyncBackedField<LockResource>],
    guaranteed_writes: &[LockResource],
    caller_formals: &mut Vec<usize>,
    unresolved_binding: &mut Option<PrivateWaitFailure>,
) -> bool {
    let mut unbacked_formal_propagated = false;
    for &param_idx in callee_formals {
        let Some(arg) = actuals.get(param_idx) else {
            unresolved_binding.get_or_insert(PrivateWaitFailure {
                machine: caller_machine,
                operation: call_op,
                cause: ProgressFailure::Unproved,
            });
            continue;
        };
        let Some(targets) = capture_argument_binding(places, arg).and_then(|b| b.targets_at(&[]))
        else {
            unresolved_binding.get_or_insert(PrivateWaitFailure {
                machine: caller_machine,
                operation: call_op,
                cause: ProgressFailure::Unproved,
            });
            continue;
        };
        // Check exact observed field paths on `param_idx` when known; fall
        // back to the parameter root only when the callee has no field list.
        let has_param_paths =
            callee_observed.is_some_and(|obs| obs.iter().any(|s| s.parameter == param_idx));
        let mut unbacked = false;
        for resource in targets.resources() {
            let check_backed = |res: &LockResource| -> bool {
                if !has_param_paths {
                    resource_is_async_backed(res, async_backed, guaranteed_writes)
                } else {
                    callee_observed
                        .unwrap()
                        .iter()
                        .filter(|s| s.parameter == param_idx)
                        .all(|s| {
                            if s.path.is_empty() {
                                resource_is_async_backed(res, async_backed, guaranteed_writes)
                            } else {
                                let projected =
                                    res.extended(&s.path).unwrap_or_else(|| res.clone());
                                resource_is_async_backed(
                                    &projected,
                                    async_backed,
                                    guaranteed_writes,
                                )
                            }
                        })
                }
            };
            match resource {
                LockResource::Formal(subj) => {
                    if !check_backed(resource) {
                        unbacked_formal_propagated = true;
                        if !caller_formals.contains(&subj.parameter) {
                            caller_formals.push(subj.parameter);
                        }
                    }
                }
                LockResource::Local { .. } => {
                    if !check_backed(resource) {
                        unbacked = true;
                    }
                }
                LockResource::ProviderResult { .. } => {
                    unbacked = true;
                }
            }
        }
        if unbacked {
            unresolved_binding.get_or_insert(PrivateWaitFailure {
                machine: caller_machine,
                operation: call_op,
                cause: ProgressFailure::Unproved,
            });
        }
    }
    unbacked_formal_propagated
}
