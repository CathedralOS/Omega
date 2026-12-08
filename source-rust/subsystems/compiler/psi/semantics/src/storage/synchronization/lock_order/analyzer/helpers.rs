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
    if !list.contains(&resource) {
        list.push(resource);
    }
}

pub(super) fn intersect_resources(slot: &mut Option<Vec<LockResource>>, incoming: &[LockResource]) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.to_vec());
            true
        }
        Some(existing) => {
            let before = existing.len();
            existing.retain(|r| incoming.contains(r));
            existing.len() != before
        }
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

pub(super) fn insert_write_effect(
    dest: &mut Vec<(LockResource, WriteEffect)>,
    resource: LockResource,
    effect: WriteEffect,
) {
    if let Some((_, existing)) = dest.iter_mut().find(|(r, _)| *r == resource) {
        *existing = match (*existing, effect) {
            (WriteEffect::FetchOrConst(a), WriteEffect::FetchOrConst(b)) => {
                WriteEffect::FetchOrConst(a | b)
            }
            _ => effect,
        };
    } else {
        dest.push((resource, effect));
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
            let mut changed = false;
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

pub(super) fn insert_async_backed(
    async_backed: &mut Vec<AsyncBackedField<LockResource>>,
    mutated: LockResource,
    blocked_on: Option<Vec<LockResource>>,
) {
    if let Some(existing) = async_backed.iter_mut().find(|e| e.mutated == mutated) {
        match (&mut existing.blocked_on, blocked_on) {
            (_, None) => existing.blocked_on = None,
            (None, _) => {}
            (Some(existing_waits), Some(new_waits)) => {
                for w in new_waits {
                    if !existing_waits.contains(&w) {
                        existing_waits.push(w);
                    }
                }
            }
        }
    } else {
        async_backed.push(AsyncBackedField {
            mutated,
            blocked_on,
        });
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
            let mut changed = false;
            let mut next = Vec::with_capacity(existing.len());
            for entry in existing.iter() {
                let Some(inc) = incoming.iter().find(|e| e.mutated == entry.mutated) else {
                    changed = true;
                    continue;
                };
                let merged_blocked = match (&entry.blocked_on, &inc.blocked_on) {
                    (None, None) => None,
                    (None, Some(w)) | (Some(w), None) => Some(w.clone()),
                    (Some(a), Some(b)) => Some(
                        a.iter()
                            .filter(|w| b.contains(w))
                            .cloned()
                            .collect::<Vec<_>>(),
                    ),
                };
                if merged_blocked != entry.blocked_on {
                    changed = true;
                }
                next.push(AsyncBackedField {
                    mutated: entry.mutated.clone(),
                    blocked_on: merged_blocked,
                });
            }
            if changed {
                *existing = next;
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
                    let mut waits = Vec::new();
                    for wp in wait_paths {
                        let wait_res = resource.extended(wp).unwrap_or_else(|| resource.clone());
                        if !waits.contains(&wait_res) {
                            waits.push(wait_res);
                        }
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
        let mapped_waits = entry.blocked_on.as_ref().map(|waits| {
            let mut resolved = Vec::new();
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
                        if !resolved.contains(&extended) {
                            resolved.push(extended);
                        }
                    }
                }
            }
            resolved
        });
        if let Some(targets) = binding.targets_at(&[]) {
            for resource in targets.resources() {
                let mutated = resource
                    .extended(&entry.mutated.path)
                    .unwrap_or_else(|| resource.clone());
                insert_async_backed(async_backed, mutated, mapped_waits.clone());
            }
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

#[allow(clippy::too_many_arguments)]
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
        // Collect exact observed field paths on `param_idx` when known; fall
        // back to the parameter root only when the callee has no field list.
        let param_paths: Vec<&[terminal_psi::StructuralPathSegment]> = callee_observed
            .map(|obs| {
                obs.iter()
                    .filter(|s| s.parameter == param_idx)
                    .map(|s| s.path.as_slice())
                    .collect()
            })
            .unwrap_or_default();
        let mut unbacked = false;
        for resource in targets.resources() {
            let check_backed = |res: &LockResource| -> bool {
                if param_paths.is_empty() {
                    resource_is_async_backed(res, async_backed, guaranteed_writes)
                } else {
                    param_paths.iter().all(|suffix| {
                        let projected = res.extended(suffix).unwrap_or_else(|| res.clone());
                        resource_is_async_backed(&projected, async_backed, guaranteed_writes)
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
