// Step declared calls, async callback spawns, `OwnedActivation::Prepare`,
// affine cleanup actions, and returned reference/guard extraction inside
// `Analyzer`.

use super::*;

#[derive(Clone, Copy)]
pub(super) struct DeclaredCallSite<'a, 'i> {
    pub(super) machine: &'a TerminalMachine,
    pub(super) operation: &'a Operation,
    pub(super) allocation_id: usize, // Stable per-(block, op) ID for locally owned return values.
    pub(super) call: &'a terminal_psi::ModuleInvocationInputs<'i, TargetMachineCallable>,
    pub(super) may_have_crashed: bool, // True if an earlier op on a reaching path may trap or abort.
    pub(super) preceded_by_crash_or_wait: bool, // True if an earlier op may crash, block, or acquire a lock.
}

pub(super) struct CallLockFlowState<'a> {
    pub(super) places: &'a mut Facts<PlaceId, LockBinding>,
    pub(super) held: &'a mut Vec<(LockResource, SpinCondition)>,
    pub(super) def_stores: &'a mut Vec<(LockResource, Scalar)>,
    pub(super) mask: &'a mut MaskState,
    pub(super) enables_interrupts: &'a mut bool,
    pub(super) call_definitely_enables: &'a mut bool,
    pub(super) all_acquires: &'a mut Vec<LockResource>,
    pub(super) all_constraints: &'a mut Vec<LockOrderEdge<LockResource>>,
    pub(super) all_unmasked: &'a mut Vec<(LockResource, MachineId, OperationId)>,
    pub(super) events: &'a mut Vec<ProtocolEvent<LockResource>>,
}

pub(super) struct CallDiagnosticsAndSpinState<'a> {
    pub(super) unknown_while_holding: &'a mut Option<(MachineId, OperationId)>,
    pub(super) unknown_call: &'a mut Option<(MachineId, OperationId)>,
    pub(super) opaque_boundary_call: &'a mut Option<(MachineId, OperationId)>,
    pub(super) unresolved_binding: &'a mut Option<PrivateWaitFailure>,
    pub(super) spin_state: &'a mut ObservedSpinState,
}

pub(super) struct CallAsyncAndWriteState<'a> {
    pub(super) prepared_workers: &'a mut Vec<PreparedWorker>,
    pub(super) callee_prepares_workers: &'a mut bool,
    pub(super) cycle_wait_formals: &'a mut Vec<usize>,
    pub(super) async_backed: &'a mut Vec<AsyncBackedField<LockResource>>,
    pub(super) guaranteed_writes: &'a mut Vec<LockResource>,
    pub(super) path_writes: &'a mut Vec<LockResource>,
    pub(super) guaranteed_write_effects: &'a mut Vec<(LockResource, WriteEffect)>,
    pub(super) place_case: &'a mut Facts<PlaceId, semantic_vocabulary::StructuralCaseId>,
    pub(super) place_returned_case_preds:
        &'a mut Facts<PlaceId, Vec<ReturnedCasePredicate<LockResource>>>,
    pub(super) spawns_async_callbacks: &'a mut bool,
}

impl<'m, 'b> Analyzer<'m, 'b> {
    pub(super) fn step_declared_call(
        &mut self,
        site: DeclaredCallSite<'_, '_>,
        flow: CallLockFlowState<'_>,
        diagnostics: CallDiagnosticsAndSpinState<'_>,
        effects: CallAsyncAndWriteState<'_>,
    ) -> (bool, bool) {
        let DeclaredCallSite {
            machine,
            operation: op,
            allocation_id: alloc_id,
            call,
            may_have_crashed,
            preceded_by_crash_or_wait,
        } = site;
        let CallLockFlowState {
            places,
            held,
            def_stores,
            mask,
            enables_interrupts,
            call_definitely_enables,
            all_acquires,
            all_constraints,
            all_unmasked,
            events,
        } = flow;
        let CallDiagnosticsAndSpinState {
            unknown_while_holding,
            unknown_call,
            opaque_boundary_call,
            unresolved_binding,
            spin_state,
        } = diagnostics;
        let CallAsyncAndWriteState {
            prepared_workers,
            callee_prepares_workers,
            cycle_wait_formals,
            async_backed,
            guaranteed_writes,
            path_writes,
            guaranteed_write_effects,
            place_case,
            place_returned_case_preds,
            spawns_async_callbacks,
        } = effects;
        if let TargetMachineCallable::Boundary(slot) = call.callee {
            for (cb_id, mut mutations) in
                crate::synchronization::async_workers::async_mutating_callback_fields(
                    self.module,
                    machine.id,
                    op.id,
                    slot,
                    call.structural_arguments,
                    self.boundary,
                )
            {
                *spawns_async_callbacks = true;
                let Some(cb_body) = self.summarize_machine(cb_id, MaskState::MayUnmasked) else {
                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::Unproved,
                    });
                    spin_state.mark_non_interrupt_unresolved();
                    continue;
                };
                if let Some(failure) = cb_body.summary.unresolved_binding {
                    unresolved_binding.get_or_insert(failure);
                    spin_state.mark_non_interrupt_unresolved();
                }
                if let Some(self_loop) = cb_body
                    .all_constraints
                    .iter()
                    .find(|e| e.before.conflicts_with(&e.after))
                {
                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                        machine: self_loop.machine,
                        operation: self_loop.operation,
                        cause: ProgressFailure::Deadlock,
                    });
                    spin_state.mark_non_interrupt_unresolved();
                }
                if !cb_body.summary.holds_on_return.is_empty()
                    || cb_body.summary.unknown_while_holding.is_some()
                    || cb_body.summary.unknown_call.is_some()
                    || cb_body.summary.nonformal_wait.is_some()
                {
                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::Unproved,
                    });
                    spin_state.mark_non_interrupt_unresolved();
                }
                if !cb_body.summary.constraints.is_empty() {
                    let cb_param_count = self
                        .module
                        .machine(cb_id)
                        .map_or(0, |m| m.structural_parameters.len());
                    let mut cb_bindings: Vec<Option<LockBinding>> = vec![None; cb_param_count];
                    for m in &mutations {
                        if let Some(arg) = call.structural_arguments.get(m.arg_index)
                            && let Some(slot) = cb_bindings.get_mut(m.callback_param)
                            && slot.is_none()
                        {
                            *slot = capture_argument_binding(places, arg);
                        }
                    }
                    if let Err(failure) = super::checks::push_bound_constraints(
                        all_constraints,
                        &cb_body.summary.constraints,
                        |subject| substitute_in_bindings(subject, &cb_bindings),
                    ) {
                        unresolved_binding.get_or_insert(failure);
                        spin_state.mark_non_interrupt_unresolved();
                    }
                }
                // Strict Must filter for pre-wait / unconditional writes, plus
                // post-wait writes guarded by non-empty blocking wait cells:
                // - Unconditional entry prefix (`blocked_on.is_none()`) is
                //   always admitted.
                // - A mutation proved on every normal return path of the
                //   callback (`guaranteed_writes`) is promoted to unconditional
                //   (`blocked_on = None`) even when it follows a multi-arm
                //   branch that writes on every arm.
                // - A post-wait mutation (`blocked_on == Some(waits)` with
                //   `!waits.is_empty()`) remains gated by
                //   `sync_model::async_entry_is_enabled`, requiring every wait
                //   cell in `waits` to be discharged by exact `must_equal`.
                // - Conditional / post-trap mutations with empty wait sets
                //   (`blocked_on == Some([])` and not in `guaranteed_writes`)
                //   are rejected.
                mutations.retain_mut(|m| {
                    if cb_body
                        .summary
                        .guaranteed_writes
                        .iter()
                        .any(|s| s.parameter == m.callback_param && s.path == m.path)
                    {
                        m.blocked_on = None;
                        true
                    } else {
                        m.blocked_on.as_ref().is_none_or(|waits| !waits.is_empty())
                    }
                });
                record_async_worker_mutations(
                    &mutations,
                    call.structural_arguments,
                    places,
                    async_backed,
                );
            }
            // `OwnedActivation::Prepare`: record worker entry and actual structural arguments.
            // `prepare(work, backing)` passes only the leading input arguments to `worker_entry`;
            // the trailing stack backing slice is retained by the activation owner, never passed
            // into the worker body.
            if let Some(&worker_entry) = self.prepared_by_boundary.get(&slot) {
                let worker_inputs = call
                    .structural_arguments
                    .split_last()
                    .map_or(&[][..], |(_, inputs)| inputs);
                let arguments: Vec<Option<LockBinding>> = worker_inputs
                    .iter()
                    .map(|arg| capture_argument_binding(places, arg))
                    .collect();
                let guaranteed = !preceded_by_crash_or_wait;
                prepared_workers.push(PreparedWorker {
                    preparation: (machine.id, op.id),
                    entry_machine: worker_entry,
                    arguments,
                    initial_stores: if guaranteed {
                        def_stores.clone()
                    } else {
                        Vec::new()
                    },
                    guaranteed,
                });
                return (false, false);
            }
            if let Some(decl) = self
                .module
                .boundary_machine(slot)
                .and_then(|row| row.declaration.as_ref())
            {
                match decl.execution {
                    // `view_static_interrupt_context`: binds the handler's returned `@Context`
                    // borrow to parameter 0 (the installation's shared `@Context`).
                    CheckedBoundaryExecution::StaticInterruptContext => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Reference(LockTargets::One(LockResource::formal(
                                    0,
                                    Vec::new(),
                                ))),
                            );
                        }
                        return (false, false);
                    }
                    // `view_static_interrupt_arrival_frame`: borrows the captured
                    // 21-word hardware arrival frame; acquires no locks and cannot crash.
                    CheckedBoundaryExecution::StaticInterruptArrivalFrame => {
                        return (false, false);
                    }
                    _ => {}
                }
            }
        }

        let resolved = SelectedCall::resolve(call.callee, self.boundary);
        match resolved {
            Some(SelectedCall::Local(callee_id)) => {
                if let Some(callee) = self.summarize_machine(callee_id, *mask) {
                    let last_guaranteed_worker = if preceded_by_crash_or_wait {
                        None
                    } else {
                        callee.prepared_workers.iter().rposition(|w| w.guaranteed)
                    };
                    let mut pre_call_stores = if last_guaranteed_worker.is_some() {
                        def_stores.clone()
                    } else {
                        Vec::new()
                    };
                    let held_before_call = !held.is_empty();
                    spin_state.merge_callee_observations(
                        &callee.summary,
                        call.structural_arguments,
                        places,
                    );
                    if let Err(failure) = apply_callee_summary(
                        &callee.summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    ) {
                        unresolved_binding.get_or_insert(failure);
                        spin_state.record_callee_unresolved(
                            &callee.summary,
                            call.structural_arguments,
                            places,
                        );
                    }
                    if callee.summary.unknown_call.is_some() {
                        unknown_call.get_or_insert((machine.id, op.id));
                        if held_before_call || !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    if callee.summary.opaque_boundary_call.is_some() {
                        opaque_boundary_call.get_or_insert((machine.id, op.id));
                        if held_before_call || !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    if callee.summary.unknown_while_holding.is_some() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                    record_guaranteed_writes_from_summary(
                        &callee.summary.guaranteed_writes,
                        call.structural_arguments,
                        places,
                        path_writes,
                    );
                    if !may_have_crashed {
                        record_guaranteed_writes_from_summary(
                            &callee.summary.guaranteed_writes,
                            call.structural_arguments,
                            places,
                            guaranteed_writes,
                        );
                        record_write_effects_from_summary(
                            &callee.summary.guaranteed_write_effects,
                            call.structural_arguments,
                            places,
                            guaranteed_write_effects,
                        );
                    }
                    if let Some(res) = op.result.structural() {
                        if let Some(case_id) = callee.summary.returned_case {
                            place_case.insert(res.place, case_id);
                        }
                        if !callee.summary.returned_case_predicates.is_empty() {
                            record_returned_case_predicates_from_summary(
                                &callee.summary.returned_case_predicates,
                                call.structural_arguments,
                                places,
                                res.place,
                                place_returned_case_preds,
                            );
                        }
                    }
                    *call_definitely_enables |= callee.summary.definitely_enables_interrupts;
                    *spawns_async_callbacks |= callee.spawns_async_callbacks
                        || !callee.summary.spawns_async_workers_on.is_empty();
                    record_async_worker_subjects(
                        &callee.summary.spawns_async_workers_on,
                        call.structural_arguments,
                        places,
                        async_backed,
                    );
                    let had_unresolved = unresolved_binding.is_some();
                    let prev_waits = cycle_wait_formals.len();
                    if propagate_cycle_wait_formals(
                        &callee.summary.cycle_wait_formals,
                        callee.summary.cycle_wait_atomics.as_deref(),
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        async_backed,
                        path_writes,
                        cycle_wait_formals,
                        unresolved_binding,
                    ) {
                        spin_state.merge_cycle_wait_atomics(
                            callee.summary.cycle_wait_atomics.as_deref(),
                            call.structural_arguments,
                            places,
                        );
                    }
                    if (!had_unresolved && unresolved_binding.is_some())
                        || cycle_wait_formals.len() > prev_waits
                    {
                        spin_state.record_callee_unresolved(
                            &callee.summary,
                            call.structural_arguments,
                            places,
                        );
                    }
                    *callee_prepares_workers |= callee.summary.prepares_workers;
                    bind_returned_value(
                        self.module,
                        &callee.summary,
                        op,
                        alloc_id,
                        call.structural_arguments,
                        places,
                    );
                    if !callee.prepared_workers.is_empty() {
                        let caller_args: Vec<Option<LockBinding>> = call
                            .structural_arguments
                            .iter()
                            .map(|arg| capture_argument_binding(places, arg))
                            .collect();
                        for (worker_idx, worker) in callee.prepared_workers.iter().enumerate() {
                            if worker.arguments.iter().flatten().any(binding_has_local) {
                                unresolved_binding.get_or_insert(PrivateWaitFailure {
                                    machine: worker.preparation.0,
                                    operation: worker.preparation.1,
                                    cause: ProgressFailure::Unproved,
                                });
                            }
                            let remapped = worker
                                .arguments
                                .iter()
                                .map(|arg| {
                                    arg.as_ref()
                                        .and_then(|b| substitute_binding(b, &caller_args))
                                })
                                .collect();
                            let guaranteed = worker.guaranteed && !preceded_by_crash_or_wait;
                            let mut remapped_stores = if guaranteed {
                                if last_guaranteed_worker == Some(worker_idx) {
                                    std::mem::take(&mut pre_call_stores)
                                } else {
                                    pre_call_stores.clone()
                                }
                            } else {
                                Vec::new()
                            };
                            if guaranteed {
                                for (res, val) in &worker.initial_stores {
                                    if let Some(formal) = res.as_formal()
                                        && let Some(mapped) =
                                            substitute_in_bindings(formal, &caller_args)
                                    {
                                        let Some(mapped_lock) = mapped.exact() else {
                                            remapped_stores.retain(|(resource, _)| {
                                                !mapped.may_write(resource)
                                            });
                                            continue;
                                        };
                                        if let Some(existing) = remapped_stores
                                            .iter_mut()
                                            .find(|(r, _)| r == mapped_lock)
                                        {
                                            existing.1 = *val;
                                        } else {
                                            remapped_stores.push((mapped_lock.clone(), *val));
                                        }
                                    }
                                }
                            }
                            prepared_workers.push(PreparedWorker {
                                preparation: worker.preparation,
                                entry_machine: worker.entry_machine,
                                arguments: remapped,
                                initial_stores: remapped_stores,
                                guaranteed,
                            });
                        }
                    }
                    return (callee.summary.may_diverge, callee.summary.may_crash);
                } else {
                    spin_state.mark_unknown_observation();
                    let is_recursive = self.visiting.get(&(callee_id, *mask)).is_some();
                    if is_recursive
                        && held.is_empty()
                        && let Some(callee_machine) = self.module.machine(callee_id)
                    {
                        let may_acquire_lock = callee_machine.operations().any(|op| {
                            matches!(
                                op.kind,
                                OperationKind::AtomicAccess { event, .. }
                                    if !matches!(event, AtomicAccessEvent::Store { .. })
                            )
                        }) || crate::synchronization::spin::may_spin(
                            self.module,
                            callee_machine,
                        );
                        if callee_machine.contract.termination
                            == semantic_vocabulary::Termination::Terminates
                            && !may_acquire_lock
                        {
                            def_stores.clear();
                            *mask = MaskState::MayUnmasked;
                            *enables_interrupts = true;
                            return (false, !callee_machine.contract.crash_routes.is_empty());
                        }
                        if !call.structural_arguments.is_empty()
                            && matches!(
                                crate::synchronization::spin::atomic_dependent_cycle_status(
                                    self.module,
                                    callee_machine,
                                    self.boundary,
                                ),
                                crate::synchronization::spin::AtomicCycleStatus::SharedParameters(
                                    _
                                )
                            )
                        {
                            let mut shared_formals = Vec::new();
                            let all_shared_formals = call.structural_arguments.iter().all(|arg| {
                                let Some(targets) = capture_argument_binding(places, arg)
                                    .and_then(|b| b.targets_at(&[]))
                                else {
                                    return false;
                                };
                                let mut any = false;
                                let ok = targets.resources().iter().all(|res| {
                                    any = true;
                                    matches!(res, LockResource::Formal(subj)
                                    if machine
                                        .structural_parameters
                                        .get(subj.parameter)
                                        .is_some_and(|p| {
                                            p.access
                                                == terminal_psi::StructuralAccess::SharedBorrow
                                        }))
                                });
                                if any && ok {
                                    for res in targets.resources() {
                                        if let LockResource::Formal(subj) = res
                                            && !shared_formals.contains(&subj.parameter)
                                        {
                                            shared_formals.push(subj.parameter);
                                        }
                                    }
                                    true
                                } else {
                                    false
                                }
                            });
                            if all_shared_formals {
                                for param in shared_formals {
                                    let backed = async_backed.iter().any(|entry| {
                                        matches!(&entry.mutated, LockResource::Formal(s) if s.parameter == param)
                                            && async_entry_is_enabled(entry, path_writes)
                                    });
                                    if !backed {
                                        if !cycle_wait_formals.contains(&param) {
                                            cycle_wait_formals.push(param);
                                        }
                                        spin_state.mark_unknown_cycle_wait_observation();
                                    }
                                }
                                def_stores.clear();
                                *mask = MaskState::MayUnmasked;
                                *enables_interrupts = true;
                                return (true, !callee_machine.contract.crash_routes.is_empty());
                            }
                        }
                    }
                    unknown_call.get_or_insert((machine.id, op.id));
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                        for (held_lock, _) in held.iter() {
                            all_unmasked.push((held_lock.clone(), machine.id, op.id));
                        }
                    }
                    def_stores.clear();
                    *mask = MaskState::MayUnmasked;
                    *enables_interrupts = true;
                    return (true, true);
                }
            }
            Some(SelectedCall::ImportedWait(wait)) => {
                spin_state.mark_unknown_observation();
                if let Some((subject, condition)) = exclusive_acquisition(&wait) {
                    let summary = LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject.clone(), condition)],
                        protocol_events: vec![ProtocolEvent::AcquireLock {
                            subject,
                            while_value: condition,
                            machine: machine.id,
                            operation: op.id,
                        }],
                        ..LockOrderSummary::default()
                    };
                    if let Err(failure) = apply_callee_summary(
                        &summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    ) {
                        unresolved_binding.get_or_insert(failure);
                        spin_state.mark_non_interrupt_unresolved();
                    }
                } else if let Some((subject, while_value)) = signal_wait(&wait) {
                    let summary = LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject,
                            while_value,
                            held_locks: Vec::new(),
                            machine: machine.id,
                            operation: op.id,
                        }],
                        ..LockOrderSummary::default()
                    };
                    if let Err(failure) = apply_callee_summary(
                        &summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        mask,
                        enables_interrupts,
                        all_acquires,
                        all_constraints,
                        all_unmasked,
                        events,
                    ) {
                        unresolved_binding.get_or_insert(failure);
                        spin_state.mark_non_interrupt_unresolved();
                    }
                } else {
                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                        machine: machine.id,
                        operation: op.id,
                        cause: ProgressFailure::Unproved,
                    });
                    spin_state.mark_non_interrupt_unresolved();
                    unknown_call.get_or_insert((machine.id, op.id));
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                        for (held_lock, _) in held.iter() {
                            all_unmasked.push((held_lock.clone(), machine.id, op.id));
                        }
                    }
                    def_stores.clear();
                    return (true, true);
                }
            }
            Some(SelectedCall::ImportedLockOrder(summary))
            | Some(SelectedCall::ImportedEffects(_, Some(summary))) => {
                let held_before_call = !held.is_empty();
                *callee_prepares_workers |= summary.prepares_workers;
                *call_definitely_enables |= summary.definitely_enables_interrupts;
                *spawns_async_callbacks |= !summary.spawns_async_workers_on.is_empty();
                spin_state.merge_callee_observations(&summary, call.structural_arguments, places);
                if let Err(failure) = apply_callee_summary(
                    &summary,
                    call.structural_arguments,
                    places,
                    machine.id,
                    op.id,
                    held,
                    def_stores,
                    mask,
                    enables_interrupts,
                    all_acquires,
                    all_constraints,
                    all_unmasked,
                    events,
                ) {
                    unresolved_binding.get_or_insert(failure);
                    spin_state.record_callee_unresolved(
                        &summary,
                        call.structural_arguments,
                        places,
                    );
                }
                if summary.unknown_call.is_some() {
                    unknown_call.get_or_insert((machine.id, op.id));
                    if held_before_call || !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                }
                if summary.opaque_boundary_call.is_some() {
                    opaque_boundary_call.get_or_insert((machine.id, op.id));
                    if held_before_call || !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                }
                if summary.unknown_while_holding.is_some() {
                    unknown_while_holding.get_or_insert((machine.id, op.id));
                }
                record_guaranteed_writes_from_summary(
                    &summary.guaranteed_writes,
                    call.structural_arguments,
                    places,
                    path_writes,
                );
                if !may_have_crashed {
                    record_guaranteed_writes_from_summary(
                        &summary.guaranteed_writes,
                        call.structural_arguments,
                        places,
                        guaranteed_writes,
                    );
                    record_write_effects_from_summary(
                        &summary.guaranteed_write_effects,
                        call.structural_arguments,
                        places,
                        guaranteed_write_effects,
                    );
                }
                if let Some(res) = op.result.structural() {
                    if let Some(case_id) = summary.returned_case {
                        place_case.insert(res.place, case_id);
                    }
                    if !summary.returned_case_predicates.is_empty() {
                        record_returned_case_predicates_from_summary(
                            &summary.returned_case_predicates,
                            call.structural_arguments,
                            places,
                            res.place,
                            place_returned_case_preds,
                        );
                    }
                }
                record_async_worker_subjects(
                    &summary.spawns_async_workers_on,
                    call.structural_arguments,
                    places,
                    async_backed,
                );
                let had_unresolved = unresolved_binding.is_some();
                let prev_waits = cycle_wait_formals.len();
                if propagate_cycle_wait_formals(
                    &summary.cycle_wait_formals,
                    summary.cycle_wait_atomics.as_deref(),
                    call.structural_arguments,
                    places,
                    machine.id,
                    op.id,
                    async_backed,
                    path_writes,
                    cycle_wait_formals,
                    unresolved_binding,
                ) {
                    spin_state.merge_cycle_wait_atomics(
                        summary.cycle_wait_atomics.as_deref(),
                        call.structural_arguments,
                        places,
                    );
                }
                if (!had_unresolved && unresolved_binding.is_some())
                    || cycle_wait_formals.len() > prev_waits
                {
                    spin_state.record_callee_unresolved(
                        &summary,
                        call.structural_arguments,
                        places,
                    );
                }
                bind_returned_value(
                    self.module,
                    &summary,
                    op,
                    alloc_id,
                    call.structural_arguments,
                    places,
                );
                return (summary.may_diverge, summary.may_crash);
            }
            Some(SelectedCall::ImportedEffects(_, None)) => {
                // Imported NormalEffects without lock-order or protocol events.
            }
            Some(SelectedCall::PendingProvider) => {
                spin_state.mark_unknown_observation();
                // Only declared result borrows depend on the future selection.
                // The lifetime group identifies the field but cannot name its backing lock.
                if let TargetMachineCallable::Boundary(slot) = call.callee
                    && let Some(row) = self.module.boundary_machine(slot)
                    && row
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.execution == CheckedBoundaryExecution::Provider)
                    && let Some(groups) = &row.result_lifetimes
                {
                    super::transfer::bind_pending_result(
                        machine.id,
                        op,
                        call.structural_arguments,
                        groups,
                        places,
                    );
                }
            }
            Some(SelectedCall::UnresolvedImport) => {
                spin_state.mark_unknown_observation();
                unknown_call.get_or_insert((machine.id, op.id));
                if !held.is_empty() {
                    unknown_while_holding.get_or_insert((machine.id, op.id));
                    for (held_lock, _) in held.iter() {
                        all_unmasked.push((held_lock.clone(), machine.id, op.id));
                    }
                }
                def_stores.clear();
                *mask = MaskState::MayUnmasked;
                *enables_interrupts = true;
                return (true, true);
            }
            None => {
                // Ignore inert boundary calls that cannot touch any lock, crash, or mask state.
                let boundary_row = match call.callee {
                    TargetMachineCallable::Boundary(slot) => self.module.boundary_machine(slot),
                    TargetMachineCallable::Machine(_) => None,
                };
                match boundary_row
                    .and_then(|row| row.declaration.as_ref())
                    .map(|contract| contract.execution)
                {
                    Some(CheckedBoundaryExecution::RunSlice(_)) => {
                        if let Some(res) = op.result.structural() {
                            let binding =
                                call.structural_arguments
                                    .first()
                                    .and_then(|arg| capture_argument_binding(places, arg))
                                    .unwrap_or_else(|| {
                                        LockBinding::Resource(LockTargets::One(
                                            LockResource::local(alloc_id, Vec::new()),
                                        ))
                                    });
                            places.insert(res.place, binding);
                        }
                        return (false, false);
                    }
                    Some(
                        CheckedBoundaryExecution::ZeroedRun { .. }
                        | CheckedBoundaryExecution::ByteRun(_),
                    ) => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Resource(LockTargets::One(LockResource::local(
                                    alloc_id,
                                    Vec::new(),
                                ))),
                            );
                        }
                        return (false, false);
                    }
                    _ => {}
                }
                let is_inert = match call.callee {
                    TargetMachineCallable::Boundary(slot) => {
                        crate::synchronization::spin::is_inert_compiler_boundary(self.module, slot)
                            || boundary_row.is_some_and(|row| {
                                call.structural_arguments.is_empty()
                                    && row.published_service_ceiling.is_empty()
                                    && row.published_synchronous_entries.is_empty()
                                    && row.crash_routes.is_empty()
                                    && row.completion
                                        == semantic_vocabulary::BoundaryCompletion::NormalReturn
                            })
                    }
                    TargetMachineCallable::Machine(_) => false,
                };
                if !is_inert {
                    let mut recorded_exact_external = false;
                    if let TargetMachineCallable::Boundary(slot) = call.callee
                        && let Some(atomic_params) =
                            crate::synchronization::spin::pure_external_boundary_atomic_param_indices(
                                self.module,
                                slot,
                            )
                    {
                        recorded_exact_external = true;
                        for param_idx in atomic_params {
                            if let Some(arg) = call.structural_arguments.get(param_idx)
                                && let Some(target) = resolve_resource(places, arg.place, &arg.path)
                            {
                                spin_state.record_atomic_observation(&target);
                            } else {
                                recorded_exact_external = false;
                                break;
                            }
                        }
                    }
                    if !recorded_exact_external {
                        spin_state.mark_unknown_observation();
                    }
                    opaque_boundary_call.get_or_insert((machine.id, op.id));
                    *mask = MaskState::MayUnmasked;
                    *enables_interrupts = true;
                    def_stores.clear();
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                        for (held_lock, _) in held.iter() {
                            all_unmasked.push((held_lock.clone(), machine.id, op.id));
                        }
                    }
                }
                let (may_diverge, may_crash) = match boundary_row {
                    Some(row) => (
                        !row.unconditional_termination,
                        !row.crash_routes.is_empty()
                            || row.completion
                                != semantic_vocabulary::BoundaryCompletion::NormalReturn,
                    ),
                    None => (true, true),
                };
                return (may_diverge, may_crash);
            }
        }
        (false, false)
    }

    pub(in super::super) fn apply_cleanups(
        &mut self,
        actions: &[TerminalAffineCleanupAction],
        places: &Facts<PlaceId, LockBinding>,
        caller_machine: MachineId,
        caller_operation: OperationId,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
        mask: &mut MaskState,
        enables_interrupts: &mut bool,
        all_acquires: &mut Vec<LockResource>,
        all_constraints: &mut Vec<LockOrderEdge<LockResource>>,
        all_unmasked: &mut Vec<(LockResource, MachineId, OperationId)>,
        events: &mut Vec<ProtocolEvent<LockResource>>,
        unknown_while_holding: &mut Option<(MachineId, OperationId)>,
        unknown_call: &mut Option<(MachineId, OperationId)>,
        opaque_boundary_call: &mut Option<(MachineId, OperationId)>,
        unresolved_binding: &mut Option<PrivateWaitFailure>,
        spin_state: &mut ObservedSpinState,
        callee_prepares_workers: &mut bool,
    ) -> bool {
        let mut any_may_fail = false;
        for action in actions {
            let TerminalAffineCleanupAction::InvokeOwned(invocation) = action else {
                continue;
            };
            let action_prev_len = events.len();
            let mut this_may_fail = declared_callee_may_crash(
                self.module,
                TargetMachineCallable::Machine(invocation.cleanup_machine),
            );
            let Some(binding) = places.get(&invocation.subject.place) else {
                if let Some(destructor) = self.summarize_machine(invocation.cleanup_machine, *mask)
                {
                    if destructor
                        .summary
                        .observed_atomics
                        .as_ref()
                        .is_none_or(|subjects| !subjects.is_empty())
                    {
                        spin_state.mark_unknown_observation();
                    }
                    this_may_fail |= destructor.summary.may_diverge || destructor.summary.may_crash;
                    if destructor.summary.enables_interrupts {
                        *enables_interrupts = true;
                        *mask = MaskState::MayUnmasked;
                        for (held_lock, _) in held.iter() {
                            all_unmasked.push((
                                held_lock.clone(),
                                caller_machine,
                                caller_operation,
                            ));
                        }
                    }
                    if destructor.summary.prepares_workers {
                        *callee_prepares_workers = true;
                    }
                    if destructor.summary.has_lock_behavior()
                        || destructor.summary.nonformal_wait.is_some()
                        || destructor.summary.prepares_workers
                    {
                        unresolved_binding.get_or_insert(PrivateWaitFailure {
                            machine: caller_machine,
                            operation: caller_operation,
                            cause: ProgressFailure::Unproved,
                        });
                        spin_state.mark_non_interrupt_unresolved();
                    }
                    if destructor.summary.unknown_call.is_some() {
                        unknown_call.get_or_insert((caller_machine, caller_operation));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                        }
                    }
                    if destructor.summary.opaque_boundary_call.is_some() {
                        opaque_boundary_call.get_or_insert((caller_machine, caller_operation));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                        }
                    }
                    if destructor.summary.unknown_while_holding.is_some()
                        || (this_may_fail && !held.is_empty())
                    {
                        unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                    }
                } else {
                    this_may_fail = true;
                    spin_state.mark_unknown_observation();
                    unknown_call.get_or_insert((caller_machine, caller_operation));
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                        for (held_lock, _) in held.iter() {
                            all_unmasked.push((
                                held_lock.clone(),
                                caller_machine,
                                caller_operation,
                            ));
                        }
                    }
                    def_stores.clear();
                    *mask = MaskState::MayUnmasked;
                    *enables_interrupts = true;
                }
                any_may_fail |= this_may_fail;
                continue;
            };
            if let LockBinding::Record {
                guard: Some(guard), ..
            } = binding
                && guard.cleanup == invocation.cleanup_machine
            {
                let held_before_call = !held.is_empty();
                for (resource, scalar) in &guard.cleanup_stores {
                    apply_store_to_targets(resource, *scalar, held, def_stores);
                    for lock in resource.resources() {
                        events.push(ProtocolEvent::WriteSignal {
                            subject: lock.clone(),
                            value: *scalar,
                            guaranteed: !any_may_fail && resource.exact().is_some(),
                        });
                    }
                }
                if this_may_fail && (held_before_call || !held.is_empty()) {
                    unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                }
            } else if let Some(destructor) =
                self.summarize_machine(invocation.cleanup_machine, *mask)
            {
                let held_before_call = !held.is_empty();
                this_may_fail |= destructor.summary.may_diverge || destructor.summary.may_crash;
                let subject_arg = [StructuralArgument {
                    place: invocation.subject.place,
                    path: invocation.subject.path.clone(),
                    access: terminal_psi::StructuralAccess::Owned,
                }];
                spin_state.merge_callee_observations(&destructor.summary, &subject_arg, places);
                if let Err(failure) = apply_callee_summary(
                    &destructor.summary,
                    &subject_arg,
                    places,
                    caller_machine,
                    caller_operation,
                    held,
                    def_stores,
                    mask,
                    enables_interrupts,
                    all_acquires,
                    all_constraints,
                    all_unmasked,
                    events,
                ) {
                    unresolved_binding.get_or_insert(failure);
                    spin_state.mark_non_interrupt_unresolved();
                }
                if destructor.summary.prepares_workers {
                    *callee_prepares_workers = true;
                    unresolved_binding.get_or_insert(PrivateWaitFailure {
                        machine: caller_machine,
                        operation: caller_operation,
                        cause: ProgressFailure::Unproved,
                    });
                    spin_state.mark_non_interrupt_unresolved();
                }
                if destructor.summary.unknown_call.is_some() {
                    unknown_call.get_or_insert((caller_machine, caller_operation));
                    if held_before_call || !held.is_empty() {
                        unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                    }
                }
                if destructor.summary.opaque_boundary_call.is_some() {
                    opaque_boundary_call.get_or_insert((caller_machine, caller_operation));
                    if held_before_call || !held.is_empty() {
                        unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                    }
                }
                if destructor.summary.unknown_while_holding.is_some()
                    || (this_may_fail && (held_before_call || !held.is_empty()))
                {
                    unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                }
            } else {
                this_may_fail = true;
                spin_state.mark_unknown_observation();
                unknown_call.get_or_insert((caller_machine, caller_operation));
                if !held.is_empty() {
                    unknown_while_holding.get_or_insert((caller_machine, caller_operation));
                    for (held_lock, _) in held.iter() {
                        all_unmasked.push((held_lock.clone(), caller_machine, caller_operation));
                    }
                }
                def_stores.clear();
                *mask = MaskState::MayUnmasked;
                *enables_interrupts = true;
            }
            if any_may_fail {
                for ev in &mut events[action_prev_len..] {
                    if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                        *guaranteed = false;
                    }
                }
            }
            any_may_fail |= this_may_fail;
        }
        any_may_fail
    }

    pub(super) fn returned_references(
        &self,
        machine: &TerminalMachine,
    ) -> Vec<ReturnedLockReference> {
        let Some(result) = machine.result.structural() else {
            return Vec::new();
        };
        result
            .reference_sources
            .iter()
            .map(|field| {
                let sources = field
                    .sources
                    .iter()
                    .map(|origin| {
                        LockSubject::from_returned_source(self.module, machine, origin.parameter()?)
                    })
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default();
                ReturnedLockReference {
                    field: field.path.clone(),
                    sources,
                }
            })
            .collect()
    }

    pub(in super::super) fn extract_returned_guard(
        &mut self,
        machine: &TerminalMachine,
    ) -> Option<ReturnedGuardLock> {
        let guard = crate::synchronization::private_cells::guard_locks(
            self.module,
            machine.id,
            self.boundary,
        )?;
        let cleanup_stores: Vec<(LockSubject, Scalar)> = guard
            .cleanup_writes
            .iter()
            .filter_map(|write| {
                let subject = LockSubject::from_spin_subject(&write.subject)?;
                let scalar = write.value.literal()?;
                Some((subject, scalar))
            })
            .collect();
        if cleanup_stores.is_empty() {
            return None;
        }
        Some(ReturnedGuardLock {
            cleanup: guard.cleanup,
            cleanup_stores,
        })
    }
}
