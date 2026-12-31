// Full-module token-flow body traversal, task spawning, and inter-procedural call analysis.

use super::super::*;
use super::{
    Analysis, CoreOperation, Occupancy, OriginArena, OriginHandle, SYNC_LINEAR_POOL, State,
    SyncLinearArena, TaskBoundary, carries_token, kind, location_body, owner, root,
    start_outcome_task_path, task_boundary, task_worker,
};
use semantic_vocabulary::{CrashCause, Termination};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralPathSegment, StructuralTypeShape,
    TargetMachineCallable as Target, TerminalMachine, Terminator,
};

impl<F: Fn(BoundaryMachineId) -> Option<TokenCall>> Analysis<'_, F> {
    fn body(&self, machine: &TerminalMachine) -> TokenSummary {
        if self.token_free_module {
            return self.body_token_free(machine);
        }
        let mut summary = TokenSummary {
            inputs: machine.structural_parameters.len(),
            ..Default::default()
        };
        let machine_slot = self.slots.slot(machine.id).expect("checked machine");
        if let Some(primitive) = self.machines[machine_slot].core_op {
            let payload_carries_token = machine
                .structural_parameters
                .iter()
                .skip(1)
                .any(|parameter| self.carries_token(parameter.structural_type));
            let action = match primitive {
                CoreOperation::Acquire => {
                    Action::Wait(WaitTarget::new(ResourceRole::Lock, root(0)))
                }
                CoreOperation::AcquirePermit => {
                    Action::Wait(WaitTarget::new(ResourceRole::Permit, root(0)))
                }
                CoreOperation::Wait => {
                    Action::Wait(WaitTarget::new(ResourceRole::Obligation, root(0)))
                }
                CoreOperation::Receive => {
                    Action::Wait(WaitTarget::new(ResourceRole::ChannelSender, root(0)))
                }
                CoreOperation::Send | CoreOperation::Fulfill | CoreOperation::TrySend
                    if payload_carries_token =>
                {
                    Action::Store
                }
                CoreOperation::Send => {
                    Action::Wait(WaitTarget::new(ResourceRole::ChannelReceiver, root(0)))
                }
                CoreOperation::TryReceive
                | CoreOperation::Release
                | CoreOperation::ReleasePermit
                | CoreOperation::Fulfill
                | CoreOperation::Close
                | CoreOperation::CloseReceiver
                | CoreOperation::Oneshot
                | CoreOperation::Channel
                | CoreOperation::TrySend => Action::Local,
            };
            summary.sites.push(Snapshot {
                machine: machine.id,
                operation: location_body(
                    crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
                        self.module,
                        machine,
                    ),
                ),
                action,
                live: Vec::new(),
                spawned: false,
            });
            return summary;
        }
        let mut arena = crate::machine_arena::MachineSemanticArena::acquire(&SYNC_LINEAR_POOL);
        let SyncLinearArena {
            pool,
            join_scratch,
            work_state,
            outgoing_state,
            entries,
            entry_seen,
            pending,
            actual_keys,
            ..
        } = &mut *arena;
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
            self.module,
            machine,
        );
        let block_count = body.len();
        if entries.len() < block_count {
            entries.resize_with(block_count, State::default);
        }
        entry_seen.clear_and_resize(block_count);
        let entry = body.block_slot(machine.entry).expect("checked entry");
        let initial = &mut entries[entry];
        initial.clear();
        for (index, input) in machine.structural_parameters.iter().enumerate() {
            let input_root = OriginHandle::Root(index);
            initial.bind(input.place, input_root);
            let kinds = self.token_kinds(input.structural_type);
            if !kinds.is_empty() {
                initial.push_tokens(input.place, kinds, input_root);
            }
        }
        if !initial.live.is_empty() {
            summary.sites.push(initial.snapshot(
                pool,
                machine.id,
                location_body(body),
                Action::Local,
            ));
        }
        entry_seen.mark(entry as u32);
        let dominators = (machine.termination == Termination::NoGuarantee
            && machine.ranked_scc.is_none())
        .then(|| crate::control_graph::dominators_body(machine, body));
        pending.push(entry);
        while let Some(slot) = pending.pop() {
            let block = body.block_at(slot);
            debug_assert!(entry_seen.is_marked(slot as u32));
            work_state.copy_from(&entries[slot]);
            let state = &mut *work_state;
            let mut at = location_body(body);
            for operation in &block.operations {
                at = operation.id;
                let result = operation.result.as_structural();
                let mut origin = None;
                if let Some(call) = operation.declared_invocation() {
                    self.arguments_keys_into(
                        pool,
                        machine_slot,
                        machine,
                        state,
                        call.structural_arguments,
                        actual_keys,
                    );
                    let actuals = actual_keys.as_slice();
                    if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(result) = result
                        && let Some(arguments) = actuals.first()
                        && matches!(
                            boundary.declaration.as_ref().map(|decl| decl.execution),
                            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                language_core::sealed_intrinsics::ActivationOperation::Prepare
                            ))
                        )
                        && let Ok(prepared) =
                            crate::calls::owned_activation::prepare_shape(self.module, boundary)
                    {
                        let key =
                            self.project(pool, machine_slot, machine, state, result.place, &[]);
                        let mut key_path = pool.materialize(key);
                        key_path
                            .path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Case(
                                prepared.ready,
                            ));
                        key_path
                            .path
                            .push(terminal_psi::ResolvedStructuralPathSegment::Field(
                                prepared.owner,
                            ));
                        let key = pool.intern(key_path);
                        state.bind_field(pool, key, *arguments);
                    }
                    let result_kinds =
                        result.map_or(&[][..], |output| self.token_kinds(output.structural_type));
                    let result_kind = result_kinds.first().copied();
                    let input = call.structural_arguments.first().and_then(|arg| {
                        let root = machine.structural_place_type(arg.place)?;
                        let value_type = crate::runtime_structural_path_tip(
                            self.module.types.structural_types.iter(),
                            root,
                            &arg.path,
                        )?;
                        let identity = if let StructuralTypeShape::Reference { referent, .. } =
                            value_type.shape
                        {
                            referent
                        } else {
                            value_type.id
                        };
                        owner(self.module, identity)
                    });
                    let callee_core = match call.callee {
                        Target::Machine(callee) => self.core_operation(callee),
                        Target::Boundary(_) => None,
                    };
                    let acquiring = matches!(
                        (input, result_kind),
                        (Some("toolchain::Lock"), Some(Kind::Guard))
                            | (Some("toolchain::PermitPool"), Some(Kind::Permit))
                    );
                    let payload_carries_token =
                        call.structural_arguments.iter().skip(1).any(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|value_type| self.carries_token(value_type))
                        });
                    let first_actual = actuals.first().copied().unwrap_or(OriginHandle::Unknown);
                    if let Some(primitive) = callee_core {
                        match primitive {
                            CoreOperation::Channel => {
                                state.set_occupancy(pool, first_actual, Occupancy::KnownEmpty);
                            }
                            CoreOperation::Send => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                match state.get_occupancy(pool, first_actual) {
                                    Occupancy::KnownEmpty => {
                                        // Known available capacity: no wait edge, but `blocks?`
                                        // still forbids calling while `InterruptMaskGuard` is held.
                                        summary.sites.push(state.snapshot(
                                            pool,
                                            machine.id,
                                            at,
                                            Action::Block,
                                        ));
                                        state.set_occupancy(
                                            pool,
                                            first_actual,
                                            Occupancy::KnownFull,
                                        );
                                    }
                                    Occupancy::KnownFull | Occupancy::Unknown => {
                                        let mut wait_site = state.snapshot(
                                            pool,
                                            machine.id,
                                            at,
                                            Action::Wait(WaitTarget::new(
                                                ResourceRole::ChannelReceiver,
                                                pool.materialize(first_actual),
                                            )),
                                        );
                                        wait_site.record_paired_channel_slots();
                                        summary.sites.push(wait_site);
                                        state.degrade_occupancy_for(pool, first_actual);
                                    }
                                }
                            }
                            CoreOperation::Receive => {
                                match state.get_occupancy(pool, first_actual) {
                                    Occupancy::KnownFull => {
                                        summary.sites.push(state.snapshot(
                                            pool,
                                            machine.id,
                                            at,
                                            Action::Block,
                                        ));
                                        state.set_occupancy(
                                            pool,
                                            first_actual,
                                            Occupancy::KnownEmpty,
                                        );
                                    }
                                    Occupancy::KnownEmpty | Occupancy::Unknown => {
                                        let mut wait_site = state.snapshot(
                                            pool,
                                            machine.id,
                                            at,
                                            Action::Wait(WaitTarget::new(
                                                ResourceRole::ChannelSender,
                                                pool.materialize(first_actual),
                                            )),
                                        );
                                        wait_site.record_paired_channel_slots();
                                        summary.sites.push(wait_site);
                                        state.degrade_occupancy_for(pool, first_actual);
                                    }
                                }
                            }
                            CoreOperation::TrySend => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                                state.degrade_occupancy_for(pool, first_actual);
                            }
                            CoreOperation::TryReceive
                            | CoreOperation::Close
                            | CoreOperation::CloseReceiver => {
                                state.degrade_occupancy_for(pool, first_actual);
                            }
                            CoreOperation::Acquire => {
                                summary.sites.push(state.snapshot(
                                    pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Lock,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::AcquirePermit => {
                                summary.sites.push(state.snapshot(
                                    pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Permit,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::Wait => {
                                summary.sites.push(state.snapshot(
                                    pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::Obligation,
                                        pool.materialize(first_actual),
                                    )),
                                ));
                            }
                            CoreOperation::Fulfill => {
                                if payload_carries_token {
                                    summary.sites.push(state.snapshot(
                                        pool,
                                        machine.id,
                                        at,
                                        Action::Store,
                                    ));
                                }
                            }
                            CoreOperation::Release
                            | CoreOperation::ReleasePermit
                            | CoreOperation::Oneshot => {
                                // Non-blocking lifecycle operations; token custody is tracked via
                                // structural argument/result movement below.
                            }
                        }
                    } else if let Target::Boundary(slot) = call.callee
                        && let Some(boundary) = self.module.boundary_machine(slot)
                        && let Some(kind) = task_boundary(self.module, boundary)
                    {
                        match kind {
                            TaskBoundary::Start | TaskBoundary::TryStart => {
                                if let Some(worker) = task_worker(self.module, boundary)
                                    && let Some(completion_root) = self.task_completion_root(worker)
                                {
                                    let pool_root_key =
                                        actuals.first().copied().unwrap_or(OriginHandle::Unknown);
                                    let pool_root = pool.materialize(pool_root_key);
                                    let worker_actuals = self
                                        .materialize_keys(pool, actuals.get(1..).unwrap_or(&[]));
                                    let completion_key = pool.intern(completion_root.clone());
                                    let _caller_snap =
                                        state.snapshot(pool, machine.id, at, Action::Local);
                                    self.spawn_task(
                                        pool,
                                        state,
                                        summary.inputs,
                                        &mut summary,
                                        _caller_snap,
                                        worker,
                                        &completion_root,
                                        &pool_root,
                                        &worker_actuals,
                                    );
                                    state.bind_task_pool(completion_key, pool_root_key);
                                    if kind == TaskBoundary::Start {
                                        origin = Some(completion_key);
                                    } else if let Some(result) = result
                                        && let Some((started_case, task_field)) =
                                            start_outcome_task_path(
                                                self.module,
                                                result.structural_type,
                                            )
                                    {
                                        let base = self.project(
                                            pool,
                                            machine_slot,
                                            machine,
                                            state,
                                            result.place,
                                            &[],
                                        );
                                        let mut key_path = pool.materialize(base);
                                        key_path.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Case(
                                                started_case,
                                            ),
                                        );
                                        key_path.path.push(
                                            terminal_psi::ResolvedStructuralPathSegment::Field(
                                                task_field,
                                            ),
                                        );
                                        let key = pool.intern(key_path);
                                        state.bind_field(pool, key, completion_key);
                                    }
                                } else {
                                    summary.sites.push(state.snapshot(
                                        pool,
                                        machine.id,
                                        at,
                                        Action::Unknown,
                                    ));
                                }
                                {
                                    let _cs = state.snapshot(pool, machine.id, at, Action::Local);
                                    let _ma = self.materialize_keys(pool, actuals);
                                    self.call(pool, state, &mut summary, _cs, call.callee, &_ma);
                                }
                            }
                            TaskBoundary::Finish => {
                                let task_origin = pool.materialize(first_actual);
                                let pool_origin = state
                                    .lookup_task_pool(first_actual)
                                    .map(|key| pool.materialize(key))
                                    .unwrap_or_else(|| {
                                        if task_origin
                                            .root
                                            .is_some_and(|index| index < summary.inputs)
                                        {
                                            task_origin.clone()
                                        } else {
                                            unknown()
                                        }
                                    });
                                summary.sites.push(state.snapshot(
                                    pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::TaskCompletion,
                                        task_origin,
                                    )),
                                ));
                                summary.sites.push(state.snapshot(
                                    pool,
                                    machine.id,
                                    at,
                                    Action::Wait(WaitTarget::new(
                                        ResourceRole::WorkerCapacity,
                                        pool_origin,
                                    )),
                                ));
                                {
                                    let _cs = state.snapshot(pool, machine.id, at, Action::Local);
                                    let _ma = self.materialize_keys(pool, actuals);
                                    self.call(pool, state, &mut summary, _cs, call.callee, &_ma);
                                }
                            }
                            TaskBoundary::RequestCancel => {
                                let _cs = state.snapshot(pool, machine.id, at, Action::Local);
                                let _ma = self.materialize_keys(pool, actuals);
                                self.call(pool, state, &mut summary, _cs, call.callee, &_ma);
                            }
                        }
                        for path in actuals {
                            state.degrade_occupancy_for(pool, *path);
                        }
                    } else {
                        let first_owned = call
                            .structural_arguments
                            .first()
                            .is_some_and(|arg| arg.access == StructuralAccess::Owned);
                        let synthetic_wait_role = match (input, result_kind) {
                            (Some("toolchain::Lock"), Some(Kind::Guard)) => {
                                Some(ResourceRole::Lock)
                            }
                            (Some("toolchain::PermitPool"), Some(Kind::Permit)) => {
                                Some(ResourceRole::Permit)
                            }
                            (Some("toolchain::Await"), _) => Some(ResourceRole::Obligation),
                            (Some("toolchain::ChannelReceiver"), _) if !first_owned => {
                                Some(ResourceRole::ChannelSender)
                            }
                            _ => None,
                        };
                        if matches!(
                            input,
                            Some("toolchain::ChannelSender" | "toolchain::Obligation")
                        ) && payload_carries_token
                        {
                            summary
                                .sites
                                .push(state.snapshot(pool, machine.id, at, Action::Store));
                        }
                        if let Some(role) = synthetic_wait_role {
                            let mut wait_site = state.snapshot(
                                pool,
                                machine.id,
                                at,
                                Action::Wait(WaitTarget::new(role, pool.materialize(first_actual))),
                            );
                            wait_site.record_paired_channel_slots();
                            summary.sites.push(wait_site);
                        }
                        {
                            let _cs = state.snapshot(pool, machine.id, at, Action::Local);
                            let _ma = self.materialize_keys(pool, actuals);
                            self.call(pool, state, &mut summary, _cs, call.callee, &_ma);
                        }
                        if let Target::Machine(callee_id) = call.callee
                            && let Some(callee_summary) = self
                                .slots
                                .slot(callee_id)
                                .and_then(|slot| self.machines[slot].summary.as_ref())
                            && let Some(returned) = &callee_summary.returned_origin
                        {
                            let materialized_actuals = self.materialize_keys(pool, actuals);
                            let mapped_origin = Self::substitute_path(
                                pool,
                                state,
                                callee_summary.inputs,
                                &materialized_actuals,
                                false,
                                returned,
                            );
                            let mapped_origin_key = pool.intern(mapped_origin);
                            if let Some(returned_pool) = &callee_summary.returned_task_pool {
                                let mapped_pool = Self::substitute_path(
                                    pool,
                                    state,
                                    callee_summary.inputs,
                                    &materialized_actuals,
                                    false,
                                    returned_pool,
                                );
                                let mapped_pool_key = pool.intern(mapped_pool);
                                state.bind_task_pool(mapped_origin_key, mapped_pool_key);
                            }
                            origin = Some(mapped_origin_key);
                        }
                        // Passing either channel endpoint or its slot to any non-core
                        // callable (helper, callback, spawn, boundary) can mutate or
                        // share occupancy concurrently; degrade its local summary.
                        for path in actuals {
                            state.degrade_occupancy_for(pool, *path);
                        }
                    }
                    for argument in call.structural_arguments {
                        state.consume(self, machine, argument);
                    }
                    if origin.is_none()
                        && (!result_kinds.is_empty()
                            || result.is_some_and(|output| {
                                self.is_task_type(output.structural_type)
                                    || matches!(
                                        self.module
                                            .structural_type(output.structural_type)
                                            .map(|value_type| &value_type.shape),
                                        Some(StructuralTypeShape::Reference { .. })
                                    )
                            }))
                    {
                        origin = Some(if acquiring || matches!(input, Some("toolchain::Slot")) {
                            first_actual
                        } else {
                            OriginHandle::Unknown
                        });
                    }
                } else if let Some(call) = operation.kind.callable_invocation() {
                    self.arguments_keys_into(
                        pool,
                        machine_slot,
                        machine,
                        state,
                        call.structural_arguments,
                        actual_keys,
                    );
                    let actuals = actual_keys.as_slice();
                    if let Some(callbacks) = self.callbacks(machine, operation) {
                        for callback in callbacks {
                            let first = summary.sites.len();
                            {
                                let _cs = state.snapshot(pool, machine.id, at, Action::Local);
                                let _ma = self.materialize_keys(pool, actuals);
                                self.call(
                                    pool,
                                    state,
                                    &mut summary,
                                    _cs,
                                    Target::Machine(callback),
                                    &_ma,
                                );
                            }
                            for site in &mut summary.sites[first..] {
                                if let Action::Wait(wait) = &site.action {
                                    site.action = Action::Callback(wait.clone());
                                }
                            }
                        }
                    } else if self.pure_callback_contract(call.contract, !state.live.is_empty())
                        && call.structural_arguments.iter().all(|argument| {
                            machine
                                .structural_place_type(argument.place)
                                .is_some_and(|value_type| !self.carries_token(value_type))
                        })
                    {
                        // Verified pure callback contract cannot wait, block, suspend,
                        // crash recoverably, or manipulate synchronization tokens.
                    } else {
                        summary
                            .sites
                            .push(state.snapshot(pool, machine.id, at, Action::Unknown));
                    }
                    for path in actuals {
                        state.degrade_occupancy_for(pool, *path);
                    }
                    for argument in call.structural_arguments {
                        state.consume(self, machine, argument);
                    }
                } else if let OperationKind::EstablishReference { source, .. }
                | OperationKind::MoveStructuralValue { source } = &operation.kind
                {
                    origin = Some(self.project(
                        pool,
                        machine_slot,
                        machine,
                        state,
                        source.place,
                        &source.path,
                    ));
                    state.consume(self, machine, source);
                } else if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
                    origin = Some(self.project(pool, machine_slot, machine, state, *source, path));
                } else if let OperationKind::MoveStructuralField { source, path, .. } =
                    &operation.kind
                {
                    origin = Some(self.project(pool, machine_slot, machine, state, *source, path));
                    if let Some(output) = result {
                        let moved_kinds = self.token_kinds(output.structural_type);
                        if !moved_kinds.is_empty() {
                            state.live.retain(|(place, held)| {
                                place != source || !moved_kinds.contains(&held.kind)
                            });
                        }
                    }
                } else if let OperationKind::DecomposeStructuralValue { subject } = &operation.kind
                {
                    state.consume(self, machine, subject);
                } else if let OperationKind::StoreStructuralField {
                    value,
                    destination,
                    path,
                    field,
                    ..
                } = &operation.kind
                {
                    if (state.live.iter().any(|(place, _)| *place == value.place)
                        || machine
                            .structural_place_type(value.place)
                            .is_some_and(|value_type| self.carries_token(value_type)))
                        && (machine.structural_parameter(*destination).is_some()
                            || path.contains(&StructuralPathSegment::Referent))
                    {
                        let escaped = self.project(
                            pool,
                            machine_slot,
                            machine,
                            state,
                            value.place,
                            &value.path,
                        );
                        state.degrade_occupancy_for(pool, escaped);
                        summary
                            .sites
                            .push(state.snapshot(pool, machine.id, at, Action::Store));
                    } else if path.is_empty()
                        && field.is_none()
                        && value.access == StructuralAccess::Owned
                    {
                        // Initializing a local moves the debt from the temporary.
                        let resource = self.project(
                            pool,
                            machine_slot,
                            machine,
                            state,
                            value.place,
                            &value.path,
                        );
                        state.consume(self, machine, value);
                        state.bind(*destination, resource);
                        if let Some(dest_type) = machine.structural_place_type(*destination) {
                            let dest_kinds = self.token_kinds(dest_type);
                            if !dest_kinds.is_empty() {
                                state.live.retain(|(place, _)| place != destination);
                                state.push_tokens(*destination, dest_kinds, resource);
                            }
                        }
                    } else {
                        let stored = self.project(
                            pool,
                            machine_slot,
                            machine,
                            state,
                            value.place,
                            &value.path,
                        );
                        state.degrade_occupancy_for(pool, stored);
                    }
                } else if let OperationKind::EstablishRecord { fields } = &operation.kind
                    && let Some(record) = result
                {
                    for field in fields {
                        if let Some(argument) = field.value.as_structural() {
                            let key =
                                self.project(pool, machine_slot, machine, state, record.place, &[]);
                            let key = pool.push_segment(
                                key,
                                terminal_psi::ResolvedStructuralPathSegment::Field(field.field),
                            );
                            let value = self.project(
                                pool,
                                machine_slot,
                                machine,
                                state,
                                argument.place,
                                &argument.path,
                            );
                            state.degrade_occupancy_for(pool, value);
                            state.bind_field(pool, key, value);
                        }
                    }
                } else if matches!(operation.kind, OperationKind::TrappingInteger { .. }) {
                    summary
                        .sites
                        .push(state.snapshot(pool, machine.id, at, Action::Crash));
                }
                if operation.suspension_crossing.is_some() {
                    summary
                        .sites
                        .push(state.snapshot(pool, machine.id, at, Action::Suspend));
                }
                if let Some(result) = result {
                    if !matches!(operation.kind, OperationKind::EstablishStructuralLocal {}) {
                        let kinds = self.token_kinds(result.structural_type);
                        if !kinds.is_empty() {
                            let resource = origin.unwrap_or(OriginHandle::Unknown);
                            state.push_tokens(result.place, kinds, resource);
                            summary
                                .sites
                                .push(state.snapshot(pool, machine.id, at, Action::Local));
                        }
                    }
                    if let Some(origin) = origin {
                        state.bind(result.place, origin);
                    }
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                let terminator_snap = state.snapshot(pool, machine.id, at, Action::Local);
                self.arguments_keys_into(
                    pool,
                    machine_slot,
                    machine,
                    state,
                    call.structural_arguments,
                    actual_keys,
                );
                let terminator_args = self.materialize_keys(pool, actual_keys);
                self.call(
                    pool,
                    state,
                    &mut summary,
                    terminator_snap,
                    call.callee,
                    &terminator_args,
                );
            }
            if let Terminator::Crash { cause, .. } = block.terminator {
                summary.sites.push(state.snapshot(
                    pool,
                    machine.id,
                    at,
                    match cause {
                        CrashCause::Trap => Action::Crash,
                        CrashCause::Abort => Action::Abort,
                    },
                ));
            }
            let cleanup =
                |pool: &mut OriginArena,
                 actual_keys: &mut Vec<OriginHandle>,
                 summary: &mut TokenSummary,
                 actions: &[terminal_psi::TerminalAffineCleanupAction]| {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                            action
                        {
                            let cleanup_snap = state.snapshot(pool, machine.id, at, Action::Local);
                            self.arguments_keys_into(
                                pool,
                                machine_slot,
                                machine,
                                state,
                                std::slice::from_ref(&invocation.subject),
                                actual_keys,
                            );
                            let cleanup_args = self.materialize_keys(pool, actual_keys);
                            self.call(
                                pool,
                                state,
                                summary,
                                cleanup_snap,
                                Target::Machine(invocation.cleanup_machine),
                                &cleanup_args,
                            );
                        }
                    }
                };
            if let Terminator::ReturnStructural { source, .. } = &block.terminator {
                let returned = self.project(pool, machine_slot, machine, state, *source, &[]);
                let returned_pool = state.lookup_task_pool(returned);
                let returned_path = pool.materialize(returned);
                if self.is_task_completion_root(&returned_path) || returned_pool.is_some() {
                    match &mut summary.returned_origin {
                        Some(prior) if prior != &returned_path => *prior = unknown(),
                        Some(_) => {}
                        None => summary.returned_origin = Some(returned_path),
                    }
                    if let Some(task_pool) = returned_pool {
                        let task_pool_path = pool.materialize(task_pool);
                        match &mut summary.returned_task_pool {
                            Some(prior) if prior != &task_pool_path => *prior = unknown(),
                            Some(_) => {}
                            None => summary.returned_task_pool = Some(task_pool_path),
                        }
                    } else if let Some(prior) = &mut summary.returned_task_pool {
                        *prior = unknown();
                    }
                }
            }
            if let Terminator::Return {
                cleanup_actions, ..
            }
            | Terminator::ReturnUnit {
                cleanup_actions, ..
            }
            | Terminator::ReturnStructural {
                cleanup_actions, ..
            } = &block.terminator
            {
                cleanup(pool, actual_keys, &mut summary, cleanup_actions);
            }
            for edge in crate::control_graph::forwarded_bindings(&block) {
                let target = edge.target;
                let arguments = edge.structural_arguments;
                cleanup(pool, actual_keys, &mut summary, edge.cleanup_actions);
                let next = body.block_slot(target).expect("checked successor");
                outgoing_state.copy_from(state);
                for (argument, parameter) in
                    arguments.iter().zip(body.block_structural_parameters(next))
                {
                    let resource = self.project(
                        pool,
                        machine_slot,
                        machine,
                        state,
                        argument.place,
                        &argument.path,
                    );
                    outgoing_state.consume(self, machine, argument);
                    outgoing_state.bind(parameter.place, resource);
                    let kinds = self.token_kinds(parameter.structural_type);
                    if !kinds.is_empty() {
                        outgoing_state.push_tokens(parameter.place, kinds, resource);
                    }
                }
                if dominators
                    .as_ref()
                    .is_some_and(|tree| tree.dominates(target, block.id))
                {
                    summary.sites.push(outgoing_state.snapshot(
                        pool,
                        machine.id,
                        at,
                        Action::BackEdge,
                    ));
                }
                if entry_seen.is_marked(next as u32) {
                    if !entries[next].join(pool, join_scratch, outgoing_state) {
                        continue;
                    }
                } else {
                    entries[next].copy_from(outgoing_state);
                    entry_seen.mark(next as u32);
                }
                pending.push(next);
            }
        }
        summary
    }

    pub(super) fn callees(&self, slot: BoundaryMachineId) -> Result<Vec<MachineId>, &'static str> {
        let boundary = self
            .module
            .boundary_machine(slot)
            .ok_or("missing synchronization boundary")?;
        if let Some(worker) = crate::calls::owned_activation::step_worker(self.module, boundary)? {
            return Ok(vec![worker]);
        }
        Ok(match (self.resolve)(slot) {
            Some(TokenCall::Local(machine)) => vec![machine],
            Some(TokenCall::PendingProvider) => {
                crate::descriptor_results::selected_checked_provider_bodies(self.module, boundary)
                    .unwrap_or_default()
            }
            None | Some(TokenCall::Imported(_) | TokenCall::UnresolvedImport) => Vec::new(),
        })
    }

    fn spawn_task(
        &self,
        pool: &mut OriginArena,
        state: &State,
        caller_inputs: usize,
        output: &mut TokenSummary,
        caller: Snapshot,
        worker: MachineId,
        completion_root: &PlacePath,
        pool_root: &PlacePath,
        worker_actuals: &[PlacePath],
    ) {
        let task_held = [
            Held {
                kind: Kind::TaskCompletion,
                resource: completion_root.clone(),
            },
            Held {
                kind: Kind::WorkerCapacity,
                resource: pool_root.clone(),
            },
        ];
        let Some(summary) = self
            .slots
            .slot(worker)
            .and_then(|slot| self.machines[slot].summary.as_ref())
        else {
            // Recursive spawn cycle (e.g., worker spawns itself directly or
            // mutually recursively). If the worker has no termination guarantee
            // or rank, record an unranked back-edge carrying its TaskCompletion
            // obligation so diverging recursive spawns fail closed.
            let action = match self.module.machine(worker) {
                Some(body)
                    if body.termination == Termination::Terminates || body.ranked_scc.is_some() =>
                {
                    Action::Ranked
                }
                Some(_) => Action::BackEdge,
                None => Action::Unknown,
            };
            output.sites.push(Snapshot {
                machine: caller.machine,
                operation: caller.operation,
                live: task_held.to_vec(),
                action,
                spawned: true,
            });
            return;
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(pool, state, summary.inputs, worker_actuals, false, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(pool, state, caller_inputs, wait.target.clone());
            }
            if !nested.spawned {
                for held in &task_held {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.spawned = true;
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    fn call(
        &self,
        pool: &mut OriginArena,
        state: &State,
        output: &mut TokenSummary,
        caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
    ) {
        self.call_inner(pool, state, output, caller, target, actuals, false);
    }

    fn call_inner(
        &self,
        pool: &mut OriginArena,
        state: &State,
        output: &mut TokenSummary,
        mut caller: Snapshot,
        target: Target,
        actuals: &[PlacePath],
        separate_activation: bool,
    ) {
        let selection = match target {
            Target::Machine(machine) => Some(TokenCall::Local(machine)),
            Target::Boundary(slot) => (self.resolve)(slot),
        };
        let imported = matches!(selection, Some(TokenCall::Imported(_)));
        let summary = match &selection {
            Some(TokenCall::Imported(summary)) => summary.as_ref(),
            Some(TokenCall::Local(machine)) => {
                let Some(summary) = self
                    .slots
                    .slot(*machine)
                    .and_then(|slot| self.machines[slot].summary.as_ref())
                else {
                    caller.action = match self.module.machine(*machine) {
                        Some(body)
                            if body.termination == Termination::Terminates
                                || body.ranked_scc.is_some() =>
                        {
                            Action::Ranked
                        }
                        Some(_) => Action::BackEdge,
                        None => Action::Unknown,
                    };
                    output.sites.push(caller);
                    return;
                };
                summary
            }
            Some(TokenCall::UnresolvedImport) => {
                caller.action = Action::MissingImport;
                output.sites.push(caller);
                return;
            }
            Some(TokenCall::PendingProvider) | None => {
                let Target::Boundary(slot) = target else {
                    unreachable!()
                };
                let Some(boundary) = self.module.boundary_machine(slot) else {
                    caller.action = Action::MissingImport;
                    output.sites.push(caller);
                    return;
                };
                let mut record = |action| {
                    output.sites.push(Snapshot {
                        action,
                        ..caller.clone()
                    })
                };
                let is_internal_park = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::Park
                            | language_core::sealed_intrinsics::ActivationOperation::ParkShared
                            | language_core::sealed_intrinsics::ActivationOperation::ParkMutable
                    ))
                );
                let is_step_worker = matches!(
                    boundary.declaration.as_ref().map(|decl| decl.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::StepFixed
                            | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                            | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
                    ))
                );
                // Record recoverable crash effects before blocking/suspension so
                // `token_wait_dag::verify` reports stranded tokens at the same
                // precedence as single-site crash diagnostics.
                if boundary
                    .crash_routes
                    .iter()
                    .any(|route| route.cause == CrashCause::Trap)
                {
                    record(Action::Crash);
                }
                if let Some(declaration) = &boundary.declaration {
                    if declaration.source.published_may_block {
                        let reaches_wait_wake = self
                            .reaches_wait_wake(&boundary.fixed_service_reach)
                            || self.reaches_wait_wake(&boundary.published_service_ceiling)
                            || boundary
                                .owning_service
                                .is_some_and(|service_id| self.reaches_wait_wake(&[service_id]));
                        if reaches_wait_wake {
                            record(Action::InternalWaitWake);
                        } else {
                            record(Action::Block);
                        }
                    }
                    if is_internal_park {
                        record(Action::InternalPark);
                    } else if declaration.source.published_may_suspend {
                        record(Action::Suspend);
                    }
                }
                // The selected body contributes its waits in addition to the
                // boundary's declared blocking, suspension and crash effects.
                let Ok(bodies) = self.callees(slot) else {
                    record(Action::Unknown);
                    return;
                };
                if !bodies.is_empty() {
                    for body in bodies {
                        self.call_inner(
                            pool,
                            state,
                            output,
                            caller.clone(),
                            Target::Machine(body),
                            actuals,
                            is_step_worker,
                        );
                    }
                    return;
                }
                if selection.is_none()
                    && task_boundary(self.module, boundary).is_none()
                    && boundary.structural_parameters.iter().any(|input| {
                        carries_token(self.module, input.structural_type)
                            && !(kind(self.module, input.structural_type)
                                == Some(Kind::InterruptMaskGuard)
                                && boundary.declaration.as_ref().is_some_and(|declaration| {
                                    declaration.execution
                                        == terminal_psi::CheckedBoundaryExecution::Provider
                                }))
                    })
                {
                    record(Action::Foreign);
                }
                if !boundary.published_synchronous_entries.is_empty() && !caller.live.is_empty() {
                    record(Action::Unknown);
                }
                return;
            }
        };
        for site in &summary.sites {
            let mut nested = site.clone();
            nested.map_paths(|resource| {
                Self::substitute_path(pool, state, summary.inputs, actuals, imported, resource)
            });
            if let Action::Wait(wait) | Action::Callback(wait) = &mut nested.action
                && wait.role == ResourceRole::WorkerCapacity
            {
                wait.target =
                    self.resolve_capacity_target(pool, state, output.inputs, wait.target.clone());
            }
            if imported {
                nested.machine = caller.machine;
                nested.operation = caller.operation;
            }
            // A stepped worker parks its own activation and returns `Parked`
            // synchronously to the scheduler; the scheduler's held tokens stay
            // on the scheduler's stack and do not cross the worker's park.
            // Spawned tasks execute in independent concurrent activations and
            // never inherit the spawner's held stack tokens either.
            let merge_caller_tokens =
                !nested.spawned && !(separate_activation && nested.action == Action::InternalPark);
            if merge_caller_tokens {
                for held in &caller.live {
                    if !nested.live.contains(held) {
                        nested.live.push(held.clone());
                    }
                }
            }
            nested.record_paired_channel_slots();
            if !output.sites.contains(&nested) {
                output.sites.push(nested);
            }
        }
        if !summary.handlers.is_empty() {
            output.handlers.push(unknown());
        }
    }

    pub(super) fn append_root(
        &mut self,
        machine: &TerminalMachine,
        result: &mut TokenSummary,
        handler: bool,
    ) {
        self.build(machine.id);
        let slot = self.slots.slot(machine.id).expect("checked registration");
        let summary = self.machines[slot]
            .summary
            .as_ref()
            .expect("built registration");
        for site in &summary.sites {
            let mut snapshot = site.clone();
            snapshot.record_paired_channel_slots();
            snapshot.map_paths(|path| {
                if path.root.is_some_and(|root| root < summary.inputs) {
                    unknown()
                } else {
                    path.clone()
                }
            });
            if handler && let Action::Wait(wait) | Action::Callback(wait) = &snapshot.action {
                result.handlers.push(wait.target.clone());
            }
            result.sites.push(snapshot);
        }
    }

    pub(super) fn build(&mut self, entry: MachineId) {
        let mut active = vec![false; self.module.machines.len()];
        let mut pending = vec![(entry, false)];
        while let Some((identity, finish)) = pending.pop() {
            // Missing callees produce Unknown at the exact calling site.
            let Some(index) = self.slots.slot(identity) else {
                continue;
            };
            let machine = &self.module.machines[index];
            if self.machines[index].summary.is_some() {
                continue;
            }
            if finish {
                let built = self.body(machine);
                self.machines[index].summary = Some(built);
                active[index] = false;
            } else if !active[index] {
                active[index] = true;
                pending.push((identity, true));
                let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
                    self.module,
                    index,
                );
                body.visit_module_invocation_callees(|callee| pending.push((callee, false)));
                let record_boundary = |boundary_id, pending: &mut Vec<(MachineId, bool)>| {
                    if let Some(boundary) = self.module.boundary_machine(boundary_id)
                        && matches!(
                            task_boundary(self.module, boundary),
                            Some(TaskBoundary::Start | TaskBoundary::TryStart)
                        )
                        && let Some(worker) = task_worker(self.module, boundary)
                    {
                        pending.push((worker, false));
                    }
                    // Failed resolution is reported at the exact site in call().
                    if let Ok(bodies) = self.callees(boundary_id) {
                        pending.extend(bodies.into_iter().map(|callee| (callee, false)));
                    }
                };
                for block_slot in 0..body.len() {
                    for op_index in 0..body.block_op_count(block_slot) {
                        if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                            && !matches!(
                                row.op_tag(),
                                Some(
                                    terminal_psi::machines::body_slab::OpTag::CallMachine
                                        | terminal_psi::machines::body_slab::OpTag::BoundaryCall
                                )
                            )
                        {
                            continue;
                        }
                        let operation = body.op_at(block_slot, op_index);
                        if let Some(callees) = self.callbacks(machine, &operation) {
                            pending.extend(callees.into_iter().map(|callee| (callee, false)));
                        }
                        if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind {
                            record_boundary(*boundary, &mut pending);
                        }
                    }
                    if let Some((_, term_row)) = body.slab_term_row(block_slot)
                        && term_row.term_tag()
                            != Some(terminal_psi::machines::body_slab::TermTag::ExternalCompletion)
                    {
                        continue;
                    }
                    if let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                        &*body.terminator_at(block_slot)
                    {
                        record_boundary(*boundary, &mut pending);
                    }
                }
            }
        }
    }
}
