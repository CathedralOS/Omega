use super::*;

/// Maskable-interrupt state at a CFG point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum MaskState {
    /// Maskable interrupts are disabled on every path reaching this point.
    Masked,
    /// Maskable interrupts may be enabled on at least one path reaching this point.
    MayUnmasked,
}

impl MaskState {
    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Masked, Self::Masked) => Self::Masked,
            _ => Self::MayUnmasked,
        }
    }
}

#[derive(Clone)]
pub(super) struct PreparedWorker {
    pub(super) preparation: (MachineId, OperationId),
    pub(super) entry_machine: MachineId,
    pub(super) arguments: Vec<Option<LockBinding>>,
    pub(super) initial_stores: Vec<(LockResource, Scalar)>,
}

#[derive(Clone)]
pub(super) struct BodyAnalysis {
    pub(super) summary: LockOrderSummary,
    pub(super) all_constraints: Vec<LockOrderEdge<LockResource>>,
    pub(super) prepared_workers: Vec<PreparedWorker>,
}

/// Value of a local place during polynomial-time lock-order dataflow.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum LockBinding {
    /// Direct storage (a formal parameter or local allocation).
    Resource(LockTargets),
    /// A reference/borrow pointing to `LockResource` (dereferenced via `Segment::Referent`).
    Reference(LockTargets),
    /// A struct/record holding field-level reference bindings and optional guard cleanup.
    Record {
        fields: Vec<(Vec<StructuralPathSegment>, LockTargets)>,
        guard: Option<GuardBinding>,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct GuardBinding {
    pub(super) cleanup: MachineId,
    pub(super) cleanup_stores: Vec<(LockTargets, Scalar)>,
}

pub(super) struct Analyzer<'m, 'b, B> {
    module: &'m TerminalModule,
    boundary: &'b B,
    spins: Summaries,
    completed: Facts<(MachineId, MaskState), Option<BodyAnalysis>>,
    visiting: Facts<(MachineId, MaskState), ()>,
    prepared_by_boundary: Facts<BoundaryMachineId, MachineId>,
}

impl<'m, 'b, B: Fn(BoundaryMachineId) -> Option<SelectedCall>> Analyzer<'m, 'b, B> {
    pub(super) fn new(module: &'m TerminalModule, boundary: &'b B) -> Self {
        let mut prepared_by_boundary = Facts::default();
        for demand in &module.execution.task_activation_demands {
            if let TerminalActivationOrigin::Caller(prepared) = demand.origin {
                prepared_by_boundary.insert(prepared.preparation, prepared.entry_machine);
            }
        }
        for row in &module.interfaces.boundary_machines {
            if prepared_by_boundary.get(&row.id).is_some() {
                continue;
            }
            let Some(decl) = row.declaration.as_ref() else {
                continue;
            };
            if decl.execution
                != CheckedBoundaryExecution::OwnedActivation(ActivationOperation::Prepare)
            {
                continue;
            }
            for arg in &decl.method_arguments {
                if let Some(entry_id) = find_machine_by_reach_arg(module, arg) {
                    prepared_by_boundary.insert(row.id, entry_id);
                    break;
                }
            }
        }
        Self {
            module,
            boundary,
            spins: Summaries::default(),
            completed: Facts::default(),
            visiting: Facts::default(),
            prepared_by_boundary,
        }
    }

    pub(super) fn summarize_machine(
        &mut self,
        id: MachineId,
        entry_mask: MaskState,
    ) -> Option<BodyAnalysis> {
        let key = (id, entry_mask);
        if let Some(cached) = self.completed.get(&key) {
            return cached.clone();
        }
        if self.visiting.insert(key, ()).is_some() {
            return None;
        }
        let result = self.compute_machine(id, entry_mask);
        self.visiting.remove(&key);
        self.completed.insert(key, result.clone());
        result
    }

    pub(super) fn compute_machine(
        &mut self,
        id: MachineId,
        entry_mask: MaskState,
    ) -> Option<BodyAnalysis> {
        let machine = self.module.machine(id)?;

        // Check if this machine itself is a primitive exclusive lock acquisition
        // or read-only signal wait spin loop.
        if let Some(wait) = self.spins.get(self.module, id, self.boundary) {
            let first_op = machine
                .blocks
                .iter()
                .flat_map(|b| &b.operations)
                .next()
                .map(|o| o.id);
            if let Some((subject, condition)) = exclusive_acquisition(&wait) {
                let held_while_unmasked = if entry_mask == MaskState::MayUnmasked
                    && let Some(op_id) = first_op
                {
                    vec![(subject.clone(), id, op_id)]
                } else {
                    Vec::new()
                };
                let protocol_events = first_op
                    .map(|op_id| {
                        vec![ProtocolEvent::AcquireLock {
                            subject: subject.clone(),
                            while_value: condition,
                            machine: id,
                            operation: op_id,
                        }]
                    })
                    .unwrap_or_default();
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject, condition)],
                        held_while_unmasked,
                        protocol_events,
                        masks_on_return: entry_mask == MaskState::Masked,
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    prepared_workers: Vec::new(),
                });
            }
            if let Some((subject, while_value)) = signal_wait(&wait)
                && let Some(op_id) = first_op
            {
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject,
                            while_value,
                            held_locks: Vec::new(),
                            machine: id,
                            operation: op_id,
                        }],
                        masks_on_return: entry_mask == MaskState::Masked,
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    prepared_workers: Vec::new(),
                });
            }
        }

        let block_count = machine.blocks.len();
        if block_count == 0 {
            return None;
        }

        // Map BlockId -> dense block index for flat Vec storage.
        let mut block_indices: Facts<BlockId, usize> = Facts::default();
        for (idx, block) in machine.blocks.iter().enumerate() {
            block_indices.insert(block.id, idx);
        }
        let entry_idx = *block_indices.get(&machine.entry)?;

        // All three graph walks must agree on which lock operations can execute.
        let scalar_index = std::cell::OnceCell::new();
        let conditions: Vec<_> = machine
            .blocks
            .iter()
            .map(|block| {
                let Terminator::Conditional { condition, .. } = block.terminator else {
                    return None;
                };
                let index = scalar_index.get_or_init(|| crate::MachineScalarIndex::new(machine));
                match index.constant_value(condition)? {
                    (
                        semantic_vocabulary::ScalarType::Boolean,
                        semantic_vocabulary::IntegerValue::Unsigned(0),
                    ) => Some(false),
                    (
                        semantic_vocabulary::ScalarType::Boolean,
                        semantic_vocabulary::IntegerValue::Unsigned(1),
                    ) => Some(true),
                    _ => None,
                }
            })
            .collect();

        let rpo_order = rpo_reachable_blocks(machine, entry_idx, &conditions, &block_indices);
        let mut visit_order = vec![0; block_count];
        for (position, &block) in rpo_order.iter().enumerate() {
            visit_order[block] = position;
        }

        let mut loop_headers = vec![false; block_count];
        for &i in &rpo_order {
            for edge in crate::control_graph::feasible_bindings(&machine.blocks[i], conditions[i]) {
                if let Some(&target) = block_indices.get(&edge.target)
                    && visit_order[target] <= visit_order[i]
                {
                    loop_headers[target] = true;
                }
            }
        }
        let mut incoming_edges = vec![Vec::new(); block_count];
        // Allocate stable local IDs per (block_idx, op_idx) so revisiting a block
        // in the fixed-point worklist always produces the exact same LockResource ID.
        let mut next_alloc_base = vec![0usize; block_count];
        let mut cursor = 0usize;
        for (idx, block) in machine.blocks.iter().enumerate() {
            next_alloc_base[idx] = cursor;
            cursor += block.operations.len() + 1;
        }

        // Initial place bindings at machine entry.
        let mut entry_places: Facts<PlaceId, LockBinding> = Facts::default();
        for (param_idx, formal) in machine.structural_parameters.iter().enumerate() {
            entry_places.insert(
                formal.place,
                LockBinding::Resource(LockTargets::One(LockResource::formal(
                    param_idx,
                    Vec::new(),
                ))),
            );
        }

        let mut reachable = vec![false; block_count];
        let mut block_held: Vec<Vec<(LockResource, SpinCondition)>> = vec![Vec::new(); block_count];
        let mut block_stores: Vec<Option<Vec<(LockResource, Scalar)>>> = vec![None; block_count];
        let mut block_mask: Vec<Option<MaskState>> = vec![None; block_count];
        let mut block_places: Vec<Facts<PlaceId, LockBinding>> =
            vec![Facts::default(); block_count];
        let mut block_events: Vec<Vec<ProtocolEvent<LockResource>>> = vec![Vec::new(); block_count];

        reachable[entry_idx] = true;
        block_stores[entry_idx] = Some(Vec::new());
        block_mask[entry_idx] = Some(entry_mask);
        block_places[entry_idx] = entry_places;

        let mut worklist = vec![entry_idx];
        let mut in_queue = vec![false; block_count];
        in_queue[entry_idx] = true;

        let mut all_acquires: Vec<LockResource> = Vec::new();
        let mut all_constraints: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut all_unmasked: Vec<(LockResource, MachineId, OperationId)> = Vec::new();
        let mut enables_interrupts = false;
        let mut exit_held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut exit_stores: Option<Vec<(LockResource, Scalar)>> = None;
        let mut exit_mask: Option<MaskState> = None;
        let mut unknown_while_holding: Option<(MachineId, OperationId)> = None;
        let mut unresolved_binding = None;
        let mut unknown_call: Option<(MachineId, OperationId)> = None;
        let mut block_workers = vec![Vec::new(); block_count];
        let mut block_may_crash = vec![false; block_count];

        while let Some(b_idx) = worklist.pop() {
            in_queue[b_idx] = false;
            let block = &machine.blocks[b_idx];
            let prepared_workers = &mut block_workers[b_idx];
            prepared_workers.clear();
            let mut held = block_held[b_idx].clone();
            let mut def_stores = block_stores[b_idx].clone().unwrap_or_default();
            let mut mask = block_mask[b_idx].unwrap_or(entry_mask);
            let mut places = block_places[b_idx].clone();
            let mut scalars: Facts<ValueId, Scalar> = Facts::default();
            let mut events: Vec<ProtocolEvent<LockResource>> = Vec::new();
            let mut may_have_crashed = false;
            let alloc_base = next_alloc_base[b_idx];

            for (op_idx, op) in block.operations.iter().enumerate() {
                if let Some(value) = constant(op) {
                    if let Some(res) = op.result.scalar() {
                        scalars.insert(res.id, value);
                    }
                    continue;
                }

                if let Some(call) = op.declared_invocation() {
                    let prev_len = events.len();
                    self.step_declared_call(
                        machine,
                        op,
                        &call,
                        &mut places,
                        &mut held,
                        &mut def_stores,
                        &mut mask,
                        &mut enables_interrupts,
                        &mut all_acquires,
                        &mut all_constraints,
                        &mut all_unmasked,
                        &mut events,
                        &mut unknown_while_holding,
                        &mut unknown_call,
                        &mut unresolved_binding,
                        prepared_workers,
                    );
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    if declared_callee_may_crash(self.module, call.callee) {
                        may_have_crashed = true;
                        block_may_crash[b_idx] = true;
                    }
                    continue;
                }

                if let Some(call) = op.kind.callable_invocation() {
                    may_have_crashed = true;
                    block_may_crash[b_idx] = true;
                    // Always resolve runtime callback targets even when `held` is empty so
                    // callbacks cannot hide AB-BA lock-order edges, interrupt-unmasked locks,
                    // or signal waits/resets. Only record `unknown_while_holding` if targets
                    // cannot be resolved while a lock is held.
                    let resolved = resolve_callback_targets(self.module, machine, &call);
                    if let Some(targets) = resolved {
                        let mut merged_held = held.clone();
                        let mut merged_stores: Option<Vec<(LockResource, Scalar)>> = None;
                        let mut merged_mask = mask;
                        for target in targets {
                            if let Some(callee) = self.summarize_machine(target, mask) {
                                let mut arm_held = held.clone();
                                let mut arm_stores = def_stores.clone();
                                let mut arm_mask = mask;
                                let prev_len = events.len();
                                if let Err(failure) = apply_callee_summary(
                                    &callee.summary,
                                    call.structural_arguments,
                                    &places,
                                    machine.id,
                                    op.id,
                                    &mut arm_held,
                                    &mut arm_stores,
                                    &mut arm_mask,
                                    &mut enables_interrupts,
                                    &mut all_acquires,
                                    &mut all_constraints,
                                    &mut all_unmasked,
                                    &mut events,
                                ) {
                                    unresolved_binding.get_or_insert(failure);
                                }
                                // Indirect call targets are conditional, so never promote
                                // their WriteSignal events to unconditional enablers, while
                                // preserving them as may-writes for reset detection.
                                for ev in &mut events[prev_len..] {
                                    if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                        *guaranteed = false;
                                    }
                                }
                                if callee.summary.unknown_call.is_some() {
                                    unknown_call.get_or_insert((machine.id, op.id));
                                }
                                union_held(&mut merged_held, &arm_held);
                                intersect_stores(&mut merged_stores, &arm_stores);
                                merged_mask = merged_mask.join(arm_mask);
                            } else {
                                unknown_call.get_or_insert((machine.id, op.id));
                                if !held.is_empty() {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                }
                            }
                        }
                        held = merged_held;
                        mask = merged_mask;
                        if let Some(s) = merged_stores {
                            def_stores = s;
                        }
                    } else {
                        unknown_call.get_or_insert((machine.id, op.id));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    continue;
                }

                // Ordinary non-call operation: track local allocations, references,
                // record fields, moves, interrupt control, and atomic stores (releases).
                match &op.kind {
                    OperationKind::RegisterAccess {
                        event: RegisterAccessEvent::InterruptControl { kind },
                        ..
                    } => match kind {
                        AsmInterruptControlKind::Disable => {
                            mask = MaskState::Masked;
                        }
                        AsmInterruptControlKind::Enable => {
                            mask = MaskState::MayUnmasked;
                            enables_interrupts = true;
                            for (resource, _) in &held {
                                insert_unmasked(
                                    &mut all_unmasked,
                                    resource.clone(),
                                    machine.id,
                                    op.id,
                                );
                            }
                        }
                    },
                    OperationKind::RegisterAccess {
                        event:
                            RegisterAccessEvent::Write {
                                register: language_core::inline_assembly::AsmSystemRegister::Rflags,
                                ..
                            },
                        ..
                    } => {
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                        for (resource, _) in &held {
                            insert_unmasked(&mut all_unmasked, resource.clone(), machine.id, op.id);
                        }
                    }
                    OperationKind::EstablishZeroedStructural {}
                    | OperationKind::EstablishStructuralLocal {} => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Resource(LockTargets::One(LockResource::local(
                                    alloc_base + op_idx,
                                    Vec::new(),
                                ))),
                            );
                        }
                    }
                    OperationKind::EstablishReference {
                        source,
                        storage: None,
                    } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) =
                                resolve_resource(&places, source.place, &source.path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::EstablishRecord { fields, .. } => {
                        if let Some(res) = op.result.structural() {
                            let mut field_refs = Vec::new();
                            if let Some(ty) = self.module.structural_type(res.structural_type)
                                && let Some(direct) = ty.shape.direct_fields()
                            {
                                for init in fields {
                                    if let terminal_psi::RecordFieldValue::Structural(src) =
                                        &init.value
                                        && let Some(field_decl) =
                                            terminal_psi::live_field_by_id(direct, init.field)
                                        && let Some(target) =
                                            resolve_resource(&places, src.place, &src.path)
                                    {
                                        field_refs.push((
                                            vec![StructuralPathSegment::Field(field_decl.identity)],
                                            target,
                                        ));
                                    }
                                }
                            }
                            if !field_refs.is_empty() {
                                places.insert(
                                    res.place,
                                    LockBinding::Record {
                                        fields: field_refs,
                                        guard: None,
                                    },
                                );
                            }
                        }
                    }
                    OperationKind::MoveStructuralValue { source } => {
                        if let Some(res) = op.result.structural()
                            && source.path.is_empty()
                            && let Some(binding) = places.get(&source.place).cloned()
                        {
                            places.insert(res.place, binding);
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        let mut full_path = path.clone();
                        if let Some(field_id) = field
                            && let Some(root_ty) = machine.structural_place_type(*destination)
                            && let Some(decl) = crate::projected_field_declaration(
                                self.module.types.structural_types.iter(),
                                root_ty,
                                path,
                                *field_id,
                            )
                        {
                            full_path.push(StructuralPathSegment::Field(decl.identity));
                        }
                        if full_path.is_empty() {
                            if let Some(binding) = capture_argument_binding(&places, value) {
                                places.insert(*destination, binding);
                            } else {
                                places.remove(destination);
                            }
                        } else {
                            // Replacing a field invalidates its previous backing, including
                            // a cleanup derived from the old reference. Siblings stay known.
                            let target = resolve_resource(&places, value.place, &value.path);
                            if let Some(LockBinding::Record { fields, guard }) =
                                places.get_mut(destination)
                            {
                                fields.retain(|(path, _)| {
                                    !path.starts_with(&full_path) && !full_path.starts_with(path)
                                });
                                *guard = None;
                                if let Some(target) = target {
                                    fields.push((full_path, target));
                                }
                            } else {
                                let fields = target
                                    .into_iter()
                                    .map(|target| (full_path.clone(), target))
                                    .collect();
                                places.insert(
                                    *destination,
                                    LockBinding::Record {
                                        fields,
                                        guard: None,
                                    },
                                );
                            }
                        }
                    }
                    OperationKind::MoveStructuralField {
                        source,
                        path,
                        field,
                    } => {
                        if let Some(res) = op.result.structural() {
                            let mut full_path = path.clone();
                            if let Some(field_id) = field
                                && let Some(root_ty) = machine.structural_place_type(*source)
                                && let Some(decl) = crate::projected_field_declaration(
                                    self.module.types.structural_types.iter(),
                                    root_ty,
                                    path,
                                    *field_id,
                                )
                            {
                                full_path.push(StructuralPathSegment::Field(decl.identity));
                            }
                            if let Some(target) = resolve_resource(&places, *source, &full_path) {
                                places.insert(res.place, LockBinding::Reference(target));
                            }
                        }
                    }
                    OperationKind::StructuralLeafCopy { source, path } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) = resolve_resource(&places, *source, path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event,
                        resident_obligation: None,
                    } if !matches!(event, AtomicAccessEvent::Load { .. }) => {
                        if let Some(target) = resolve_resource(&places, *place, path) {
                            if let AtomicAccessEvent::Store { value, .. } = event
                                && let Some(&scalar) = scalars.get(value)
                            {
                                apply_store_to_targets(&target, scalar, &mut held, &mut def_stores);
                                for lock in target.resources() {
                                    events.push(ProtocolEvent::WriteSignal {
                                        subject: lock.clone(),
                                        value: scalar,
                                        guaranteed: !may_have_crashed && target.exact().is_some(),
                                    });
                                }
                            } else {
                                def_stores.retain(|(lock, _)| !target.resources().contains(lock));
                                for lock in target.resources() {
                                    events.push(ProtocolEvent::MayResetSignal {
                                        subject: lock.clone(),
                                    });
                                }
                            }
                        } else {
                            unresolved_binding.get_or_insert(PrivateWaitFailure {
                                machine: machine.id,
                                operation: op.id,
                                cause: ProgressFailure::Unproved,
                            });
                        }
                    }
                    _ => {}
                }
            }
            block_events[b_idx] = events;

            // Apply owned cleanup actions on the block's terminator edges.
            match &block.terminator {
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                }
                | Terminator::Return {
                    cleanup_actions, ..
                }
                | Terminator::ReturnStructural {
                    cleanup_actions, ..
                } => {
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. } => {
                    for (arm, edge) in
                        crate::control_graph::feasible_bindings(block, conditions[b_idx])
                            .enumerate()
                    {
                        let (mut cleaned_held, mut cleaned_stores);
                        let (edge_held, edge_stores) = if edge.cleanup_actions.is_empty() {
                            (&held, &def_stores)
                        } else {
                            cleaned_held = held.clone();
                            cleaned_stores = def_stores.clone();
                            self.apply_cleanups(
                                edge.cleanup_actions,
                                &places,
                                &mut cleaned_held,
                                &mut cleaned_stores,
                            );
                            (&cleaned_held, &cleaned_stores)
                        };
                        let Some(&successor) = block_indices.get(&edge.target) else {
                            continue;
                        };
                        let incoming = (b_idx, arm);
                        let join = JoinEdge {
                            block: (machine.id, edge.target),
                            previous: &incoming_edges[successor],
                            incoming,
                            loop_header: loop_headers[successor],
                            back_edge: visit_order[successor] <= visit_order[b_idx],
                        };
                        propagate_edge(
                            &machine.blocks[successor],
                            successor,
                            &join,
                            edge.structural_arguments,
                            &places,
                            edge_held,
                            edge_stores,
                            mask,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_mask,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                        if !incoming_edges[successor].contains(&incoming) {
                            incoming_edges[successor].push(incoming);
                        }
                    }
                }
                Terminator::Crash { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::InvokeNoNormal { .. } => {}
            }
        }

        // Check if this machine constructs an owned guard whose cleanup releases formal locks.
        let returned_guard = self.extract_returned_guard(machine);

        // Project formal-only facts into the published LockOrderSummary.
        let mut formal_acquires: Vec<LockSubject> = all_acquires
            .iter()
            .filter_map(|r| r.as_formal().cloned())
            .collect();
        formal_acquires.sort();
        formal_acquires.dedup();

        let formal_holds: Vec<(LockSubject, SpinCondition)> = exit_held
            .into_iter()
            .filter_map(|(r, c)| Some((r.as_formal()?.clone(), c)))
            .collect();

        let formal_stores: Vec<(LockSubject, Scalar)> = exit_stores
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(r, s)| Some((r.as_formal()?.clone(), s)))
            .collect();

        let mut formal_constraints: Vec<LockOrderEdge<LockSubject>> = all_constraints
            .iter()
            .filter_map(|e| {
                Some(LockOrderEdge {
                    before: e.before.as_formal()?.clone(),
                    after: e.after.as_formal()?.clone(),
                    machine: e.machine,
                    operation: e.operation,
                })
            })
            .collect();
        dedup_edges(&mut formal_constraints);

        let mut formal_unmasked: Vec<(LockSubject, MachineId, OperationId)> = all_unmasked
            .into_iter()
            .filter_map(|(r, m, o)| Some((r.as_formal()?.clone(), m, o)))
            .collect();
        dedup_unmasked(&mut formal_unmasked);

        let must_execute = must_execute_without_crash(
            machine,
            entry_idx,
            &reachable,
            &block_may_crash,
            &conditions,
            &block_indices,
        );
        let formal_protocol_events: Vec<ProtocolEvent<LockSubject>> = rpo_order
            .into_iter()
            .filter(|&idx| reachable[idx])
            .flat_map(|idx| {
                let is_must = must_execute[idx];
                std::mem::take(&mut block_events[idx])
                    .into_iter()
                    .map(move |ev| (is_must, ev))
            })
            .filter_map(|(is_must, ev)| match ev {
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => Some(ProtocolEvent::AcquireLock {
                    subject: subject.as_formal()?.clone(),
                    while_value,
                    machine,
                    operation,
                }),
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => Some(ProtocolEvent::WaitSignal {
                    subject: subject.as_formal()?.clone(),
                    while_value,
                    held_locks: held_locks
                        .into_iter()
                        .filter_map(|l| l.as_formal().cloned())
                        .collect(),
                    machine,
                    operation,
                }),
                ProtocolEvent::WriteSignal {
                    subject,
                    value,
                    guaranteed,
                } => Some(ProtocolEvent::WriteSignal {
                    subject: subject.as_formal()?.clone(),
                    value,
                    guaranteed: guaranteed && is_must,
                }),
                ProtocolEvent::MayResetSignal { subject } => Some(ProtocolEvent::MayResetSignal {
                    subject: subject.as_formal()?.clone(),
                }),
            })
            .collect();

        Some(BodyAnalysis {
            summary: LockOrderSummary {
                acquires: formal_acquires,
                holds_on_return: formal_holds,
                definite_stores: formal_stores,
                constraints: formal_constraints,
                held_while_unmasked: formal_unmasked,
                enables_interrupts,
                masks_on_return: exit_mask == Some(MaskState::Masked),
                returned_guard,
                returned_references: self.returned_references(machine),
                protocol_events: formal_protocol_events,
                unknown_while_holding,
                unknown_call,
                unresolved_binding,
            },
            all_constraints,
            prepared_workers: block_workers.into_iter().flatten().collect(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn step_declared_call(
        &mut self,
        machine: &TerminalMachine,
        op: &Operation,
        call: &terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>,
        places: &mut Facts<PlaceId, LockBinding>,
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
        unresolved_binding: &mut Option<PrivateWaitFailure>,
        prepared_workers: &mut Vec<PreparedWorker>,
    ) {
        if let TargetMachineCallable::Boundary(slot) = call.callee {
            // `OwnedActivation::Prepare`: record worker entry and actual structural arguments.
            if let Some(&worker_entry) = self.prepared_by_boundary.get(&slot) {
                let arguments: Vec<Option<LockBinding>> = call
                    .structural_arguments
                    .iter()
                    .map(|arg| capture_argument_binding(places, arg))
                    .collect();
                prepared_workers.push(PreparedWorker {
                    preparation: (machine.id, op.id),
                    entry_machine: worker_entry,
                    arguments,
                    initial_stores: def_stores.clone(),
                });
                return;
            }
            // `view_static_interrupt_context`: binds the handler's returned `@Context`
            // borrow to parameter 0 (the installation's shared `@Context`).
            if self
                .module
                .boundary_machine(slot)
                .and_then(|row| row.declaration.as_ref())
                .is_some_and(|decl| {
                    decl.execution == CheckedBoundaryExecution::StaticInterruptContext
                })
            {
                if let Some(res) = op.result.structural() {
                    places.insert(
                        res.place,
                        LockBinding::Reference(LockTargets::One(LockResource::formal(
                            0,
                            Vec::new(),
                        ))),
                    );
                }
                return;
            }
        }

        let resolved = SelectedCall::resolve(call.callee, self.boundary);
        match resolved {
            Some(SelectedCall::Local(callee_id)) => {
                if let Some(callee) = self.summarize_machine(callee_id, *mask) {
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
                    }
                    if callee.summary.unknown_call.is_some() {
                        unknown_call.get_or_insert((machine.id, op.id));
                    }
                    bind_returned_value(&callee.summary, op, call.structural_arguments, places);
                    if !callee.prepared_workers.is_empty() {
                        let caller_args: Vec<Option<LockBinding>> = call
                            .structural_arguments
                            .iter()
                            .map(|arg| capture_argument_binding(places, arg))
                            .collect();
                        for worker in &callee.prepared_workers {
                            let remapped = worker
                                .arguments
                                .iter()
                                .map(|arg| {
                                    arg.as_ref()
                                        .and_then(|b| substitute_binding(b, &caller_args))
                                })
                                .collect();
                            let mut remapped_stores = def_stores.clone();
                            for (res, val) in &worker.initial_stores {
                                if let Some(formal) = res.as_formal()
                                    && let Some(mapped) =
                                        substitute_in_bindings(formal, &caller_args)
                                {
                                    let Some(mapped_lock) = mapped.exact() else {
                                        remapped_stores.retain(|(resource, _)| {
                                            !mapped.resources().contains(resource)
                                        });
                                        continue;
                                    };
                                    let mapped = mapped_lock.clone();
                                    if let Some(existing) =
                                        remapped_stores.iter_mut().find(|(r, _)| r == &mapped)
                                    {
                                        existing.1 = *val;
                                    } else {
                                        remapped_stores.push((mapped, *val));
                                    }
                                }
                            }
                            prepared_workers.push(PreparedWorker {
                                preparation: worker.preparation,
                                entry_machine: worker.entry_machine,
                                arguments: remapped,
                                initial_stores: remapped_stores,
                            });
                        }
                    }
                } else if !held.is_empty() {
                    unknown_while_holding.get_or_insert((machine.id, op.id));
                }
            }
            Some(SelectedCall::ImportedWait(wait)) => {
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
                    }
                }
            }
            Some(SelectedCall::ImportedLockOrder(summary))
            | Some(SelectedCall::ImportedEffects(_, Some(summary))) => {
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
                }
                if summary.unknown_call.is_some() {
                    unknown_call.get_or_insert((machine.id, op.id));
                }
                bind_returned_value(&summary, op, call.structural_arguments, places);
            }
            Some(SelectedCall::ImportedEffects(_, None)) => {
                // Imported NormalEffects without lock-order or protocol events.
            }
            Some(SelectedCall::PendingProvider) => {
                // Only declared result borrows depend on the future selection.
                // The lifetime group identifies the field but cannot name its backing lock.
                if let TargetMachineCallable::Boundary(slot) = call.callee
                    && let Some(result) = op.result.structural()
                    && let Some(row) = self.module.boundary_machine(slot)
                    && row
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.execution == CheckedBoundaryExecution::Provider)
                    && let Some(groups) = &row.result_lifetimes
                {
                    let fields = groups
                        .iter()
                        .filter(|group| !group.inputs.is_empty())
                        .flat_map(|group| &group.results)
                        .map(|field| {
                            let subject = LockResource::ProviderResult {
                                machine: machine.id,
                                operation: op.id,
                                path: field.clone(),
                            };
                            (field.clone(), LockTargets::One(subject))
                        })
                        .collect();
                    places.insert(
                        result.place,
                        LockBinding::Record {
                            fields,
                            guard: None,
                        },
                    );
                }
            }
            Some(SelectedCall::UnresolvedImport) | None => {
                if !held.is_empty() {
                    // Ignore inert boundary calls that cannot touch any lock.
                    let is_inert = match call.callee {
                        TargetMachineCallable::Boundary(slot) => {
                            self.module.boundary_machine(slot).is_some_and(|row| {
                                call.structural_arguments.is_empty()
                                    && row.published_service_ceiling.is_empty()
                                    && row.published_synchronous_entries.is_empty()
                            })
                        }
                        TargetMachineCallable::Machine(_) => false,
                    };
                    if !is_inert {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                }
            }
        }
    }

    pub(super) fn apply_cleanups(
        &mut self,
        actions: &[TerminalAffineCleanupAction],
        places: &Facts<PlaceId, LockBinding>,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
    ) {
        for action in actions {
            let TerminalAffineCleanupAction::InvokeOwned(invocation) = action else {
                continue;
            };
            let Some(binding) = places.get(&invocation.subject.place) else {
                continue;
            };
            if let LockBinding::Record {
                guard: Some(guard), ..
            } = binding
                && guard.cleanup == invocation.cleanup_machine
            {
                for (resource, scalar) in &guard.cleanup_stores {
                    apply_store_to_targets(resource, *scalar, held, def_stores);
                }
            } else if let LockBinding::Record {
                fields,
                guard: None,
            } = binding
                && let Some(destructor) =
                    self.summarize_machine(invocation.cleanup_machine, MaskState::MayUnmasked)
            {
                for (store_subj, scalar) in &destructor.summary.definite_stores {
                    if store_subj.parameter == 0
                        && let Some(target) = match_record_field(fields, &store_subj.path)
                    {
                        apply_store_to_targets(&target, *scalar, held, def_stores);
                    }
                }
            }
        }
    }

    fn returned_references(&self, machine: &TerminalMachine) -> Vec<ReturnedLockReference> {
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

    pub(super) fn extract_returned_guard(
        &mut self,
        machine: &TerminalMachine,
    ) -> Option<ReturnedGuardLock> {
        let guard =
            super::super::private_cells::guard_locks(self.module, machine.id, self.boundary)?;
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
