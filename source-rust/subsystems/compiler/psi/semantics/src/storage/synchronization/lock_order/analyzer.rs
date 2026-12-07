use super::types::ReturnedCasePredicate;
use super::*;
use crate::storage::synchronization::sync_model::{
    MaskedCfgEdge, ValuePredicate, WriteEffect, masked_subgraph_is_acyclic, scalar_to_u64,
};

pub(super) struct ObservedSpinState {
    observed_atomics: Option<Vec<LockSubject>>,
    cycle_wait_atomics: Option<Vec<LockSubject>>,
    callee_interrupt_wait_subjects: Option<Vec<LockSubject>>,
    callee_interrupt_wait_predicates: Vec<(LockSubject, ValuePredicate)>,
    has_callee_interrupt_wait: bool,
    non_interrupt_unresolved: bool,
}

impl ObservedSpinState {
    fn new() -> Self {
        Self {
            observed_atomics: Some(Vec::new()),
            cycle_wait_atomics: Some(Vec::new()),
            callee_interrupt_wait_subjects: Some(Vec::new()),
            callee_interrupt_wait_predicates: Vec::new(),
            has_callee_interrupt_wait: false,
            non_interrupt_unresolved: false,
        }
    }

    fn record_targets(dest: &mut Option<Vec<LockSubject>>, target: &LockTargets) {
        let Some(subjects) = dest.as_mut() else {
            return;
        };
        for resource in target.resources() {
            if let Some(formal) = resource.as_formal() {
                if !subjects.contains(formal) {
                    subjects.push(formal.clone());
                }
            } else {
                *dest = None;
                return;
            }
        }
    }

    fn merge_subjects(
        dest: &mut Option<Vec<LockSubject>>,
        callee_subjects: Option<&[LockSubject]>,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        let Some(callee_subjects) = callee_subjects else {
            *dest = None;
            return;
        };
        if callee_subjects.is_empty() || dest.is_none() {
            return;
        }
        let bindings: Vec<_> = actuals
            .iter()
            .map(|arg| capture_argument_binding(places, arg))
            .collect();
        for subject in callee_subjects {
            if let Some(mapped) = substitute_in_bindings(subject, &bindings) {
                Self::record_targets(dest, &mapped);
            } else {
                *dest = None;
                return;
            }
        }
    }

    fn record_atomic_observation(&mut self, target: &LockTargets) {
        Self::record_targets(&mut self.observed_atomics, target);
    }

    fn mark_unknown_observation(&mut self) {
        self.observed_atomics = None;
    }

    fn merge_cycle_wait_atomics(
        &mut self,
        callee_subjects: Option<&[LockSubject]>,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        Self::merge_subjects(
            &mut self.cycle_wait_atomics,
            callee_subjects,
            actuals,
            places,
        );
    }

    fn mark_unknown_cycle_wait_observation(&mut self) {
        self.cycle_wait_atomics = None;
    }

    fn mark_non_interrupt_unresolved(&mut self) {
        self.non_interrupt_unresolved = true;
    }

    fn merge_callee_observations(
        &mut self,
        summary: &LockOrderSummary,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        Self::merge_subjects(
            &mut self.observed_atomics,
            summary.observed_atomics.as_deref(),
            actuals,
            places,
        );
    }

    fn record_callee_unresolved(
        &mut self,
        summary: &LockOrderSummary,
        actuals: &[StructuralArgument],
        places: &Facts<PlaceId, LockBinding>,
    ) {
        if summary.interrupt_wait_subjects.is_some() && summary.nonformal_wait.is_none() {
            self.has_callee_interrupt_wait = true;
            Self::merge_subjects(
                &mut self.callee_interrupt_wait_subjects,
                summary.interrupt_wait_subjects.as_deref(),
                actuals,
                places,
            );
            let bindings: Vec<_> = actuals
                .iter()
                .map(|arg| capture_argument_binding(places, arg))
                .collect();
            for (subject, predicate) in &summary.interrupt_wait_predicates {
                if let Some(mapped) = substitute_in_bindings(subject, &bindings) {
                    for resource in mapped.resources() {
                        if let Some(formal) = resource.as_formal() {
                            let entry = (formal.clone(), *predicate);
                            if !self.callee_interrupt_wait_predicates.contains(&entry) {
                                self.callee_interrupt_wait_predicates.push(entry);
                            }
                        }
                    }
                }
            }
        } else {
            self.non_interrupt_unresolved = true;
        }
    }
}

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
    pub(super) guaranteed: bool,
}

#[derive(Clone)]
pub(super) struct BodyAnalysis {
    pub(super) summary: LockOrderSummary,
    pub(super) all_constraints: Vec<LockOrderEdge<LockResource>>,
    pub(super) all_protocol_events: Vec<ProtocolEvent<LockResource>>,
    pub(super) exit_held: Vec<(LockResource, SpinCondition)>,
    pub(super) prepared_workers: Vec<PreparedWorker>,
    pub(super) spawns_async_callbacks: bool,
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

pub(super) fn binding_has_local(binding: &LockBinding) -> bool {
    fn resource_has_local(res: &LockResource) -> bool {
        match res {
            LockResource::Local { .. } => true,
            LockResource::Formal(_) => false,
            LockResource::ProviderResult { input_regions, .. } => {
                input_regions.iter().any(resource_has_local)
            }
        }
    }
    let has_local = |targets: &LockTargets| targets.resources().iter().any(resource_has_local);
    match binding {
        LockBinding::Resource(targets) | LockBinding::Reference(targets) => has_local(targets),
        LockBinding::Record { fields, guard } => {
            fields.iter().any(|(_, targets)| has_local(targets))
                || guard.as_ref().is_some_and(|guard| {
                    guard
                        .cleanup_stores
                        .iter()
                        .any(|(targets, _)| has_local(targets))
                })
        }
    }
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
                let all_protocol_events = first_op
                    .map(|op_id| {
                        vec![ProtocolEvent::AcquireLock {
                            subject: LockResource::Formal(subject.clone()),
                            while_value: condition,
                            machine: id,
                            operation: op_id,
                        }]
                    })
                    .unwrap_or_default();
                let exit_held = vec![(LockResource::Formal(subject.clone()), condition)];
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject.clone(), condition)],
                        held_while_unmasked,
                        protocol_events,
                        masks_on_return: entry_mask == MaskState::Masked,
                        observed_atomics: Some(vec![subject]),
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    all_protocol_events,
                    exit_held,
                    prepared_workers: Vec::new(),
                    spawns_async_callbacks: false,
                });
            }
            if let Some((subject, while_value)) = signal_wait(&wait)
                && let Some(op_id) = first_op
            {
                return Some(BodyAnalysis {
                    summary: LockOrderSummary {
                        protocol_events: vec![ProtocolEvent::WaitSignal {
                            subject: subject.clone(),
                            while_value,
                            held_locks: Vec::new(),
                            machine: id,
                            operation: op_id,
                        }],
                        masks_on_return: entry_mask == MaskState::Masked,
                        observed_atomics: Some(vec![subject.clone()]),
                        ..LockOrderSummary::default()
                    },
                    all_constraints: Vec::new(),
                    all_protocol_events: vec![ProtocolEvent::WaitSignal {
                        subject: LockResource::Formal(subject),
                        while_value,
                        held_locks: Vec::new(),
                        machine: id,
                        operation: op_id,
                    }],
                    exit_held: Vec::new(),
                    prepared_workers: Vec::new(),
                    spawns_async_callbacks: false,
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
        let mut block_async_backed: Vec<Option<Vec<AsyncBackedField<LockResource>>>> =
            vec![None; block_count];
        let mut block_guaranteed_writes: Vec<Option<Vec<LockResource>>> = vec![None; block_count];
        let mut block_path_writes: Vec<Option<Vec<LockResource>>> = vec![None; block_count];
        let mut block_guaranteed_write_effects: Vec<Option<Vec<(LockResource, WriteEffect)>>> =
            vec![None; block_count];
        let mut block_may_have_crashed = vec![false; block_count];
        let mut block_must_unmasked: Vec<Option<bool>> = vec![None; block_count];
        let mut block_saw_must_unmasked: Vec<Option<bool>> = vec![None; block_count];
        let mut block_incoming_predicate: Vec<Option<Option<(LockResource, ValuePredicate, bool)>>> =
            vec![None; block_count];
        let mut block_masked_edges: Vec<Vec<(MaskedCfgEdge, Option<LockResource>)>> =
            vec![Vec::new(); block_count];
        let mut non_zero_written_resources: Vec<LockResource> = Vec::new();

        reachable[entry_idx] = true;
        block_stores[entry_idx] = Some(Vec::new());
        block_mask[entry_idx] = Some(entry_mask);
        block_places[entry_idx] = entry_places;
        block_async_backed[entry_idx] = Some(Vec::new());
        block_guaranteed_writes[entry_idx] = Some(Vec::new());
        block_path_writes[entry_idx] = Some(Vec::new());
        block_guaranteed_write_effects[entry_idx] = Some(Vec::new());
        block_must_unmasked[entry_idx] = Some(entry_mask == MaskState::MayUnmasked);
        block_saw_must_unmasked[entry_idx] = Some(entry_mask == MaskState::MayUnmasked);
        block_incoming_predicate[entry_idx] = Some(None);

        let mut worklist = vec![entry_idx];
        let mut in_queue = vec![false; block_count];
        in_queue[entry_idx] = true;

        let mut all_acquires: Vec<LockResource> = Vec::new();
        let mut all_constraints: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut all_unmasked: Vec<(LockResource, MachineId, OperationId)> = Vec::new();
        let mut enables_interrupts = false;
        let mut spawns_async_callbacks = false;
        let mut exit_held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut exit_stores: Option<Vec<(LockResource, Scalar)>> = None;
        let mut exit_mask: Option<MaskState> = None;
        let mut exit_async_backed: Option<Vec<AsyncBackedField<LockResource>>> = None;
        let mut exit_guaranteed_writes: Option<Vec<LockResource>> = None;
        let mut exit_guaranteed_write_effects: Option<Vec<(LockResource, WriteEffect)>> = None;
        let mut exit_saw_must_unmasked: Option<bool> = None;
        let mut returned_case_preds: Vec<(
            semantic_vocabulary::StructuralCaseId,
            Option<(LockResource, ValuePredicate, bool)>,
        )> = Vec::new();
        let mut exit_returned_case: Option<Option<semantic_vocabulary::StructuralCaseId>> = None;
        let mut wait_predicates: Vec<(LockResource, ValuePredicate)> = Vec::new();
        let mut const_u64: Facts<ValueId, u64> = Facts::default();
        let mut const_bool: Facts<ValueId, bool> = Facts::default();
        let mut atomic_origins: Facts<ValueId, (LockResource, bool)> = Facts::default();
        let mut masked_origins: Facts<ValueId, (LockResource, u64, bool)> = Facts::default();
        let mut value_predicates: Facts<ValueId, (LockResource, ValuePredicate, bool)> =
            Facts::default();
        let mut place_case: Facts<PlaceId, semantic_vocabulary::StructuralCaseId> = Facts::default();
        let mut place_returned_case_preds: Facts<
            PlaceId,
            Vec<ReturnedCasePredicate<LockResource>>,
        > = Facts::default();
        let mut unknown_while_holding: Option<(MachineId, OperationId)> = None;
        let self_enabling_spin = self
            .spins
            .get(self.module, machine.id, self.boundary)
            .is_some_and(|wait| !wait.can_block_without_inputs());
        let (spin_cycle_failure, mut cycle_wait_formals) = if self_enabling_spin {
            (None, Vec::new())
        } else {
            match super::super::spin::atomic_dependent_cycle_status(
                self.module,
                machine,
                self.boundary,
            ) {
                super::super::spin::AtomicCycleStatus::None => (None, Vec::new()),
                super::super::spin::AtomicCycleStatus::SharedParameters(params) => (None, params),
                super::super::spin::AtomicCycleStatus::PrivateOrUnresolved => {
                    let op_id = machine
                        .operations()
                        .find(|op| matches!(op.kind, OperationKind::AtomicAccess { .. }))
                        .or_else(|| {
                            machine.operations().find(|op| {
                                op.declared_invocation().is_some()
                                    || op.kind.callable_invocation().is_some()
                            })
                        })
                        .or_else(|| machine.operations().next())
                        .map(|op| op.id)
                        .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));
                    (
                        Some(PrivateWaitFailure {
                            machine: machine.id,
                            operation: op_id,
                            cause: ProgressFailure::Unproved,
                        }),
                        Vec::new(),
                    )
                }
            }
        };
        let own_shared_cycle = !cycle_wait_formals.is_empty();
        let mut unresolved_binding: Option<PrivateWaitFailure> = None;
        let mut spin_state = ObservedSpinState::new();
        let mut unknown_call: Option<(MachineId, OperationId)> = None;
        let mut opaque_boundary_call: Option<(MachineId, OperationId)> = None;
        let mut callee_may_diverge = false;
        let mut machine_may_crash = !machine.contract.crash_routes.is_empty()
            || machine
                .contract
                .declared_crash_routes
                .as_ref()
                .is_some_and(|routes| !routes.is_empty());
        let mut callee_prepares_workers = false;
        let mut block_workers = vec![Vec::new(); block_count];
        let mut block_may_crash = vec![false; block_count];
        let mut block_may_block = vec![false; block_count];

        while let Some(b_idx) = worklist.pop() {
            in_queue[b_idx] = false;
            let block = &machine.blocks[b_idx];
            let prepared_workers = &mut block_workers[b_idx];
            prepared_workers.clear();
            let mut held = block_held[b_idx].clone();
            let mut def_stores = block_stores[b_idx].clone().unwrap_or_default();
            let mut mask = block_mask[b_idx].unwrap_or(entry_mask);
            let mut places = block_places[b_idx].clone();
            let mut async_backed = block_async_backed[b_idx].clone().unwrap_or_default();
            let mut guaranteed_writes = block_guaranteed_writes[b_idx].clone().unwrap_or_default();
            let mut path_writes = block_path_writes[b_idx].clone().unwrap_or_default();
            let mut guaranteed_write_effects = block_guaranteed_write_effects[b_idx]
                .clone()
                .unwrap_or_default();
            let mut must_unmasked =
                block_must_unmasked[b_idx].unwrap_or(entry_mask == MaskState::MayUnmasked);
            let mut saw_must_unmasked = must_unmasked;
            let mut saw_must_unmasked_path =
                block_saw_must_unmasked[b_idx].unwrap_or(entry_mask == MaskState::MayUnmasked);
            let mut scalars: Facts<ValueId, Scalar> = Facts::default();
            let mut events: Vec<ProtocolEvent<LockResource>> = Vec::new();
            let mut may_have_crashed = block_may_have_crashed[b_idx];
            let alloc_base = next_alloc_base[b_idx];
            block_masked_edges[b_idx].clear();

            for (op_idx, op) in block.operations.iter().enumerate() {
                if let Some(value) = constant(op) {
                    if let Some(res) = op.result.scalar() {
                        scalars.insert(res.id, value);
                        if let Some(n) = scalar_to_u64(value) {
                            const_u64.insert(res.id, n);
                        }
                        if let Scalar::Boolean(b) = value {
                            const_bool.insert(res.id, b);
                        }
                    }
                    continue;
                }

                if let Some(call) = op.declared_invocation() {
                    let prev_len = events.len();
                    let preceded_by_crash_or_wait = may_have_crashed
                        || events.iter().any(|ev| {
                            matches!(
                                ev,
                                ProtocolEvent::WaitSignal { .. }
                                    | ProtocolEvent::AcquireLock { .. }
                            )
                        });
                    let held_before_call = !held.is_empty();
                    let mut call_enables = false;
                    let mut call_definitely_enables = false;
                    let (call_may_diverge, call_may_crash) = self.step_declared_call(
                        machine,
                        op,
                        alloc_base + op_idx,
                        &call,
                        &mut places,
                        &mut held,
                        &mut def_stores,
                        &mut mask,
                        &mut call_enables,
                        &mut all_acquires,
                        &mut all_constraints,
                        &mut all_unmasked,
                        &mut events,
                        &mut unknown_while_holding,
                        &mut unknown_call,
                        &mut opaque_boundary_call,
                        &mut unresolved_binding,
                        &mut spin_state,
                        prepared_workers,
                        &mut callee_prepares_workers,
                        &mut cycle_wait_formals,
                        &mut async_backed,
                        &mut guaranteed_writes,
                        &mut path_writes,
                        &mut guaranteed_write_effects,
                        &mut place_case,
                        &mut place_returned_case_preds,
                        &mut call_definitely_enables,
                        &mut spawns_async_callbacks,
                        may_have_crashed,
                        preceded_by_crash_or_wait,
                    );
                    if call_enables {
                        enables_interrupts = true;
                    }
                    if call_definitely_enables {
                        saw_must_unmasked = true;
                        saw_must_unmasked_path = true;
                        must_unmasked = mask == MaskState::MayUnmasked;
                    } else if mask == MaskState::Masked {
                        must_unmasked = false;
                    }
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    let callee_may_crash =
                        call_may_crash || declared_callee_may_crash(self.module, call.callee);
                    if callee_may_crash || call_may_diverge {
                        may_have_crashed = true;
                        block_may_crash[b_idx] = true;
                    }
                    let known_callee_may_crash = call_may_crash
                        || (matches!(call.callee, TargetMachineCallable::Machine(_))
                            && callee_may_crash);
                    if (known_callee_may_crash || call_may_diverge)
                        && (held_before_call || !held.is_empty())
                    {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                    callee_may_diverge |= call_may_diverge;
                    machine_may_crash |= known_callee_may_crash;
                    continue;
                }

                if let Some(call) = op.kind.callable_invocation() {
                    may_have_crashed = true;
                    block_may_crash[b_idx] = true;
                    spin_state.mark_unknown_observation();
                    // Always resolve runtime callback targets even when `held` is empty so
                    // callbacks cannot hide AB-BA lock-order edges, interrupt-unmasked locks,
                    // or signal waits/resets. Only record `unknown_while_holding` if targets
                    // cannot be resolved while a lock is held.
                    let resolved = resolve_callback_targets(self.module, machine, &call);
                    if let Some(targets) = resolved {
                        let mut merged_held = held.clone();
                        let mut merged_stores: Option<Vec<(LockResource, Scalar)>> = None;
                        let mut merged_mask = mask;
                        for &target in &targets {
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
                                    spin_state.mark_non_interrupt_unresolved();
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
                                    if !held.is_empty() || !arm_held.is_empty() {
                                        unknown_while_holding.get_or_insert((machine.id, op.id));
                                    }
                                }
                                if callee.summary.opaque_boundary_call.is_some() {
                                    opaque_boundary_call.get_or_insert((machine.id, op.id));
                                    if !held.is_empty() || !arm_held.is_empty() {
                                        unknown_while_holding.get_or_insert((machine.id, op.id));
                                    }
                                }
                                if callee.summary.unknown_while_holding.is_some()
                                    || ((callee.summary.may_diverge || callee.summary.may_crash)
                                        && (!held.is_empty() || !arm_held.is_empty()))
                                {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                }
                                if callee.summary.definitely_enables_interrupts
                                    && targets.len() == 1
                                {
                                    saw_must_unmasked = true;
                                    saw_must_unmasked_path = true;
                                    must_unmasked = !callee.summary.masks_on_return;
                                } else if callee.summary.masks_on_return {
                                    must_unmasked = false;
                                }
                                callee_may_diverge |= callee.summary.may_diverge;
                                machine_may_crash |= callee.summary.may_crash;
                                callee_prepares_workers |= callee.summary.prepares_workers;
                                spawns_async_callbacks |= callee.spawns_async_callbacks
                                    || !callee.summary.spawns_async_workers_on.is_empty();
                                if targets.len() == 1 {
                                    record_guaranteed_writes_from_summary(
                                        &callee.summary.guaranteed_writes,
                                        call.structural_arguments,
                                        &places,
                                        &mut path_writes,
                                    );
                                    if !may_have_crashed {
                                        record_guaranteed_writes_from_summary(
                                            &callee.summary.guaranteed_writes,
                                            call.structural_arguments,
                                            &places,
                                            &mut guaranteed_writes,
                                        );
                                        record_write_effects_from_summary(
                                            &callee.summary.guaranteed_write_effects,
                                            call.structural_arguments,
                                            &places,
                                            &mut guaranteed_write_effects,
                                        );
                                    }
                                    record_async_worker_subjects(
                                        &callee.summary.spawns_async_workers_on,
                                        call.structural_arguments,
                                        &places,
                                        &mut async_backed,
                                    );
                                }
                                if propagate_cycle_wait_formals(
                                    &callee.summary.cycle_wait_formals,
                                    callee.summary.cycle_wait_atomics.as_deref(),
                                    call.structural_arguments,
                                    &places,
                                    machine.id,
                                    op.id,
                                    &async_backed,
                                    &path_writes,
                                    &mut cycle_wait_formals,
                                    &mut unresolved_binding,
                                ) {
                                    spin_state.merge_cycle_wait_atomics(
                                        callee.summary.cycle_wait_atomics.as_deref(),
                                        call.structural_arguments,
                                        &places,
                                    );
                                }
                                if !callee.prepared_workers.is_empty() {
                                    let caller_args: Vec<Option<LockBinding>> = call
                                        .structural_arguments
                                        .iter()
                                        .map(|arg| capture_argument_binding(&places, arg))
                                        .collect();
                                    for worker in &callee.prepared_workers {
                                        if worker.arguments.iter().flatten().any(binding_has_local)
                                        {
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
                                                arg.as_ref().and_then(|b| {
                                                    substitute_binding(b, &caller_args)
                                                })
                                            })
                                            .collect();
                                        prepared_workers.push(PreparedWorker {
                                            preparation: worker.preparation,
                                            entry_machine: worker.entry_machine,
                                            arguments: remapped,
                                            initial_stores: Vec::new(),
                                            guaranteed: false,
                                        });
                                    }
                                }
                                union_held(&mut merged_held, &arm_held);
                                intersect_stores(&mut merged_stores, &arm_stores);
                                merged_mask = merged_mask.join(arm_mask);
                            } else {
                                callee_may_diverge = true;
                                machine_may_crash = true;
                                unknown_call.get_or_insert((machine.id, op.id));
                                if !held.is_empty() {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                    for (held_lock, _) in &held {
                                        insert_unmasked(
                                            &mut all_unmasked,
                                            held_lock.clone(),
                                            machine.id,
                                            op.id,
                                        );
                                    }
                                }
                                intersect_stores(&mut merged_stores, &[]);
                                merged_mask = MaskState::MayUnmasked;
                                enables_interrupts = true;
                            }
                        }
                        held = merged_held;
                        mask = merged_mask;
                        if let Some(s) = merged_stores {
                            def_stores = s;
                        }
                    } else {
                        callee_may_diverge = true;
                        machine_may_crash = true;
                        unknown_call.get_or_insert((machine.id, op.id));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                            for (held_lock, _) in &held {
                                insert_unmasked(
                                    &mut all_unmasked,
                                    held_lock.clone(),
                                    machine.id,
                                    op.id,
                                );
                            }
                        }
                        def_stores.clear();
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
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
                            must_unmasked = false;
                        }
                        AsmInterruptControlKind::Enable => {
                            mask = MaskState::MayUnmasked;
                            enables_interrupts = true;
                            must_unmasked = true;
                            saw_must_unmasked = true;
                            saw_must_unmasked_path = true;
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
                        // Writing RFLAGS may enable interrupts (May-unmasked for lock
                        // preemption) or clear IF (so it cannot prove Must-unmasked).
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                        must_unmasked = false;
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
                                        && let Some(binding) =
                                            capture_argument_binding(&places, src)
                                    {
                                        let seg = StructuralPathSegment::Field(field_decl.identity);
                                        match binding {
                                            LockBinding::Resource(target)
                                            | LockBinding::Reference(target) => {
                                                field_refs.push((vec![seg], target));
                                            }
                                            LockBinding::Record {
                                                fields: sub_fields, ..
                                            } => {
                                                for (sub_path, target) in sub_fields {
                                                    let mut full =
                                                        Vec::with_capacity(1 + sub_path.len());
                                                    full.push(seg.clone());
                                                    full.extend(sub_path);
                                                    field_refs.push((full, target));
                                                }
                                            }
                                        }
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
                            } else if super::transfer::structural_type_is_purely_owned(
                                self.module,
                                res.structural_type,
                            ) {
                                places.insert(
                                    res.place,
                                    LockBinding::Resource(LockTargets::One(LockResource::local(
                                        alloc_base + op_idx,
                                        Vec::new(),
                                    ))),
                                );
                            }
                        }
                    }
                    OperationKind::EstablishStructuralCase { result_case, .. }
                    | OperationKind::EstablishScalarCase { result_case, .. } => {
                        if let Some(res) = op.result.structural() {
                            place_case.insert(res.place, *result_case);
                        }
                    }
                    OperationKind::MoveStructuralValue { source } => {
                        if let Some(res) = op.result.structural() {
                            if let Some(binding) = capture_argument_binding(&places, source) {
                                places.insert(res.place, binding);
                            }
                            if source.path.is_empty() {
                                if let Some(&case) = place_case.get(&source.place) {
                                    place_case.insert(res.place, case);
                                }
                                if let Some(preds) =
                                    place_returned_case_preds.get(&source.place).cloned()
                                {
                                    place_returned_case_preds.insert(res.place, preds);
                                }
                            }
                        }
                    }
                    OperationKind::IntegerBitwiseAnd { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (origin_val, const_val) in [(left, right), (right, left)] {
                                if let Some((lock, consumed)) = atomic_origins.get(origin_val)
                                    && let Some(&mask) = const_u64.get(const_val)
                                {
                                    masked_origins.insert(res.id, (lock.clone(), mask, *consumed));
                                    break;
                                }
                            }
                        }
                    }
                    OperationKind::IntegerEqual { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (lhs, rhs) in [(left, right), (right, left)] {
                                if let Some((lock, mask, consumed)) = masked_origins.get(lhs)
                                    && let Some(&expected) = const_u64.get(rhs)
                                {
                                    value_predicates.insert(
                                        res.id,
                                        (
                                            lock.clone(),
                                            ValuePredicate::MaskEq {
                                                mask: *mask,
                                                expected,
                                            },
                                            *consumed,
                                        ),
                                    );
                                    break;
                                }
                                if let Some((lock, consumed)) = atomic_origins.get(lhs)
                                    && let Some(&expected) = const_u64.get(rhs)
                                {
                                    value_predicates.insert(
                                        res.id,
                                        (lock.clone(), ValuePredicate::Eq(expected), *consumed),
                                    );
                                    break;
                                }
                            }
                        }
                    }
                    OperationKind::BooleanEqual { left, right } => {
                        if let Some(res) = op.result.scalar() {
                            for (lhs, rhs) in [(left, right), (right, left)] {
                                if let Some(&expected) = const_bool.get(rhs) {
                                    if let Some((lock, pred, consumed)) =
                                        value_predicates.get(lhs).cloned()
                                    {
                                        value_predicates.insert(
                                            res.id,
                                            (
                                                lock,
                                                if expected { pred } else { pred.negate() },
                                                consumed,
                                            ),
                                        );
                                        break;
                                    }
                                    if let Some((lock, consumed)) =
                                        atomic_origins.get(lhs).cloned()
                                    {
                                        value_predicates.insert(
                                            res.id,
                                            (
                                                lock,
                                                ValuePredicate::Eq(u64::from(expected)),
                                                consumed,
                                            ),
                                        );
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    OperationKind::BooleanNot { operand } => {
                        if let Some(res) = op.result.scalar() {
                            if let Some((lock, pred, consumed)) =
                                value_predicates.get(operand).cloned()
                            {
                                value_predicates.insert(res.id, (lock, pred.negate(), consumed));
                            } else if let Some((lock, consumed)) =
                                atomic_origins.get(operand).cloned()
                            {
                                value_predicates.insert(
                                    res.id,
                                    (lock, ValuePredicate::Eq(0), consumed),
                                );
                            }
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        if path.is_empty() && field.is_none() && value.path.is_empty() {
                            if let Some(&case) = place_case.get(&value.place) {
                                place_case.insert(*destination, case);
                            }
                            if let Some(preds) =
                                place_returned_case_preds.get(&value.place).cloned()
                            {
                                place_returned_case_preds.insert(*destination, preds);
                            }
                        }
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
                            let mut additions = Vec::new();
                            if let Some(binding) = capture_argument_binding(&places, value) {
                                match binding {
                                    LockBinding::Resource(target)
                                    | LockBinding::Reference(target) => {
                                        additions.push((full_path.clone(), target));
                                    }
                                    LockBinding::Record {
                                        fields: sub_fields, ..
                                    } => {
                                        for (sub_path, target) in sub_fields {
                                            let mut joined = Vec::with_capacity(
                                                full_path.len() + sub_path.len(),
                                            );
                                            joined.extend(full_path.iter().cloned());
                                            joined.extend(sub_path);
                                            additions.push((joined, target));
                                        }
                                    }
                                }
                            }
                            if let Some(LockBinding::Record { fields, guard }) =
                                places.get_mut(destination)
                            {
                                fields.retain(|(path, _)| {
                                    !path.starts_with(&full_path) && !full_path.starts_with(path)
                                });
                                *guard = None;
                                fields.extend(additions);
                            } else {
                                places.insert(
                                    *destination,
                                    LockBinding::Record {
                                        fields: additions,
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
                            if let Some(binding) =
                                places.get(source).and_then(|b| b.project(&full_path))
                            {
                                places.insert(res.place, binding);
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
                        resident_obligation: _,
                    } => {
                        let resolved = resolve_resource(&places, *place, path);
                        if !matches!(event, AtomicAccessEvent::Store { .. }) {
                            if let Some(target) = &resolved {
                                spin_state.record_atomic_observation(target);
                                if let Some(res) = op.result.scalar()
                                    && let Some(lock) = target.exact()
                                {
                                    let consumed_to_zero = match event {
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation: terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                            operand,
                                            ..
                                        }
                                        | AtomicAccessEvent::Swap { value: operand, .. } => {
                                            scalars
                                                .get(operand)
                                                .copied()
                                                .and_then(scalar_to_u64)
                                                == Some(0)
                                        }
                                        _ => false,
                                    };
                                    atomic_origins
                                        .insert(res.id, (lock.clone(), consumed_to_zero));
                                }
                            } else {
                                spin_state.mark_unknown_observation();
                            }
                        }
                        if !matches!(event, AtomicAccessEvent::Load { .. }) {
                            if let Some(target) = resolved {
                                // Any non-zero write to a cell invalidates prior
                                // `consumed_to_zero` flags on that cell in this block.
                                let clears_to_zero = matches!(
                                    event,
                                    AtomicAccessEvent::ReadModifyWrite {
                                        operation: terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                        operand,
                                        ..
                                    } | AtomicAccessEvent::Swap { value: operand, .. }
                                        | AtomicAccessEvent::Store { value: operand, .. }
                                        if scalars
                                            .get(operand)
                                            .copied()
                                            .and_then(scalar_to_u64)
                                            == Some(0)
                                );
                                if !clears_to_zero {
                                    for res in target.resources() {
                                        insert_resource(&mut non_zero_written_resources, res.clone());
                                        place_returned_case_preds.retain(|_, preds| {
                                            for entry in preds.iter_mut() {
                                                if entry.subject.conflicts_with(res) {
                                                    entry.consumed_to_zero = false;
                                                }
                                            }
                                            true
                                        });
                                    }
                                }
                                if let Some(lock) = target.exact() {
                                    match event {
                                        AtomicAccessEvent::Store { value, .. }
                                        | AtomicAccessEvent::Swap { value, .. } => {
                                            insert_resource(&mut path_writes, lock.clone());
                                            if !may_have_crashed {
                                                insert_resource(
                                                    &mut guaranteed_writes,
                                                    lock.clone(),
                                                );
                                                let eff = scalars
                                                    .get(value)
                                                    .copied()
                                                    .and_then(scalar_to_u64)
                                                    .map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::StoreConst,
                                                    );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    eff,
                                                );
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation:
                                                terminal_psi::AtomicReadModifyWrite::FetchOr,
                                            operand,
                                            ..
                                        } => {
                                            let const_op = scalars
                                                .get(operand)
                                                .copied()
                                                .and_then(scalar_to_u64);
                                            if const_op != Some(0) {
                                                insert_resource(&mut path_writes, lock.clone());
                                                if !may_have_crashed {
                                                    insert_resource(
                                                        &mut guaranteed_writes,
                                                        lock.clone(),
                                                    );
                                                    let eff = const_op.map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::FetchOrConst,
                                                    );
                                                    insert_write_effect(
                                                        &mut guaranteed_write_effects,
                                                        lock.clone(),
                                                        eff,
                                                    );
                                                }
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation:
                                                terminal_psi::AtomicReadModifyWrite::FetchAnd,
                                            operand,
                                            ..
                                        } => {
                                            if !may_have_crashed {
                                                let eff = scalars
                                                    .get(operand)
                                                    .copied()
                                                    .and_then(scalar_to_u64)
                                                    .map_or(
                                                        WriteEffect::Unknown,
                                                        WriteEffect::FetchAndConst,
                                                    );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    eff,
                                                );
                                            }
                                        }
                                        AtomicAccessEvent::ReadModifyWrite {
                                            operation:
                                                terminal_psi::AtomicReadModifyWrite::FetchAdd
                                                | terminal_psi::AtomicReadModifyWrite::FetchSub
                                                | terminal_psi::AtomicReadModifyWrite::FetchXor,
                                            operand,
                                            ..
                                        } if scalars
                                            .get(operand)
                                            .is_some_and(|&s| !is_zero_scalar(s)) =>
                                        {
                                            insert_resource(&mut path_writes, lock.clone());
                                            if !may_have_crashed {
                                                insert_resource(
                                                    &mut guaranteed_writes,
                                                    lock.clone(),
                                                );
                                                insert_write_effect(
                                                    &mut guaranteed_write_effects,
                                                    lock.clone(),
                                                    WriteEffect::Unknown,
                                                );
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                if let AtomicAccessEvent::Store { value, .. } = event
                                    && let Some(&scalar) = scalars.get(value)
                                {
                                    apply_store_to_targets(
                                        &target,
                                        scalar,
                                        &mut held,
                                        &mut def_stores,
                                    );
                                    for lock in target.resources() {
                                        events.push(ProtocolEvent::WriteSignal {
                                            subject: lock.clone(),
                                            value: scalar,
                                            guaranteed: !may_have_crashed
                                                && target.exact().is_some(),
                                        });
                                    }
                                } else {
                                    def_stores
                                        .retain(|(lock, _)| !target.resources().contains(lock));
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
                                spin_state.mark_non_interrupt_unresolved();
                            }
                        }
                    }
                    OperationKind::TrappingInteger { .. } => {
                        may_have_crashed = true;
                        block_may_crash[b_idx] = true;
                        machine_may_crash = true;
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    _ => {}
                }
            }
            let cleanup_op = block
                .operations
                .last()
                .map(|op| op.id)
                .unwrap_or_else(|| OperationId::new(1).expect("non-zero operation id"));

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
                    if let Terminator::ReturnStructural { source, .. } = &block.terminator {
                        let this_case = place_case.get(source).copied();
                        exit_returned_case = Some(match exit_returned_case {
                            None => this_case,
                            Some(prev) if prev == this_case => prev,
                            Some(_) => None,
                        });
                        if let Some(case_id) = this_case {
                            let incoming_pred =
                                block_incoming_predicate[b_idx].as_ref().and_then(|o| o.clone());
                            if let Some((_, existing)) =
                                returned_case_preds.iter_mut().find(|(c, _)| *c == case_id)
                            {
                                if *existing != incoming_pred {
                                    *existing = None;
                                }
                            } else {
                                returned_case_preds.push((case_id, incoming_pred));
                            }
                        }
                    } else {
                        exit_returned_case = Some(None);
                    }
                    let prev_len = events.len();
                    let cleanup_may_fail = self.apply_cleanups(
                        cleanup_actions,
                        &places,
                        machine.id,
                        cleanup_op,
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
                        &mut opaque_boundary_call,
                        &mut unresolved_binding,
                        &mut spin_state,
                        &mut callee_prepares_workers,
                    );
                    if may_have_crashed {
                        for ev in &mut events[prev_len..] {
                            if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                *guaranteed = false;
                            }
                        }
                    }
                    if cleanup_may_fail {
                        block_may_crash[b_idx] = true;
                        callee_may_diverge = true;
                        machine_may_crash = true;
                    }
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                    intersect_async_backed(&mut exit_async_backed, &async_backed);
                    intersect_resources(&mut exit_guaranteed_writes, &guaranteed_writes);
                    intersect_write_effects(
                        &mut exit_guaranteed_write_effects,
                        &guaranteed_write_effects,
                    );
                    exit_saw_must_unmasked = Some(
                        exit_saw_must_unmasked.map_or(saw_must_unmasked_path, |prev| {
                            prev && saw_must_unmasked_path
                        }),
                    );
                    exit_mask = Some(exit_mask.map_or(mask, |prev| prev.join(mask)));
                }
                Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. } => {
                    let feasible: Vec<_> =
                        crate::control_graph::feasible_bindings(block, conditions[b_idx]).collect();
                    let multi_arm = feasible.len() > 1;
                    for (arm, edge) in feasible.into_iter().enumerate() {
                        let (mut cleaned_held, mut cleaned_stores, mut cleaned_mask);
                        let (edge_held, edge_stores, edge_mask) = if edge.cleanup_actions.is_empty()
                        {
                            (&held, &def_stores, mask)
                        } else {
                            cleaned_held = held.clone();
                            cleaned_stores = def_stores.clone();
                            cleaned_mask = mask;
                            let prev_len = events.len();
                            let cleanup_may_fail = self.apply_cleanups(
                                edge.cleanup_actions,
                                &places,
                                machine.id,
                                cleanup_op,
                                &mut cleaned_held,
                                &mut cleaned_stores,
                                &mut cleaned_mask,
                                &mut enables_interrupts,
                                &mut all_acquires,
                                &mut all_constraints,
                                &mut all_unmasked,
                                &mut events,
                                &mut unknown_while_holding,
                                &mut unknown_call,
                                &mut opaque_boundary_call,
                                &mut unresolved_binding,
                                &mut spin_state,
                                &mut callee_prepares_workers,
                            );
                            if may_have_crashed || multi_arm {
                                for ev in &mut events[prev_len..] {
                                    if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                        *guaranteed = false;
                                    }
                                }
                            }
                            if cleanup_may_fail {
                                block_may_crash[b_idx] = true;
                                callee_may_diverge = true;
                                machine_may_crash = true;
                            }
                            (&cleaned_held, &cleaned_stores, cleaned_mask)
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
                        if join.back_edge
                            && !edge_held.is_empty()
                            && machine.contract.termination
                                != semantic_vocabulary::Termination::Terminates
                        {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                        }
                        propagate_edge(
                            &machine.blocks[successor],
                            successor,
                            &join,
                            edge.structural_arguments,
                            &places,
                            edge_held,
                            edge_stores,
                            edge_mask,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_mask,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                        for (param, arg) in machine.blocks[successor]
                            .structural_parameters
                            .iter()
                            .zip(edge.structural_arguments.iter())
                        {
                            if arg.path.is_empty() {
                                if let Some(&case) = place_case.get(&arg.place) {
                                    place_case.insert(param.place, case);
                                }
                                if let Some(preds) =
                                    place_returned_case_preds.get(&arg.place).cloned()
                                {
                                    place_returned_case_preds.insert(param.place, preds);
                                }
                            }
                        }
                        let async_changed = intersect_async_backed(
                            &mut block_async_backed[successor],
                            &async_backed,
                        );
                        let written_changed = intersect_resources(
                            &mut block_guaranteed_writes[successor],
                            &guaranteed_writes,
                        );
                        let path_written_changed =
                            intersect_resources(&mut block_path_writes[successor], &path_writes);
                        let enabling_changed = intersect_write_effects(
                            &mut block_guaranteed_write_effects[successor],
                            &guaranteed_write_effects,
                        );
                        let edge_incoming_pred: Option<(LockResource, ValuePredicate, bool)> =
                            match &block.terminator {
                                Terminator::Conditional {
                                    condition,
                                    when_true,
                                    when_false,
                                } => value_predicates.get(condition).and_then(|(res, pred, c)| {
                                    if edge.target == when_true.target
                                        && (when_true.target != when_false.target || arm == 0)
                                    {
                                        Some((res.clone(), *pred, *c))
                                    } else if edge.target == when_false.target {
                                        Some((res.clone(), pred.negate(), *c))
                                    } else {
                                        None
                                    }
                                }),
                                Terminator::Jump { .. } => block_incoming_predicate[b_idx]
                                    .as_ref()
                                    .and_then(|o| o.clone()),
                                _ => None,
                            };
                        let incoming_pred_changed = match &mut block_incoming_predicate[successor] {
                            None => {
                                block_incoming_predicate[successor] = Some(edge_incoming_pred);
                                true
                            }
                            Some(existing) => {
                                if *existing != edge_incoming_pred {
                                    let changed = existing.is_some();
                                    *existing = None;
                                    changed
                                } else {
                                    false
                                }
                            }
                        };
                        let mut consumed_wake_subject: Option<LockResource> = None;
                        if let Terminator::StructuralCase { source, cases, .. } = &block.terminator
                            && let Some(case_edge) = cases.get(arm)
                            && let Some(preds) = place_returned_case_preds.get(source)
                        {
                            for entry in preds.iter().filter(|p| p.case == case_edge.case) {
                                if entry.consumed_to_zero
                                    && WriteEffect::StoreConst(0)
                                        .implies(entry.predicate.negate())
                                {
                                    let wp = (entry.subject.clone(), entry.predicate);
                                    if !wait_predicates.contains(&wp) {
                                        wait_predicates.push(wp);
                                    }
                                    if multi_arm {
                                        consumed_wake_subject = Some(entry.subject.clone());
                                    }
                                }
                            }
                        }
                        block_masked_edges[b_idx].push((
                            MaskedCfgEdge {
                                from: b_idx,
                                to: successor,
                                must_unmask: saw_must_unmasked,
                                consumed_wake_edge: consumed_wake_subject.is_some(),
                            },
                            consumed_wake_subject,
                        ));
                        let crash_changed = may_have_crashed && !block_may_have_crashed[successor];
                        if crash_changed {
                            block_may_have_crashed[successor] = true;
                        }
                        let must_unmasked_changed = match block_must_unmasked[successor] {
                            None => {
                                block_must_unmasked[successor] = Some(must_unmasked);
                                true
                            }
                            Some(prev) => {
                                let next = prev && must_unmasked;
                                block_must_unmasked[successor] = Some(next);
                                next != prev
                            }
                        };
                        let saw_unmasked_changed = match block_saw_must_unmasked[successor] {
                            None => {
                                block_saw_must_unmasked[successor] = Some(saw_must_unmasked_path);
                                true
                            }
                            Some(prev) => {
                                let next = prev && saw_must_unmasked_path;
                                block_saw_must_unmasked[successor] = Some(next);
                                next != prev
                            }
                        };
                        if (async_changed
                            || written_changed
                            || path_written_changed
                            || enabling_changed
                            || incoming_pred_changed
                            || crash_changed
                            || must_unmasked_changed
                            || saw_unmasked_changed)
                            && !in_queue[successor]
                        {
                            in_queue[successor] = true;
                            worklist.push(successor);
                        }
                        if !incoming_edges[successor].contains(&incoming) {
                            incoming_edges[successor].push(incoming);
                        }
                    }
                }
                Terminator::InvokeNoNormal {
                    callee,
                    structural_arguments,
                    ..
                } => {
                    callee_may_diverge = true;
                    block_may_crash[b_idx] = true;
                    machine_may_crash = true;
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                    if let Some(callee_body) = self.summarize_machine(*callee, mask) {
                        let preceded_by_crash_or_wait = may_have_crashed
                            || events.iter().any(|ev| {
                                matches!(
                                    ev,
                                    ProtocolEvent::WaitSignal { .. }
                                        | ProtocolEvent::AcquireLock { .. }
                                )
                            });
                        let pre_call_stores = if callee_body.prepared_workers.is_empty() {
                            Vec::new()
                        } else {
                            def_stores.clone()
                        };
                        let held_before_call = !held.is_empty();
                        let prev_len = events.len();
                        spin_state.merge_callee_observations(
                            &callee_body.summary,
                            structural_arguments,
                            &places,
                        );
                        if let Err(failure) = apply_callee_summary(
                            &callee_body.summary,
                            structural_arguments,
                            &places,
                            machine.id,
                            cleanup_op,
                            &mut held,
                            &mut def_stores,
                            &mut mask,
                            &mut enables_interrupts,
                            &mut all_acquires,
                            &mut all_constraints,
                            &mut all_unmasked,
                            &mut events,
                        ) {
                            unresolved_binding.get_or_insert(failure);
                            spin_state.record_callee_unresolved(
                                &callee_body.summary,
                                structural_arguments,
                                &places,
                            );
                        }
                        if may_have_crashed {
                            for ev in &mut events[prev_len..] {
                                if let ProtocolEvent::WriteSignal { guaranteed, .. } = ev {
                                    *guaranteed = false;
                                }
                            }
                        }
                        if callee_body.summary.unknown_call.is_some() {
                            unknown_call.get_or_insert((machine.id, cleanup_op));
                            if held_before_call || !held.is_empty() {
                                unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            }
                        }
                        if callee_body.summary.opaque_boundary_call.is_some() {
                            opaque_boundary_call.get_or_insert((machine.id, cleanup_op));
                            if held_before_call || !held.is_empty() {
                                unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            }
                        }
                        if callee_body.summary.unknown_while_holding.is_some() {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                        }
                        record_guaranteed_writes_from_summary(
                            &callee_body.summary.guaranteed_writes,
                            structural_arguments,
                            &places,
                            &mut path_writes,
                        );
                        if !may_have_crashed {
                            record_guaranteed_writes_from_summary(
                                &callee_body.summary.guaranteed_writes,
                                structural_arguments,
                                &places,
                                &mut guaranteed_writes,
                            );
                            record_write_effects_from_summary(
                                &callee_body.summary.guaranteed_write_effects,
                                structural_arguments,
                                &places,
                                &mut guaranteed_write_effects,
                            );
                        }
                        record_async_worker_subjects(
                            &callee_body.summary.spawns_async_workers_on,
                            structural_arguments,
                            &places,
                            &mut async_backed,
                        );
                        let had_unresolved = unresolved_binding.is_some();
                        let prev_waits = cycle_wait_formals.len();
                        if propagate_cycle_wait_formals(
                            &callee_body.summary.cycle_wait_formals,
                            callee_body.summary.cycle_wait_atomics.as_deref(),
                            structural_arguments,
                            &places,
                            machine.id,
                            cleanup_op,
                            &async_backed,
                            &path_writes,
                            &mut cycle_wait_formals,
                            &mut unresolved_binding,
                        ) {
                            spin_state.merge_cycle_wait_atomics(
                                callee_body.summary.cycle_wait_atomics.as_deref(),
                                structural_arguments,
                                &places,
                            );
                        }
                        if (!had_unresolved && unresolved_binding.is_some())
                            || cycle_wait_formals.len() > prev_waits
                        {
                            spin_state.record_callee_unresolved(
                                &callee_body.summary,
                                structural_arguments,
                                &places,
                            );
                        }
                        callee_prepares_workers |= callee_body.summary.prepares_workers;
                        if !callee_body.prepared_workers.is_empty() {
                            let caller_args: Vec<Option<LockBinding>> = structural_arguments
                                .iter()
                                .map(|arg| capture_argument_binding(&places, arg))
                                .collect();
                            for worker in &callee_body.prepared_workers {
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
                                    pre_call_stores.clone()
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
                                                    !mapped.resources().contains(resource)
                                                });
                                                continue;
                                            };
                                            let mapped = mapped_lock.clone();
                                            if let Some(existing) = remapped_stores
                                                .iter_mut()
                                                .find(|(r, _)| r == &mapped)
                                            {
                                                existing.1 = *val;
                                            } else {
                                                remapped_stores.push((mapped, *val));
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
                    } else {
                        spin_state.mark_unknown_observation();
                        unknown_call.get_or_insert((machine.id, cleanup_op));
                        if !held.is_empty() {
                            unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                            for (held_lock, _) in &held {
                                insert_unmasked(
                                    &mut all_unmasked,
                                    held_lock.clone(),
                                    machine.id,
                                    cleanup_op,
                                );
                            }
                        }
                        def_stores.clear();
                        mask = MaskState::MayUnmasked;
                        enables_interrupts = true;
                    }
                }
                Terminator::Crash { .. } => {
                    block_may_crash[b_idx] = true;
                    machine_may_crash = true;
                    intersect_resources(&mut exit_guaranteed_writes, &[]);
                    intersect_write_effects(&mut exit_guaranteed_write_effects, &[]);
                    exit_saw_must_unmasked = Some(false);
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                }
                Terminator::EliminateEmpty { .. } | Terminator::ExternalCompletion { .. } => {}
                Terminator::PrivilegeExit { .. } => {
                    enables_interrupts = true;
                    if !held.is_empty() {
                        unknown_while_holding.get_or_insert((machine.id, cleanup_op));
                    }
                }
            }
            if events.iter().any(|ev| {
                matches!(
                    ev,
                    ProtocolEvent::WaitSignal { .. } | ProtocolEvent::AcquireLock { .. }
                )
            }) {
                block_may_block[b_idx] = true;
            }
            block_events[b_idx] = events;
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
            .iter()
            .filter_map(|(r, c)| Some((r.as_formal()?.clone(), *c)))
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

        if let Some(self_loop) = all_constraints
            .iter()
            .find(|e| e.before == e.after && e.before.as_formal().is_none())
        {
            unresolved_binding.get_or_insert(PrivateWaitFailure {
                machine: self_loop.machine,
                operation: self_loop.operation,
                cause: ProgressFailure::Deadlock,
            });
        }

        let must_execute = must_execute_without_crash(
            machine,
            entry_idx,
            &reachable,
            &block_may_crash,
            &conditions,
            &block_indices,
        );
        // If a block `b_wait` containing a `WaitSignal`/`AcquireLock` appears
        // AFTER `idx` in `rpo_order` yet can reach `idx` in the CFG (e.g. a loop
        // body after its loop exit in RPO), flattening in `rpo_order` would emit
        // `idx`'s `WriteSignal` before `b_wait`'s wait. Clear `guaranteed` there.
        let mut rpo_pos = vec![usize::MAX; block_count];
        for (pos, &idx) in rpo_order.iter().enumerate() {
            rpo_pos[idx] = pos;
        }
        let mut preceded_by_later_rpo_wait = vec![false; block_count];
        for wait_idx in 0..block_count {
            if !reachable[wait_idx] || !block_may_block[wait_idx] {
                continue;
            }
            let wait_pos = rpo_pos[wait_idx];
            let mut seen = vec![false; block_count];
            let mut stack = vec![wait_idx];
            seen[wait_idx] = true;
            while let Some(u) = stack.pop() {
                for edge in
                    crate::control_graph::feasible_bindings(&machine.blocks[u], conditions[u])
                {
                    if let Some(&next) = block_indices.get(&edge.target)
                        && !seen[next]
                    {
                        seen[next] = true;
                        if rpo_pos[next] < wait_pos {
                            preceded_by_later_rpo_wait[next] = true;
                        }
                        stack.push(next);
                    }
                }
            }
        }
        let all_protocol_events: Vec<ProtocolEvent<LockResource>> = rpo_order
            .into_iter()
            .filter(|&idx| reachable[idx])
            .flat_map(|idx| {
                let is_must = must_execute[idx] && !preceded_by_later_rpo_wait[idx];
                std::mem::take(&mut block_events[idx])
                    .into_iter()
                    .map(move |ev| match ev {
                        ProtocolEvent::WriteSignal {
                            subject,
                            value,
                            guaranteed,
                        } => ProtocolEvent::WriteSignal {
                            subject,
                            value,
                            guaranteed: guaranteed && is_must,
                        },
                        other => other,
                    })
            })
            .collect();
        let formal_protocol_events: Vec<ProtocolEvent<LockSubject>> = all_protocol_events
            .iter()
            .filter_map(|ev| match ev {
                ProtocolEvent::AcquireLock {
                    subject,
                    while_value,
                    machine,
                    operation,
                } => Some(ProtocolEvent::AcquireLock {
                    subject: subject.as_formal()?.clone(),
                    while_value: *while_value,
                    machine: *machine,
                    operation: *operation,
                }),
                ProtocolEvent::WaitSignal {
                    subject,
                    while_value,
                    held_locks,
                    machine,
                    operation,
                } => Some(ProtocolEvent::WaitSignal {
                    subject: subject.as_formal()?.clone(),
                    while_value: *while_value,
                    held_locks: held_locks
                        .iter()
                        .filter_map(|l| l.as_formal().cloned())
                        .collect(),
                    machine: *machine,
                    operation: *operation,
                }),
                ProtocolEvent::WriteSignal {
                    subject,
                    value,
                    guaranteed,
                } => Some(ProtocolEvent::WriteSignal {
                    subject: subject.as_formal()?.clone(),
                    value: *value,
                    guaranteed: *guaranteed,
                }),
                ProtocolEvent::MayResetSignal { subject } => Some(ProtocolEvent::MayResetSignal {
                    subject: subject.as_formal()?.clone(),
                }),
            })
            .collect();

        let nonformal_wait = all_protocol_events.iter().find_map(|ev| match ev {
            ProtocolEvent::WaitSignal {
                subject,
                machine,
                operation,
                ..
            } if subject.as_formal().is_none() => Some((*machine, *operation)),
            _ => None,
        });
        let may_diverge = machine.contract.termination
            != semantic_vocabulary::Termination::Terminates
            && (super::super::spin::has_control_cycle(machine)
                || callee_may_diverge
                || unknown_call.is_some()
                || nonformal_wait.is_some());

        let block_may_crash_or_block: Vec<bool> = block_may_crash
            .iter()
            .zip(&block_may_block)
            .map(|(&c, &b)| c || b)
            .collect();
        let must_execute_before_wait = must_execute_without_crash(
            machine,
            entry_idx,
            &reachable,
            &block_may_crash_or_block,
            &conditions,
            &block_indices,
        );
        let prepared_workers: Vec<PreparedWorker> = block_workers
            .into_iter()
            .enumerate()
            .flat_map(|(idx, workers)| {
                let block_guaranteed = reachable[idx] && must_execute_before_wait[idx];
                workers.into_iter().map(move |mut worker| {
                    worker.guaranteed &= block_guaranteed;
                    if !worker.guaranteed {
                        worker.initial_stores.clear();
                    }
                    worker
                })
            })
            .collect();
        let prepares_workers = !prepared_workers.is_empty() || callee_prepares_workers;
        cycle_wait_formals.sort_unstable();
        cycle_wait_formals.dedup();
        let formal_async_spawns: Vec<AsyncBackedField<LockSubject>> = exit_async_backed
            .unwrap_or_default()
            .into_iter()
            .filter_map(|entry| {
                let mutated = entry.mutated.as_formal()?.clone();
                let blocked_on = entry.blocked_on.map(|waits| {
                    waits
                        .into_iter()
                        .filter_map(|w| w.as_formal().cloned())
                        .collect()
                });
                Some(AsyncBackedField {
                    mutated,
                    blocked_on,
                })
            })
            .collect();
        let mut formal_guaranteed_writes: Vec<LockSubject> = exit_guaranteed_writes
            .unwrap_or_default()
            .into_iter()
            .filter_map(|res| res.as_formal().cloned())
            .collect();
        formal_guaranteed_writes.sort();
        formal_guaranteed_writes.dedup();
        let mut formal_guaranteed_write_effects: Vec<(LockSubject, WriteEffect)> =
            exit_guaranteed_write_effects
                .unwrap_or_default()
                .into_iter()
                .filter_map(|(res, eff)| res.as_formal().cloned().map(|s| (s, eff)))
                .collect();
        formal_guaranteed_write_effects.sort();
        formal_guaranteed_write_effects.dedup();
        let mut formal_returned_case_predicates: Vec<ReturnedCasePredicate<LockSubject>> =
            returned_case_preds
                .into_iter()
                .filter_map(|(case, pred_opt)| {
                    let (res, predicate, consumed_to_zero) = pred_opt?;
                    let subject = res.as_formal().cloned()?;
                    Some(ReturnedCasePredicate {
                        case,
                        subject,
                        predicate,
                        consumed_to_zero,
                    })
                })
                .collect();
        formal_returned_case_predicates.sort();
        formal_returned_case_predicates.dedup();
        let own_cycle_wait = spin_cycle_failure.is_some() || own_shared_cycle;
        let all_masked_edges: Vec<MaskedCfgEdge> = block_masked_edges
            .into_iter()
            .flatten()
            .map(|(mut edge, subject)| {
                if let Some(subj) = subject
                    && non_zero_written_resources
                        .iter()
                        .any(|w| w.conflicts_with(&subj))
                {
                    edge.consumed_wake_edge = false;
                }
                edge
            })
            .collect();
        let has_unmasked_cycle = own_cycle_wait
            && masked_subgraph_is_acyclic(block_count, &reachable, &all_masked_edges);
        if let Some(failure) = spin_cycle_failure {
            unresolved_binding.get_or_insert(failure);
        }
        let mut formal_interrupt_wait_predicates: Vec<(LockSubject, ValuePredicate)> =
            wait_predicates
                .into_iter()
                .filter_map(|(res, pred)| res.as_formal().cloned().map(|s| (s, pred)))
                .collect();
        for entry in &spin_state.callee_interrupt_wait_predicates {
            if !formal_interrupt_wait_predicates.contains(entry) {
                formal_interrupt_wait_predicates.push(entry.clone());
            }
        }
        formal_interrupt_wait_predicates.sort();
        formal_interrupt_wait_predicates.dedup();
        let interrupt_wait_subjects = if !spin_state.non_interrupt_unresolved
            && (unresolved_binding.is_some() || !cycle_wait_formals.is_empty())
            && (!own_cycle_wait || has_unmasked_cycle)
        {
            let mut combined: Option<Vec<LockSubject>> = Some(Vec::new());
            if own_cycle_wait {
                if let Some(obs) = &spin_state.observed_atomics {
                    if obs.is_empty() {
                        combined = None;
                    } else if let Some(dest) = combined.as_mut() {
                        for subject in obs {
                            if !dest.contains(subject) {
                                dest.push(subject.clone());
                            }
                        }
                    }
                } else {
                    combined = None;
                }
            }
            if spin_state.has_callee_interrupt_wait {
                if let Some(callee_waits) = &spin_state.callee_interrupt_wait_subjects {
                    if callee_waits.is_empty() {
                        combined = None;
                    } else if let Some(dest) = combined.as_mut() {
                        for subject in callee_waits {
                            if !dest.contains(subject) {
                                dest.push(subject.clone());
                            }
                        }
                    }
                } else {
                    combined = None;
                }
            }
            combined.filter(|subjects| !subjects.is_empty())
        } else {
            None
        };

        let mut cycle_wait_atomics = spin_state.cycle_wait_atomics;
        if own_shared_cycle {
            match (&mut cycle_wait_atomics, &spin_state.observed_atomics) {
                (_, None) => cycle_wait_atomics = None,
                (Some(dest), Some(obs)) => {
                    for subj in obs {
                        if !dest.contains(subj) {
                            dest.push(subj.clone());
                        }
                    }
                }
                (None, Some(_)) => {}
            }
        }

        Some(BodyAnalysis {
            summary: LockOrderSummary {
                acquires: formal_acquires,
                holds_on_return: formal_holds,
                definite_stores: formal_stores,
                constraints: formal_constraints,
                held_while_unmasked: formal_unmasked,
                enables_interrupts,
                definitely_enables_interrupts: exit_saw_must_unmasked.unwrap_or(false),
                masks_on_return: exit_mask == Some(MaskState::Masked),
                returned_guard,
                returned_references: self.returned_references(machine),
                protocol_events: formal_protocol_events,
                unknown_while_holding,
                unknown_call,
                unresolved_binding,
                may_diverge,
                prepares_workers,
                nonformal_wait,
                opaque_boundary_call,
                may_crash: machine_may_crash,
                observed_atomics: spin_state.observed_atomics,
                interrupt_wait_subjects,
                cycle_wait_formals,
                cycle_wait_atomics,
                spawns_async_workers_on: formal_async_spawns,
                guaranteed_writes: formal_guaranteed_writes,
                guaranteed_write_effects: formal_guaranteed_write_effects,
                interrupt_wait_predicates: formal_interrupt_wait_predicates,
                returned_case_predicates: formal_returned_case_predicates,
                returned_case: exit_returned_case.flatten(),
            },
            all_constraints,
            all_protocol_events,
            exit_held,
            prepared_workers,
            spawns_async_callbacks,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn step_declared_call(
        &mut self,
        machine: &TerminalMachine,
        op: &Operation,
        alloc_id: usize,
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
        opaque_boundary_call: &mut Option<(MachineId, OperationId)>,
        unresolved_binding: &mut Option<PrivateWaitFailure>,
        spin_state: &mut ObservedSpinState,
        prepared_workers: &mut Vec<PreparedWorker>,
        callee_prepares_workers: &mut bool,
        cycle_wait_formals: &mut Vec<usize>,
        async_backed: &mut Vec<AsyncBackedField<LockResource>>,
        guaranteed_writes: &mut Vec<LockResource>,
        path_writes: &mut Vec<LockResource>,
        guaranteed_write_effects: &mut Vec<(LockResource, WriteEffect)>,
        place_case: &mut Facts<PlaceId, semantic_vocabulary::StructuralCaseId>,
        place_returned_case_preds: &mut Facts<PlaceId, Vec<ReturnedCasePredicate<LockResource>>>,
        call_definitely_enables: &mut bool,
        spawns_async_callbacks: &mut bool,
        may_have_crashed: bool,
        preceded_by_crash_or_wait: bool,
    ) -> (bool, bool) {
        if let TargetMachineCallable::Boundary(slot) = call.callee {
            for (cb_id, mutations) in super::super::async_workers::async_mutating_callback_fields(
                self.module,
                machine.id,
                op.id,
                slot,
                call.structural_arguments,
                self.boundary,
            ) {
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
                    if let Err(failure) = super::checks::bind_constraints(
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
                let must_mutations: Vec<_> = mutations
                    .into_iter()
                    .filter_map(|mut m| {
                        let subj = LockSubject {
                            parameter: m.callback_param,
                            path: m.path.clone(),
                        };
                        if cb_body.summary.guaranteed_writes.contains(&subj) {
                            m.blocked_on = None;
                            Some(m)
                        } else if m.blocked_on.as_ref().is_none_or(|waits| !waits.is_empty()) {
                            Some(m)
                        } else {
                            None
                        }
                    })
                    .collect();
                record_async_worker_mutations(
                    &must_mutations,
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
                return (false, false);
            }
            // `view_static_interrupt_arrival_frame`: borrows the captured
            // 21-word hardware arrival frame; acquires no locks and cannot crash.
            if self
                .module
                .boundary_machine(slot)
                .and_then(|row| row.declaration.as_ref())
                .is_some_and(|decl| {
                    decl.execution == CheckedBoundaryExecution::StaticInterruptArrivalFrame
                })
            {
                return (false, false);
            }
        }

        let resolved = SelectedCall::resolve(call.callee, self.boundary);
        match resolved {
            Some(SelectedCall::Local(callee_id)) => {
                if let Some(callee) = self.summarize_machine(callee_id, *mask) {
                    let pre_call_stores = if callee.prepared_workers.is_empty() {
                        Vec::new()
                    } else {
                        def_stores.clone()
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
                        for worker in &callee.prepared_workers {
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
                                pre_call_stores.clone()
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
                        let may_acquire_lock =
                            callee_machine.operations().any(|op| {
                                matches!(
                                    op.kind,
                                    OperationKind::AtomicAccess { event, .. }
                                        if !matches!(event, AtomicAccessEvent::Store { .. })
                                )
                            }) || super::super::spin::may_spin(self.module, callee_machine);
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
                                super::super::spin::atomic_dependent_cycle_status(
                                    self.module,
                                    callee_machine,
                                    self.boundary,
                                ),
                                super::super::spin::AtomicCycleStatus::SharedParameters(_)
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
                            insert_unmasked(all_unmasked, held_lock.clone(), machine.id, op.id);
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
                            insert_unmasked(all_unmasked, held_lock.clone(), machine.id, op.id);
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
                        insert_unmasked(all_unmasked, held_lock.clone(), machine.id, op.id);
                    }
                }
                def_stores.clear();
                *mask = MaskState::MayUnmasked;
                *enables_interrupts = true;
                return (true, true);
            }
            None => {
                // Ignore inert boundary calls that cannot touch any lock, crash, or mask state.
                let is_inert = match call.callee {
                    TargetMachineCallable::Boundary(slot) => {
                        super::super::spin::is_inert_compiler_boundary(self.module, slot)
                            || self.module.boundary_machine(slot).is_some_and(|row| {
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
                            super::super::spin::pure_external_boundary_atomic_param_indices(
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
                            insert_unmasked(all_unmasked, held_lock.clone(), machine.id, op.id);
                        }
                    }
                }
                let (may_diverge, may_crash) = match call.callee {
                    TargetMachineCallable::Boundary(slot) => {
                        match self.module.boundary_machine(slot) {
                            Some(row) => (
                                !row.unconditional_termination,
                                !row.crash_routes.is_empty()
                                    || row.completion
                                        != semantic_vocabulary::BoundaryCompletion::NormalReturn,
                            ),
                            None => (true, true),
                        }
                    }
                    TargetMachineCallable::Machine(_) => (true, true),
                };
                return (may_diverge, may_crash);
            }
        }
        (false, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_cleanups(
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
                            insert_unmasked(
                                all_unmasked,
                                held_lock.clone(),
                                caller_machine,
                                caller_operation,
                            );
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
                            insert_unmasked(
                                all_unmasked,
                                held_lock.clone(),
                                caller_machine,
                                caller_operation,
                            );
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
                        insert_unmasked(
                            all_unmasked,
                            held_lock.clone(),
                            caller_machine,
                            caller_operation,
                        );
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

fn is_zero_scalar(scalar: Scalar) -> bool {
    matches!(
        scalar,
        Scalar::Integer {
            value: semantic_vocabulary::IntegerValue::Unsigned(0)
                | semantic_vocabulary::IntegerValue::Signed(0),
            ..
        } | Scalar::Boolean(false)
    )
}

fn insert_resource(list: &mut Vec<LockResource>, resource: LockResource) {
    if !list.contains(&resource) {
        list.push(resource);
    }
}

fn intersect_resources(slot: &mut Option<Vec<LockResource>>, incoming: &[LockResource]) -> bool {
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

fn record_guaranteed_writes_from_summary(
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

fn insert_write_effect(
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

fn intersect_write_effects(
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

fn record_write_effects_from_summary(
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

fn record_returned_case_predicates_from_summary(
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

fn insert_async_backed(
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

fn intersect_async_backed(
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

fn record_async_worker_mutations(
    mutations: &[super::super::async_workers::AsyncMutation],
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

fn record_async_worker_subjects(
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

fn async_entry_is_enabled(
    entry: &AsyncBackedField<LockResource>,
    guaranteed_writes: &[LockResource],
) -> bool {
    crate::storage::synchronization::sync_model::async_entry_is_enabled(entry, guaranteed_writes)
}

fn resource_is_async_backed(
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
fn propagate_cycle_wait_formals(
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

#[cfg(test)]
mod path_write_tests {
    use super::*;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{
        ContractId, CrashCause, EdgeId, IntegerSign, IntegerType, IntegerValue, ScalarType,
        StructuralPlaceKind, StructuralTypeId, Termination, ValueId,
    };
    use terminal_psi::{
        Block, CrashRouteBucket, MachineContract, Operation, OperationResult,
        RegisterTargetApplicability, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
        TerminalIdentityIndex, TerminalMachineResult, ValueDeclaration,
    };

    fn fallible_then_store_module(may_crash: bool) -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let fallible_id = MachineId::new(2).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));

        let p_shared = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let v_one = ValueId::new(1).unwrap();

        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: fallible_id,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: v_one,
                scalar_type: ScalarType::Integer(u64_ty),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Unit,
            OperationKind::AtomicAccess {
                place: p_shared,
                path: vec![field(1)],
                event: AtomicAccessEvent::Store {
                    value: v_one,
                    ordering: MemoryOrdering::Publish,
                },
                resident_obligation: None,
            },
        ));

        let mut entry_contract = MachineContract::empty(ContractId::new(1).unwrap());
        entry_contract.termination = Termination::Terminates;
        entry_contract.result = TerminalMachineResult::Unit;
        entry_contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_shared,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_shared,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract: entry_contract,
        };

        let b_fallible = BlockId::new(2).unwrap();
        let fallible_block = Block::plain(
            b_fallible,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        let mut fallible_contract = MachineContract::empty(ContractId::new(2).unwrap());
        fallible_contract.termination = Termination::Terminates;
        fallible_contract.result = TerminalMachineResult::Unit;
        if may_crash {
            fallible_contract.crash_routes = vec![CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: Vec::new(),
            }];
        }
        let fallible_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: fallible_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_fallible,
            blocks: vec![fallible_block],
            contract: fallible_contract,
        };

        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![entry_machine, fallible_machine];
        module
    }

    #[test]
    fn fallible_predecessor_keeps_exit_guaranteed_writes_empty() {
        let no_boundary = |_: BoundaryMachineId| None;

        let crashing = fallible_then_store_module(true);
        let mut analyzer = Analyzer::new(&crashing, &no_boundary);
        let body = analyzer
            .summarize_machine(MachineId::new(1).unwrap(), MaskState::MayUnmasked)
            .expect("entry analysis should succeed");
        assert!(
            body.summary.guaranteed_writes.is_empty(),
            "a write after a potentially crashing call must not enter exit guaranteed_writes"
        );

        let total = fallible_then_store_module(false);
        let mut analyzer = Analyzer::new(&total, &no_boundary);
        let body = analyzer
            .summarize_machine(MachineId::new(1).unwrap(), MaskState::MayUnmasked)
            .expect("entry analysis should succeed");
        assert_eq!(
            body.summary.guaranteed_writes,
            vec![LockSubject {
                parameter: 0,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
            }],
            "a write after a non-crashing call enters exit guaranteed_writes"
        );
    }

    #[test]
    fn cycle_wait_atomics_excludes_non_cycle_observations_and_checks_post_wait_backing() {
        let entry_id = MachineId::new(1).unwrap();
        let state_ty = StructuralTypeId::new(1).unwrap();
        let field = |n| StructuralPathSegment::Field(TerminalIdentityIndex(n));
        let b_wait = BoundaryMachineId::new(1).unwrap();
        let b_wake = BoundaryMachineId::new(2).unwrap();

        let p_shared = PlaceId::new(1).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        let shared_arg = StructuralArgument {
            place: p_shared,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: b_wait,
                arguments: Vec::new(),
                structural_arguments: vec![shared_arg.clone()],
                requirement_obligations: Vec::new(),
                completion_receipts: Vec::new(),
            },
        ));
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: b_wake,
                arguments: Vec::new(),
                structural_arguments: vec![shared_arg],
                requirement_obligations: Vec::new(),
                completion_receipts: Vec::new(),
            },
        ));
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.termination = Termination::NoGuarantee;
        contract.result = TerminalMachineResult::Unit;
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: p_shared,
            position: 0,
            structural_type: state_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }];
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: entry_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: p_shared,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_id);
        module.machines = vec![machine];

        let f1 = LockSubject {
            parameter: 0,
            path: vec![field(1)],
        };
        let waiter_summary = std::sync::Arc::new(LockOrderSummary {
            observed_atomics: Some(vec![f1.clone()]),
            cycle_wait_formals: vec![0],
            cycle_wait_atomics: Some(vec![f1.clone()]),
            ..LockOrderSummary::default()
        });
        // Non-cycle waker/spawner whose `observed_atomics` is `None`: must not
        // pollute `wrapper`'s `cycle_wait_atomics`.
        let waker_summary = std::sync::Arc::new(LockOrderSummary {
            observed_atomics: None,
            cycle_wait_formals: Vec::new(),
            cycle_wait_atomics: Some(Vec::new()),
            ..LockOrderSummary::default()
        });
        let boundary = |slot: BoundaryMachineId| {
            if slot == b_wait {
                Some(SelectedCall::ImportedLockOrder(waiter_summary.clone()))
            } else if slot == b_wake {
                Some(SelectedCall::ImportedLockOrder(waker_summary.clone()))
            } else {
                None
            }
        };
        let mut analyzer = Analyzer::new(&module, &boundary);
        let body = analyzer
            .summarize_machine(entry_id, MaskState::MayUnmasked)
            .expect("wrapper summary should succeed");
        assert_eq!(body.summary.cycle_wait_formals, vec![0]);
        assert_eq!(body.summary.cycle_wait_atomics, Some(vec![f1]));

        // Positive & negative twins for post-wait async backing against `cycle_wait_atomics`:
        let local_arg = StructuralArgument {
            place: p_shared,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        let mut places = Facts::default();
        places.insert(
            p_shared,
            LockBinding::Resource(LockTargets::One(LockResource::local(0, Vec::new()))),
        );
        let backed_ok = vec![AsyncBackedField {
            mutated: LockResource::local(0, vec![field(1)]),
            blocked_on: Some(vec![LockResource::local(0, vec![field(2)])]),
        }];
        let mut caller_formals = Vec::new();
        let mut unresolved = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_ok,
            &[LockResource::local(0, vec![field(2)])],
            &mut caller_formals,
            &mut unresolved,
        );
        assert!(
            unresolved.is_none(),
            "post-wait async backing with discharged wait cell must pass: {unresolved:?}"
        );

        let mut unresolved_missing_write = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_ok,
            &[],
            &mut caller_formals,
            &mut unresolved_missing_write,
        );
        assert_eq!(
            unresolved_missing_write.map(|f| f.cause),
            Some(ProgressFailure::Unproved),
            "post-wait async backing without discharging wait cell must reject"
        );

        let backed_empty_waits = vec![AsyncBackedField {
            mutated: LockResource::local(0, vec![field(1)]),
            blocked_on: Some(Vec::new()),
        }];
        let mut unresolved_empty_waits = None;
        propagate_cycle_wait_formals(
            &body.summary.cycle_wait_formals,
            body.summary.cycle_wait_atomics.as_deref(),
            std::slice::from_ref(&local_arg),
            &places,
            entry_id,
            OperationId::new(1).unwrap(),
            &backed_empty_waits,
            &[LockResource::local(0, vec![field(2)])],
            &mut caller_formals,
            &mut unresolved_empty_waits,
        );
        assert_eq!(
            unresolved_empty_waits.map(|f| f.cause),
            Some(ProgressFailure::Unproved),
            "empty blocked_on (conditional non-blocking write) must reject"
        );
    }
}
