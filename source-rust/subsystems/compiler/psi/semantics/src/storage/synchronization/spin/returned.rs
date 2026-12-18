// Support module for `spin`: classifies which boundaries and callees can
// observe atomics, runs whole-module O(V + E) spin reachability, and traces
// scalar-returning helpers back to a single observed cell and comparison.
use super::{
    Arguments, Attempt, Comparison, Facts, ForwardedWait, Operand, Read, SpinCondition, Subjects,
    TargetMachineCallable, TerminalModule, Terminator, Trace, Word,
};
use crate::synchronization::selected::BoundaryResolver;

/// Returns `true` for compiler-implemented boundaries that only project a
/// structural view or installed interrupt context, partition run descriptors,
/// or initialize and retire plain storage. These do not invoke profile hooks, observe
/// atomics, acquire locks, or change interrupt masks.
pub(in crate::storage::synchronization) fn is_inert_compiler_boundary(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let is_access_primitive = module.access.access_lifecycle_plans.iter().any(|plan| {
        plan.boundary == boundary
            && matches!(
                &plan.execution,
                terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
            )
    });
    if is_access_primitive {
        return true;
    }
    module
        .boundary_machine(boundary)
        .and_then(|row| row.declaration.as_ref())
        .is_some_and(|decl| {
            matches!(
                decl.execution,
                terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                    | terminal_psi::CheckedBoundaryExecution::RunPartition(_)
                    | terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
                    | terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
                    | terminal_psi::CheckedBoundaryExecution::ByteRun(_)
                    | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
                    | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
            )
        })
}

/// An observation may affect a call's result and writable arguments. A shared
/// input can carry it back to the loop only via interior mutation. Keep opaque
/// storage, unknown calls and shared atomic cells conservative.
pub(super) fn is_read_only_input(
    module: &TerminalModule,
    callee: TargetMachineCallable,
    index: usize,
    argument: &terminal_psi::StructuralArgument,
) -> bool {
    use terminal_psi::StructuralAccess::SharedBorrow;
    let TargetMachineCallable::Machine(id) = callee else {
        return false;
    };
    argument.access == SharedBorrow
        && module
            .machine(id)
            .and_then(|machine| machine.structural_parameters.get(index))
            .is_some_and(|param| {
                param.access == SharedBorrow
                    && !structural_type_may_contain_atomic(module, param.structural_type)
            })
}

fn structural_type_may_contain_atomic(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
) -> bool {
    use crate::slot_worklist::SlotWorklist;
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};
    let catalog = &module.types.structural_types;
    let Some(root_slot) = terminal_psi::types::structural_type_position(catalog, root) else {
        return true;
    };
    let root_declaration = &catalog[root_slot];
    if root_declaration.has_erased_lifetimes {
        return true;
    }
    match &root_declaration.shape {
        StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_) => {
            return false;
        }
        StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter => return true,
        _ => {}
    }
    let mut worklist = SlotWorklist::default();
    worklist.enqueue_slot(root_slot);
    while let Some(slot) = worklist.pop() {
        let declaration = &catalog[slot];
        if declaration.has_erased_lifetimes {
            return true;
        }
        let mut inspect_fields = |fields: &[terminal_psi::StructuralFieldDeclaration]| -> bool {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                match &field.field_type {
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => {}
                    StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_) => return true,
                    StructuralFieldType::Structural(nested) => {
                        if !worklist.enqueue_type(catalog, *nested) {
                            return true;
                        }
                    }
                }
            }
            false
        };
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_) => {}
            StructuralTypeShape::Reference {
                referent: child, ..
            }
            | StructuralTypeShape::ElementView { element: child, .. }
            | StructuralTypeShape::FixedArray { element: child, .. } => {
                if !worklist.enqueue_type(catalog, *child) {
                    return true;
                }
            }
            StructuralTypeShape::Record { fields, .. } => {
                if inspect_fields(fields) {
                    return true;
                }
            }
            StructuralTypeShape::Sum { cases } => {
                if cases.iter().any(|case| inspect_fields(&case.fields)) {
                    return true;
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                if inspect_fields(fields) || cases.iter().any(|case| inspect_fields(&case.fields)) {
                    return true;
                }
            }
            StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter => return true,
        }
    }
    false
}

fn pure_external_boundary_structural_params(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&[terminal_psi::StructuralParameterDeclaration]> {
    let row = module.boundary_machine(boundary)?;
    if row.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
        )
    }) {
        return Some(&[]);
    }
    let abi = module.boundary_calling_abi(boundary).ok()?;
    let storage = abi.storage.as_ref().ok()?;
    if !(row.has_valid_parameter_order()
        && storage.telescope.binders.is_empty()
        && storage.telescope.direct_callbacks.is_empty()
        && row.published_synchronous_entries.is_empty()
        && row
            .attachment
            .is_none_or(|ty| !structural_type_may_contain_atomic(module, ty))
        && row
            .result
            .structural()
            .is_none_or(|ty| !structural_type_may_contain_atomic(module, ty)))
    {
        return None;
    }
    Some(&row.structural_parameters)
}

/// Yield positions in the structural argument slice that may carry atomic
/// observations. An empty scan proves there are none. An incomplete header
/// or another observation path (such as a callback) returns `None`.
pub(in crate::storage::synchronization) fn pure_external_boundary_atomic_param_indices(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<impl Iterator<Item = usize> + '_> {
    let parameters = pure_external_boundary_structural_params(module, boundary)?;
    Some(
        parameters
            .iter()
            .enumerate()
            .filter_map(move |(index, parameter)| {
                structural_type_may_contain_atomic(module, parameter.structural_type)
                    .then_some(index)
            }),
    )
}

pub(in crate::storage::synchronization) fn is_non_atomic_external_boundary(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    pure_external_boundary_atomic_param_indices(module, boundary)
        .is_some_and(|mut indices| indices.next().is_none())
}

/// Whole-module O(V + E) equivalent of
/// `module.machines.iter().any(|machine| may_spin(module, machine))`.
/// Computes direct non-store atomic observers first and propagates backward
/// along structural-argument call edges instead of running a fresh DFS per call.
pub(super) fn may_any_machine_spin(
    module: &TerminalModule,
    boundary: BoundaryResolver<'_>,
) -> bool {
    let machines = &module.machines;
    let count = machines.len();
    if count == 0 {
        return false;
    }
    let mut states = Vec::with_capacity(count);
    let mut any_atomic = false;
    let mut any_callback = false;
    for machine in machines {
        let has_backedge = super::has_control_cycle(machine);
        let mut direct_atomic = false;
        for operation in machine.operations() {
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::AtomicAccess { event, .. }
                    if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. })
            ) {
                direct_atomic = true;
            }
            any_callback |= operation.kind.callable_invocation().is_some();
            if let Some(call) = operation.declared_invocation()
                && !call.structural_arguments.is_empty()
                && let TargetMachineCallable::Boundary(identity) = call.callee
                && !is_inert_compiler_boundary(module, identity)
                && !is_non_atomic_external_boundary(module, identity)
                && !matches!(
                    boundary(identity),
                    Some(super::super::selected::SelectedCall::Local(_))
                )
            {
                // A non-local observer can re-enter without a local backedge.
                return true;
            }
        }
        any_atomic |= direct_atomic;
        if (direct_atomic && has_backedge) || (any_atomic && any_callback) {
            return true;
        }
        states.push(SpinState {
            has_backedge,
            terminates: machine.contract.termination
                == semantic_vocabulary::Termination::Terminates,
            can_observe: direct_atomic,
            reached: false,
        });
    }
    if !any_atomic {
        return false;
    }
    let dense = machines
        .iter()
        .enumerate()
        .all(|(slot, machine)| machine.id.get() == (slot as u64) + 1);
    let by_id = if dense {
        Facts::default()
    } else {
        machines
            .iter()
            .enumerate()
            .map(|(slot, machine)| (machine.id, slot))
            .collect()
    };
    let slot_of = |id: semantic_vocabulary::MachineId| -> Option<usize> {
        if dense {
            let slot = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (slot < count).then_some(slot)
        } else {
            by_id.get(&id).copied()
        }
    };
    // Calls arrive in caller order. Each machine owns one contiguous range.
    let mut callee_offsets = Vec::with_capacity(count + 1);
    let mut callees = Vec::new();
    callee_offsets.push(0);
    for machine in machines {
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(call) = operation.declared_invocation()
                    && let Some(super::super::selected::SelectedCall::Local(callee_id)) =
                        super::super::selected::SelectedCall::resolve(call.callee, boundary)
                    && let Some(slot) = slot_of(callee_id)
                {
                    callees.push(slot);
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = block.terminator
                && let Some(slot) = slot_of(callee)
            {
                callees.push(slot);
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && let Some(slot) = slot_of(invocation.cleanup_machine)
                    {
                        callees.push(slot);
                    }
                }
            }
        }
        callee_offsets.push(callees.len());
    }
    !callees.is_empty() && calls_may_spin(&mut states, &callee_offsets, &callees)
}

#[derive(Clone, Copy, Default)]
struct SpinState {
    has_backedge: bool, // True if this machine's CFG contains a directed cycle.
    terminates: bool,   // True if the machine contract promises Termination::Terminates.
    can_observe: bool, // True if this machine directly or transitively observes a non-store atomic.
    reached: bool,     // Visited flag for the forward walk from observer machines into callees.
}

/// Direct observers with their own control cycles were handled in the initial scan.
fn calls_may_spin(states: &mut [SpinState], callee_offsets: &[usize], callees: &[usize]) -> bool {
    let count = states.len();
    let callees_of = |slot: usize| &callees[callee_offsets[slot]..callee_offsets[slot + 1]];
    // Each write cursor starts at the beginning of its range. Filling the
    // range advances it to the end, leaving the reverse offsets in place.
    let mut caller_offsets = vec![0usize; count + 1];
    for &callee in callees {
        caller_offsets[callee + 1] += 1;
    }
    let mut start = 0;
    for offset in &mut caller_offsets[1..] {
        let incoming = *offset;
        *offset = start;
        start += incoming;
    }
    let mut callers = vec![0usize; callees.len()];
    let mut pending = Vec::with_capacity(count);
    for (caller, state) in states.iter().enumerate() {
        if state.can_observe {
            pending.push(caller);
        }
        for &callee in callees_of(caller) {
            let cursor = &mut caller_offsets[callee + 1];
            callers[*cursor] = caller;
            *cursor += 1;
        }
    }
    // Keep the entire observer closure as the seeds of the forward walk.
    let mut cursor = 0;
    while cursor < pending.len() {
        let callee = pending[cursor];
        cursor += 1;
        for &caller in &callers[caller_offsets[callee]..caller_offsets[callee + 1]] {
            if states[caller].has_backedge {
                return true;
            }
            if !states[caller].can_observe {
                states[caller].can_observe = true;
                pending.push(caller);
            }
        }
    }
    // A loaded scalar can also flow into a non-terminating callee's loop.
    let mut observers_left = pending.len();
    while let Some(caller) = pending.pop() {
        for &callee in callees_of(caller) {
            let state = &mut states[callee];
            if state.has_backedge && !state.terminates {
                return true;
            }
            if !state.can_observe && !state.reached {
                state.reached = true;
                pending.push(callee);
            }
        }
    }
    // Every caller of an observer is itself an observer. Reuse the reverse
    // offsets as incoming counts and peel off roots until only cycles and
    // their descendants remain.
    let incoming = &mut caller_offsets;
    for (slot, state) in states.iter().enumerate() {
        incoming[slot] = incoming[slot + 1] - incoming[slot];
        if state.can_observe && incoming[slot] == 0 {
            pending.push(slot);
        }
    }
    while let Some(caller) = pending.pop() {
        observers_left -= 1;
        for &callee in callees_of(caller) {
            if states[callee].can_observe {
                incoming[callee] -= 1;
                if incoming[callee] == 0 {
                    pending.push(callee);
                }
            }
        }
    }
    observers_left != 0
}

/// Ordinary scalar calls in loops are common. Only visit the caller's wait
/// state if a reachable scalar helper can actually observe an atomic word.
pub(super) fn may_observe(module: &TerminalModule, entry: TargetMachineCallable) -> bool {
    may_observe_with_boundary(module, entry, &|_| None)
}

pub(super) fn may_observe_with_boundary(
    module: &TerminalModule,
    entry: TargetMachineCallable,
    boundary: super::super::selected::BoundaryResolver<'_>,
) -> bool {
    use crate::slot_worklist::SlotWorklist;

    // Boundaries have no local body to schedule unless `boundary` binds them
    // to a concrete local machine. For a machine, reserve its catalog bit
    // before following another edge to the same body.
    let observe_or_enqueue = |pending: &mut SlotWorklist, target| match target {
        TargetMachineCallable::Boundary(identity) => {
            if is_inert_compiler_boundary(module, identity)
                || is_non_atomic_external_boundary(module, identity)
            {
                return false;
            }
            if let Some(super::super::selected::SelectedCall::Local(local_machine)) =
                boundary(identity)
            {
                if let Some(slot) = module.machine_position(local_machine) {
                    pending.enqueue_slot(slot);
                }
                return false;
            }
            true
        }
        TargetMachineCallable::Machine(identity) => {
            if let Some(slot) = module.machine_position(identity) {
                pending.enqueue_slot(slot);
            }
            false
        }
    };
    let mut pending = SlotWorklist::default();
    if observe_or_enqueue(&mut pending, entry) {
        return true;
    }
    while let Some(slot) = pending.pop() {
        for block in &module.machines[slot].blocks {
            for operation in &block.operations {
                if matches!(operation.kind,
                    terminal_psi::OperationKind::AtomicAccess { event, .. }
                    if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. }))
                    || operation.kind.callable_invocation().is_some()
                {
                    return true;
                }
                if let Some(call) = operation.declared_invocation()
                    && observe_or_enqueue(&mut pending, call.callee)
                {
                    return true;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation()
                && observe_or_enqueue(&mut pending, call.callee)
            {
                return true;
            }
            for (_, roster) in block.terminator.cleanup_rosters() {
                for action in roster {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && let Some(cleanup) = module.machine_position(invocation.cleanup_machine)
                    {
                        pending.enqueue_slot(cleanup);
                    }
                }
            }
        }
    }
    false
}

/// Returns `true` when every observation reachable from `entry` comes solely
/// from `PendingProvider` boundaries with external service reach (no local
/// non-store atomic accesses, no indirect callbacks, and no non-pending or
/// service-free observing boundaries), and at least one such pending-provider
/// boundary is reached.
pub(super) fn only_observes_pending_service_providers(
    module: &TerminalModule,
    entry: TargetMachineCallable,
    boundary: super::super::selected::BoundaryResolver<'_>,
) -> bool {
    use crate::slot_worklist::SlotWorklist;

    let mut pending = SlotWorklist::default();
    let mut saw_pending_provider = false;
    let mut classify_or_enqueue = |pending: &mut SlotWorklist, target| -> bool {
        match target {
            TargetMachineCallable::Boundary(identity) => {
                if is_inert_compiler_boundary(module, identity)
                    || is_non_atomic_external_boundary(module, identity)
                {
                    return true;
                }
                match boundary(identity) {
                    Some(super::super::selected::SelectedCall::Local(local_machine)) => {
                        if let Some(slot) = module.machine_position(local_machine) {
                            pending.enqueue_slot(slot);
                            return true;
                        }
                        false
                    }
                    Some(super::super::selected::SelectedCall::PendingProvider) => {
                        let has_service_reach =
                            module.boundary_machine(identity).is_some_and(|row| {
                                !row.fixed_service_reach.is_empty()
                                    || !row.published_service_ceiling.is_empty()
                            });
                        if has_service_reach {
                            saw_pending_provider = true;
                            true
                        } else {
                            false
                        }
                    }
                    _ => false,
                }
            }
            TargetMachineCallable::Machine(identity) => {
                if let Some(slot) = module.machine_position(identity) {
                    pending.enqueue_slot(slot);
                    return true;
                }
                false
            }
        }
    };
    if !classify_or_enqueue(&mut pending, entry) {
        return false;
    }
    while let Some(slot) = pending.pop() {
        for block in &module.machines[slot].blocks {
            for operation in &block.operations {
                if matches!(
                    operation.kind,
                    terminal_psi::OperationKind::AtomicAccess { event, .. }
                        if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. })
                ) || operation.kind.callable_invocation().is_some()
                {
                    return false;
                }
                if let Some(call) = operation.declared_invocation()
                    && !classify_or_enqueue(&mut pending, call.callee)
                {
                    return false;
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation()
                && !classify_or_enqueue(&mut pending, call.callee)
            {
                return false;
            }
            for (_, roster) in block.terminator.cleanup_rosters() {
                for action in roster {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && !classify_or_enqueue(
                            &mut pending,
                            TargetMachineCallable::Machine(invocation.cleanup_machine),
                        )
                    {
                        return false;
                    }
                }
            }
        }
    }
    saw_pending_provider
}

fn returns_result(terminator: &Terminator, op: &terminal_psi::Operation) -> bool {
    matches!(terminator, Terminator::Return { value, cleanup_actions, .. }
        if cleanup_actions.is_empty() && op.result.scalar().is_some_and(|result| result.id == *value))
}

pub(super) fn observation(
    module: &TerminalModule,
    first: ForwardedWait,
    outcome: Attempt,
) -> Option<(Read, Option<Comparison>, Word)> {
    let mut calls = vec![first];
    let mut entered = Facts::default();
    let mut saved_read: Option<(Read, Option<Comparison>)> = None;
    let mut incoming_words: Option<Vec<Word>> = None;
    'callee: loop {
        let TargetMachineCallable::Machine(id) = calls.last()?.callee else {
            return None;
        };
        if entered.insert(id, ()).is_some() {
            return None;
        }
        let machine = module.machine(id)?;
        let values = if let Some(words) = incoming_words.take() {
            if words.len() != machine.parameters.len() {
                return None;
            }
            machine
                .parameters
                .iter()
                .zip(words)
                .map(|(formal, word)| (formal.id, word))
                .collect()
        } else {
            Operand::formals(machine, Word::Argument)
        };
        let mut trace = Trace {
            follow_scalar_observations: true,
            subjects: Subjects::at_entry(machine),
            values,
            ..Trace::default()
        };
        let mut block = machine.block(&machine.entry)?;
        let mut visited = Facts::default();
        loop {
            if visited.insert(block.id, ()).is_some() {
                return None;
            }
            for (position, op) in block.operations.iter().enumerate() {
                if let Some(call) = op.declared_invocation()
                    && position + 1 == block.operations.len()
                    && returns_result(&block.terminator, op)
                    && call.claim_transfers.is_empty()
                    && call.completion_receipts.is_empty()
                    && call.crash_continuations.is_empty()
                {
                    if saved_read.is_none() && trace.read.is_none() {
                        calls.push(trace.call_arguments(module, machine, &call)?);
                        continue 'callee;
                    }
                    if call.structural_arguments.is_empty() {
                        // Tail-calling a scalar-only state/helper (e.g. `claimed() -> 0`
                        // or `busy(observed) -> observed`) after the atomic observation.
                        if saved_read.is_none() {
                            let mut read = trace.read.take()?;
                            let mut tested = trace.tested.take();
                            for c in calls.iter().rev() {
                                c.apply_subject(&mut read.cell)?;
                                read.update = read.update.try_map(|v| c.scalar(v))?;
                                if let Some(cmp) = tested.as_mut() {
                                    cmp.pivot = c.scalar(cmp.pivot)?;
                                    cmp.mask = match cmp.mask {
                                        Some(m) => Some(c.scalar(m)?),
                                        None => None,
                                    };
                                }
                            }
                            saved_read = Some((read, tested));
                        }
                        let mut words = Vec::with_capacity(call.arguments.len());
                        for &arg in call.arguments {
                            let mut w = trace.scalar(arg)?;
                            for c in calls.iter().rev() {
                                w = map_word(w, c)?;
                            }
                            words.push(w);
                        }
                        incoming_words = Some(words);
                        calls.clear();
                        calls.push(ForwardedWait {
                            callee: call.callee,
                            borrowed: Vec::new(),
                            scalars: Vec::new(),
                        });
                        continue 'callee;
                    }
                }
                trace.operation(module, machine, op, outcome)?;
            }
            let (next, arguments, places, cleanup) = match &block.terminator {
                Terminator::Return {
                    value,
                    cleanup_actions,
                    ..
                } if cleanup_actions.is_empty() => {
                    let mut returned = trace.scalar(*value)?;
                    if let Some((read, tested)) = saved_read {
                        if trace.read.is_some() || trace.tested.is_some() {
                            return None;
                        }
                        return Some((read, tested, returned));
                    }
                    let mut tested = trace.tested;
                    let mut read = trace.read?;
                    for call in calls.iter().rev() {
                        call.apply_subject(&mut read.cell)?;
                        read.update = read.update.try_map(|v| call.scalar(v))?;
                        if let Some(cmp) = tested.as_mut() {
                            cmp.pivot = call.scalar(cmp.pivot)?;
                            cmp.mask = match cmp.mask {
                                Some(m) => Some(call.scalar(m)?),
                                None => None,
                            };
                        }
                        returned = map_word(returned, call)?;
                    }
                    return Some((read, tested, returned));
                }
                Terminator::Jump {
                    target,
                    arguments,
                    structural_arguments,
                    cleanup_actions,
                    ..
                } => (
                    target,
                    Arguments::Values(arguments),
                    structural_arguments,
                    cleanup_actions,
                ),
                Terminator::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    let edge = if trace.branch(*condition, outcome != Attempt::Mismatched)? {
                        when_true
                    } else {
                        when_false
                    };
                    (
                        &edge.target,
                        Arguments::Values(&edge.arguments),
                        &edge.structural_arguments,
                        &edge.cleanup_actions,
                    )
                }
                Terminator::StructuralCase {
                    source,
                    path,
                    cases,
                } if path.is_empty() => {
                    let known = trace.cases.get(source)?;
                    let edge = cases.iter().find(|edge| known.is(edge.case))?;
                    (
                        &edge.target,
                        Arguments::Case(*source, &edge.payload_fields),
                        &edge.structural_arguments,
                        &edge.cleanup_actions,
                    )
                }
                _ => return None,
            };
            let discard = match cleanup.as_slice() {
                [] => None,
                [terminal_psi::TerminalAffineCleanupAction::DiscardRoot(root)]
                    if matches!(arguments, Arguments::Case(source, _) if source == *root)
                        && places.is_empty() =>
                {
                    Some(*root)
                }
                _ => return None,
            };
            block = machine.block(next)?;
            trace.transfer(module, machine, block, arguments, places)?;
            if let Some(root) = discard {
                trace.cases.remove(&root)?;
            }
        }
    }
}

fn map_word(word: Word, call: &ForwardedWait) -> Option<Word> {
    match word {
        Word::Literal(value) => Some(Word::Literal(value)),
        Word::Observed => Some(Word::Observed),
        Word::Masked(mask) => Some(Word::Masked(call.scalar(mask)?)),
        Word::Argument(arg) => Some(Word::from(call.scalar(arg)?)),
        Word::Test(SpinCondition {
            mut comparison,
            positive,
        }) => {
            comparison.pivot = call.scalar(comparison.pivot)?;
            comparison.mask = match comparison.mask {
                Some(m) => Some(call.scalar(m)?),
                None => None,
            };
            Some(Word::Test(SpinCondition {
                comparison,
                positive,
            }))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AtomicCellType, BoundaryMachineId, CallbackRequirementId, CallingDeclarationOwner,
        CallingSignatureId, IntegerSign, IntegerType, PlaceId, ScalarType, StaticMachineBinderId,
        StructuralTypeId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryParameterKind, CallingAbiDeclaration, CallingAbiStorage, CallingCallbackBinder,
        CallingSignatureDeclaration, CallingSignatureTelescope, CheckedBoundaryCallable,
        CheckedBoundaryExecution, CheckedMachineDeclaration, NominalDeclarationIdentity,
        StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn spin_edges_preserve_high_slots_and_only_peel_observer_roots() {
        // Two calls to slot 32, an isolated self-cycle, and a loop at slot 63.
        let mut states = [SpinState::default(); 64];
        states[32].can_observe = true;
        states[63].has_backedge = true;
        let mut offsets = [3; 65];
        offsets[0] = 0;
        offsets[1] = 2;
        offsets[33..].fill(4);
        let callees = [32, 32, 1, 63];
        assert!(calls_may_spin(&mut { states }, &offsets, &callees));
        states[63].terminates = true;
        assert!(!calls_may_spin(&mut { states }, &offsets, &callees));
        states[0].has_backedge = true;
        assert!(calls_may_spin(&mut { states }, &offsets, &callees));
        states[0].has_backedge = false;
        assert!(calls_may_spin(&mut states, &offsets, &[32, 32, 1, 0]));
    }

    #[test]
    fn local_observation_follows_only_reachable_machine_slots() {
        use semantic_vocabulary::{BlockId, ContractId, EdgeId, MachineId, OperationId};
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
        };

        let identity = |slot: u64| MachineId::new(1_000_000 + slot * 7).unwrap();
        let call = |position, callee| {
            Operation::unsuspended(
                OperationId::new(position).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee,
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            )
        };
        let mut module = TerminalModule::declarations();
        let entry = BlockId::new(1).unwrap();
        for slot in 0..66 {
            let mut block = Block::plain(
                entry,
                vec![],
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: vec![],
                },
            );
            block.operations.push(call(1, identity(slot)));
            module.machines.push(TerminalMachine {
                id: identity(slot),
                assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
                entry,
                blocks: vec![block],
                contract: MachineContract::empty(ContractId::new(slot + 1).unwrap()),
                attachment: None,
                ranked_scc: None,
                structural_places: vec![],
                block_entry_claims: vec![],
                call_formations: vec![],
                loan_completions: vec![],
                content_identity_reshuffles: vec![],
                content_partition_compositions: vec![],
            });
        }
        module.machines[65].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    arguments: vec![],
                    structural_arguments: vec![],
                    completion_receipts: vec![],
                    requirement_obligations: vec![],
                },
            ));
        let root = TargetMachineCallable::Machine(identity(0));
        for position in 2..=130 {
            module.machines[0].blocks[0]
                .operations
                .push(call(position, identity(1)));
        }
        assert!(!may_observe(&module, root));
        module.machines[1].blocks[0]
            .operations
            .push(call(2, identity(65)));
        assert!(may_observe(&module, root));
    }

    fn boundary_decl(
        id: u64,
        execution: CheckedBoundaryExecution,
        structural_parameters: Vec<StructuralParameterDeclaration>,
    ) -> BoundaryMachineDeclaration {
        let b_id = BoundaryMachineId::new(id).unwrap();
        BoundaryMachineDeclaration {
            id: b_id,
            declaration: Some(CheckedBoundaryCallable {
                service_declaration: [0; 32],
                source: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
                    state: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
                    semantic_declaration: TerminalIdentityIndex::ABSENT,
                    parameter_types: Vec::new(),
                    callable: TerminalIdentityIndex::ABSENT,
                    result_type: TerminalIdentityIndex::ABSENT,
                    contract: [0; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                execution,
                method_arguments: Vec::new(),
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
            completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: TerminalIdentityIndex::ABSENT,
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
            attachment: None,
            parameter_order: structural_parameters
                .iter()
                .map(|_| BoundaryParameterKind::Structural)
                .collect(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters,
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    fn structural_param(ty_id: u64) -> StructuralParameterDeclaration {
        StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: StructuralTypeId::new(ty_id).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }
    }

    fn calling_abi(id: u64, with_callback: bool) -> CallingAbiDeclaration {
        let mut binders = Vec::new();
        if with_callback {
            binders.push(CallingCallbackBinder {
                binder: StaticMachineBinderId::new(1).unwrap(),
                requirement: CallbackRequirementId::new(1).unwrap(),
                requirement_identity: TerminalIdentityIndex::ABSENT,
                static_machine_ordinal: 0,
                invokes_synchronously: false,
            });
        }
        CallingAbiDeclaration {
            id: CallingSignatureId::new(id).unwrap(),
            requirement_identity: TerminalIdentityIndex::ABSENT,
            declaring_application: TerminalIdentityIndex::ABSENT,
            default_eligible: false,
            operands: Vec::new(),
            formals: Vec::new(),
            physical_owner: Ok(CallingDeclarationOwner::BoundaryTrait),
            storage: Ok(CallingAbiStorage {
                parameters: Vec::new(),
                result: None,
                telescope: CallingSignatureTelescope {
                    parameters: Vec::new(),
                    binders,
                    direct_callbacks: Vec::new(),
                },
            }),
        }
    }

    #[test]
    fn run_descriptors_do_not_observe_atomic_values() {
        use language_core::sealed_intrinsics::{
            ByteRunOperation, RunPartitionOperation, RunSliceOperation,
        };

        for execution in [
            CheckedBoundaryExecution::RunSlice(RunSliceOperation::Shared),
            CheckedBoundaryExecution::RunSlice(RunSliceOperation::Mutable),
            CheckedBoundaryExecution::RunPartition(RunPartitionOperation::Split),
            CheckedBoundaryExecution::RunPartition(RunPartitionOperation::Merge),
            CheckedBoundaryExecution::EmptyRunRelease,
            CheckedBoundaryExecution::ZeroedRun {
                element: StructuralTypeId::new(1).unwrap(),
            },
            CheckedBoundaryExecution::ByteRun(ByteRunOperation::InitializeZeroedBytes),
            CheckedBoundaryExecution::ByteRun(ByteRunOperation::RetireByteRun),
            CheckedBoundaryExecution::ByteRun(ByteRunOperation::RetirePlainRun),
        ] {
            let mut module = TerminalModule::declarations();
            let id = BoundaryMachineId::new(1).unwrap();
            module.interfaces.boundary_machines.push(boundary_decl(
                1,
                execution,
                vec![structural_param(1)],
            ));
            assert!(!may_observe(&module, TargetMachineCallable::Boundary(id)));
        }
    }

    #[test]
    fn unresolved_access_profiles_remain_possible_atomic_observers() {
        let mut module = TerminalModule::declarations();
        let boundary = BoundaryMachineId::new(1).unwrap();
        module.interfaces.boundary_machines.push(boundary_decl(
            1,
            CheckedBoundaryExecution::AccessInitialize,
            vec![structural_param(1)],
        ));
        assert!(may_observe(
            &module,
            TargetMachineCallable::Boundary(boundary)
        ));
    }

    #[test]
    fn atomic_type_walk_checks_the_last_child_after_repeated_back_edges() {
        use semantic_vocabulary::StructuralFieldId;
        use terminal_psi::{
            BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
            StructuralRecordStorage,
        };

        let identity = |index| StructuralTypeId::new(index).unwrap();
        let root = identity(1);
        let field = |ordinal: u32, target| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(ordinal)).unwrap(),
            identity: TerminalIdentityIndex(ordinal),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(target),
            storage: None,
        };
        let mut module = TerminalModule::declarations();
        module
            .types
            .structural_types
            .extend((1..=32).map(|index| StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: identity(index),
                identity: TerminalIdentityIndex::ABSENT,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                scalar_restriction: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![field(1, root), field(2, identity(index + 1))],
                    storage: StructuralRecordStorage::Packed,
                },
            }));
        // The missing declaration must keep this input observable.
        assert!(structural_type_may_contain_atomic(&module, root));
        let mut last = module.types.structural_types[0].clone();
        last.id = identity(33);
        last.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean);
        module.types.structural_types.push(last);
        assert!(!structural_type_may_contain_atomic(&module, root));
        module.types.structural_types[32].shape =
            StructuralTypeShape::AtomicCell(AtomicCellType::Boolean);
        assert!(structural_type_may_contain_atomic(&module, root));
    }

    #[test]
    fn non_atomic_external_boundaries_exclude_plain_foreign_and_hosted_io_only() {
        let i32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let u32_atomic = AtomicCellType::from_scalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ))
        .unwrap();
        let mut module = TerminalModule::declarations();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: StructuralTypeId::new(1).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                scalar_restriction: None,
                shape: StructuralTypeShape::PrimitiveScalar(i32_ty),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: StructuralTypeId::new(2).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                scalar_restriction: None,
                shape: StructuralTypeShape::AtomicCell(u32_atomic),
            });

        let b_hosted = BoundaryMachineId::new(1).unwrap();
        let b_plain_foreign = BoundaryMachineId::new(2).unwrap();
        let b_atomic_foreign = BoundaryMachineId::new(3).unwrap();
        let b_callback_foreign = BoundaryMachineId::new(4).unwrap();
        let b_provider = BoundaryMachineId::new(5).unwrap();
        let b_mixed_foreign = BoundaryMachineId::new(6).unwrap();

        module.interfaces.boundary_machines.extend([
            boundary_decl(
                1,
                CheckedBoundaryExecution::HostedPrimitive {
                    operation: language_core::sealed_intrinsics::HostedOperation::ConsoleReadByte,
                    requirement: b_hosted,
                },
                Vec::new(),
            ),
            boundary_decl(
                2,
                CheckedBoundaryExecution::Provider,
                vec![structural_param(1)],
            ),
            boundary_decl(
                3,
                CheckedBoundaryExecution::Provider,
                vec![structural_param(2)],
            ),
            boundary_decl(
                4,
                CheckedBoundaryExecution::Provider,
                vec![structural_param(1)],
            ),
            boundary_decl(5, CheckedBoundaryExecution::Provider, Vec::new()),
            boundary_decl(
                6,
                CheckedBoundaryExecution::Provider,
                vec![
                    structural_param(1),
                    structural_param(2),
                    structural_param(1),
                    structural_param(2),
                ],
            ),
        ]);

        let sig_plain = CallingSignatureId::new(1).unwrap();
        let sig_cb = CallingSignatureId::new(2).unwrap();
        module
            .interfaces
            .calling_abi_signatures
            .extend([calling_abi(1, false), calling_abi(2, true)]);
        module.interfaces.calling_signatures.extend([
            CallingSignatureDeclaration {
                boundary: b_plain_foreign,
                application: Ok(sig_plain),
            },
            CallingSignatureDeclaration {
                boundary: b_atomic_foreign,
                application: Ok(sig_plain),
            },
            CallingSignatureDeclaration {
                boundary: b_callback_foreign,
                application: Ok(sig_cb),
            },
            CallingSignatureDeclaration {
                boundary: b_mixed_foreign,
                application: Ok(sig_plain),
            },
        ]);

        // Positive: hosted console I/O and callback-free plain foreign ABI do not observe atomics.
        assert!(is_non_atomic_external_boundary(&module, b_hosted));
        assert!(
            pure_external_boundary_atomic_param_indices(&module, b_hosted)
                .is_some_and(|indices| indices.eq([]))
        );
        assert!(!may_observe(
            &module,
            TargetMachineCallable::Boundary(b_hosted)
        ));
        assert!(is_non_atomic_external_boundary(&module, b_plain_foreign));
        assert!(
            pure_external_boundary_atomic_param_indices(&module, b_plain_foreign)
                .is_some_and(|indices| indices.eq([]))
        );
        assert!(!may_observe(
            &module,
            TargetMachineCallable::Boundary(b_plain_foreign)
        ));
        assert!(
            pure_external_boundary_atomic_param_indices(&module, b_atomic_foreign)
                .is_some_and(|indices| indices.eq([0]))
        );
        assert!(
            pure_external_boundary_atomic_param_indices(&module, b_mixed_foreign)
                .is_some_and(|indices| indices.eq([1, 3]))
        );

        assert!(!is_non_atomic_external_boundary(&module, b_mixed_foreign));

        // The order declares four structural parameters but the last type is absent.
        module.interfaces.boundary_machines[5]
            .structural_parameters
            .pop();
        assert!(pure_external_boundary_atomic_param_indices(&module, b_mixed_foreign).is_none());
        assert!(!is_non_atomic_external_boundary(&module, b_mixed_foreign));

        // Negative twins: atomic-bearing foreign ABI, callback-taking foreign ABI,
        // and Omega Provider boundaries without Calling ABI remain atomic-observing.
        assert!(!is_non_atomic_external_boundary(&module, b_atomic_foreign));
        assert!(may_observe(
            &module,
            TargetMachineCallable::Boundary(b_atomic_foreign)
        ));
        assert!(!is_non_atomic_external_boundary(
            &module,
            b_callback_foreign
        ));
        assert!(pure_external_boundary_atomic_param_indices(&module, b_callback_foreign).is_none());
        assert!(may_observe(
            &module,
            TargetMachineCallable::Boundary(b_callback_foreign)
        ));
        assert!(!is_non_atomic_external_boundary(&module, b_provider));
        assert!(pure_external_boundary_atomic_param_indices(&module, b_provider).is_none());
        assert!(may_observe(
            &module,
            TargetMachineCallable::Boundary(b_provider)
        ));
    }

    #[test]
    fn boundary_aware_observation_and_pending_service_provider_helpers() {
        use super::super::super::selected::SelectedCall;
        use language_core::atomic::MemoryOrdering;
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId, OperationId, PlaceId,
            ServiceId,
        };
        use terminal_psi::{
            AtomicAccessEvent, Block, CheckedBoundaryExecution, MachineContract, Operation,
            OperationKind, OperationResult, TerminalMachine, TerminalModule, Terminator,
        };

        let entry = BlockId::new(1).unwrap();
        let make_machine = |id_num: u64, operations: Vec<Operation>| {
            let mut block = Block::plain(
                entry,
                vec![],
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: vec![],
                },
            );
            block.operations = operations;
            TerminalMachine {
                id: MachineId::new(id_num).unwrap(),
                assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
                entry,
                blocks: vec![block],
                contract: MachineContract::empty(ContractId::new(id_num).unwrap()),
                attachment: None,
                ranked_scc: None,
                structural_places: vec![],
                block_entry_claims: vec![],
                call_formations: vec![],
                loan_completions: vec![],
                content_identity_reshuffles: vec![],
                content_partition_compositions: vec![],
            }
        };
        let boundary_call = |op_num: u64, boundary: BoundaryMachineId| {
            Operation::unsuspended(
                OperationId::new(op_num).unwrap(),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary,
                    arguments: vec![],
                    structural_arguments: vec![],
                    completion_receipts: vec![],
                    requirement_obligations: vec![],
                },
            )
        };
        let local_call = |op_num: u64, callee: MachineId| {
            Operation::unsuspended(
                OperationId::new(op_num).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee,
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            )
        };

        let mut module = TerminalModule::declarations();

        // Boundary 1: HostedPrimitive (non-atomic external).
        // Boundary 2: Provider with external service reach (e.g., Filesystem::read_at).
        // Boundary 3: Provider with no service reach.
        let b_hosted = BoundaryMachineId::new(1).unwrap();
        let b_service_provider = BoundaryMachineId::new(2).unwrap();
        let b_no_service_provider = BoundaryMachineId::new(3).unwrap();
        let mut service_decl = boundary_decl(2, CheckedBoundaryExecution::Provider, vec![]);
        service_decl
            .fixed_service_reach
            .push(ServiceId::new(1).unwrap());
        module.interfaces.boundary_machines = vec![
            boundary_decl(
                1,
                CheckedBoundaryExecution::HostedPrimitive {
                    operation: language_core::sealed_intrinsics::HostedOperation::ConsoleWriteByte,
                    requirement: b_hosted,
                },
                vec![],
            ),
            service_decl,
            boundary_decl(3, CheckedBoundaryExecution::Provider, vec![]),
        ];

        // Machine 1: pure local wrapper calling b_service_provider (like io::read_exact_at).
        // Machine 2: installed non-atomic provider body calling b_hosted (like posix::read_at).
        // Machine 3: wrapper doing a real AtomicAccess Load alongside b_service_provider.
        // Machine 4: pure local machine calling only b_hosted (no pending provider).
        // Machine 5: wrapper calling b_no_service_provider.
        let wrapper_service = MachineId::new(1).unwrap();
        let installed_plain = MachineId::new(2).unwrap();
        let wrapper_with_atomic = MachineId::new(3).unwrap();
        let pure_local = MachineId::new(4).unwrap();
        let wrapper_no_service = MachineId::new(5).unwrap();
        module.machines = vec![
            make_machine(1, vec![boundary_call(1, b_service_provider)]),
            make_machine(2, vec![boundary_call(1, b_hosted)]),
            make_machine(
                3,
                vec![
                    boundary_call(1, b_service_provider),
                    Operation::unsuspended(
                        OperationId::new(2).unwrap(),
                        OperationResult::Unit,
                        OperationKind::AtomicAccess {
                            place: PlaceId::new(1).unwrap(),
                            path: vec![],
                            event: AtomicAccessEvent::Load {
                                ordering: MemoryOrdering::Receive,
                            },
                            resident_obligation: None,
                        },
                    ),
                ],
            ),
            make_machine(4, vec![boundary_call(1, b_hosted)]),
            make_machine(
                5,
                vec![
                    local_call(1, wrapper_service),
                    boundary_call(2, b_no_service_provider),
                ],
            ),
        ];

        // Stage 06 resolver: providers are PendingProvider.
        let pending_resolver = |slot: BoundaryMachineId| {
            if slot == b_service_provider || slot == b_no_service_provider {
                Some(SelectedCall::PendingProvider)
            } else {
                None
            }
        };
        assert!(only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Boundary(b_service_provider),
            &pending_resolver,
        ));
        assert!(only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Machine(wrapper_service),
            &pending_resolver,
        ));
        // Negative twins: no service reach, mixed local atomic access, pure helper, mixed no-service.
        assert!(!only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Boundary(b_no_service_provider),
            &pending_resolver,
        ));
        assert!(!only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Machine(wrapper_with_atomic),
            &pending_resolver,
        ));
        assert!(!only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Machine(pure_local),
            &pending_resolver,
        ));
        assert!(!only_observes_pending_service_providers(
            &module,
            TargetMachineCallable::Machine(wrapper_no_service),
            &pending_resolver,
        ));

        // Stage 01 resolver: b_service_provider is bound to installed_plain (non-atomic).
        let installed_plain_resolver = |slot: BoundaryMachineId| {
            if slot == b_service_provider {
                Some(SelectedCall::Local(installed_plain))
            } else {
                None
            }
        };
        assert!(!may_observe_with_boundary(
            &module,
            TargetMachineCallable::Machine(wrapper_service),
            &installed_plain_resolver,
        ));
        // Negative twin: when bound to a body with an AtomicAccess, observation is preserved.
        let installed_atomic_resolver = |slot: BoundaryMachineId| {
            if slot == b_service_provider {
                Some(SelectedCall::Local(wrapper_with_atomic))
            } else {
                None
            }
        };
        assert!(may_observe_with_boundary(
            &module,
            TargetMachineCallable::Machine(wrapper_service),
            &installed_atomic_resolver,
        ));
        // Negative twin: unresolved provider stays conservative.
        assert!(may_observe_with_boundary(
            &module,
            TargetMachineCallable::Machine(wrapper_service),
            &pending_resolver,
        ));
    }
}
