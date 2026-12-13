//! A polling loop can obtain its observed word from a helper. Follow its
//! checked operations and tail delegates, then translate the single observation
//! and its update back to the polling machine's borrowed storage and operands.
use super::{
    Arguments, Attempt, Comparison, Facts, ForwardedWait, Operand, Read, SpinCondition, Subjects,
    TargetMachineCallable, TerminalModule, Terminator, Trace, Word,
};

/// Returns `true` for compiler-implemented boundaries that only project a
/// structural view or installed interrupt context, or transfer vacant and
/// plain run storage. These do not invoke runtime profile hooks, observe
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
    use crate::storage::synchronization::type_worklist::TypeWorklist;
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
    let mut worklist = TypeWorklist::default();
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
                        if !worklist.enqueue(catalog, *nested) {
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
                if !worklist.enqueue(catalog, *child) {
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
    boundary: &impl Fn(
        semantic_vocabulary::BoundaryMachineId,
    ) -> Option<super::super::selected::SelectedCall>,
) -> bool {
    let machines = &module.machines;
    let count = machines.len();
    if count == 0 {
        return false;
    }
    let mut has_backedge = vec![false; count];
    let mut has_callback = vec![false; count];
    let mut direct_atomic = vec![false; count];
    let mut any_atomic = false;
    for (slot, machine) in machines.iter().enumerate() {
        let backedge = super::has_control_cycle(machine);
        has_backedge[slot] = backedge;
        let mut atomic = false;
        let mut callback = false;
        for op in machine.operations() {
            if matches!(
                op.kind,
                terminal_psi::OperationKind::AtomicAccess { event, .. }
                    if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. })
            ) {
                atomic = true;
            }
            if op.kind.callable_invocation().is_some() {
                callback = true;
            }
            if let Some(call) = op.declared_invocation()
                && !call.structural_arguments.is_empty()
                && let TargetMachineCallable::Boundary(b_slot) = call.callee
                && !is_inert_compiler_boundary(module, b_slot)
                && !is_non_atomic_external_boundary(module, b_slot)
                && !matches!(
                    boundary(b_slot),
                    Some(super::super::selected::SelectedCall::Local(_))
                )
            {
                if backedge {
                    return true;
                }
                callback = true;
                any_atomic = true;
            }
        }
        has_callback[slot] = callback;
        if atomic {
            if backedge {
                return true;
            }
            direct_atomic[slot] = true;
            any_atomic = true;
        }
    }
    if !any_atomic {
        return false;
    }
    // Any runtime callback or non-local structural boundary call in a module
    // with atomic observers may recurse or spin without a local CFG backedge.
    if has_callback.iter().any(|&callback| callback) {
        return true;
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
            let idx = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (idx < count).then_some(idx)
        } else {
            by_id.get(&id).copied()
        }
    };
    let mut raw_edges: Vec<(usize, usize)> = Vec::new();
    let mut caller_counts = vec![0usize; count];
    let mut callee_counts = vec![0usize; count];
    for (caller_slot, machine) in machines.iter().enumerate() {
        for block in &machine.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
                    && let Some(super::super::selected::SelectedCall::Local(callee_id)) =
                        super::super::selected::SelectedCall::resolve(call.callee, boundary)
                    && let Some(callee_slot) = slot_of(callee_id)
                {
                    raw_edges.push((caller_slot, callee_slot));
                    caller_counts[callee_slot] += 1;
                    callee_counts[caller_slot] += 1;
                }
            }
            if let Terminator::InvokeNoNormal {
                callee: callee_id, ..
            } = block.terminator
                && let Some(callee_slot) = slot_of(callee_id)
            {
                raw_edges.push((caller_slot, callee_slot));
                caller_counts[callee_slot] += 1;
                callee_counts[caller_slot] += 1;
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && let Some(callee_slot) = slot_of(invocation.cleanup_machine)
                    {
                        raw_edges.push((caller_slot, callee_slot));
                        caller_counts[callee_slot] += 1;
                        callee_counts[caller_slot] += 1;
                    }
                }
            }
        }
    }
    let edge_count = raw_edges.len();
    let mut caller_offsets = Vec::with_capacity(count + 1);
    let mut callee_offsets = Vec::with_capacity(count + 1);
    let mut caller_running = 0usize;
    let mut callee_running = 0usize;
    for slot in 0..count {
        caller_offsets.push(caller_running);
        caller_running += caller_counts[slot];
        callee_offsets.push(callee_running);
        callee_running += callee_counts[slot];
    }
    caller_offsets.push(caller_running);
    callee_offsets.push(callee_running);
    let mut caller_slots = vec![0usize; edge_count];
    let mut callee_slots = vec![0usize; edge_count];
    let mut caller_cursors = caller_offsets[..count].to_vec();
    let mut callee_cursors = callee_offsets[..count].to_vec();
    for (caller_slot, callee_slot) in raw_edges {
        caller_slots[caller_cursors[callee_slot]] = caller_slot;
        caller_cursors[callee_slot] += 1;
        callee_slots[callee_cursors[caller_slot]] = callee_slot;
        callee_cursors[caller_slot] += 1;
    }
    let mut can_observe_or_callback = vec![false; count];
    let mut queue: Vec<usize> = Vec::new();
    for slot in 0..count {
        if direct_atomic[slot] || has_callback[slot] {
            can_observe_or_callback[slot] = true;
            queue.push(slot);
        }
    }
    while let Some(callee_slot) = queue.pop() {
        for &caller_slot in
            &caller_slots[caller_offsets[callee_slot]..caller_offsets[callee_slot + 1]]
        {
            if has_backedge[caller_slot] {
                return true;
            }
            if !can_observe_or_callback[caller_slot] {
                can_observe_or_callback[caller_slot] = true;
                queue.push(caller_slot);
            }
        }
    }
    // Forward check: an atomic-observing machine that passes the loaded scalar
    // into a non-Terminates callee with a backedge (e.g. `spin_if_zero(cell.load())`)
    // can also form an atomic-dependent spin.
    let mut forward_seen = vec![false; count];
    queue.clear();
    queue.extend((0..count).filter(|&slot| can_observe_or_callback[slot]));
    while let Some(slot) = queue.pop() {
        for &callee_slot in &callee_slots[callee_offsets[slot]..callee_offsets[slot + 1]] {
            if has_backedge[callee_slot]
                && machines[callee_slot].contract.termination
                    != semantic_vocabulary::Termination::Terminates
            {
                return true;
            }
            if !forward_seen[callee_slot] {
                forward_seen[callee_slot] = true;
                queue.push(callee_slot);
            }
        }
    }
    // Any call-graph cycle among machines that can observe an atomic (or invoke
    // a runtime callback) can form a recursive spin wait without a CFG backedge.
    let mut color = vec![0u8; count]; // 0 = unvisited, 1 = on stack, 2 = done
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..count {
        if !can_observe_or_callback[start] || color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, callee_offsets[start]));
        while let Some((node, edge_cursor)) = stack.last_mut() {
            let current = *node;
            if *edge_cursor < callee_offsets[current + 1] {
                let next = callee_slots[*edge_cursor];
                *edge_cursor += 1;
                if !can_observe_or_callback[next] {
                    continue;
                }
                if color[next] == 1 {
                    return true;
                }
                if color[next] == 0 {
                    color[next] = 1;
                    stack.push((next, callee_offsets[next]));
                }
            } else {
                color[current] = 2;
                stack.pop();
            }
        }
    }
    false
}

/// Ordinary scalar calls in loops are common. Only visit the caller's wait
/// state if a reachable scalar helper can actually observe an atomic word.
pub(super) fn may_observe(module: &TerminalModule, entry: TargetMachineCallable) -> bool {
    if let TargetMachineCallable::Boundary(b_slot) = entry {
        return !(is_inert_compiler_boundary(module, b_slot)
            || is_non_atomic_external_boundary(module, b_slot));
    }
    let mut pending = vec![entry];
    let mut seen = Facts::default();
    while let Some(call) = pending.pop() {
        let TargetMachineCallable::Machine(id) = call else {
            if let TargetMachineCallable::Boundary(b_slot) = call
                && (is_inert_compiler_boundary(module, b_slot)
                    || is_non_atomic_external_boundary(module, b_slot))
            {
                continue;
            }
            return true;
        };
        if seen.insert(id, ()).is_some() {
            continue;
        }
        let Some(body) = module.machine(id) else {
            continue;
        };
        for block in &body.blocks {
            for op in &block.operations {
                if matches!(op.kind,
                    terminal_psi::OperationKind::AtomicAccess { event, .. }
                    if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. }))
                    || op.kind.callable_invocation().is_some()
                {
                    return true;
                }
                if let Some(call) = op.declared_invocation() {
                    pending.push(call.callee);
                }
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                pending.push(call.callee);
            }
            for (_, roster) in block.terminator.cleanup_rosters() {
                for action in roster {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                    {
                        pending.push(TargetMachineCallable::Machine(invocation.cleanup_machine));
                    }
                }
            }
        }
    }
    false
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
        use language_core::sealed_intrinsics::{ByteRunOperation, RunSliceOperation};

        for execution in [
            CheckedBoundaryExecution::RunSlice(RunSliceOperation::Shared),
            CheckedBoundaryExecution::RunSlice(RunSliceOperation::Mutable),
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
}
