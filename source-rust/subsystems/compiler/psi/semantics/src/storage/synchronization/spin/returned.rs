//! A polling loop can obtain its observed word from a helper. Follow its
//! checked operations and tail delegates, then translate the single observation
//! and its update back to the polling machine's borrowed storage and operands.
use super::{
    Arguments, Attempt, Comparison, Facts, ForwardedWait, Operand, Read, SpinCondition, Subjects,
    TargetMachineCallable, TerminalModule, Terminator, Trace, Word,
};

/// Returns `true` for compiler-implemented boundaries that only project a
/// structural view or installed interrupt context without invoking runtime
/// profile hooks, observing atomics, acquiring locks, or changing interrupt
/// masks.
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
            decl.execution == terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
        })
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
    let mut by_id = Facts::default();
    let mut dense = true;
    for (slot, machine) in machines.iter().enumerate() {
        if machine.id.get() != (slot as u64) + 1 {
            dense = false;
        }
        by_id.insert(machine.id, slot);
    }
    let slot_of = |id: semantic_vocabulary::MachineId| -> Option<usize> {
        if dense {
            let idx = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (idx < count).then_some(idx)
        } else {
            by_id.get(&id).copied()
        }
    };
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (caller_slot, machine) in machines.iter().enumerate() {
        for block in &machine.blocks {
            for op in &block.operations {
                if let Some(call) = op.declared_invocation()
                    && let Some(super::super::selected::SelectedCall::Local(callee_id)) =
                        super::super::selected::SelectedCall::resolve(call.callee, boundary)
                    && let Some(callee_slot) = slot_of(callee_id)
                {
                    callers[callee_slot].push(caller_slot);
                    callees[caller_slot].push(callee_slot);
                }
            }
            if let Terminator::InvokeNoNormal {
                callee: callee_id, ..
            } = block.terminator
                && let Some(callee_slot) = slot_of(callee_id)
            {
                callers[callee_slot].push(caller_slot);
                callees[caller_slot].push(callee_slot);
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                        && let Some(callee_slot) = slot_of(invocation.cleanup_machine)
                    {
                        callers[callee_slot].push(caller_slot);
                        callees[caller_slot].push(callee_slot);
                    }
                }
            }
        }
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
        for &caller_slot in &callers[callee_slot] {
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
    let mut forward_queue: Vec<usize> = (0..count)
        .filter(|&slot| can_observe_or_callback[slot])
        .collect();
    while let Some(slot) = forward_queue.pop() {
        for &callee_slot in &callees[slot] {
            if has_backedge[callee_slot]
                && machines[callee_slot].contract.termination
                    != semantic_vocabulary::Termination::Terminates
            {
                return true;
            }
            if !forward_seen[callee_slot] {
                forward_seen[callee_slot] = true;
                forward_queue.push(callee_slot);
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
        stack.push((start, 0));
        while let Some((node, edge_idx)) = stack.last_mut() {
            let current = *node;
            if *edge_idx < callees[current].len() {
                let next = callees[current][*edge_idx];
                *edge_idx += 1;
                if !can_observe_or_callback[next] {
                    continue;
                }
                if color[next] == 1 {
                    return true;
                }
                if color[next] == 0 {
                    color[next] = 1;
                    stack.push((next, 0));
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
    let mut pending = vec![entry];
    let mut seen = Facts::default();
    while let Some(call) = pending.pop() {
        let TargetMachineCallable::Machine(id) = call else {
            if let TargetMachineCallable::Boundary(b_slot) = call
                && is_inert_compiler_boundary(module, b_slot)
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
