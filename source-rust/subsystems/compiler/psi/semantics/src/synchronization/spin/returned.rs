//! A polling loop can obtain its observed word from a helper. Follow its
//! checked operations and tail delegates, then translate the single observation
//! and its update back to the polling machine's borrowed storage and operands.
use super::{
    Arguments, Attempt, Facts, ForwardedWait, Operand, Read, Subjects, TargetMachineCallable,
    TerminalModule, Terminator, Trace, Word,
};

/// Ordinary scalar calls in loops are common. Only visit the caller's wait
/// state if a reachable scalar helper can actually observe an atomic word.
pub(super) fn may_observe(module: &TerminalModule, entry: TargetMachineCallable) -> bool {
    let mut pending = vec![entry];
    let mut seen = Facts::default();
    while let Some(call) = pending.pop() {
        let TargetMachineCallable::Machine(id) = call else {
            continue;
        };
        if seen.insert(id, ()).is_some() {
            continue;
        }
        let Some(body) = module.machine(id) else {
            continue;
        };
        for block in &body.blocks {
            if block.operations.iter().any(|op| {
                matches!(op.kind,
                terminal_psi::OperationKind::AtomicAccess { event, .. }
                if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. }))
            }) {
                return true;
            }
            if let Some(op) = block.operations.last()
                && let Some(call) = op.declared_invocation()
                && returns_result(&block.terminator, op)
                && !call.structural_arguments.is_empty()
            {
                pending.push(call.callee);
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
) -> Option<Read> {
    let mut calls = vec![first];
    let mut entered = Facts::default();
    'callee: loop {
        let TargetMachineCallable::Machine(id) = calls.last()?.callee else {
            return None;
        };
        if entered.insert(id, ()).is_some() {
            return None;
        }
        let machine = module.machine(id)?;
        let mut trace = Trace {
            subjects: Subjects::at_entry(machine),
            values: Operand::formals(machine, Word::Argument),
            ..Trace::default()
        };
        let mut block = machine.block(&machine.entry)?;
        let mut visited = Facts::default();
        loop {
            if visited.insert(block.id, ()).is_some() {
                return None;
            }
            for (position, op) in block.operations.iter().enumerate() {
                if let Some(call) = op.declared_invocation() {
                    if position + 1 != block.operations.len()
                        || !returns_result(&block.terminator, op)
                        || trace.read.is_some()
                        || !call.claim_transfers.is_empty()
                        || !call.completion_receipts.is_empty()
                        || !call.crash_continuations.is_empty()
                    {
                        return None;
                    }
                    calls.push(trace.call_arguments(module, machine, &call)?);
                    continue 'callee;
                }
                trace.operation(module, machine, op, outcome)?;
            }
            match &block.terminator {
                Terminator::Return {
                    value,
                    cleanup_actions,
                    ..
                } if cleanup_actions.is_empty()
                    && matches!(trace.scalar(*value), Some(Word::Observed)) =>
                {
                    let mut read = trace.read?;
                    for call in calls.iter().rev() {
                        call.apply_subject(&mut read.cell)?;
                        read.update = read.update.try_map(|v| call.scalar(v))?;
                    }
                    return Some(read);
                }
                Terminator::Jump {
                    target,
                    arguments,
                    structural_arguments,
                    cleanup_actions,
                    ..
                } if cleanup_actions.is_empty() => {
                    block = machine.block(target)?;
                    trace.transfer(
                        module,
                        machine,
                        block,
                        Arguments::Values(arguments),
                        structural_arguments,
                    )?;
                }
                _ => return None,
            }
        }
    }
}
