//! A polling loop can obtain its observed word from a helper. Follow its
//! checked operations and tail delegates, then translate the single observation
//! and its update back to the polling machine's borrowed storage and operands.
use super::{
    Arguments, Attempt, Comparison, Facts, ForwardedWait, Operand, Read, SpinCondition, Subjects,
    TargetMachineCallable, TerminalModule, Terminator, Trace, Word,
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
            for op in &block.operations {
                if matches!(op.kind,
                    terminal_psi::OperationKind::AtomicAccess { event, .. }
                    if !matches!(event, terminal_psi::AtomicAccessEvent::Store { .. }))
                {
                    return true;
                }
                if let Some(call) = op.declared_invocation()
                    && !call.structural_arguments.is_empty()
                {
                    pending.push(call.callee);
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
