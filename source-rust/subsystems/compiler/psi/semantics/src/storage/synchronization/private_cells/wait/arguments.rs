//! A wait receives the same scalar throughout a retry, including when two
//! formals name one actual. Check the feasible choices against the storage
//! on the branch that supplied each word, and join the returning writes.
use super::{Bindings, Operand, ProgressFailure, ScalarFact, Storage, Stored};
use crate::synchronization::private_cells::storage::Arrivals;
use semantic_vocabulary::ValueId;
use std::cell::Cell;

pub(super) fn check(
    bindings: &Bindings,
    memory: &mut Storage,
    argument: impl Fn(usize) -> Option<ValueId>,
    read_only: bool,
    assess: impl Fn(&mut Storage, &dyn Fn(Operand) -> Option<ScalarFact>) -> Result<(), ProgressFailure>,
) -> Result<(), ProgressFailure> {
    let mut pending = Vec::new();
    let mut current = (memory.clone(), Vec::<(ValueId, ScalarFact)>::new());
    let mut returned: Option<Storage> = None;
    let mut blocked = false;
    loop {
        let (before, choices) = current;
        let mut branch = before.clone();
        let needed = Cell::new(None);
        let resolve = |operand: Operand| {
            let Operand::Parameter {
                position,
                scalar_type,
            } = operand
            else {
                return operand.literal().map(ScalarFact::Literal);
            };
            let actual = argument(position)?;
            if let Some((_, value)) = choices.iter().find(|(id, _)| *id == actual) {
                return (value.ty() == scalar_type).then_some(*value);
            }
            let stored = bindings.values.get(&actual)?;
            if let Some(value) = stored.scalar(scalar_type) {
                return Some(value);
            }
            if needed.get().is_none()
                && matches!(
                    stored,
                    Stored::Alternatives {
                        pending_provider: false,
                        ..
                    }
                )
            {
                needed.set(Some((actual, scalar_type)));
            }
            None
        };
        let result = assess(&mut branch, &resolve);
        // If an observation already proves progress with an unknown operand,
        // choosing its value cannot change that result or any later storage.
        if let Some((id, ty)) = needed.get().filter(|_| !read_only || result.is_err()) {
            let values = bindings.contents(&id).under(&before.conditions);
            let count = pending.len();
            values
                .visit_witnesses(ty, |value, guards| {
                    let mut selected = before.clone();
                    for &guard in guards {
                        selected.assume(guard);
                    }
                    let mut actuals = choices.clone();
                    actuals.push((id, value));
                    pending.push((selected, actuals));
                })
                .ok_or(ProgressFailure::Unproved)?;
            if pending.len() == count {
                return Err(ProgressFailure::Unproved);
            }
        } else {
            match result {
                Ok(()) => {
                    if let Some(prior) = &mut returned {
                        let left = prior.clone();
                        prior.join(&branch, Arrivals::new(&left, &branch));
                    } else {
                        returned = Some(branch);
                    }
                }
                Err(ProgressFailure::Deadlock) => blocked = true,
                Err(cause) => return Err(cause),
            }
            if blocked && returned.is_some() {
                return Err(ProgressFailure::Unproved);
            }
        }
        let Some(next) = pending.pop() else { break };
        current = next;
    }
    if blocked {
        return Err(ProgressFailure::Deadlock);
    }
    if !read_only {
        *memory = returned.ok_or(ProgressFailure::Unproved)?;
    }
    Ok(())
}
