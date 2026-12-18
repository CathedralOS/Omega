// Splits branch-selected scalar operands across their feasible witness paths
// when evaluating private atomic updates or waits, then joins the resulting storage.

use super::activation::Bindings;
use super::storage::{Arrivals, Location, Storage, Stored};
use crate::synchronization::progress::{ProgressFailure, ScalarFact};
use crate::synchronization::spin::{AtomicWordUpdate, Operand};
use semantic_vocabulary::{ScalarType, ValueId};
use std::cell::Cell;

pub(super) type Lookup<'a> = dyn Fn(ValueId, ScalarType) -> Option<ScalarFact> + 'a;

pub(super) fn actual(
    operand: Operand,
    argument: &impl Fn(usize) -> Option<ValueId>,
    lookup: &Lookup<'_>,
) -> Option<ScalarFact> {
    operand.binding(&|index| lookup(argument(index)?, operand.scalar_type()))
}

fn resolve_operand(
    bindings: &Bindings,
    choices: &[(ValueId, ScalarFact)],
    needed: &Cell<Option<(ValueId, ScalarType)>>,
    actual: ValueId,
    scalar_type: ScalarType,
) -> Option<ScalarFact> {
    if !choices.is_empty()
        && let Some((_, value)) = choices.iter().find(|(id, _)| *id == actual)
    {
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
}

/// A calculation with one known value per operand needs no storage fork.
/// Otherwise each incoming path must supply a result before the values can join.
pub(super) fn result<T>(
    bindings: &Bindings,
    memory: &Storage,
    compute: impl Fn(&Storage, &Lookup<'_>) -> Option<T>,
    join: impl Fn(&mut T, T, &mut Arrivals<'_>),
) -> Option<T> {
    let needed = Cell::new(None);
    let value = compute(memory, &|id, ty| {
        resolve_operand(bindings, &[], &needed, id, ty)
    });
    if needed.get().is_none() {
        return value;
    }
    evaluate(
        bindings,
        memory,
        false,
        |branch, lookup| compute(branch, lookup).ok_or(ProgressFailure::Unproved),
        join,
    )
    .ok()
    .map(|(_, value)| value)
}

pub(super) fn apply(
    bindings: &Bindings,
    memory: &mut Storage,
    read_only: bool,
    assess: impl Fn(&mut Storage, &Lookup<'_>) -> Result<(), ProgressFailure>,
) -> Result<(), ProgressFailure> {
    let (state, ()) = evaluate(bindings, memory, read_only, assess, |(), (), _| {})?;
    if !read_only {
        *memory = state;
    }
    Ok(())
}

fn evaluate<T>(
    bindings: &Bindings,
    memory: &Storage,
    read_only: bool,
    assess: impl Fn(&mut Storage, &Lookup<'_>) -> Result<T, ProgressFailure>,
    join: impl Fn(&mut T, T, &mut Arrivals<'_>),
) -> Result<(Storage, T), ProgressFailure> {
    let mut pending = Vec::new();
    let mut current: (Option<Storage>, Vec<(ValueId, ScalarFact)>) = (None, Vec::new());
    let mut returned: Option<(Storage, T)> = None;
    let mut blocked = false;
    loop {
        let (owned_before, choices) = current;
        let before = owned_before.as_ref().unwrap_or(memory);
        let mut branch = before.clone();
        let needed = Cell::new(None);
        let resolve = |id, ty| resolve_operand(bindings, &choices, &needed, id, ty);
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
                    pending.push((Some(selected), actuals));
                })
                .ok_or(ProgressFailure::Unproved)?;
            if pending.len() == count {
                return Err(ProgressFailure::Unproved);
            }
        } else {
            match result {
                Ok(value) => {
                    if let Some((prior, previous_value)) = &mut returned {
                        let left = prior.clone();
                        let mut arrivals = Arrivals::new(&left, &branch);
                        join(previous_value, value, &mut arrivals);
                        prior.join(&branch, arrivals);
                    } else {
                        returned = Some((branch, value));
                    }
                }
                Err(ProgressFailure::Deadlock) => blocked = true,
                Err(cause) => return Err(cause),
            }
            if blocked && returned.is_some() {
                // One witness path deadlocks while another succeeds, so the wait
                // is neither universally deadlocked nor proved to make progress.
                return Err(ProgressFailure::Unproved);
            }
        }
        let Some(next) = pending.pop() else { break };
        current = next;
    }
    if blocked {
        return Err(ProgressFailure::Deadlock);
    }
    returned.ok_or(ProgressFailure::Unproved)
}

/// Each possible operand updates the word present on the path that supplied it.
/// Keep the displaced word available to the caller before applying the write.
pub(super) fn update_word<V: Copy>(
    bindings: &Bindings<'_>,
    memory: &mut Storage,
    location: &Location,
    ty: ScalarType,
    update: AtomicWordUpdate<V>,
    value: impl Fn(V, &Lookup<'_>) -> Option<ScalarFact>,
) -> Stored {
    let displaced = memory.get(location);
    let known = |id: ValueId, ty| bindings.fact(&id).copied().filter(|word| word.ty() == ty);
    if let Some(bound) = update.try_map(|operand| value(operand, &known)) {
        if let Some(next) = displaced.after_observation(ty, bound, Some) {
            memory.set(location, next);
        }
        return displaced;
    }
    let replay = apply(bindings, memory, false, |branch, lookup| {
        let prior = branch.get(location);
        if let Some(next) = prior.after_observation(ty, update, |operand| value(operand, lookup)) {
            branch.set(location, next);
        }
        Ok(())
    });
    if replay.is_err() {
        memory.set(location, Stored::Unknown);
    }
    displaced
}
