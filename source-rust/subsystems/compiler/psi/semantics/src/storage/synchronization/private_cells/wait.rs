// Evaluates a `SpinWait` rule (`Cell`, `Periodic`, or `Observations`) against
// the caller's `Storage` and `Bindings` to classify whether the wait makes progress.

use super::super::progress::comparison::Evidence;
use super::super::progress::{ProgressFailure, ProgressScope, ScalarFact};
use super::super::spin::Subject;
use super::super::spin::{
    CellUpdate, Observation, Operand, SpinCondition, SpinWait, Trip, WaitRule,
};
use super::activation::Bindings;
use super::operands;
use super::storage::{Storage, Stored};
use semantic_vocabulary::{Proposition, ValueId};
use terminal_psi::{StructuralArgument, StructuralPathSegment};

pub(super) fn apply(
    wait: &SpinWait,
    bindings: &Bindings,
    memory: &mut Storage,
    arguments: &[StructuralArgument],
    argument: impl Fn(usize) -> Option<ValueId>,
    requirements: &[Proposition],
    scope: ProgressScope,
) -> Result<(), ProgressFailure> {
    let read_only = matches!(&wait.0, WaitRule::Observations(_))
        || wait
            .single_cell()
            .is_some_and(|cell| cell.update == CellUpdate::Observe);
    operands::apply(bindings, memory, read_only, |memory, lookup| {
        let resolve = |operand| operands::actual(operand, &argument, lookup);
        apply_resolved(
            wait,
            bindings,
            memory,
            arguments,
            &resolve,
            requirements,
            scope,
        )
    })
}

fn apply_resolved(
    wait: &SpinWait,
    bindings: &Bindings,
    memory: &mut Storage,
    arguments: &[StructuralArgument],
    resolve: &dyn Fn(Operand) -> Option<ScalarFact>,
    requirements: &[Proposition],
    scope: ProgressScope,
) -> Result<(), ProgressFailure> {
    let locate = |subject: &Subject| {
        let actual = arguments.get(subject.parameter)?;
        if !matches!(actual.access, terminal_psi::reading_borrow_pair_pattern!()) {
            return None;
        }
        let mut location = memory.locate(bindings, actual.place, &actual.path)?;
        if let Some(path) = subject.fixed_path() {
            return memory.project(location, &path);
        }
        let mut indices = subject.indices();
        for part in &subject.path {
            location = match part {
                StructuralPathSegment::FixedRange { start: 0, end } => {
                    Storage::index(location, resolve(indices.next()?), *end)?
                }
                part => memory.project(location, std::slice::from_ref(part))?,
            };
        }
        Some(location)
    };
    let pivot = |test: SpinCondition| test.with_actuals(resolve);
    match &wait.0 {
        WaitRule::Cell(cell) => {
            let location = locate(&cell.subject).ok_or(ProgressFailure::Unproved)?;
            let stored = memory.get(&location);
            let (condition, input) = pivot(cell.while_value);
            let update = cell.update.try_map(resolve);
            let observation = classify(memory, &location, condition, input, update, requirements);
            require_progress(observation, scope)?;
            if update != Some(CellUpdate::Observe) {
                memory.set(
                    &location,
                    update
                        .map(|update| stored.after_update(update))
                        .unwrap_or_default(),
                );
            }
            Ok(())
        }
        WaitRule::Periodic(cell) => {
            let location = locate(&cell.subject).ok_or(ProgressFailure::Unproved)?;
            let (condition, input) = pivot(cell.while_value);
            let ty = condition.comparison.pivot.scalar_type();
            let orbit = cell.update.try_map(|operand| resolve(operand)?.literal());
            let stored = memory.get(&location);
            let shared = location.includes_shared();
            let trip = |prior: Option<ScalarFact>, requires: &Evidence<'_>| {
                if condition
                    .failure(prior, input, Some(CellUpdate::Observe), requires)
                    .is_none()
                {
                    let updated = orbit.and_then(|update| update.next(prior?.literal()?));
                    return Some(Trip::Returns(updated));
                }
                if shared {
                    return None;
                }
                orbit?.trip(condition, prior.and_then(ScalarFact::literal))
            };
            let assess = |prior, requires: &Evidence<'_>| match trip(prior, requires) {
                Some(Trip::Stuck) => Some(ProgressFailure::Deadlock),
                Some(Trip::Returns(_)) => None,
                None => Some(ProgressFailure::Unproved),
            };
            let observation = classify_entries(memory, &location, ty, requirements, assess);
            require_progress(observation, scope)?;
            let common = memory.conditions.common();
            let facts = Evidence::new(requirements, &common);
            let updated = match trip(None, &facts) {
                Some(Trip::Returns(Some(word))) if !stored.includes_pending_provider() => {
                    Stored::Scalar(ScalarFact::Literal(word))
                }
                _ => stored.map_scalars(ty, |old| match trip(Some(old), &facts)? {
                    Trip::Returns(Some(value)) => Some(ScalarFact::Literal(value)),
                    _ => None,
                }),
            };
            memory.set(&location, updated);
            Ok(())
        }
        WaitRule::Observations(predicate) => {
            let retry = predicate.evaluate(
                |subject, test| {
                    let Some(location) = locate(subject) else {
                        return (Observation::Unproved, None);
                    };
                    let (test, input) = pivot(test);
                    let observation = classify(
                        memory,
                        &location,
                        test,
                        input,
                        Some(CellUpdate::Observe),
                        requirements,
                    );
                    let stable = (!location.includes_shared()
                        && location.stable()
                        && test.comparison.pivot.literal().is_some())
                    .then_some((location, test));
                    (observation, stable)
                },
                |subject, ty| {
                    let location = locate(subject).ok_or(Observation::Unproved)?;
                    let value = memory.get(&location);
                    if !location.includes_shared()
                        && !value.includes_pending_provider()
                        && let Some(literal) = value.scalar(ty).and_then(ScalarFact::literal)
                    {
                        return Ok(literal);
                    }
                    Err(classify_entries(
                        memory,
                        &location,
                        ty,
                        requirements,
                        |_, _| Some(ProgressFailure::Unproved),
                    ))
                },
                |operand| resolve(operand)?.literal(),
            );
            require_progress(retry, scope)
        }
    }
}

pub(super) fn require_progress(
    observation: Observation,
    scope: ProgressScope,
) -> Result<(), ProgressFailure> {
    match observation {
        Observation::Known(false) | Observation::PendingProvider => Ok(()),
        Observation::Known(true) => Err(ProgressFailure::Deadlock),
        Observation::Unproved => Err(ProgressFailure::Unproved),
        Observation::Supplied if scope == ProgressScope::OpenInterface => Ok(()),
        Observation::Supplied => Err(ProgressFailure::UnprovedExternal),
    }
}

pub(super) fn classify(
    memory: &Storage,
    location: &super::storage::Location,
    condition: SpinCondition,
    pivot_input: Option<ScalarFact>,
    update: Option<CellUpdate<ScalarFact>>,
    requirements: &[Proposition],
) -> Observation {
    let observation = classify_entries(
        memory,
        location,
        condition.comparison.pivot.scalar_type(),
        requirements,
        |initial, facts| condition.failure(initial, pivot_input, update, facts),
    );
    if observation == Observation::Unproved
        && (pivot_input.is_some_and(ScalarFact::awaits_provider)
            || update.is_some_and(|update| {
                update
                    .try_map(|word| (!word.awaits_provider()).then_some(word))
                    .is_none()
            }))
    {
        Observation::PendingProvider
    } else {
        observation
    }
}

fn classify_entries(
    memory: &Storage,
    location: &super::storage::Location,
    ty: semantic_vocabulary::ScalarType,
    requirements: &[Proposition],
    failure: impl Fn(Option<ScalarFact>, &Evidence<'_>) -> Option<ProgressFailure>,
) -> Observation {
    let common = memory.conditions.common();
    let evidence = Evidence::new(requirements, &common);
    let assess = |stored: &Stored| observation(stored, ty, &evidence, &failure);
    let result = assess(&memory.get(location));
    if result != Observation::Known(false) && memory.conditions.awaits_provider() {
        return Observation::PendingProvider;
    }
    if result != Observation::Known(false)
        && memory.only_caller_can_block(location, |stored| {
            assess(stored) != Observation::Known(false)
        })
    {
        Observation::Supplied
    } else {
        result
    }
}

fn observation(
    stored: &Stored,
    ty: semantic_vocabulary::ScalarType,
    evidence: &Evidence<'_>,
    failure: impl Fn(Option<ScalarFact>, &Evidence<'_>) -> Option<ProgressFailure>,
) -> Observation {
    let mut all_block = true;
    let mut can_block = false;
    let mut awaits_provider = false;
    let visited = stored.visit_witnesses(ty, |value, when| {
        let facts = evidence.with_witness(when);
        let cause = failure(Some(value), &facts);
        all_block &= cause == Some(ProgressFailure::Deadlock);
        if (cause == Some(ProgressFailure::Unproved) && value.awaits_provider())
            || (cause.is_some() && when.iter().any(|guard| guard.awaits_provider()))
        {
            awaits_provider = true;
        } else {
            can_block |= cause.is_some();
        }
    });
    let unresolved = || failure(None, evidence);
    if awaits_provider {
        // Defer to `PendingProvider` only if no locally known witness already
        // blocks independently of the unresolved provider.
        return if can_block {
            Observation::Unproved
        } else {
            Observation::PendingProvider
        };
    }
    if visited.is_none() || stored.includes_pending_provider() {
        let unresolved = unresolved();
        if stored.includes_pending_provider() && unresolved.is_some() {
            return if can_block {
                Observation::Unproved
            } else {
                Observation::PendingProvider
            };
        }
        if visited.is_none() {
            return match unresolved {
                Some(ProgressFailure::Deadlock) => Observation::Known(true),
                Some(_) => Observation::Unproved,
                None => Observation::Known(false),
            };
        }
    }
    if all_block && can_block {
        Observation::Known(true)
    } else if can_block {
        Observation::Unproved
    } else {
        Observation::Known(false)
    }
}
