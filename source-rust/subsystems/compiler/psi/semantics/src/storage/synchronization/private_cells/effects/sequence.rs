// Symbolically interprets each feasible returning path of a machine to build
// its `NormalEffects` summary, pairing owned guards with their cleanup writes.

use super::super::activation::{Bindings, Destination, Frame};
use super::super::storage::{Location, Storage, Stored};
use super::super::successor;
use super::guards::{OwnedGuardLocks, guard_locks};
use super::{
    AtomicWrite, Decision, Effect, NormalEffects, Operand, ReturnedScalar, ScalarFact, Selector,
    Subject,
};
use crate::synchronization::facts::Facts;
use crate::synchronization::selected::BoundaryResolver;
use semantic_vocabulary::MachineId;
use terminal_psi::{
    AtomicAccessEvent, OperationKind, TargetMachineCallable, TerminalAffineCleanupAction,
    TerminalModule, Terminator,
};

pub(super) fn effects_in_body(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    boundary: BoundaryResolver<'_>,
    completed: &Facts<MachineId, Option<NormalEffects>>,
    program_size: usize,
) -> Option<NormalEffects> {
    let mut results = NormalEffects::none();
    let mut pending = vec![Vec::<Decision>::new()];
    let mut constructors = Facts::<MachineId, Option<OwnedGuardLocks>>::default();
    // Bound branch-decision exploration proportionally to program size so
    // exponential branch nests fail closed instead of hanging summary synthesis.
    let limit = program_size.saturating_add(1).max(machine.blocks.len());
    let mut inputs_examined = 0;
    while let Some(known) = pending.pop() {
        inputs_examined += 1;
        if inputs_examined > 2 * limit {
            return None;
        }
        let mut missing = None;
        let result = effects_on_path(
            module,
            machine,
            boundary,
            completed,
            &mut constructors,
            program_size,
            &mut |selector| {
                let answer = known.iter().find_map(|test| test.answer_for(selector));
                if answer.is_none() {
                    missing = Some(selector);
                }
                answer
            },
        );
        if let Some(selector) = missing {
            for answer in [false, true] {
                let mut decisions = known.clone();
                decisions.push(Decision::new(selector, answer));
                pending.push(decisions);
            }
        } else {
            let mut path = result?;
            for condition in known {
                path.assume(condition);
            }
            results.add_returns(path, limit)?;
        }
    }
    if machine.result.structural().is_some() {
        results.record_returned_references(module, machine)?;
    }
    Some(results)
}

fn effects_on_path(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    boundary: BoundaryResolver<'_>,
    completed: &Facts<MachineId, Option<NormalEffects>>,
    constructors: &mut Facts<MachineId, Option<OwnedGuardLocks>>,
    program_size: usize,
    decide: &mut impl FnMut(Selector) -> Option<bool>,
) -> Option<NormalEffects> {
    let mut memory = Storage::default();
    let mut roots = Vec::with_capacity(machine.structural_parameters.len());
    let mut bindings = Bindings::entry(module, machine);
    for (parameter, formal) in machine.structural_parameters.iter().enumerate() {
        // An effect is visible to the caller only through a borrowed argument.
        let root = memory.allocate(Stored::Unknown);
        if formal.access != terminal_psi::StructuralAccess::Owned {
            roots.push((parameter, root.clone()));
        }
        bindings.places.insert(formal.place, root);
    }
    let mut frame = Frame::enter(machine, bindings, Destination::Unit)?;
    let mut effects = NormalEffects::default();
    let mut observations = Some(0usize);
    // Indexed by `Stored::Guard(id)`; entries are `.take()`n on `InvokeOwned`
    // so each guard's cleanup writes are recorded at most once.
    let mut guards = Vec::new();
    loop {
        for op in &frame.block.operations {
            if let Some(call) = op.declared_invocation() {
                if !call.crash_continuations.is_empty() {
                    return None;
                }
                let TargetMachineCallable::Machine(id) = call.callee else {
                    return None;
                };
                let remap = |value| {
                    let Operand::Parameter {
                        position,
                        scalar_type,
                    } = value
                    else {
                        return Some(value);
                    };
                    let actual = call.arguments.get(position)?;
                    let operand = operand(machine, *frame.bindings.fact(actual)?)?;
                    (operand.scalar_type() == scalar_type).then_some(operand)
                };
                let project = |subject: &Subject| {
                    let actual = call.structural_arguments.get(subject.parameter)?;
                    let root = memory.locate(&frame.bindings, actual.place, &actual.path)?;
                    let parent = subject_of(&roots, &root)?;
                    let mut result = subject.clone();
                    result.forwarded(&parent, remap)?;
                    Some(result)
                };
                if let Some(mut nested) = completed.get(&id).and_then(Option::as_ref).cloned() {
                    nested.map_subjects(|subject| {
                        *subject = project(subject)?;
                        Some(())
                    })?;
                    nested.map_operands(remap)?;
                    if let Some(result) = op.result.as_scalar() {
                        let returned = match nested.returned_scalar(decide)? {
                            ReturnedScalar::Operand(operand) => operand.binding(&|index| {
                                let formal = machine.parameters.get(index)?;
                                frame.bindings.fact(&formal.id).copied()
                            })?,
                            ReturnedScalar::Observation {
                                ordinal,
                                scalar_type,
                            } => ScalarFact::Observation {
                                occurrence: observations?.checked_add(ordinal)?,
                                scalar_type,
                                pending_provider: false,
                            },
                        };
                        (result.scalar_type == returned.ty()).then_some(())?;
                        frame.bindings.bind_fact(result.id, returned);
                    }
                    observations = observations
                        .zip(nested.observation_count())
                        .and_then(|(before, count)| before.checked_add(count));
                    nested.bind_result(
                        op,
                        call.structural_arguments,
                        &mut frame.bindings,
                        &mut memory,
                    )?;
                    effects.append_call(nested, program_size)?;
                    continue;
                }
                let summary = constructors
                    .get_or_insert_with(id, || guard_locks(module, id, boundary))
                    .as_ref()?;
                let acquisitions = summary
                    .acquisitions
                    .iter()
                    .map(|source| {
                        let mut target = source.clone();
                        target.subject = project(&source.subject)?;
                        Some(target)
                    })
                    .collect::<Option<Vec<_>>>()?;
                let writes = summary
                    .cleanup_writes
                    .iter()
                    .map(|source| {
                        Some(AtomicWrite {
                            subject: project(&source.subject)?,
                            value: source.value,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                let guard = guards.len();
                guards.push(Some((summary.cleanup, writes)));
                for acquisition in acquisitions {
                    effects.push(Effect::Acquire(acquisition));
                }
                frame.bindings.places.insert(
                    op.result.structural()?.place,
                    memory.allocate(Stored::Guard(guard)),
                );
            } else {
                let mut sampled = None;
                match &op.kind {
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event: AtomicAccessEvent::Store { value, .. },
                        resident_obligation: _,
                    } => {
                        let target = memory.locate(&frame.bindings, *place, path)?;
                        let subject = subject_of(&roots, &target)?;
                        let value = operand(machine, *frame.bindings.fact(value)?)?;
                        effects.push(Effect::Write(AtomicWrite { subject, value }));
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event,
                        resident_obligation: _,
                    } => {
                        let result = op.result.as_scalar()?;
                        let target = memory.locate(&frame.bindings, *place, path)?;
                        let subject = subject_of(&roots, &target)?;
                        let update = super::AtomicWordUpdate::from_observation(event, |input| {
                            operand(machine, *frame.bindings.fact(&input)?)
                        })?;
                        let ordinal = observations?;
                        observations = ordinal.checked_add(1);
                        effects.push(Effect::Observe {
                            subject,
                            update,
                            scalar_type: result.scalar_type,
                        });
                        sampled = Some((result, ordinal));
                    }
                    OperationKind::MoveStructuralValue { source }
                    | OperationKind::DecomposeStructuralValue { subject: source }
                        if frame
                            .bindings
                            .places
                            .get(&source.place)
                            .is_some_and(|home| {
                                roots.iter().any(|(_, root)| root.suffix(home).is_some())
                            }) =>
                    {
                        return None;
                    }
                    OperationKind::MoveStructuralField {
                        source: destination,
                        path,
                        ..
                    }
                    | OperationKind::StoreStructuralField {
                        destination, path, ..
                    }
                    | OperationKind::StructuralScalarFieldStore {
                        destination, path, ..
                    } => {
                        let target = memory.locate(&frame.bindings, *destination, path)?;
                        if roots.iter().any(|(_, root)| root.suffix(&target).is_some()) {
                            return None;
                        }
                    }
                    _ => {}
                }
                frame.step(module, op, &mut memory)?;
                if let Some((value, ordinal)) = sampled {
                    frame.bindings.bind_fact(
                        value.id,
                        ScalarFact::Observation {
                            occurrence: ordinal,
                            scalar_type: value.scalar_type,
                            pending_provider: false,
                        },
                    );
                }
            }
        }
        let mut next = successor::prepare(module, &mut frame, &mut memory)?;
        if let successor::Selection::Fork(_) = next {
            let Terminator::Conditional { condition, .. } = &frame.block.terminator else {
                return None;
            };
            let selected = frame
                .bindings
                .predicate(*condition)?
                .map(|value| operand(machine, value))?;
            let answer = decide(selected)?;
            frame.selected_arm = Some(usize::from(!answer));
            next = successor::prepare(module, &mut frame, &mut memory)?;
        }
        let successor::Selection::Ready(actions) = next else {
            return None;
        };
        for action in actions {
            let TerminalAffineCleanupAction::InvokeOwned(invocation) = action else {
                continue;
            };
            let actual = &invocation.subject;
            let place = memory.locate(&frame.bindings, actual.place, &actual.path)?;
            let Stored::Guard(guard) = memory.get(&place) else {
                return None;
            };
            let (cleanup, writes) = guards.get_mut(guard)?.take()?;
            if cleanup != invocation.cleanup_machine {
                return None;
            }
            for write in writes {
                effects.push(Effect::Write(write));
            }
        }
        if frame.arrival.is_none() {
            match frame.block.terminator {
                Terminator::ReturnUnit { .. } | Terminator::ReturnStructural { .. } => {}
                Terminator::Return { value, .. } => {
                    let result = match *frame.bindings.fact(&value)? {
                        ScalarFact::Observation {
                            occurrence,
                            scalar_type,
                            pending_provider: false,
                        } => ReturnedScalar::Observation {
                            ordinal: occurrence,
                            scalar_type,
                        },
                        other => ReturnedScalar::Operand(operand(machine, other)?),
                    };
                    for path in &mut effects.paths {
                        path.scalar_result = Some(result);
                    }
                }
                _ => return None,
            }
            effects.compact_stores();
            return Some(effects);
        }
        frame.arrive(false)?;
    }
}

fn operand(machine: &terminal_psi::TerminalMachine, fact: ScalarFact) -> Option<Operand> {
    Some(match fact {
        ScalarFact::Literal(value) => Operand::Literal(value),
        ScalarFact::Observation { .. } | ScalarFact::BoundedUnsigned { .. } => return None,
        ScalarFact::EntryInput(formal) => Operand::Parameter {
            position: machine
                .parameters
                .iter()
                .position(|parameter| *parameter == formal)?,
            scalar_type: formal.scalar_type,
        },
    })
}

fn subject_of(roots: &[(usize, Location)], target: &Location) -> Option<Subject> {
    roots
        .iter()
        .find_map(|(parameter, root)| Subject::from_fixed(*parameter, root.suffix(target)?))
}
