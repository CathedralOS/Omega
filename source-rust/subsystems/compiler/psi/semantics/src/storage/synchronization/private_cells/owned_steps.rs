//! Preparation retains the worker's arguments. A synchronous step visits its body
//! with the caller's current storage, before the caller can execute another step.
use super::activation::{Bindings, Destination, Frame};
use super::storage::{Storage, Stored};
use crate::calls::owned_activation::{prepare_shape, step_shape};
use crate::synchronization::progress::ProgressFailure;
use language_core::sealed_intrinsics::ActivationOperation;
use terminal_psi::{
    BoundaryMachineDeclaration, CheckedBoundaryExecution, ModuleInvocationInputs, Operation,
    StructuralPathSegment as Segment, TargetMachineCallable, TerminalModule,
};

pub(super) fn transfer<'m>(
    module: &'m TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    operation: &Operation,
    frame: &mut Frame<'m>,
    memory: &mut Storage,
) -> Option<Result<Option<Frame<'m>>, ProgressFailure>> {
    let CheckedBoundaryExecution::OwnedActivation(action) =
        boundary.declaration.as_ref()?.execution
    else {
        return None;
    };
    let result = operation.result.structural()?;
    let member = |case, field| {
        crate::projected_field_declaration(
            module.types.structural_types.iter(),
            result.structural_type,
            &[Segment::Case(case)],
            field,
        )
        .map(|decl| decl.identity)
    };
    match action {
        ActivationOperation::Prepare => {
            let shape = prepare_shape(module, boundary).ok()?;
            let (backing, inputs) = call.structural_arguments.split_last()?;
            let retained = memory
                .locate(&frame.bindings, backing.place, &backing.path)
                .unwrap_or_else(|| memory.allocate(Stored::Unknown));
            let captured = match (call.arguments, inputs) {
                ([value], []) => frame.bindings.values.get(value).copied().into(),
                ([], [input]) => memory
                    .locate(&frame.bindings, input.place, &input.path)
                    .map_or(Stored::Unknown, |loc| memory.get(&loc)),
                _ => return Some(Err(ProgressFailure::Unproved)),
            };
            let argument = memory.allocate(captured.clone());
            let mut outcome = Stored::variant(shape.ready);
            outcome.join(&Stored::variant(shape.rejected));
            *outcome.project_mut(&[
                Segment::Case(shape.ready),
                Segment::Field(member(shape.ready, shape.owner)?),
            ]) = Stored::Ready {
                worker: shape.selected,
                argument,
                retained: retained.clone(),
            };
            *outcome.project_mut(&[
                Segment::Case(shape.rejected),
                Segment::Field(member(shape.rejected, shape.arguments)?),
            ]) = captured;
            *outcome.project_mut(&[
                Segment::Case(shape.rejected),
                Segment::Field(member(shape.rejected, shape.retained)?),
            ]) = Stored::Reference(retained);
            frame
                .bindings
                .places
                .insert(result.place, memory.allocate(outcome));
            frame.position += 1;
            Some(Ok(None))
        }
        ActivationOperation::StepFixed | ActivationOperation::StepFixedProgress => {
            let [owner] = call.structural_arguments else {
                return None;
            };
            let location = memory.locate(&frame.bindings, owner.place, &owner.path)?;
            let Stored::Ready {
                worker,
                argument,
                retained,
            } = memory.get(&location)
            else {
                return None;
            };
            let shape = step_shape(module, boundary, worker.preparation).ok()?;
            if shape.selected != worker {
                return Some(Err(ProgressFailure::Unproved));
            }
            let machine = module.machine(worker.entry_machine)?;
            let mut bindings = Bindings::new(module, machine);
            match (&machine.parameters[..], &machine.structural_parameters[..]) {
                ([scalar], []) => {
                    if let Some(fact) = memory.get(&argument).scalar(scalar.scalar_type) {
                        bindings.values.insert(scalar.id, fact);
                    }
                }
                ([], [formal]) => {
                    bindings.places.insert(formal.place, argument);
                }
                _ => return Some(Err(ProgressFailure::Unproved)),
            }
            let mut returned = Stored::variant(shape.returned);
            *returned.project_mut(&[
                Segment::Case(shape.returned),
                Segment::Field(member(shape.returned, shape.retained)?),
            ]) = Stored::Reference(retained);
            frame
                .bindings
                .places
                .insert(result.place, memory.allocate(returned));
            frame.position += 1;
            let destination = Destination::Step {
                place: result.place,
                returned: shape.returned,
                value: member(shape.returned, shape.value)?,
            };
            Some(
                Frame::enter(machine, bindings, destination)
                    .map(Some)
                    .ok_or(ProgressFailure::Unproved),
            )
        }
        _ => None,
    }
}
