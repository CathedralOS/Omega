// Transfers control and storage state across owned-activation `Prepare` and
// `Step*` boundary operations so synchronous worker steps see current caller storage.

use super::activation::{Bindings, Destination, Frame};
use super::storage::{Storage, Stored};
use crate::calls::owned_activation::{prepare_shape, step_shape};
use crate::synchronization::progress::ProgressFailure;
use language_core::sealed_intrinsics::ActivationOperation;
use terminal_psi::{
    BoundaryMachineDeclaration, CheckedBoundaryExecution, ModuleInvocationInputs, Operation,
    StructuralPathSegment as Segment, TargetMachineCallable, TerminalModule,
};

pub(super) enum Transfer<'m> {
    Continue, // Operation completed inline; caller advances to next position.
    Split,    // Split step must fork into executing (arm 0) and rejected (arm 1).
    Enter(std::rc::Rc<Frame<'m>>), // Push the prepared worker frame onto the execution stack.
}
pub(super) fn is_step(boundary: &BoundaryMachineDeclaration) -> bool {
    matches!(
        boundary.declaration.as_ref().map(|decl| &decl.execution),
        Some(CheckedBoundaryExecution::OwnedActivation(
            ActivationOperation::StepFixed
                | ActivationOperation::StepFixedProgress
                | ActivationOperation::StepSplit
                | ActivationOperation::StepSplitProgress
        ))
    )
}

pub(super) fn transfer<'m>(
    module: &'m TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    operation: &Operation,
    frame: &mut Frame<'m>,
    memory: &mut Storage,
) -> Option<Result<Transfer<'m>, ProgressFailure>> {
    let CheckedBoundaryExecution::OwnedActivation(action) =
        boundary.declaration.as_ref()?.execution
    else {
        return None;
    };
    let transfer = match action {
        ActivationOperation::Prepare => prepare(module, boundary, call, operation, frame, memory),
        ActivationOperation::StepFixed
        | ActivationOperation::StepFixedProgress
        | ActivationOperation::StepSplit
        | ActivationOperation::StepSplitProgress => {
            step(module, boundary, call, operation, frame, memory)
        }
        _ => return None,
    };
    Some(transfer.ok_or(ProgressFailure::Unproved))
}

fn member(
    module: &TerminalModule,
    result: semantic_vocabulary::StructuralTypeId,
    case: semantic_vocabulary::StructuralCaseId,
    field: semantic_vocabulary::StructuralFieldId,
) -> Option<terminal_psi::TerminalIdentityIndex> {
    crate::projected_field_declaration(
        module.types.structural_types.iter(),
        result,
        &[Segment::Case(case)],
        field,
    )
    .map(|decl| decl.identity)
}

fn prepare<'m>(
    module: &'m TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    operation: &Operation,
    frame: &mut Frame<'m>,
    memory: &mut Storage,
) -> Option<Transfer<'m>> {
    let result = operation.result.structural()?;
    let shape = prepare_shape(module, boundary).ok()?;
    let (backing, inputs) = call.structural_arguments.split_last()?;
    let backing = memory.locate(&frame.bindings, backing.place, &backing.path)?;
    let backing_value = memory.get(&backing);
    let retained = memory.allocate(backing_value.clone());
    let captured = match (call.arguments, inputs) {
        ([value], []) => frame.bindings.contents(value),
        ([], [input]) => memory
            .locate(&frame.bindings, input.place, &input.path)
            .map_or(Stored::Unknown, |loc| memory.get(&loc)),
        _ => return None,
    };
    let argument = memory.allocate(captured.clone());
    let mut outcome = Stored::variant(shape.ready);
    outcome.join(&Stored::variant(shape.rejected));
    *outcome.project_mut(&[
        Segment::Case(shape.ready),
        Segment::Field(member(
            module,
            result.structural_type,
            shape.ready,
            shape.owner,
        )?),
    ]) = Stored::Ready {
        worker: shape.selected,
        argument,
        retained: retained.clone(),
    };
    *outcome.project_mut(&[
        Segment::Case(shape.rejected),
        Segment::Field(member(
            module,
            result.structural_type,
            shape.rejected,
            shape.arguments,
        )?),
    ]) = captured;
    *outcome.project_mut(&[
        Segment::Case(shape.rejected),
        Segment::Field(member(
            module,
            result.structural_type,
            shape.rejected,
            shape.retained,
        )?),
    ]) = backing_value;
    frame
        .bindings
        .places
        .insert(result.place, memory.allocate(outcome));
    frame.position += 1;
    Some(Transfer::Continue)
}

fn step<'m>(
    module: &'m TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    operation: &Operation,
    frame: &mut Frame<'m>,
    memory: &mut Storage,
) -> Option<Transfer<'m>> {
    let result = operation.result.structural()?;
    let [owner, ..] = call.structural_arguments else {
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
        return None;
    }
    if let Some((case, owner_field)) = shape.rejected {
        // A rejected split step returns the ready owner without running the
        // worker. Its writes are visible only on the executing alternative.
        match frame.selected_arm.take() {
            None => return Some(Transfer::Split),
            Some(1) => {
                let mut rejected = memory.step_variant(case);
                *rejected.project_mut(&[
                    Segment::Case(case),
                    Segment::Field(member(module, result.structural_type, case, owner_field)?),
                ]) = Stored::Ready {
                    worker,
                    argument,
                    retained,
                };
                frame
                    .bindings
                    .places
                    .insert(result.place, memory.allocate(rejected));
                frame.position += 1;
                return Some(Transfer::Continue);
            }
            Some(0) => {}
            _ => return None,
        }
    }
    let machine = module.machine(worker.entry_machine)?;
    let mut bindings = Bindings::new(module, machine);
    match (&machine.parameters[..], &machine.structural_parameters[..]) {
        ([scalar], []) => {
            if let Some(fact) = memory.get(&argument).scalar_snapshot(scalar.scalar_type) {
                bindings.values.insert(scalar.id, fact);
            }
        }
        ([], [formal]) => {
            bindings.places.insert(formal.place, argument);
        }
        _ => return None,
    }
    let mut returned = if shape.rejected.is_some() {
        memory.step_variant(shape.returned)
    } else {
        Stored::variant(shape.returned)
    };
    *returned.project_mut(&[
        Segment::Case(shape.returned),
        Segment::Field(member(
            module,
            result.structural_type,
            shape.returned,
            shape.retained,
        )?),
    ]) = memory.get(&retained);
    frame
        .bindings
        .places
        .insert(result.place, memory.allocate(returned));
    frame.position += 1;
    let destination = Destination::Step {
        place: result.place,
        returned: shape.returned,
        value: member(module, result.structural_type, shape.returned, shape.value)?,
    };
    Frame::enter(machine, bindings, destination)
        .map(|child| Transfer::Enter(std::rc::Rc::new(child)))
}
