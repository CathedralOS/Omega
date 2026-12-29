// Traces structural places and scalar values back through block parameters and whole-value copies
// to their unique producing origin.

use super::*;
use semantic_vocabulary::{BlockId, ValueId};
use terminal_psi::StructuralArgument;

fn incoming_edges(
    machine: &TerminalMachine,
    target: BlockId,
) -> impl Iterator<Item = (Option<&[ValueId]>, &[StructuralArgument])> {
    machine.blocks.iter().flat_map(move |block| {
        crate::control_graph::forwarded_bindings(block)
            .filter(move |binding| binding.target == target)
            .map(|binding| (binding.arguments, binding.structural_arguments))
    })
}

pub(crate) fn whole_origin(machine: &TerminalMachine, place: PlaceId) -> Option<PlaceId> {
    whole(machine, place, &mut Vec::new())
}
fn whole(machine: &TerminalMachine, place: PlaceId, active: &mut Vec<PlaceId>) -> Option<PlaceId> {
    // Reject cycles through block parameters so loops cannot fabricate a unique origin.
    if active.contains(&place) {
        return None;
    }
    active.push(place);
    let result = (|| {
        if let Some((block, position)) = machine.blocks.iter().find_map(|block| {
            block
                .structural_parameters
                .iter()
                .position(|parameter| parameter.place == place)
                .map(|position| (block, position))
        }) {
            let mut origin = None;
            for (_, arguments) in incoming_edges(machine, block.id) {
                let actual = arguments.get(position)?;
                if !actual.path.is_empty()
                    || quotient_place_type(machine, actual.place)
                        != Some(block.structural_parameters[position].structural_type)
                {
                    return None;
                }
                let candidate = whole(machine, actual.place, active)?;
                if origin.is_some_and(|prior| prior != candidate) {
                    return None;
                }
                origin = Some(candidate);
            }
            return origin;
        }
        if let Some((operation, ty)) = machine.producing_operation(place) {
            let selected = match &operation.kind {
                OperationKind::StructuralLeafCopy { source, path } => {
                    Some((*source, path.as_slice()))
                }
                OperationKind::MoveStructuralValue { source } => {
                    Some((source.place, source.path.as_slice()))
                }
                _ => None,
            };
            if let Some((source, path)) = selected
                && path.is_empty()
                && quotient_place_type(machine, source) == Some(ty)
            {
                return whole(machine, source, active);
            }
        }
        Some(place)
    })();
    active.pop();
    result
}

pub(crate) fn scalar_origin(machine: &TerminalMachine, value: ValueId) -> Option<ValueId> {
    scalar(machine, value, &mut Vec::new())
}
fn scalar(machine: &TerminalMachine, value: ValueId, active: &mut Vec<ValueId>) -> Option<ValueId> {
    if active.contains(&value) {
        return None;
    }
    active.push(value);
    let result = (|| {
        if let Some((block, position)) = machine.blocks.iter().find_map(|block| {
            block
                .parameters
                .iter()
                .position(|parameter| parameter.id == value)
                .map(|position| (block, position))
        }) {
            let mut origin = None;
            for (arguments, _) in incoming_edges(machine, block.id) {
                let candidate = scalar(machine, *arguments?.get(position)?, active)?;
                if origin.is_some_and(|prior| prior != candidate) {
                    return None;
                }
                origin = Some(candidate);
            }
            return origin;
        }
        let operation = machine.operations().find(|operation| {
            operation
                .result
                .scalar()
                .is_some_and(|result| result.id == value)
        })?;
        if let OperationKind::PrimitiveScalarRead { source, path } = &operation.kind {
            if !path.is_empty() {
                return None;
            }
            let source = whole_origin(machine, *source)?;
            let (producer, _) = machine.producing_operation(source)?;
            if let OperationKind::EstablishPrimitiveLocal { value, .. } = producer.kind {
                return scalar(machine, value, active);
            }
            return None;
        }
        Some(value)
    })();
    active.pop();
    result
}
