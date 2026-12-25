// Support file for `packages`: traces a complete owned package field backward
// through whole-value moves, local stores, and mutable-borrow calls to its
// unique reaching opening origin.
use super::*;
use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPosition};
use crate::descriptor_results::{
    DescriptorAnalysis, terminal_borrowed_storage_graph_from,
    unchanged_stored_projection_sources_in,
};
use semantic_vocabulary::PlaceId;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Opening(u32, OperationId),
    Move(PlaceId),
}

fn write_locations(
    machine: &TerminalMachine,
    at: DescriptorPosition,
    origins: &ProjectedOrigins,
) -> Vec<(DescriptorLocation, (DescriptorPosition, Source))> {
    let Some(operation) = machine
        .block(&at.0)
        .and_then(|block| block.operations.get(at.1 as usize))
    else {
        return Vec::new();
    };
    let entry = |destination: PlaceId, source: Source| {
        machine
            .structural_place_type(destination)
            .map(|_| (DescriptorLocation::whole(destination), (at, source)))
    };
    if let Some(result) = operation.result.structural()
        && let Some(&(opening, producer)) =
            origins.get(&(machine.id, Projected::Owner(result.place)))
        && producer == operation.id
    {
        return entry(result.place, Source::Opening(opening, producer))
            .into_iter()
            .collect();
    }
    // Record whole-place mutable-borrow arguments as self-moves so the
    // backward reaching-definition walk stays continuous across in-place calls
    // rather than treating the call as an opaque kill.
    if let OperationKind::CallMachine {
        structural_arguments,
        ..
    } = &operation.kind
    {
        return structural_arguments
            .iter()
            .filter(|arg| arg.access == StructuralAccess::MutableBorrow && arg.path.is_empty())
            .filter_map(|arg| entry(arg.place, Source::Move(arg.place)))
            .collect();
    }
    let (destination, input) = match &operation.kind {
        OperationKind::MoveStructuralValue { source } => {
            let Some(result) = operation.result.structural() else {
                return Vec::new();
            };
            (result.place, source)
        }
        OperationKind::StoreStructuralField {
            destination,
            path,
            field: None,
            value,
            ..
        } if path.is_empty()
            && machine
                .producing_operation(*destination)
                .is_some_and(|(producer, _)| {
                    matches!(producer.kind, OperationKind::EstablishStructuralLocal {})
                }) =>
        {
            (*destination, value)
        }
        _ => return Vec::new(),
    };
    if input.access != StructuralAccess::Owned || !input.path.is_empty() {
        return Vec::new();
    }
    let same_type = machine
        .structural_place_type(destination)
        .zip(machine.structural_place_type(input.place))
        .is_some_and(|(dest_ty, input_ty)| dest_ty == input_ty);
    if same_type {
        vec![(
            DescriptorLocation::whole(destination),
            (at, Source::Move(input.place)),
        )]
    } else {
        Vec::new()
    }
}

pub(super) fn origin(
    module: &TerminalModule,
    machine: &TerminalMachine,
    origins: &ProjectedOrigins,
    mut place: PlaceId,
    use_site: OperationId,
) -> Option<(u32, OperationId)> {
    if origins.is_empty() {
        return None;
    }
    let mut cut = machine.blocks.iter().find_map(|block| {
        let index = block
            .operations
            .iter()
            .position(|operation| operation.id == use_site)?;
        Some((block.id, u32::try_from(index).ok()?))
    })?;
    let location = |root| {
        machine
            .structural_place_type(root)
            .map(|_| DescriptorLocation::whole(root))
    };
    let mut current_location = location(place)?;
    let graph = terminal_borrowed_storage_graph_from(module, [machine.id], &[]).ok()?;
    let types = &module.types.structural_types;
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, &graph);
    let mut seen = Vec::new();
    loop {
        let sources = unchanged_stored_projection_sources_in(
            types,
            &graph,
            &mut analysis,
            machine.id,
            cut,
            &current_location,
            |at| write_locations(machine, at, origins),
        )?;
        let &[(at, source)] = sources.as_slice() else {
            return None;
        };
        match source {
            Source::Opening(index, producer) => return Some((index, producer)),
            Source::Move(input) => {
                if (input, at) == (place, cut) || seen.contains(&(input, at)) {
                    return None;
                }
                seen.push((place, cut));
                place = input;
                cut = at;
                current_location = location(place)?;
            }
        }
    }
}
