//! Follow the complete owned field through the moves and local assignments
//! that implement a consuming record pattern. Each link must be the reaching
//! definition on every path to its next use.
use super::*;
use crate::descriptor_lifetimes::DescriptorPosition;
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

fn writes(
    machine: &TerminalMachine,
    at: DescriptorPosition,
    origins: &ProjectedOrigins,
) -> Vec<(PlaceId, Source)> {
    let Some(op) = machine
        .block(&at.0)
        .and_then(|b| b.operations.get(at.1 as usize))
    else {
        return Vec::new();
    };
    if let Some(result) = op.result.structural()
        && let Some(&(opening, producer)) =
            origins.get(&(machine.id, Projected::Owner(result.place)))
        && producer == op.id
    {
        return vec![(result.place, Source::Opening(opening, producer))];
    }
    if let OperationKind::CallMachine {
        structural_arguments,
        ..
    } = &op.kind
    {
        return structural_arguments
            .iter()
            .filter(|arg| arg.access == StructuralAccess::MutableBorrow && arg.path.is_empty())
            .map(|arg| (arg.place, Source::Move(arg.place)))
            .collect();
    }
    let (destination, input) = match &op.kind {
        OperationKind::MoveStructuralValue { source } => {
            let Some(result) = op.result.structural() else {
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
                .is_some_and(|(p, _)| {
                    matches!(p.kind, OperationKind::EstablishStructuralLocal {})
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
        vec![(destination, Source::Move(input.place))]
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
    let graph = terminal_borrowed_storage_graph_from(module, [machine.id], &[]).ok()?;
    let types = &module.types.structural_types;
    let type_index = StructuralTypeIndex::new(types);
    let mut analysis = DescriptorAnalysis::with_reference_slots(types, &graph);
    let mut cut = machine.blocks.iter().find_map(|block| {
        let index = block.operations.iter().position(|op| op.id == use_site)?;
        Some((block.id, u32::try_from(index).ok()?))
    })?;
    let location = |root| {
        type_index.descriptor_location(root, machine.structural_place_type(root)?, &[], None)
    };
    let mut seen = Vec::new();
    while !seen.contains(&(place, cut)) {
        seen.push((place, cut));
        let sources = unchanged_stored_projection_sources_in(
            types,
            &graph,
            &mut analysis,
            machine.id,
            cut,
            &location(place)?,
            |at| {
                writes(machine, at, origins)
                    .into_iter()
                    .filter_map(|(destination, source)| {
                        Some((location(destination)?, (at, source)))
                    })
                    .collect()
            },
        )?;
        let &[(at, source)] = sources.as_slice() else {
            return None;
        };
        match source {
            Source::Opening(index, producer) => return Some((index, producer)),
            Source::Move(input) => {
                place = input;
                cut = at;
            }
        }
    }
    None
}
