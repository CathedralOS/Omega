// Tracks virtual-register homes for byte views and resolves block-parameter
// views back to their underlying backing places across control-flow edges.

use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{PlaceId, StructuralPlaceKind, ValueId};

use crate::instruction_selection::SelectedInstructionError;

#[derive(Clone, Copy)]
pub(crate) struct ByteViewHomes {
    pub place: PlaceId,        // The view place whose registers are tracked here.
    pub source: PlaceId,       // Immediate parent place this view was sliced or projected from.
    pub root: Option<PlaceId>, // None when `source` is a block parameter whose roots must be traced over CFG edges.
    pub backing_pointer: VirtualRegisterId, // Base pointer to the underlying byte storage.
    pub byte_offset: VirtualRegisterId, // Byte offset from `backing_pointer` to the start of this view.
    pub byte_length: VirtualRegisterId, // Length of this view in bytes.
    pub root_length: ValueId, // Semantic value holding the extent of the root backing storage.
}

pub(crate) fn own_view_root(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<PlaceId> {
    match source
        .structural
        .as_ref()
        .and_then(|contract| contract.structural_place(place))
        .map(|declaration| declaration.kind)
    {
        Some(StructuralPlaceKind::BlockParameter { .. }) => None,
        _ => Some(place),
    }
}

pub(crate) fn view_backing_roots(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    views: &[ByteViewHomes],
    place: PlaceId,
    extent: ValueId,
) -> Result<Option<Vec<(PlaceId, ValueId)>>, SelectedInstructionError> {
    if let Some(view) = views.iter().find(|view| view.place == place) {
        return match view.root {
            Some(root) => Ok(Some(vec![(root, view.root_length)])),
            None => bound_view_roots(
                source,
                views,
                view.source,
                view.root_length,
                &mut Vec::new(),
            )
            .map(Some),
        };
    }
    if crate::instruction_selection::selection::established_view_input::view_type(source, place)
        .is_none()
    {
        return Ok(None);
    }
    let Some(contract) = source.structural.as_ref() else {
        return Ok(None);
    };
    if !contract.structural_place(place).is_some_and(|declaration| {
        matches!(declaration.kind, StructuralPlaceKind::BlockParameter { .. })
    }) {
        return Ok(None);
    }
    bound_view_roots(source, views, place, extent, &mut Vec::new()).map(Some)
}

fn push_unique_root(roots: &mut Vec<(PlaceId, ValueId)>, candidate: (PlaceId, ValueId)) {
    if !roots.contains(&candidate) {
        roots.push(candidate);
    }
}

fn bound_view_roots(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    views: &[ByteViewHomes],
    parameter: PlaceId,
    extent: ValueId,
    explored: &mut Vec<PlaceId>,
) -> Result<Vec<(PlaceId, ValueId)>, SelectedInstructionError> {
    let mut roots = Vec::new();
    transitive_view_roots(source, views, parameter, extent, explored, &mut roots)?;
    if roots.is_empty() {
        return Err(SelectedInstructionError::custody());
    }
    Ok(roots)
}

fn transitive_view_roots(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    views: &[ByteViewHomes],
    parameter: PlaceId,
    extent: ValueId,
    explored: &mut Vec<PlaceId>,
    roots: &mut Vec<(PlaceId, ValueId)>,
) -> Result<(), SelectedInstructionError> {
    // Break cycles through loop block parameters; any root reachable along a
    // backedge is already discovered via the loop's entry edges.
    if explored.contains(&parameter) {
        return Ok(());
    }
    explored.push(parameter);
    if let Some(view) = views.iter().find(|view| view.place == parameter) {
        return match view.root {
            Some(root) => {
                push_unique_root(roots, (root, view.root_length));
                Ok(())
            }
            None => transitive_view_roots(
                source,
                views,
                view.source,
                view.root_length,
                explored,
                roots,
            ),
        };
    }
    bound_view_roots_recurse(source, views, parameter, extent, explored, roots)
}

// A projected argument such as arguments[i] borrows its descriptor from
// the incoming place. Follow that place only when the edge transports the
// exact borrowed byte type and the selectors belong to this projection.
fn projected_byte_view(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    binding: &legalized_operations::LegalizedStructuralBinding,
) -> bool {
    use crate::instruction_selection::selection::{
        construction::scalar_graph::structural::descriptor_operands, established_view_input,
    };
    let argument = &binding.semantic.argument;
    let Some((geometry, shape)) = descriptor_operands::source_geometry(source, argument) else {
        return false;
    };
    shape.is_borrowed_byte_carrier()
        && established_view_input::view_type(source, binding.semantic.parameter)
            == Some(geometry.selected)
        && crate::instruction_selection::structural_inputs::runtime_indices_match(
            &binding.indices,
            &geometry.elements,
        )
}

fn bound_view_roots_recurse(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    views: &[ByteViewHomes],
    parameter: PlaceId,
    extent: ValueId,
    explored: &mut Vec<PlaceId>,
    roots: &mut Vec<(PlaceId, ValueId)>,
) -> Result<(), SelectedInstructionError> {
    let Some(contract) = source.structural.as_ref() else {
        return Err(SelectedInstructionError::custody());
    };
    let Some(declaration) = contract.structural_place(parameter) else {
        return Err(SelectedInstructionError::custody());
    };
    let StructuralPlaceKind::BlockParameter { block, .. } = declaration.kind else {
        return Err(SelectedInstructionError::custody());
    };
    let mut bound_edges = 0usize;
    let mut unbound_edges = 0usize;
    for owner in &source.blocks {
        for (target, successor) in super::super::structural_successors(&owner.terminator) {
            if target != block {
                continue;
            }
            let mut bound = false;
            for binding in successor {
                if binding.semantic.parameter != parameter {
                    continue;
                }
                if binding.semantic.argument.path.is_empty() || projected_byte_view(source, binding)
                {
                    bound = true;
                    let argument_place = binding.semantic.argument.place;
                    if views.iter().any(|view| view.place == argument_place) {
                        transitive_view_roots(
                            source,
                            views,
                            argument_place,
                            extent,
                            explored,
                            roots,
                        )?;
                    } else {
                        match contract
                            .structural_place(argument_place)
                            .map(|declaration| declaration.kind)
                        {
                            Some(
                                StructuralPlaceKind::Parameter { .. }
                                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                                | StructuralPlaceKind::OperationResult { .. },
                            ) => push_unique_root(roots, (argument_place, extent)),
                            Some(StructuralPlaceKind::BlockParameter { .. }) => {
                                transitive_view_roots(
                                    source,
                                    views,
                                    argument_place,
                                    extent,
                                    explored,
                                    roots,
                                )?;
                            }
                            _ => return Err(SelectedInstructionError::custody()),
                        }
                    }
                } else {
                    return Err(SelectedInstructionError::custody());
                }
            }
            if bound {
                bound_edges += 1;
            } else {
                unbound_edges += 1;
            }
        }
    }
    // Every incoming edge to the block must bind `parameter`; a missing or
    // unrecognized edge leaves the backing root unproved, so we fail closed.
    if bound_edges == 0 || unbound_edges != 0 {
        return Err(SelectedInstructionError::custody());
    }
    Ok(())
}
