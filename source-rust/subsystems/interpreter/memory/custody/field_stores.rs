use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};
use std::collections::BTreeSet;
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape,
};

impl TerminalExecution<'_> {
    pub(crate) fn restore_store_frontier(
        &self,
        frontier: &mut BTreeSet<StructuralAffineDiscard>,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        hole: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        if path.contains(&StructuralPathSegment::Referent) {
            return Ok(());
        }
        let machine = self.program.machine(self.current_machine)?;
        let parameter = machine.structural_parameter(destination);
        let owned_affine = if let Some(parameter) = parameter {
            parameter.access == StructuralAccess::Owned
                && parameter.multiplicity == StructuralMultiplicity::Affine
        } else {
            let declaration = machine.structural_place(destination).ok_or(malformed())?;
            let StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } = declaration.kind
            else {
                return Err(malformed());
            };
            let result = machine
                .operation(producer)
                .and_then(|operation| operation.result.structural())
                .ok_or(malformed())?;
            if result.place != destination || result.structural_type != structural_type {
                return Err(malformed());
            }
            result.multiplicity == StructuralMultiplicity::Affine
        };
        if !owned_affine {
            return Ok(());
        }
        let root = self.structural_value(destination)?;
        let Some(owned) = self.owned_window_projection(destination, root, path, hole)? else {
            return Ok(());
        };
        let selected_path = owned.path;
        let mut has_descendant = false;
        for entry in frontier
            .range(super::affine_frontier::frontier_place_start(destination)..)
            .take_while(|entry| entry.place == destination)
        {
            if selected_path.starts_with(&entry.path) {
                return Ok(());
            }
            if entry.path.starts_with(&selected_path) {
                has_descendant = true;
            }
        }
        if has_descendant {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        frontier.insert(StructuralAffineDiscard {
            place: destination,
            path: selected_path.clone(),
            structural_type,
        });
        for depth in (0..selected_path.len()).rev() {
            let parent_path = &selected_path[..depth];
            // A case selects its payload namespace. The enclosing sum owns
            // the storage and can regain whole-value cleanup after the fill.
            if matches!(parent_path.last(), Some(StructuralPathSegment::Case(_))) {
                continue;
            }
            let parent_type = crate::engine::custody::resolve_structural_path_type(
                &self.structural_types(),
                root.structural_type,
                parent_path,
            )?;
            let declaration = self.structural_declaration(parent_type)?;
            let children = match &declaration.shape {
                StructuralTypeShape::Record { .. }
                | terminal_psi::sum_or_mixed_shape_pattern!() => {
                    let case = match &declaration.shape {
                        StructuralTypeShape::Record { .. } => None,
                        _ => Some(
                            self.stored_case_at_value(root, parent_path)
                                .ok_or(malformed())?,
                        ),
                    };
                    terminal_psi::structural_initializer_declarations(&declaration.shape, case)
                        .ok_or(malformed())?
                        .filter_map(|(case, field)| {
                            super::cleanup_field_type(&self.structural_types(), field)
                                .transpose()
                                .map(|ty| {
                                    ty.map(|structural_type| {
                                        let mut path = Vec::with_capacity(
                                            parent_path.len() + 1 + usize::from(case.is_some()),
                                        );
                                        path.extend_from_slice(parent_path);
                                        path.extend(case.map(StructuralPathSegment::Case));
                                        path.push(StructuralPathSegment::Field(field.identity));
                                        StructuralAffineDiscard {
                                            place: destination,
                                            path,
                                            structural_type,
                                        }
                                    })
                                })
                        })
                        .collect::<Result<Vec<_>, _>>()?
                }
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } if usize::try_from(*length).is_ok_and(|length| length <= frontier.len()) => (0
                    ..*length)
                    .map(|index| {
                        let mut path = Vec::with_capacity(parent_path.len() + 1);
                        path.extend_from_slice(parent_path);
                        path.push(StructuralPathSegment::FixedIndex(index));
                        StructuralAffineDiscard {
                            place: destination,
                            path,
                            structural_type: *element,
                        }
                    })
                    .collect::<Vec<_>>(),
                _ => break,
            };
            if children.is_empty() || !children.iter().all(|child| frontier.contains(child)) {
                break;
            }
            for child in children {
                frontier.remove(&child);
            }
            frontier.insert(StructuralAffineDiscard {
                place: destination,
                path: parent_path.to_vec(),
                structural_type: parent_type,
            });
        }
        Ok(())
    }
}
