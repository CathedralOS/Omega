// Affine frontier restoration after field stores, coalescing complete sibling sets back into their enclosing parent entry.

use crate::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{PlaceId, StructuralCaseId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape,
};

impl TerminalExecution<'_> {
    pub(crate) fn restore_store_frontier(
        &self,
        frontier: &mut SortedIdSet<StructuralAffineDiscard>,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        hole: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        if path.contains(&StructuralPathSegment::Referent) {
            return Ok(());
        }
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let parameter = body.structural_parameter(machine, destination);
        let owned_affine = if let Some(parameter) = parameter {
            parameter.access == StructuralAccess::Owned
                && matches!(
                    parameter.multiplicity,
                    StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
                )
        } else {
            let declaration = machine.structural_place(destination).ok_or(malformed())?;
            let StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } = declaration.kind
            else {
                return Err(malformed());
            };
            let producer_op = body.operation_by_id(producer).ok_or(malformed())?;
            let result = producer_op.result.structural().ok_or(malformed())?;
            if result.place != destination || result.structural_type != structural_type {
                return Err(malformed());
            }
            matches!(
                result.multiplicity,
                StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
            )
        };
        if !owned_affine || self.linear_homes.contains_key(&destination) {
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
        let types = self.structural_types();
        // Insert the newly populated leaf, then walk upward toward the root coalescing any
        // enclosing record, sum, or fixed array whose full sibling set is now present.
        let mut probe = StructuralAffineDiscard {
            place: destination,
            path: (selected_path).to_vec(),
            structural_type,
        };
        frontier.insert(probe.clone());
        for depth in (0..probe.path.len()).rev() {
            probe.path.truncate(depth);
            // A case selects its payload namespace. The enclosing sum owns
            // the storage and can regain whole-value cleanup after the fill.
            if matches!(probe.path.last(), Some(StructuralPathSegment::Case(_))) {
                continue;
            }
            let parent_type = crate::engine::custody::resolve_structural_path_type(
                &types,
                root.structural_type,
                &probe.path,
            )?;
            let declaration = self.structural_declaration(parent_type)?;
            let complete = match &declaration.shape {
                StructuralTypeShape::Record { .. }
                | terminal_psi::sum_or_mixed_shape_pattern!() => {
                    let case = match &declaration.shape {
                        StructuralTypeShape::Record { .. } => None,
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => Some(
                            self.stored_case_at_value(root, &probe.path)
                                .ok_or(malformed())?,
                        ),
                    };
                    let fields =
                        terminal_psi::structural_initializer_declarations(&declaration.shape, case)
                            .ok_or(malformed())?
                            .filter_map(|(case, field)| {
                                super::cleanup_field_type(&types, field)
                                    .transpose()
                                    .map(|ty| {
                                        ty.map(|structural_type| Sibling {
                                            case,
                                            segment: StructuralPathSegment::Field(field.identity),
                                            structural_type,
                                        })
                                    })
                            });
                    take_complete_siblings(frontier, &mut probe, fields)?
                }
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } if usize::try_from(*length).is_ok_and(|length| length <= frontier.len()) => {
                    let elements = (0..*length).map(|index| {
                        Ok(Sibling {
                            case: None,
                            segment: StructuralPathSegment::FixedIndex(index),
                            structural_type: *element,
                        })
                    });
                    take_complete_siblings(frontier, &mut probe, elements)?
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => break,
            };
            if !complete {
                break;
            }
            probe.structural_type = parent_type;
            frontier.insert(probe.clone());
        }
        Ok(())
    }
}

pub(super) struct Sibling {
    pub(super) case: Option<StructuralCaseId>,
    pub(super) segment: StructuralPathSegment,
    pub(super) structural_type: StructuralTypeId,
}

// A complete array or ordered record normally occupies one run in the sorted
// frontier. Keep individual offsets only when fields arrive out of order or
// other paths interleave. Commit removals only after validating every field.
pub(super) fn take_complete_siblings(
    frontier: &mut SortedIdSet<StructuralAffineDiscard>,
    probe: &mut StructuralAffineDiscard,
    mut siblings: impl Iterator<Item = Result<Sibling, TerminalInterpretError>>,
) -> Result<bool, TerminalInterpretError> {
    let depth = probe.path.len();
    let rows = frontier.as_slice();
    let mut run = 0..0;
    let mut scattered = Vec::new();
    while let Some(sibling) = siblings.next() {
        let sibling = sibling?;
        probe
            .path
            .extend(sibling.case.map(StructuralPathSegment::Case));
        probe.path.push(sibling.segment);
        probe.structural_type = sibling.structural_type;
        let slot = if rows.get(run.end) == Some(probe) {
            Ok(run.end)
        } else {
            rows.binary_search(probe)
        };
        probe.path.truncate(depth);
        let Ok(slot) = slot else {
            // A later inline carrier can still report a malformed declaration.
            siblings.try_for_each(|sibling| sibling.map(|_| ()))?;
            return Ok(false);
        };
        if run.is_empty() {
            run = slot..slot + 1;
        } else if slot == run.end {
            run.end += 1;
        } else if slot + 1 == run.start {
            run.start = slot;
        } else if !run.contains(&slot) {
            scattered.extend(run);
            run = slot..slot + 1;
        }
    }
    if run.is_empty() {
        return Ok(false);
    }
    if scattered.is_empty() {
        frontier.remove_range(run);
    } else {
        scattered.extend(run);
        scattered.sort_unstable();
        scattered.dedup();
        let mut removed = scattered.into_iter().peekable();
        let mut slot = 0;
        frontier.retain(|_| {
            let keep = removed.next_if_eq(&slot).is_none();
            slot += 1;
            keep
        });
    }
    Ok(true)
}
