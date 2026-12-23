//! The borrowed contents that an opaque call can retain from an input.
//! A shared array with a symbolic length contributes its element origins
//! without claiming that any particular index exists.

use super::*;
use crate::descriptor_lifetimes::{StructuralTypeIndex, descriptor_location_type};
use std::borrow::Cow;
use terminal_psi::StructuralParameterDeclaration;

/// A returned opaque owner can keep the input loans alive without exposing
/// any of their addresses. Include loans hidden in owned arguments as well
/// as directly borrowed inputs.
pub(crate) fn retained_input_debts_indexed(
    types: &StructuralTypeIndex<'_>,
    parameters: &[StructuralParameterDeclaration],
) -> Option<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>> {
    retained_debts(types.types(), Some(types), parameters.iter().enumerate())
}

pub(crate) fn retained_parameter_debts_indexed<'a>(
    types: &StructuralTypeIndex<'_>,
    parameters: impl IntoIterator<Item = (usize, &'a StructuralParameterDeclaration)>,
) -> Option<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>> {
    retained_debts(types.types(), Some(types), parameters)
}

pub(crate) fn retained_parameter_debts<'a>(
    types: &[StructuralTypeDeclaration],
    parameters: impl IntoIterator<Item = (usize, &'a StructuralParameterDeclaration)>,
) -> Option<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>> {
    retained_debts(types, None, parameters)
}

// Borrow cached inventory paths. For an uncached walk the caller can
// move a slot path straight into its final origin.
fn visit_input_paths(
    types: &[StructuralTypeDeclaration],
    index: Option<&StructuralTypeIndex<'_>>,
    place: PlaceId,
    carrier: StructuralTypeId,
    mut visit: impl FnMut(Cow<'_, [DescriptorPathSegment]>, bool) -> Option<()>,
) -> Option<()> {
    let kind = DescriptorSlotKind::BorrowedStorage;
    let scope = DescriptorStorageScope::Owned;
    if let Some(index) = index {
        let template = slot_inventory_template_indexed(kind, scope, index, carrier)?;
        for path in &template.slots {
            visit(Cow::Borrowed(path), false)?;
        }
        for (path, kind) in &template.unknown_contents {
            visit(
                Cow::Borrowed(path),
                *kind == UnknownContentsKind::SymbolicArray,
            )?;
        }
    } else {
        let inventory = slot_inventory(kind, scope, types, place, carrier)?;
        for slot in inventory.slots {
            visit(Cow::Owned(slot.path), false)?;
        }
        for unknown in inventory.unknown_contents {
            visit(
                Cow::Owned(unknown.location.path),
                unknown.kind == UnknownContentsKind::SymbolicArray,
            )?;
        }
    }
    Some(())
}

fn retained_debts<'a>(
    types: &[StructuralTypeDeclaration],
    index: Option<&StructuralTypeIndex<'_>>,
    parameters: impl IntoIterator<Item = (usize, &'a StructuralParameterDeclaration)>,
) -> Option<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>> {
    let lookup = |id| match index {
        Some(index) => index.find(id),
        None => find_structural_type(types, id),
    };
    let mut debts = Vec::new();
    let mut pending = Vec::new();
    for (position, formal) in parameters {
        let declaration = lookup(formal.structural_type)?;
        let access = formal.access;
        if access != StructuralAccess::Owned && !declaration.shape.is_view_descriptor() {
            debts.push(DescriptorLifetimeDebt {
                origin: DescriptorStoredOrigin::Parameter {
                    position,
                    projection: Projection::new(&[]),
                },
                access,
            });
        }
        if access == StructuralAccess::WriteOnlyBorrow {
            continue;
        }

        // The limit counts contents of this formal, excluding its direct loan.
        let start = debts.len();
        let mut current = Some((formal.structural_type, Vec::<DescriptorContentsStep>::new()));
        while let Some((carrier, prefix)) = current {
            visit_input_paths(types, index, formal.place, carrier, |path, symbolic| {
                if symbolic {
                    let (last, parent) = path.split_last()?;
                    if access != StructuralAccess::SharedBorrow
                        || *last != DescriptorPathSegment::UnknownContents
                    {
                        return None;
                    }
                    let array = match index {
                        Some(index) => index.descriptor_location_type(carrier, parent)?,
                        None => descriptor_location_type(types, carrier, parent)?,
                    };
                    let StructuralTypeShape::FixedArray { element, .. } = lookup(array)?.shape
                    else {
                        return None;
                    };
                    // Each symbolic expansion already records its element in
                    // the prefix. Only the initial carrier is implicit.
                    let repeats = prefix.iter().any(|step| {
                        matches!(step, DescriptorContentsStep::Element { element: ancestor, .. } if *ancestor == element)
                    });
                    if element == formal.structural_type || repeats {
                        return None;
                    }
                    let mut steps = Vec::with_capacity(prefix.len() + parent.len() + 1);
                    steps.extend_from_slice(&prefix);
                    steps.extend(parent.iter().copied().map(DescriptorContentsStep::Address));
                    steps.push(DescriptorContentsStep::any_element(element));
                    pending.push((element, steps));
                } else {
                    let origin = if prefix.is_empty() {
                        DescriptorStoredOrigin::IncomingSlot {
                            position,
                            path: path.into_owned(),
                        }
                    } else {
                        let mut steps = Vec::with_capacity(prefix.len() + path.len());
                        steps.extend_from_slice(&prefix);
                        steps.extend(path.iter().copied().map(DescriptorContentsStep::Address));
                        DescriptorStoredOrigin::IncomingContents {
                            position,
                            steps,
                            projection: Projection::new(&[]),
                        }
                    };
                    debts.push(DescriptorLifetimeDebt { origin, access });
                }
                Some(())
            })?;
            // Bound total retained debts per formal so nested symbolic arrays
            // cannot blow up summary size; exceeding the cap fails closed.
            if (debts.len() - start).checked_add(pending.len())? > 4096 {
                return None;
            }
            current = pending.pop();
        }
    }
    Some(debts)
}
