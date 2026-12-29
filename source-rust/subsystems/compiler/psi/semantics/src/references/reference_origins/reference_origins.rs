// Reference origin binding, refinement, and coverage judgments for returned
// references and borrowed views.
//
// When a callee returns a reference or a borrowed view, its contract records
// one or more `ReferenceOriginSource` entries describing which input storage
// (or invocation carrier) backs the result. Here we:
// - `bind_reference_origin` splits each origin path at the first dynamic or
//   fixed-index element selection (after any stored-reference dereference)
//   into a concrete `StructuralArgument` storage prefix and a trailing
//   `ReferenceOriginProjection` suffix.
// - `reference_origin_refines` and `reference_origin_is_covered` decide
//   whether an actual origin falls inside a set of advertised public regions,
//   including expanding an `Element` wildcard across all fixed indices of a
//   closed `FixedArray`.
// - `reference_origin_type` and `captured_reference_origin_type` resolve the
//   endpoint `StructuralTypeId` along a projection path.
//
// Submodules own the surrounding pieces: `borrowed_leaves` enumerates
// borrowed leaves in a result carrier, `call_results` binds callee contracts
// onto caller arguments, `descriptor_regions` validates returned view slots
// and unknown-contents custody packets, `result_regions` inventories stored
// references and checks input-region paths, and `memberships` preserves
// shared-referent domain memberships across calls.

// Scope boundary: this module checks origin containment and type endpoints
// only. Lifetime graph construction and loan invalidation live in
// `descriptors::descriptor_results`.

use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId};
use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment, StructuralTypeShape};

pub(crate) mod borrowed_leaves;
pub(crate) mod call_results;
pub(crate) mod memberships;
pub use borrowed_leaves::{BorrowedResultLeaf, BorrowedResultLeafKind, borrowed_result_leaves};
pub use memberships::ReferenceResultMemberships;
pub(crate) mod descriptor_regions;
pub(crate) mod result_regions;
pub(crate) use call_results::bind_public_reference_call_results;
pub use call_results::{
    ReferenceCallContract, ReferenceCallOrigin, ReferenceCallResult, ReferenceCallSource,
    bind_reference_call_results,
};
pub(crate) use descriptor_regions::reference_result_contents_indexed;
pub use descriptor_regions::{reference_result_contents, validate_descriptor_result_regions};
pub(crate) use result_regions::{
    ReferenceInventory, ReferenceLeaf, reference_inventory_indexed, reference_leaves,
};

pub struct ReferenceOriginBinding<'origin> {
    pub source: terminal_psi::StructuralArgument, // Concrete storage prefix before the first element selection (with any non-reference trailing `Referent` stripped).
    pub suffix: &'origin [ReferenceOriginProjection], // Remaining projections starting at the first element selection; empty when the whole origin path is exact.
    pub endpoint: StructuralTypeId, // Resolved structural type at the tip of the full origin path.
    pub extent: semantic_vocabulary::ReferenceOriginExtent, // Whether the binding names the exact projected target or only an enclosing region.
}

impl ReferenceOriginBinding<'_> {
    pub fn transfers_existing<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    ) -> bool {
        if self.extent == semantic_vocabulary::ReferenceOriginExtent::WithinRegion
            && access == terminal_psi::StructuralAccess::Owned
        {
            return true;
        }
        self.extent == semantic_vocabulary::ReferenceOriginExtent::Projected
            && self.suffix.is_empty()
            && matches!(
                access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::SharedBorrow
            )
            && self.source.path.split_last().is_some_and(|(last, prefix)| {
                *last == StructuralPathSegment::Referent
                    && crate::runtime_structural_path_tip(types, root, prefix).is_some_and(|row| {
                        matches!(row.shape, StructuralTypeShape::Reference { .. })
                    })
            })
    }
}

pub fn bind_reference_origin<'types, 'origin>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    origin: &'origin terminal_psi::ReferenceOriginSource,
) -> Result<ReferenceOriginBinding<'origin>, &'static str> {
    use ReferenceOriginProjection::{Element, Exact};
    use StructuralPathSegment::{FixedIndex, Referent};
    let endpoint = reference_origin_type(types.clone(), root, &origin.path)
        .ok_or("returned origin has no typed endpoint")?;
    let mut selection = None;
    let mut first_element = None;
    let mut last_crossing = None;
    for (segment_index, projection) in origin.path.iter().enumerate() {
        match projection {
            Element => {
                if selection.is_none() {
                    selection = Some(segment_index);
                }
                if first_element.is_none() {
                    first_element = Some(segment_index);
                }
            }
            Exact(FixedIndex(_)) => {
                if selection.is_none() {
                    selection = Some(segment_index);
                }
            }
            Exact(Referent) => {
                last_crossing = Some(segment_index);
            }
            Exact(
                StructuralPathSegment::AllElements
                | StructuralPathSegment::Case(..)
                | StructuralPathSegment::Field(..)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::RepresentationView { .. },
            ) => {}
        }
    }
    // Split at the first index/element selection, except we must keep every
    // `Referent` crossing inside the concrete prefix unless an `Element`
    // wildcard appeared earlier (since we cannot cross a stored reference
    // through an unresolved element identity).
    let split = selection.map_or(origin.path.len(), |selection| {
        last_crossing.map_or(selection, |crossing| selection.max(crossing + 1))
    });
    let split = first_element.map_or(split, |element| split.min(element));
    let prefix = origin.path[..split]
        .iter()
        .map(|projection| match projection {
            Exact(segment) => Ok(segment.clone()),
            Element => Err("returned origin needs a captured stored-descriptor identity"),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let source = terminal_psi::StructuralArgument {
        place: origin.place,
        path: crate::reference_source_storage_path(types, root, &prefix).into(),
        access: origin.access,
    };
    Ok(ReferenceOriginBinding {
        source,
        suffix: &origin.path[split..],
        endpoint,
        extent: origin.extent,
    })
}

fn reference_origin_refines<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    actual: &terminal_psi::ReferenceOriginSource,
    allowed: &terminal_psi::ReferenceOriginSource,
) -> bool {
    use ReferenceOriginProjection::{Element, Exact};
    use semantic_vocabulary::ReferenceOriginExtent::{Projected, WithinRegion};
    if actual.place != allowed.place
        || actual.access != allowed.access
        || actual.path.len() < allowed.path.len()
        || (allowed.extent == Projected
            && (actual.extent != Projected || actual.path.len() != allowed.path.len()))
        || !allowed
            .path
            .iter()
            .zip(&actual.path)
            .all(|(expected, observed)| {
                expected == observed
                    || matches!(
                        (expected, observed),
                        (Element, Exact(StructuralPathSegment::FixedIndex(_)))
                    )
            })
        || captured_reference_origin_type(types.clone(), root, &actual.path).is_none()
        || reference_origin_type(types.clone(), root, &allowed.path).is_none()
    {
        return false;
    }
    match allowed.extent {
        Projected => true,
        WithinRegion => {
            for (position, projection) in actual.path.iter().enumerate().skip(allowed.path.len()) {
                if !matches!(
                    projection,
                    Exact(StructuralPathSegment::Referent | StructuralPathSegment::FixedIndex(_))
                        | Element
                ) {
                    continue;
                }
                let Some(endpoint) =
                    captured_reference_origin_type(types.clone(), root, &actual.path[..position])
                else {
                    return false;
                };
                let Some(declaration) = types.find_declaration(endpoint) else {
                    return false;
                };
                match projection {
                    Exact(StructuralPathSegment::Referent) => {
                        if position + 1 != actual.path.len()
                            || matches!(declaration.shape, StructuralTypeShape::Reference { .. })
                        {
                            return false;
                        }
                    }
                    _ if descriptor_region(&declaration.shape)
                        && position != allowed.path.len() =>
                    {
                        return false;
                    }
                    Exact(_) | Element => {}
                }
            }
            !(actual.extent == WithinRegion
                && actual.path.len() > allowed.path.len()
                && captured_reference_origin_type(types.clone(), root, &actual.path)
                    .and_then(|endpoint| crate::structural_declaration(types.clone(), endpoint))
                    .is_some_and(|row| descriptor_region(&row.shape)))
        }
    }
}

pub(crate) fn reference_origin_is_covered<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    actual: &terminal_psi::ReferenceOriginSource,
    allowed: &[terminal_psi::ReferenceOriginSource],
) -> bool {
    if allowed
        .iter()
        .any(|source| reference_origin_refines(types.clone(), root, actual, source))
    {
        return true;
    }
    for (position, projection) in actual.path.iter().enumerate() {
        if *projection != ReferenceOriginProjection::Element {
            continue;
        }
        let Some(collection) =
            captured_reference_origin_type(types.clone(), root, &actual.path[..position])
                .and_then(|identity| crate::structural_declaration(types.clone(), identity))
        else {
            return false;
        };
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = collection.shape
        else {
            continue;
        };
        if length == 0 {
            return false;
        }
        // For arrays up to 64 elements, track covered indices in a single u64
        // bitmask to avoid allocating and sorting an index Vec before recursing.
        if length <= 64 {
            let mut covered_mask = 0u64;
            for source in allowed {
                if source.place != actual.place || source.access != actual.access {
                    continue;
                }
                if let Some(ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                    index,
                ))) = source.path.get(position)
                    && *index < length
                {
                    covered_mask |= 1u64 << *index;
                }
            }
            let expected_mask = if length == 64 {
                u64::MAX
            } else {
                (1u64 << length) - 1
            };
            if covered_mask != expected_mask {
                continue;
            }
            let mut selected = actual.clone();
            return (0..length).all(|index| {
                selected.path[position] =
                    ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(index));
                reference_origin_is_covered(types.clone(), root, &selected, allowed)
            });
        }
        let mut indices = allowed
            .iter()
            .filter(|source| source.place == actual.place && source.access == actual.access)
            .filter_map(|source| match source.path.get(position) {
                Some(ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                    index,
                ))) if *index < length => Some(*index),
                _ => None,
            })
            .collect::<Vec<_>>();
        if !indices.is_sorted_by(|left, right| left < right) {
            indices.sort_unstable();
            indices.dedup();
        }
        if u64::try_from(indices.len()).ok() != Some(length) {
            continue;
        }
        let mut selected = actual.clone();
        return indices.into_iter().all(|index| {
            selected.path[position] =
                ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(index));
            reference_origin_is_covered(types.clone(), root, &selected, allowed)
        });
    }
    false
}

fn descriptor_region(shape: &StructuralTypeShape) -> bool {
    matches!(
        shape,
        StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
    )
}

pub(crate) fn captured_reference_origin_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[ReferenceOriginProjection],
) -> Option<StructuralTypeId> {
    if !path.iter().any(|projection| {
        matches!(
            projection,
            ReferenceOriginProjection::Exact(StructuralPathSegment::RuntimeIndex { .. })
        )
    }) {
        return resolve_reference_origin_type(types, root, path).ok();
    }
    let geometry = path
        .iter()
        .map(|projection| match projection {
            ReferenceOriginProjection::Exact(StructuralPathSegment::RuntimeIndex { .. }) => {
                ReferenceOriginProjection::Element
            }
            _ => projection.clone(),
        })
        .collect::<Vec<_>>();
    resolve_reference_origin_type(types, root, &geometry).ok()
}

pub fn reference_origin_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[ReferenceOriginProjection],
) -> Option<StructuralTypeId> {
    if path.iter().any(|projection| {
        matches!(
            projection,
            ReferenceOriginProjection::Exact(
                StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::FixedRange { .. }
            )
        )
    }) {
        return None;
    }
    resolve_reference_origin_type(types, root, path).ok()
}

fn resolve_reference_origin_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    mut root: StructuralTypeId,
    path: &[ReferenceOriginProjection],
) -> Result<StructuralTypeId, &'static str> {
    const NO_ENDPOINT: &str = "reference result input path has no exact typed endpoint";
    let mut exact = Vec::new();
    for projection in path {
        match projection {
            ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(index)) => {
                root = exact_origin_type(types.clone(), root, &exact).ok_or(NO_ENDPOINT)?;
                exact.clear();
                let collection =
                    crate::structural_declaration(types.clone(), root).ok_or(NO_ENDPOINT)?;
                if matches!(collection.shape, StructuralTypeShape::FixedArray { length: terminal_psi::ArrayExtent::Literal(length), .. } if *index >= length)
                {
                    return Err("reference result storage index is outside its fixed array bounds");
                }
                root =
                    collection_element_type_from(types.clone(), collection).ok_or(NO_ENDPOINT)?;
            }
            ReferenceOriginProjection::Exact(segment) => {
                exact.push(segment.clone());
            }
            ReferenceOriginProjection::Element => {
                root = exact_origin_type(types.clone(), root, &exact).ok_or(NO_ENDPOINT)?;
                exact.clear();
                root = collection_element_type(types.clone(), root).ok_or(NO_ENDPOINT)?;
            }
        }
    }
    exact_origin_type(types, root, &exact).ok_or(NO_ENDPOINT)
}

fn exact_origin_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let path = crate::reference_source_storage_path(types.clone(), root, path);
    crate::runtime_structural_path_tip(types.clone(), root, path)
        .map(|declaration| declaration.id)
        .or_else(|| crate::primitive_projection_declaration(types, root, path))
}

pub fn collection_element_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    collection: StructuralTypeId,
) -> Option<StructuralTypeId> {
    let declaration = crate::structural_declaration(types.clone(), collection)?;
    collection_element_type_from(types, declaration)
}

fn collection_element_type_from<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> Option<StructuralTypeId> {
    match declaration.shape {
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => Some(element),
        StructuralTypeShape::ByteSequence(_) => {
            let byte = semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 8).ok()?;
            types
                .leaf_declaration(&terminal_psi::StructuralFieldType::Scalar(
                    ScalarType::Integer(byte),
                ))
                .map(|element| element.id)
        }
        _ => None,
    }
}
