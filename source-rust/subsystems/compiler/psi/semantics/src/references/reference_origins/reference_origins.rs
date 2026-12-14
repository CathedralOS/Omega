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
    ReferenceInventory, ReferenceLeaf, reference_inventory, reference_inventory_indexed,
    reference_leaves,
};

pub struct ReferenceOriginBinding<'origin> {
    pub source: terminal_psi::StructuralArgument,
    pub suffix: &'origin [ReferenceOriginProjection],
    pub endpoint: StructuralTypeId,
    pub extent: semantic_vocabulary::ReferenceOriginExtent,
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
    for (idx, projection) in origin.path.iter().enumerate() {
        match projection {
            Element => {
                if selection.is_none() {
                    selection = Some(idx);
                }
                if first_element.is_none() {
                    first_element = Some(idx);
                }
            }
            Exact(FixedIndex(_)) => {
                if selection.is_none() {
                    selection = Some(idx);
                }
            }
            Exact(Referent) => {
                last_crossing = Some(idx);
            }
            _ => {}
        }
    }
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
        path: crate::reference_source_storage_path(types, root, &prefix).to_vec(),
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
                    _ => {}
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

pub fn reference_result_refines_regions<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    result: &terminal_psi::StructuralResultDeclaration,
    regions: &[terminal_psi::TerminalDynamicReferenceRegion],
) -> bool {
    let mut allowed = Vec::new();
    for mapping in &result.reference_sources {
        if mapping.sources.is_empty() {
            return false;
        }
        for source in &mapping.sources {
            let result_access = source.access();
            let source = match source {
                terminal_psi::StructuralReferenceOrigin::Parameter(source)
                | terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source) => source,
                terminal_psi::StructuralReferenceOrigin::Invocation {
                    carrier_type,
                    path,
                    extent,
                    access,
                } => {
                    if *extent != semantic_vocabulary::ReferenceOriginExtent::Projected {
                        return false;
                    }
                    let Some(endpoint) = reference_origin_type(types.clone(), *carrier_type, path)
                    else {
                        return false;
                    };
                    let covered = regions.iter().any(|region| {
                        let terminal_psi::TerminalDynamicReferenceOrigin::Invocation {
                            carrier_type: allowed_carrier,
                        } = region.origin
                        else {
                            return false;
                        };
                        region.path == mapping.path
                            && region.access == *access
                            && reference_origin_type(
                                types.clone(),
                                allowed_carrier,
                                &region
                                    .source_path
                                    .iter()
                                    .cloned()
                                    .map(ReferenceOriginProjection::Exact)
                                    .collect::<Vec<_>>(),
                            ) == Some(endpoint)
                    });
                    if !covered {
                        return false;
                    }
                    continue;
                }
            };
            let Some((argument_index, parameter)) = parameters
                .iter()
                .enumerate()
                .find(|(_, parameter)| parameter.place == source.place)
            else {
                return false;
            };
            allowed.clear();
            allowed.extend(
                regions
                    .iter()
                    .filter(|region| {
                        matches!(
                            region.origin,
                            terminal_psi::TerminalDynamicReferenceOrigin::Parameter {
                                argument_index: index
                            } if index as usize == argument_index
                        ) && region.path == mapping.path
                            && region.access == result_access
                    })
                    .map(|region| terminal_psi::ReferenceOriginSource {
                        place: parameter.place,
                        path: region
                            .source_path
                            .iter()
                            .cloned()
                            .map(ReferenceOriginProjection::Exact)
                            .collect(),
                        extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
                        access: source.access,
                    }),
            );
            if !reference_origin_is_covered(
                types.clone(),
                parameter.structural_type,
                source,
                &allowed,
            ) {
                return false;
            }
        }
    }
    true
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
