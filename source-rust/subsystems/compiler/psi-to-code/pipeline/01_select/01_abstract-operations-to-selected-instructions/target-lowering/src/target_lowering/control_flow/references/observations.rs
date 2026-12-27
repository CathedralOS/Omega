// Recovers `ReferenceStorage` for dereferenced or non-local descriptor cells
// by walking live resident origins (`through_resident`) or querying
// precomputed checked storage snapshots (`observe`).

use super::*;
use terminal_semantics::descriptor_lifetimes::{
    descriptor_location, descriptor_path, fixed_runtime_index_alternatives,
};
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

pub(crate) fn through_resident(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
    active: &mut Vec<(PlaceId, Vec<StructuralPathSegment>)>,
) -> Option<ReferenceStorage> {
    let crossing = path
        .iter()
        .position(|segment| *segment == StructuralPathSegment::Referent)?;
    let carrier =
        super::reference_leaf_following(function, live, types, place, &path[..crossing], active)?;
    let expected = leaf_type(types, source_contract(function, live, place)?, path)?;
    let mut candidates = Vec::new();
    for origin in carrier.root.origins() {
        let target_operations::TargetReferenceOriginBase::Storage { root } = origin.base else {
            return None;
        };
        let mut selected = origin.exact_path()?;
        selected.extend_from_slice(&path[crossing + 1..]);
        let resident =
            super::reference_leaf_following(function, live, types, root, &selected, active)?;
        if resident.carrier_type != expected {
            return None;
        }
        candidates.push(resident.into_owned());
    }
    combine_alternatives(function, candidates).ok()
}

pub(crate) fn observe(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<ReferenceStorage> {
    let root = source_contract(function, live, place)?;
    let carrier_type = leaf_type(types, root, path)?;
    let StructuralTypeShape::Reference { referent, .. } = types.get(carrier_type)?.shape else {
        return None;
    };
    let locations =
        if let Some(location) = descriptor_location(types.catalog(), place, root, path, None) {
            vec![location]
        } else {
            fixed_runtime_index_alternatives(types.catalog(), place, root, path)?
        };
    let mut candidates = Vec::with_capacity(locations.len());
    for location in locations {
        let selected_path = descriptor_path(types.catalog(), root, &location.path)?;
        if let Some(leaf) = live.references.get(&(place, selected_path)) {
            if leaf.carrier_type != carrier_type || leaf.referent != referent {
                return None;
            }
            candidates.push(leaf.clone());
            continue;
        }
        let mut origins = Vec::new();
        let snapshot = live
            .stored_reference_effects
            .observations
            .get(&function.machine)?
            .get(&live.reference_position)?;
        let current = sources_at_storage(snapshot, &location)?;
        for source in current {
            let origin = if let Some(slot) = source.captured_entry_slot() {
                let contract = function.structural_parameter(slot.root)?.structural_type;
                let slot_path = descriptor_path(types.catalog(), contract, &slot.path)?;
                if leaf_type(types, contract, &slot_path) != Some(carrier_type) {
                    return None;
                }
                target_operations::TargetReferenceOrigin {
                    base: target_operations::TargetReferenceOriginBase::IncomingContents {
                        root: slot.root,
                        slot: slot_path.into(),
                    },
                    path: Vec::new().into(),
                    extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                }
            } else {
                match source {
                    DescriptorSourceOrigin::Provider(provider) => {
                        let origin = live.stored_reference_effects.provider_origin(provider)?;
                        let target_operations::TargetReferenceOriginBase::Provider {
                            referent: promised,
                            access,
                            ..
                        } = &origin.base
                        else {
                            return None;
                        };
                        let StructuralTypeShape::Reference {
                            access: required, ..
                        } = types.get(carrier_type)?.shape
                        else {
                            return None;
                        };
                        if leaf_type(types, *promised, &provider.projection.path) != Some(referent)
                            || !access_covers(*access, required)
                        {
                            return None;
                        }
                        origin
                    }
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) if projection.exact
                        && !projection.indirect
                        && projection.window.is_none()
                        && projection.captured_at.is_none() =>
                    {
                        target_operations::TargetReferenceOrigin {
                            base: target_operations::TargetReferenceOriginBase::Storage {
                                root: *source,
                            },
                            path: projection
                                .path
                                .iter()
                                .cloned()
                                .map(terminal_psi::ReferenceOriginProjection::Exact)
                                .collect(),
                            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                        }
                    }
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                        machine,
                        operation,
                        carrier,
                        projection,
                        ..
                    }) => {
                        let path = projection.captured_address_path().ok()?;
                        let (StructuralPathSegment::Referent, cell) = path.split_last()? else {
                            return None;
                        };
                        let StructuralTypeShape::Reference {
                            referent: base,
                            access,
                        } = types.get(*carrier)?.shape
                        else {
                            return None;
                        };
                        if projection.is_native_enclosing_storage()
                            || !matches!(
                                types.get(carrier_type)?.shape,
                                StructuralTypeShape::Reference {
                                    access: StructuralAccess::SharedBorrow,
                                    ..
                                }
                            )
                            || leaf_type(types, base, cell) != Some(carrier_type)
                            || !terminal_semantics::reference_source_projection_accessible(
                                types.declarations(),
                                base,
                                types.get(base)?.multiplicity,
                                access,
                                &path,
                                StructuralAccess::SharedBorrow,
                            )
                        {
                            return None;
                        }
                        target_operations::TargetReferenceOrigin {
                            base: target_operations::TargetReferenceOriginBase::NativeAddress {
                                machine: *machine,
                                operation: *operation,
                            },
                            path: path
                                .into_iter()
                                .map(terminal_psi::ReferenceOriginProjection::Exact)
                                .collect(),
                            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                        }
                    }
                    DescriptorSourceOrigin::OwnerBacking(_)
                    | DescriptorSourceOrigin::Backing(_)
                    | DescriptorSourceOrigin::IncomingSlot(_)
                    | DescriptorSourceOrigin::IncomingContents { .. } => return None,
                }
            };
            origins.push(origin);
        }
        if origins.is_empty() {
            return None;
        }
        if origins.len() > 1 {
            if !origins.is_sorted() {
                origins.sort_unstable();
            }
            origins.dedup();
        }
        candidates.push(ReferenceStorage {
            root: ReferenceRoot::Alternatives(origins.into()),
            carrier_type,
            referent,
            placed: None,
        });
    }
    combine_alternatives(function, candidates).ok()
}

fn sources_at_storage<'snapshot>(
    snapshot: &'snapshot terminal_semantics::descriptor_results::FlatIdMap<
        terminal_semantics::descriptor_lifetimes::DescriptorLocation,
        terminal_semantics::descriptor_results::DescriptorSourceObservation,
    >,
    location: &terminal_semantics::descriptor_lifetimes::DescriptorLocation,
) -> Option<Vec<&'snapshot DescriptorSourceOrigin>> {
    if let Some(observed) = snapshot.get(location) {
        return Some(
            observed
                .origins
                .as_ref()
                .filter(|origins| !origins.is_empty())?
                .iter()
                .collect(),
        );
    }
    let mut sources = Vec::new();
    for observed in snapshot
        .values()
        .filter(|observed| observed.storage.as_ref() == Some(location))
    {
        sources.extend(
            observed
                .origins
                .as_ref()
                .filter(|origins| !origins.is_empty())?
                .iter(),
        );
    }
    (!sources.is_empty()).then_some(sources)
}
