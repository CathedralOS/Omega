// Handles reference-descriptor release, owned-root discard, window
// descriptor/storage lookup, subtree relocation, and function-entry parameter
// seeding.

use super::*;

pub(crate) fn release(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::ReleaseReference {
        psi_operation,
        source,
        path,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let release_view = source_contract(function, live, *source)
        .and_then(|root| leaf_type(types, root, path))
        .and_then(|leaf| types.get(leaf))
        .is_some_and(|leaf| leaf.shape.is_view_descriptor());
    if release_view {
        // Releasing a projected descriptor leaves its enclosing home and
        // sibling fields in place. Whole views lose their own native home.
        if path.is_empty() {
            live.views.remove(source);
            live.block_views.remove(*source);
            live.structural_homes.remove(source);
        }
    } else {
        live.references
            .remove(&(*source, path.clone()))
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    }
    operations.push(TargetUnitOperation::ReleaseReference {
        psi_operation: *psi_operation,
        source: *source,
        path: std::sync::Arc::from(path.as_slice()),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn discard_owned(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions<'_>,
    source: PlaceId,
) -> Result<bool, LoweringError> {
    if live.retired_reference_roots.contains(&source) {
        return Ok(true);
    }
    let discarded = discard_subtree(function, types, live, source, &[])?;
    if discarded {
        live.retired_reference_roots.insert(source);
    }
    Ok(discarded)
}

pub(crate) fn discard_subtree(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions<'_>,
    source: PlaceId,
    prefix: &[StructuralPathSegment],
) -> Result<bool, LoweringError> {
    let Some(contract) = source_contract(function, live, source) else {
        return Ok(false);
    };
    let selected = leaf_type(types, contract, prefix)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if !contains_reference(types, selected) {
        return Ok(false);
    }
    live.references.retain_for_first_key(&source, |path, _| {
        !path
            .strip_prefix(prefix)
            .is_some_and(|relative| !relative.contains(&StructuralPathSegment::Referent))
    });
    Ok(true)
}

pub(crate) fn window_descriptors(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<Vec<ReferenceStorage>, LoweringError> {
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
        .ok_or_else(invalid)?;
    let regions = copies::storage_regions(function, types, live, place, &path[..crossing])?;
    let budget = live
        .references
        .len()
        .max(1)
        .checked_mul(path.len().max(1))
        .ok_or_else(invalid)?;
    let mut descriptors = Vec::new();
    for (carrier, prefix) in regions {
        let root = source_contract(function, live, carrier).ok_or_else(invalid)?;
        let candidates = stored_descriptor_paths(types.declarations(), root, &prefix, budget)
            .ok_or_else(invalid)?;
        for candidate in candidates.iter() {
            let leaf = live
                .references
                .get(&(carrier, candidate.to_vec()))
                .cloned()
                .or_else(|| observations::observe(function, live, types, carrier, candidate))
                .ok_or_else(invalid)?;
            if leaf_type(types, root, candidate) != Some(leaf.carrier_type) {
                return Err(invalid());
            }
            descriptors.push(leaf);
        }
    }
    if descriptors.is_empty() {
        return Err(invalid());
    }
    Ok(descriptors)
}

/// An asserted native address has no local home to hold its pointee's
/// descriptor metadata. The checked storage observations describe its contents.
pub(crate) fn is_native_window(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    path.contains(&StructuralPathSegment::Referent)
        && window_descriptors(function, types, live, place, path).is_ok_and(|descriptors| {
            descriptors.iter().all(|leaf| {
                let origins = leaf.root.origins();
                !origins.is_empty()
                    && origins.iter().all(|origin| {
                        matches!(
                            origin.base,
                            target_operations::TargetReferenceOriginBase::NativeAddress { .. }
                        )
                    })
            })
        })
}

pub(crate) fn window_storage(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<(PlaceId, Vec<StructuralPathSegment>), LoweringError> {
    let mut regions = copies::storage_regions(function, types, live, place, path)?;
    if regions.len() != 1 {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    regions
        .pop()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))
}

pub(crate) fn subtree_leaves(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    destination: &[StructuralPathSegment],
    nested: StructuralTypeId,
    argument: &StructuralArgument,
    transfers_storage: bool,
    relocations: &mut Vec<(ReferenceStorage, Vec<StructuralPathSegment>)>,
    moved: &mut Vec<(PlaceId, Vec<StructuralPathSegment>)>,
) -> Result<(), LoweringError> {
    if !contains_reference(types, nested) {
        return Ok(());
    }
    let contract = source_contract(function, live, argument.place)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if leaf_type(types, contract, &argument.path) != Some(nested) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    for ((carrier, source_path), descriptor) in
        live.references.entries_for_first_key(&argument.place)
    {
        let Some(path) = source_path.strip_prefix(argument.path.as_slice()) else {
            continue;
        };
        if path.contains(&StructuralPathSegment::Referent) {
            continue;
        }
        if transfers_storage {
            moved.push((*carrier, source_path.clone()));
        }
        let mut destination = destination.to_vec();
        destination.extend(path.iter().cloned());
        relocations.push((descriptor.clone(), destination));
    }
    Ok(())
}

pub(crate) fn relocate_leaves(
    live: &mut LiveDefinitions<'_>,
    result_place: Option<PlaceId>,
    relocations: Vec<(ReferenceStorage, Vec<StructuralPathSegment>)>,
    moved: Vec<(PlaceId, Vec<StructuralPathSegment>)>,
) {
    for source in moved {
        live.references.remove(&source);
    }
    let Some(result_place) = result_place else {
        return;
    };
    for (descriptor, destination) in relocations {
        live.references
            .insert((result_place, destination), descriptor);
    }
}

pub(crate) fn entry(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
) -> Result<ReferenceStorageMap, LoweringError> {
    let mut references = ReferenceStorageMap::new();
    for parameter in function.structural_parameters.iter() {
        if !contains_reference(types, parameter.structural_type) {
            continue;
        }
        let paths = leaf_paths(
            types,
            parameter.structural_type,
            4096usize.saturating_sub(references.len()),
        )
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        for path in paths.iter() {
            let owned_path = path.to_vec();
            references.insert(
                (parameter.place, owned_path.clone()),
                ReferenceStorage {
                    root: ReferenceRoot::incoming_contents(parameter.place, owned_path),
                    carrier_type: leaf_type(types, parameter.structural_type, path)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
                    referent: leaf_referent(types, parameter.structural_type, path)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
                    placed: None,
                },
            );
        }
    }
    Ok(references)
}
