// Resolves local storage regions across dereferences and copies
// reference-descriptor leaves into a destination place, falling back to checked
// observations when the pointee lives outside local homes.

use super::*;

type StorageRegion = (PlaceId, Vec<StructuralPathSegment>);

pub(crate) fn storage_regions(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<Vec<StorageRegion>, LoweringError> {
    local_storage_regions(function, types, live, source, path)?
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))
}

fn local_storage_regions(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<Option<Vec<StorageRegion>>, LoweringError> {
    let mut cursors = if let Some(sources) = live.borrowed_reference_sources.get(&source) {
        let sources = sources
            .as_ref()
            .filter(|sources| !sources.is_empty())
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        let mut cursors = Vec::with_capacity(sources.len());
        for candidate in sources {
            for storage in borrowed_arrivals::storage_sources(function, live, types, candidate)? {
                let cursor = (storage.place, storage.path);
                if !cursors.contains(&cursor) {
                    cursors.push(cursor);
                }
            }
        }
        cursors
    } else {
        vec![(source, Vec::new())]
    };
    let mut segment_start = 0;
    let budget = live
        .references
        .len()
        .max(1)
        .checked_mul(path.len().max(1))
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    for (position, segment) in path.iter().enumerate() {
        if *segment != StructuralPathSegment::Referent {
            continue;
        }
        let mut next = Vec::new();
        let mut external = false;
        for (carrier, mut prefix) in cursors {
            prefix.extend_from_slice(&path[segment_start..position]);
            let root = source_contract(function, live, carrier)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let selected = terminal_semantics::stored_descriptor_paths(
                types.declarations(),
                root,
                &prefix,
                budget,
            )
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            for selected in selected.iter() {
                let leaf = live
                    .references
                    .get(&(carrier, selected.to_vec()))
                    .cloned()
                    .or_else(|| observations::observe(function, live, types, carrier, selected))
                    .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                if leaf_type(types, root, selected) != Some(leaf.carrier_type) {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                for origin in leaf.root.origins() {
                    if matches!(
                        origin.base,
                        target_operations::TargetReferenceOriginBase::IncomingContents { .. }
                            | target_operations::TargetReferenceOriginBase::NativeAddress { .. }
                    ) {
                        external = true;
                        continue;
                    }
                    let cursor = storage_cursor(function, types, live, origin, leaf.referent)?;
                    if !next.contains(&cursor) {
                        if next.len() >= budget {
                            return Err(LoweringError::unsupported_control_flow(function.machine));
                        }
                        next.push(cursor);
                    }
                }
            }
        }
        if external {
            // A local alternative may carry a storage interpretation of its own.
            // Its metadata must agree with every other arrival before copying.
            return if next.is_empty() {
                Ok(None)
            } else {
                Err(LoweringError::unsupported_control_flow(function.machine))
            };
        }
        cursors = next;
        segment_start = position + 1;
    }
    for (_, prefix) in &mut cursors {
        prefix.extend_from_slice(&path[segment_start..]);
    }
    Ok(Some(cursors))
}

pub(crate) fn storage_cursor(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    origin: target_operations::TargetReferenceOrigin,
    expected: StructuralTypeId,
) -> Result<(PlaceId, Vec<StructuralPathSegment>), LoweringError> {
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    let mut path = origin.exact_path().ok_or_else(invalid)?;
    let place = origin.base.root_place().ok_or_else(invalid)?;
    let root = source_contract(function, live, place).ok_or_else(invalid)?;
    let selected = leaf_type(types, root, &path).ok_or_else(invalid)?;
    if selected != expected {
        let parameter = function
            .structural_parameter(place)
            .or_else(|| function.block_structural_parameter(place))
            .ok_or_else(invalid)?;
        if parameter.structural_type != root
            || path.iter().any(|segment| {
                !matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            })
            || !matches!(types.get(selected).map(|declaration| &declaration.shape),
            Some(StructuralTypeShape::Reference { referent, .. }) if *referent == expected)
        {
            return Err(invalid());
        }
        path.push(StructuralPathSegment::Referent);
    }
    Ok((place, path))
}

pub(crate) fn copied_leaves(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    result: &StructuralOperationResult,
    source: PlaceId,
    path: &abstract_operations::StructuralCopyPath,
    package: Option<OpenedReferenceField>,
) -> Result<ReferenceStorageMap, LoweringError> {
    let mut copied = ReferenceStorageMap::new();
    if !contains_reference(types, result.structural_type) {
        return Ok(copied);
    }
    let source_type = source_contract(function, live, source)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let path: std::borrow::Cow<'_, [StructuralPathSegment]> = match path {
        abstract_operations::StructuralCopyPath::Ordinary(path) => std::borrow::Cow::Borrowed(path),
        abstract_operations::StructuralCopyPath::Case(path) => std::borrow::Cow::Owned(
            terminal_semantics::canonical_structural_storage_path(
                types.declarations(),
                source_type,
                path,
            )
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?,
        ),
    };
    let storage_type = package.map_or(result.structural_type, |field| field.storage_type);
    if leaf_type(types, source_type, &path) != Some(storage_type)
        || live
            .references
            .keys()
            .any(|(carrier, _)| *carrier == result.place)
        || live.structural_homes.contains_key(&result.place)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let Some(cursors) = local_storage_regions(function, types, live, source, &path)? else {
        // The pointee is outside the callee's local homes. Recover each copied
        // descriptor from the checked observation of its cell at this operation.
        let invalid = || LoweringError::unsupported_control_flow(function.machine);
        let relative_paths = leaf_paths(types, result.structural_type, 4096).ok_or_else(invalid)?;
        for relative in relative_paths.iter() {
            let mut selected = path.to_vec();
            selected.extend_from_slice(relative);
            let mut resident = observations::observe(function, live, types, source, &selected)
                .ok_or_else(invalid)?;
            if let Some(package) = package
                && (!relative.is_empty() || !package.open(&mut resident))
            {
                return Err(invalid());
            }
            if leaf_type(types, result.structural_type, relative) != Some(resident.carrier_type)
                || leaf_referent(types, result.structural_type, relative) != Some(resident.referent)
            {
                return Err(invalid());
            }
            copied.insert((result.place, relative.to_vec()), resident);
        }
        return Ok(copied);
    };
    let mut candidates: SortedMap<Vec<StructuralPathSegment>, Vec<ReferenceStorage>> =
        SortedMap::new();
    for (carrier, prefix) in cursors {
        let root = source_contract(function, live, carrier)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        if leaf_type(types, root, &prefix) != Some(storage_type) {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let selected = terminal_semantics::StructuralStorageSelection::new(
            types.declarations(),
            root,
            &prefix,
        );
        let indexes_element_view = prefix_indexes_element_view(types, root, &prefix);
        if selected.is_none() && !indexes_element_view {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let mut matched_resident = false;
        for ((_, path), original) in live.references.entries_for_first_key(&carrier) {
            let Some(relative) = (if let Some(selected) = &selected {
                selected.relative_path(path)
            } else {
                element_view_relative_path(&prefix, path)
            }) else {
                continue;
            };
            if relative.contains(&StructuralPathSegment::Referent) {
                continue;
            }
            matched_resident = true;
            let mut original = original.clone();
            if let Some(package) = package
                && (!relative.is_empty() || !package.open(&mut original))
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let carrier_type = leaf_type(types, result.structural_type, relative)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let expected_referent = leaf_referent(types, result.structural_type, relative)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let packed_witness = types
                .catalog()
                .storage_inputs()
                .is_package_witness(expected_referent)
                && matches!(
                    (
                        types.get(carrier_type).map(|ty| &ty.shape),
                        types.get(original.carrier_type).map(|ty| &ty.shape),
                    ),
                    (
                        Some(StructuralTypeShape::Reference {
                            access: expected_access,
                            ..
                        }),
                        Some(StructuralTypeShape::Reference {
                            access: actual_access,
                            ..
                        }),
                    ) if expected_access == actual_access
                );
            if !packed_witness
                && (carrier_type != original.carrier_type || expected_referent != original.referent)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            candidates
                .get_or_insert_with(relative.to_vec(), Vec::new)
                .push(original);
        }
        if !matched_resident
            && indexes_element_view
            && function.arrival_parameter(carrier).is_some()
        {
            let invalid = || LoweringError::unsupported_control_flow(function.machine);
            let normalized_prefix = normalize_element_view_slot(types, root, &prefix);
            let relative_paths =
                leaf_paths(types, result.structural_type, 4096).ok_or_else(invalid)?;
            for relative in relative_paths.iter() {
                let mut slot = normalized_prefix.clone();
                slot.extend_from_slice(relative);
                let storage_carrier =
                    leaf_type(types, storage_type, relative).ok_or_else(invalid)?;
                let storage_referent =
                    leaf_referent(types, storage_type, relative).ok_or_else(invalid)?;
                let mut original = ReferenceStorage {
                    root: ReferenceRoot::incoming_contents(carrier, slot),
                    carrier_type: storage_carrier,
                    referent: storage_referent,
                    placed: None,
                };
                if let Some(package) = package
                    && (!relative.is_empty() || !package.open(&mut original))
                {
                    return Err(invalid());
                }
                let carrier_type =
                    leaf_type(types, result.structural_type, relative).ok_or_else(invalid)?;
                if carrier_type != original.carrier_type
                    || leaf_referent(types, result.structural_type, relative)
                        != Some(original.referent)
                {
                    return Err(invalid());
                }
                candidates
                    .get_or_insert_with(relative.to_vec(), Vec::new)
                    .push(original);
            }
        }
    }
    for (relative, alternatives) in candidates {
        copied.insert(
            (result.place, relative),
            combine_alternatives(function, alternatives)?,
        );
    }
    Ok(copied)
}

fn prefix_indexes_element_view(
    types: &StructuralTypeLookup<'_>,
    root: StructuralTypeId,
    prefix: &[StructuralPathSegment],
) -> bool {
    let mut saw_element_view = false;
    for (position, segment) in prefix.iter().enumerate() {
        if matches!(
            segment,
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
        ) {
            let Some(current) =
                leaf_type(types, root, &prefix[..position]).and_then(|id| types.get(id))
            else {
                return false;
            };
            match current.shape {
                StructuralTypeShape::ElementView { .. } => saw_element_view = true,
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(_),
                    ..
                } => {}
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => return false,
            }
        }
    }
    saw_element_view
}

fn element_view_relative_path<'stored>(
    prefix: &[StructuralPathSegment],
    stored: &'stored [StructuralPathSegment],
) -> Option<&'stored [StructuralPathSegment]> {
    let head = stored.get(..prefix.len())?;
    head.iter()
        .zip(prefix)
        .all(|(resident, selected)| {
            resident == selected
                || matches!(
                    (selected, resident),
                    (
                        StructuralPathSegment::RuntimeIndex { .. },
                        StructuralPathSegment::FixedIndex(_)
                    )
                )
        })
        .then(|| &stored[prefix.len()..])
}

fn normalize_element_view_slot(
    types: &StructuralTypeLookup<'_>,
    root: StructuralTypeId,
    prefix: &[StructuralPathSegment],
) -> Vec<StructuralPathSegment> {
    prefix
        .iter()
        .enumerate()
        .map(|(position, segment)| {
            if matches!(
                segment,
                StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
            ) && leaf_type(types, root, &prefix[..position])
                .and_then(|id| types.get(id))
                .is_some_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
                })
            {
                StructuralPathSegment::AllElements
            } else {
                segment.clone()
            }
        })
        .collect()
}
