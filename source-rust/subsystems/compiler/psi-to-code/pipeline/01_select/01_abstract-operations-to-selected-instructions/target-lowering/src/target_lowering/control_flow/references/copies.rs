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
                let cursor = (storage.place, storage.path.into_vec());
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
        let mut record_candidate = |relative: &[StructuralPathSegment],
                                    mut original: ReferenceStorage|
         -> Result<(), LoweringError> {
            if let Some(package) = package
                && (!relative.is_empty() || !package.open(&mut original))
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let carrier_type = leaf_type(types, result.structural_type, relative)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let expected_referent = leaf_referent(types, result.structural_type, relative)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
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
            Ok(())
        };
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
            record_candidate(relative, original.clone())?;
        }
        let mut fallback_carrier = carrier;
        let mut fallback_root = root;
        let mut fallback_prefix = prefix.clone();
        if !matched_resident
            && indexes_element_view
            && let Some((backing_place, combined)) =
                resolve_local_element_view_backing(function, carrier, &prefix)
        {
            for ((_, stored_path), original) in
                live.references.entries_for_first_key(&backing_place)
            {
                let Some(relative) = element_view_relative_path(&combined, stored_path) else {
                    continue;
                };
                if relative.contains(&StructuralPathSegment::Referent) {
                    continue;
                }
                matched_resident = true;
                record_candidate(relative, original.clone())?;
            }
            if !matched_resident
                && let Some(backing_root) = source_contract(function, live, backing_place)
            {
                fallback_carrier = backing_place;
                fallback_root = backing_root;
                fallback_prefix = combined;
            }
        }
        if !matched_resident
            && indexes_element_view
            && function.arrival_parameter(fallback_carrier).is_some()
        {
            let invalid = || LoweringError::unsupported_control_flow(function.machine);
            let normalized_prefix =
                normalize_element_view_slot(types, fallback_root, &fallback_prefix);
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
                    root: ReferenceRoot::incoming_contents(fallback_carrier, slot),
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

fn resolve_local_element_view_backing(
    function: &optimization_unit::PsiOptimizationFunction,
    start: PlaceId,
    prefix: &[StructuralPathSegment],
) -> Option<(PlaceId, Vec<StructuralPathSegment>)> {
    resolve_local_element_view_backing_from(|| function.operations(), start, prefix)
}

fn resolve_local_element_view_backing_from<'a, I>(
    operations: impl Fn() -> I,
    start: PlaceId,
    prefix: &[StructuralPathSegment],
) -> Option<(PlaceId, Vec<StructuralPathSegment>)>
where
    I: IntoIterator<Item = &'a AbstractOperation>,
{
    let mut current = start;
    let mut hops: Vec<(&'a [StructuralPathSegment], bool)> = Vec::new();
    for _ in 0..16 {
        let mut next: Option<(PlaceId, &'a [StructuralPathSegment], bool)> = None;
        for operation in operations() {
            let candidate = if let AbstractOperation::EstablishElementView {
                destination,
                source,
                region,
                ..
            } = operation
                && *destination == current
                && *region == terminal_psi::ElementViewRegion::WholeCollection
            {
                let (trimmed, step_shifted) = match source.path.split_last() {
                    Some((StructuralPathSegment::AllElements, head)) => (head, false),
                    Some((StructuralPathSegment::FixedRange { .. }, head)) => (head, true),
                    Some((
                        StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RuntimeIndex { .. }
                        | StructuralPathSegment::Referent
                        | StructuralPathSegment::RepresentationView { .. },
                        _,
                    ))
                    | None => (source.path.as_slice(), false),
                };
                Some((source.place, trimmed, step_shifted))
            } else if let AbstractOperation::ElementViewSubslice { result, source, .. } = operation
                && result.place == current
            {
                Some((source.place, source.path.as_slice(), true))
            } else {
                None
            };
            if let Some(candidate) = candidate {
                if next.is_some() {
                    return None;
                }
                next = Some(candidate);
            }
        }
        let Some((place, segs, step_shifted)) = next else {
            break;
        };
        if place == current {
            return None;
        }
        hops.push((segs, step_shifted));
        current = place;
    }
    if hops.is_empty() {
        return None;
    }
    let mut combined = Vec::new();
    let mut pending_shift = false;
    for (segs, step_shifted) in hops.into_iter().rev() {
        append_with_optional_shift(&mut combined, segs, &mut pending_shift);
        pending_shift |= step_shifted;
    }
    append_with_optional_shift(&mut combined, prefix, &mut pending_shift);
    Some((current, combined))
}

fn append_with_optional_shift(
    out: &mut Vec<StructuralPathSegment>,
    segments: &[StructuralPathSegment],
    pending_shift: &mut bool,
) {
    for segment in segments {
        if *pending_shift && matches!(segment, StructuralPathSegment::FixedIndex(_)) {
            out.push(StructuralPathSegment::AllElements);
            *pending_shift = false;
        } else {
            out.push(segment.clone());
        }
    }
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
                        StructuralPathSegment::RuntimeIndex { .. }
                            | StructuralPathSegment::AllElements,
                        StructuralPathSegment::FixedIndex(_)
                    ) | (
                        StructuralPathSegment::FixedIndex(_)
                            | StructuralPathSegment::RuntimeIndex { .. },
                        StructuralPathSegment::AllElements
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ObligationId, OperationId, ValueId};
    use terminal_psi::{
        ElementViewRegion, StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralOperationResult, TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };

    fn place(raw: u64) -> PlaceId {
        PlaceId::new(raw).unwrap()
    }

    fn field() -> TerminalIdentityIndex {
        TerminalIdentityTableBuilder::default().intern("view")
    }

    fn result(destination: PlaceId) -> StructuralOperationResult {
        StructuralOperationResult {
            place: destination,
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    fn establish_view(
        destination: PlaceId,
        source_place: PlaceId,
        path: Vec<StructuralPathSegment>,
    ) -> AbstractOperation {
        AbstractOperation::EstablishElementView {
            psi_operation: OperationId::new(1).unwrap(),
            result: result(destination),
            destination,
            source: StructuralArgument {
                place: source_place,
                path: path.into(),
                access: StructuralAccess::SharedBorrow,
            },
            element: StructuralTypeId::new(2).unwrap(),
            region: ElementViewRegion::WholeCollection,
        }
    }

    fn subslice_view(
        destination: PlaceId,
        source_place: PlaceId,
        path: Vec<StructuralPathSegment>,
    ) -> AbstractOperation {
        AbstractOperation::ElementViewSubslice {
            psi_operation: OperationId::new(2).unwrap(),
            result: result(destination),
            source: StructuralArgument {
                place: source_place,
                path: path.into(),
                access: StructuralAccess::SharedBorrow,
            },
            start: ValueId::new(1).unwrap(),
            end: ValueId::new(2).unwrap(),
            length: ValueId::new(3).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        }
    }

    #[test]
    fn resolves_unshifted_and_shifted_local_element_view_backings() {
        let backing = place(1);
        let full_view = place(2);
        let sub_view = place(3);
        let ops = [
            establish_view(full_view, backing, vec![StructuralPathSegment::AllElements]),
            subslice_view(sub_view, full_view, Vec::new()),
        ];
        let view_field = field();
        let leaf_prefix = vec![
            StructuralPathSegment::FixedIndex(0),
            StructuralPathSegment::Field(view_field),
        ];

        assert_eq!(
            resolve_local_element_view_backing_from(|| ops.iter(), full_view, &leaf_prefix),
            Some((
                backing,
                vec![
                    StructuralPathSegment::FixedIndex(0),
                    StructuralPathSegment::Field(view_field),
                ],
            ))
        );

        let (resolved_place, shifted_prefix) =
            resolve_local_element_view_backing_from(|| ops.iter(), sub_view, &leaf_prefix)
                .expect("subslice view should trace back to backing");
        assert_eq!(resolved_place, backing);
        assert_eq!(
            shifted_prefix,
            vec![
                StructuralPathSegment::AllElements,
                StructuralPathSegment::Field(view_field),
            ]
        );
        assert_eq!(
            element_view_relative_path(
                &shifted_prefix,
                &[
                    StructuralPathSegment::FixedIndex(1),
                    StructuralPathSegment::Field(view_field),
                ]
            ),
            Some(&[][..])
        );
    }

    #[test]
    fn ambiguous_local_element_view_definition_fails_closed() {
        let ops = [
            establish_view(place(2), place(1), vec![StructuralPathSegment::AllElements]),
            establish_view(place(2), place(3), vec![StructuralPathSegment::AllElements]),
        ];
        assert_eq!(
            resolve_local_element_view_backing_from(
                || ops.iter(),
                place(2),
                &[StructuralPathSegment::FixedIndex(0)],
            ),
            None
        );
    }
}
