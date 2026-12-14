use semantic_vocabulary::ReferenceOriginExtent;
use terminal_psi::{
    ReferenceOriginProjection, ReferenceOriginSource, StructuralAccess,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralResultDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalDynamicReferenceRegion,
};

use crate::descriptors::descriptor_lifetimes::{
    DescriptorLocation, DescriptorPathSegment, StructuralTypeIndex,
};
use crate::descriptors::descriptor_results::{
    DescriptorContentsQuery, DescriptorContentsStep, DescriptorResultSlot, DescriptorStoredOrigin,
};
use crate::storage::borrowed_storage::Projection;
use std::borrow::Borrow;

// Raw callers may supply slots out of order. Only those callers need an
// index, and sorting references keeps the paths and origins in place.
fn sorted_slot_references(slots: &[DescriptorResultSlot]) -> Vec<&DescriptorResultSlot> {
    let mut ordered: Vec<_> = slots.iter().collect();
    ordered.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    ordered
}

fn unique_view_slot<'slots>(
    slots: &'slots [impl Borrow<DescriptorResultSlot>],
    path: &[DescriptorPathSegment],
) -> Result<&'slots DescriptorResultSlot, &'static str> {
    let index = slots.partition_point(|slot| slot.borrow().path.as_slice() < path);
    let slot = slots
        .get(index)
        .map(Borrow::borrow)
        .filter(|slot| slot.path == path)
        .ok_or("dynamic row has no complete returned view origins")?;
    if slot.origins.is_empty()
        || slots
            .get(index + 1)
            .is_some_and(|next| next.borrow().path == path)
    {
        return Err("dynamic row has ambiguous or unknown returned view origins");
    }
    Ok(slot)
}

pub fn validate_descriptor_result_regions(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    result: &StructuralResultDeclaration,
    regions: &[TerminalDynamicReferenceRegion],
    slots: &[DescriptorResultSlot],
) -> Result<(), &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    let leaves = super::borrowed_result_leaves(
        &type_index,
        result.structural_type,
        result.multiplicity,
        regions.len(),
    )?;
    let reordered = (!slots.is_sorted_by(|left, right| left.path <= right.path))
        .then(|| sorted_slot_references(slots));
    let mut allowed = Vec::new();
    for leaf in leaves
        .into_iter()
        .filter(|leaf| matches!(leaf.kind, super::BorrowedResultLeafKind::View))
    {
        let location = type_index
            .descriptor_location(result.place, result.structural_type, &leaf.path, None)
            .ok_or("dynamic returned view has no typed descriptor location")?;
        let slot = match &reordered {
            Some(ordered) => unique_view_slot(ordered, &location.path)?,
            None => unique_view_slot(slots, &location.path)?,
        };
        // Literal access is a property of the leaf and its public regions.
        let mut literal_checked = false;
        for origin in &slot.origins {
            if matches!(origin, DescriptorStoredOrigin::Empty) {
                continue;
            }
            if matches!(origin, DescriptorStoredOrigin::Literal { .. }) {
                if literal_checked {
                    continue;
                }
                if leaf.access != StructuralAccess::SharedBorrow {
                    return Err("dynamic literal view exceeds immutable image access");
                }
                let mut advertised = false;
                for region in regions.iter().filter(|region| region.path == leaf.path) {
                    let terminal_psi::TerminalDynamicReferenceOrigin::Parameter { argument_index } =
                        region.origin
                    else {
                        return Err("dynamic literal view has no shared input-region contract");
                    };
                    if region.access != StructuralAccess::SharedBorrow {
                        return Err("dynamic literal view exceeds its public access");
                    }
                    let parameter = usize::try_from(argument_index)
                        .ok()
                        .and_then(|position| parameters.get(position))
                        .ok_or("dynamic literal view names no formal input")?;
                    super::result_regions::validate_input_region(
                        &type_index,
                        parameter.structural_type,
                        parameter.access,
                        &region.source_path,
                        region.access,
                    )?;
                    advertised = true;
                }
                if !advertised {
                    return Err("dynamic literal view has no public input-region contract");
                }
                literal_checked = true;
                continue;
            }
            let (position, path) =
                descriptor_input_origin_path_indexed(&type_index, parameters, origin)?;
            let parameter = parameters
                .get(position)
                .ok_or("dynamic returned view names no formal input")?;
            let actual = ReferenceOriginSource {
                place: parameter.place,
                path,
                extent: ReferenceOriginExtent::WithinRegion,
                access: leaf.access,
            };
            allowed.clear();
            allowed.extend(
                regions
                    .iter()
                    .filter(|region| {
                        region.path == leaf.path
                            && matches!(region.origin, terminal_psi::TerminalDynamicReferenceOrigin::Parameter { argument_index } if usize::try_from(argument_index).ok() == Some(position))
                    })
                    .map(|region| ReferenceOriginSource {
                        place: parameter.place,
                        path: region
                            .source_path
                            .iter()
                            .cloned()
                            .map(ReferenceOriginProjection::Exact)
                            .collect(),
                        extent: ReferenceOriginExtent::WithinRegion,
                        access: region.access,
                    }),
            );
            if !super::reference_origin_is_covered(
                &type_index,
                parameter.structural_type,
                &actual,
                &allowed,
            ) && !inline_view_is_covered(
                &type_index,
                parameter.structural_type,
                &actual,
                &allowed,
            ) {
                return Err("dynamic row returned view exceeds its public input regions");
            }
        }
    }
    Ok(())
}

pub fn reference_result_contents(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    result: &StructuralResultDeclaration,
    contents: &crate::descriptor_results::DescriptorResultContents,
) -> Result<Vec<terminal_psi::StructuralReferenceResultSource>, &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    reference_result_contents_indexed(&type_index, parameters, result, contents)
}

// Views may retain all possible input loans without selecting one address.
// Every other unresolved path still needs a complete spatial origin.
fn unresolved_slots_are_views(
    unresolved: &[Vec<DescriptorPathSegment>],
    views: &mut [DescriptorLocation],
) -> bool {
    if let [path] = unresolved {
        return views.iter().any(|slot| slot.path == *path);
    }
    if !views.is_sorted_by(|left, right| left.path <= right.path) {
        views.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    if !unresolved.is_sorted() {
        return unresolved
            .iter()
            .all(|path| views.binary_search_by(|slot| slot.path.cmp(path)).is_ok());
    }
    // Keep the matching view available for repeated observations.
    let mut cursor = 0;
    unresolved.iter().all(|path| {
        while cursor < views.len() && views[cursor].path < *path {
            cursor += 1;
        }
        cursor < views.len() && views[cursor].path == *path
    })
}

pub(crate) fn reference_result_contents_indexed(
    type_index: &StructuralTypeIndex<'_>,
    parameters: &[StructuralParameterDeclaration],
    result: &StructuralResultDeclaration,
    contents: &crate::descriptor_results::DescriptorResultContents,
) -> Result<Vec<terminal_psi::StructuralReferenceResultSource>, &'static str> {
    let types = type_index.types();
    let inventory = super::reference_inventory_indexed(
        type_index,
        result.structural_type,
        contents
            .slots
            .len()
            .checked_add(contents.unknown_contents.len())
            .ok_or("reference result contents count overflow")?,
    )
    .ok_or("reference result has no complete contents inventory")?;
    if !contents.unresolved_slots.is_empty() {
        let mut views = crate::descriptor_results::DescriptorSlotKind::Views
            .owned_inventory(types, result.place, result.structural_type)
            .ok_or("unresolved result slots have no complete view inventory")?;
        if !unresolved_slots_are_views(&contents.unresolved_slots, &mut views.slots) {
            return Err("reference result retains an unresolved spatial origin");
        }
    }
    if inventory.unknown_contents.len() != contents.unknown_contents.len() {
        return Err("reference result omits an unknown contents packet");
    }
    // Canonical packets already form their own index. Raw callers can supply
    // them out of order, in which case only the references need sorting.
    let packets = &contents.unknown_contents;
    let reordered = if packets.is_sorted_by(|left, right| left.path < right.path) {
        None
    } else {
        let ordered = sorted_slot_references(packets);
        if ordered.windows(2).any(|pair| pair[0].path == pair[1].path) {
            return Err("unknown result contents repeat or omit their origins");
        }
        Some(ordered)
    };
    let mut steps = Vec::new();
    for expected in inventory.unknown_contents {
        let carrier = type_index
            .descriptor_location(result.place, result.structural_type, &expected.path, None)
            .ok_or("unknown result contents lost their exact carrier")?;
        // Compare the terminal marker without growing the carrier's path.
        let compare = |packet: &DescriptorResultSlot| {
            packet.path.iter().cmp(
                carrier
                    .path
                    .iter()
                    .chain([&DescriptorPathSegment::UnknownContents]),
            )
        };
        let packet = match &reordered {
            None => packets
                .binary_search_by(compare)
                .ok()
                .map(|index| &packets[index]),
            Some(ordered) => ordered
                .binary_search_by(|packet| compare(packet))
                .ok()
                .map(|index| ordered[index]),
        }
        .ok_or("unknown result contents lost their custody packet")?;
        if packet.origins.is_empty() {
            if contents.case_facts.excludes_payload(
                type_index,
                result.structural_type,
                &packet.path,
            ) {
                continue;
            }
            return Err("unknown result contents repeat or omit their origins");
        }
        for origin in &packet.origins {
            if let DescriptorStoredOrigin::ProducedContents(produced) = origin {
                if produced.structural_type != expected.structural_type {
                    return Err("a call returned contents of another generic type");
                }
                continue;
            }
            steps.clear();
            let position = match origin {
                DescriptorStoredOrigin::IncomingSlot { position, path } => {
                    let Some((DescriptorPathSegment::UnknownContents, prefix)) = path.split_last()
                    else {
                        return Err("a reference address cannot stand for unknown value contents");
                    };
                    steps.extend(prefix.iter().copied().map(DescriptorContentsStep::Address));
                    *position
                }
                DescriptorStoredOrigin::IncomingContents {
                    position,
                    steps: incoming,
                    projection,
                } if *projection == Projection::new(&[]) => {
                    let Some((
                        DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents),
                        prefix,
                    )) = incoming.split_last()
                    else {
                        return Err("a reference address cannot stand for unknown value contents");
                    };
                    steps.extend_from_slice(prefix);
                    *position
                }
                _ => return Err("unknown result contents need their exact admitted producer"),
            };
            let parameter = parameters
                .get(position)
                .ok_or("unknown contents name an absent input")?;
            let query = DescriptorContentsQuery {
                root: parameter.place,
                steps,
            };
            let carrier = query
                .selected_type_indexed(type_index, parameter.structural_type)
                .flatten()
                .ok_or("unknown contents input has no exact carrier")?;
            if carrier != expected.structural_type {
                return Err("unknown contents changed their declared type parameter");
            }
            let declaration = type_index
                .find(carrier)
                .ok_or("unknown contents carrier is absent")?;
            // A typed element step selects an array or a view. The access check
            // below follows the view's backing permission; unrelated indirect
            // storage still needs its own origin.
            if !query.is_exact_location()
                && (!declaration.is_copyable()
                    || !query
                        .inline_layout_indexed(type_index, parameter.structural_type)
                        .is_some_and(|layout| layout.address_steps_inline(false)))
            {
                return Err(
                    "indexed generic contents require a copyable element with a known backing",
                );
            }
            let path = contents_path(type_index, parameter.structural_type, &query.steps)?;
            let requested = if declaration.is_copyable() {
                StructuralAccess::SharedBorrow
            } else {
                StructuralAccess::MutableBorrow
            };
            if !declaration.shape.carries_hidden_contents()
                || !input_path_accessible(type_index, parameter, &path, requested)
            {
                return Err("unknown contents were transferred without owned access");
            }
            steps = query.steps;
        }
    }
    reference_sources_for_leaves(
        type_index,
        parameters,
        result,
        contents,
        inventory.references,
    )
}

fn reference_sources_for_leaves(
    type_index: &StructuralTypeIndex<'_>,
    parameters: &[StructuralParameterDeclaration],
    result: &StructuralResultDeclaration,
    contents: &crate::descriptor_results::DescriptorResultContents,
    leaves: Vec<super::ReferenceLeaf>,
) -> Result<Vec<terminal_psi::StructuralReferenceResultSource>, &'static str> {
    if leaves.is_empty() {
        return Ok(Vec::new());
    }
    debug_assert!(leaves.is_sorted_by(|left, right| left.path < right.path));
    let mut slots_by_path: Vec<(Vec<StructuralPathSegment>, &DescriptorResultSlot)> = contents
        .slots
        .iter()
        .filter_map(|slot| {
            type_index
                .descriptor_path(result.structural_type, &slot.path)
                .map(|path| (path, slot))
        })
        .collect();
    if !slots_by_path.is_sorted_by(|left, right| left.0 <= right.0) {
        slots_by_path.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    let mut slot_cursor = 0usize;
    let mut mappings = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let StructuralTypeShape::Reference { referent, access } = type_index
            .find(leaf.structural_type)
            .ok_or("reference result leaf has no type")?
            .shape
        else {
            return Err("reference result leaf changed constructor");
        };
        while slot_cursor < slots_by_path.len() && slots_by_path[slot_cursor].0 < leaf.path {
            slot_cursor += 1;
        }
        if slot_cursor == slots_by_path.len() || slots_by_path[slot_cursor].0 != leaf.path {
            return Err("reference result leaf has no actual return origins");
        }
        let slot = slots_by_path[slot_cursor].1;
        let has_duplicate_slot =
            slot_cursor + 1 < slots_by_path.len() && slots_by_path[slot_cursor + 1].0 == leaf.path;
        if has_duplicate_slot || slot.origins.is_empty() {
            return Err("reference result origins are ambiguous or empty");
        }
        slot_cursor += 1;
        let mut sources = Vec::with_capacity(slot.origins.len());
        for origin in &slot.origins {
            if let DescriptorStoredOrigin::NativeAddress {
                carrier,
                projection,
                ..
            } = origin
            {
                if projection.window.is_some()
                    || projection.is_native_enclosing_storage()
                    || (!projection.exact && projection.stripped_origin_path().is_none())
                {
                    return Err("native reference result has no retained pointee projection");
                }
                let Some(StructuralTypeShape::Reference {
                    referent: root,
                    access: offered,
                }) = type_index.find(*carrier).map(|row| &row.shape)
                else {
                    return Err("native borrow lost its typed reference");
                };
                let mut pointee_path = Vec::new();
                append_projection(&mut pointee_path, projection)?;
                let effective = if projection.upgraded_mutability
                    && *offered == StructuralAccess::SharedBorrow
                {
                    StructuralAccess::MutableBorrow
                } else {
                    *offered
                };
                if super::reference_origin_type(type_index, *root, &pointee_path) != Some(referent)
                    || !access.admits_referent(effective)
                {
                    return Err("native reference result changes its admitted pointee or access");
                }
                sources.push(terminal_psi::StructuralReferenceOrigin::Invocation {
                    carrier_type: leaf.structural_type,
                    path: vec![ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent,
                    )],
                    extent: ReferenceOriginExtent::Projected,
                    access,
                });
                continue;
            }
            if let DescriptorStoredOrigin::Invocation {
                carrier_type,
                projection,
            } = origin
            {
                // An admitted public contract supplies the promised reference.
                // Forwarding it must retain both the typed region and its access.
                let declared = projection
                    .declared_reference_path()
                    .ok_or("returned invocation reference lost its declared region")?;
                super::result_regions::validate_input_region(
                    type_index,
                    *carrier_type,
                    StructuralAccess::Owned,
                    declared,
                    access,
                )?;
                let path = declared
                    .iter()
                    .cloned()
                    .map(ReferenceOriginProjection::Exact)
                    .collect::<Vec<_>>();
                if super::reference_origin_type(type_index, *carrier_type, &path) != Some(referent)
                    || projection.window.is_some()
                    || projection.is_native_enclosing_storage()
                {
                    return Err("returned invocation reference exceeds its admitted typed region");
                }
                sources.push(terminal_psi::StructuralReferenceOrigin::Invocation {
                    carrier_type: *carrier_type,
                    path,
                    extent: ReferenceOriginExtent::Projected,
                    access,
                });
                continue;
            }
            if let DescriptorStoredOrigin::Provider(provider) = origin {
                // The producing call supplies this reference. Its input loans travel
                // separately in the provider's replayed lifetime dependencies.
                if provider.invocations.is_empty() || provider.projection != Projection::new(&[]) {
                    return Err("returned provider reference has no exact admitted formation");
                }
                sources.push(terminal_psi::StructuralReferenceOrigin::Invocation {
                    carrier_type: leaf.structural_type,
                    path: vec![ReferenceOriginProjection::Exact(
                        StructuralPathSegment::Referent,
                    )],
                    extent: ReferenceOriginExtent::Projected,
                    access,
                });
                continue;
            }
            // A result known only within a declared input region,
            // such as a selected or rigid requirement call's, keeps
            // that whole region (lifetimes.md, "Returned views").
            // A result whose runtime element selector was stripped
            // keeps the exact storage after that element, with the
            // selector as `Element`, so the published origin names
            // only what the result can reach. Unresolved indirection or a
            // live runtime window has no static region to publish.
            let extent = match origin {
                DescriptorStoredOrigin::Parameter { projection, .. }
                | DescriptorStoredOrigin::IncomingContents { projection, .. }
                    if projection.is_native_enclosing_storage()
                        || projection.indirect
                        || projection.window.is_some() =>
                {
                    return Err("reference result needs a static retained input projection");
                }
                DescriptorStoredOrigin::Parameter { projection, .. }
                | DescriptorStoredOrigin::IncomingContents { projection, .. }
                    if !projection.exact && projection.stripped_origin_path().is_none() =>
                {
                    ReferenceOriginExtent::WithinRegion
                }
                DescriptorStoredOrigin::Parameter { .. }
                | DescriptorStoredOrigin::IncomingSlot { .. }
                | DescriptorStoredOrigin::IncomingContents { .. } => {
                    ReferenceOriginExtent::Projected
                }
                _ => {
                    return Err("reference result backing needs its actual admitted producer");
                }
            };
            let upgraded = access == StructuralAccess::MutableBorrow
                && matches!(origin,
                DescriptorStoredOrigin::Parameter { projection, .. }
                | DescriptorStoredOrigin::IncomingContents { projection, .. }
                    if projection.upgraded_mutability);
            let input_access = if upgraded {
                StructuralAccess::SharedBorrow
            } else {
                access
            };
            let (position, mut path) =
                descriptor_input_origin_path_indexed(type_index, parameters, origin)?;
            if path.iter().any(|step| {
                !matches!(
                    step,
                    ReferenceOriginProjection::Element
                        | ReferenceOriginProjection::Exact(
                            StructuralPathSegment::Field(_)
                                | StructuralPathSegment::Case(_)
                                | StructuralPathSegment::FixedIndex(_)
                                | StructuralPathSegment::Referent
                                | StructuralPathSegment::RepresentationView { .. }
                        )
                )
            }) {
                return Err("reference result needs a static captured input path");
            }
            let parameter = parameters
                .get(position)
                .ok_or("reference result input is unavailable")?;
            let endpoint =
                super::resolve_reference_origin_type(type_index, parameter.structural_type, &path)?;
            // A complete returned package hides the concrete referent. Its
            // checked initializer identifies the type, while the ordinary
            // replay below still verifies the exact input path and access.
            let concrete = contents
                .package_referents
                .referent(&leaf.path, position, &path);
            let admits = |ty| ty == referent || Some(ty) == concrete;
            if extent == ReferenceOriginExtent::WithinRegion {
                // A `WithinRegion` origin names the enclosing input region from a
                // bodiless requirement or selected call whose declared lifetime
                // binds the returned reference to that input, not an exact
                // sub-field projection.
                if !input_access.admits(parameter.access) {
                    return Err("reference result exceeds its input storage access");
                }
            } else if !admits(endpoint) {
                let Some(StructuralTypeShape::Reference {
                    referent: stored,
                    access: ceiling,
                }) = type_index.find(endpoint).map(|row| &row.shape)
                else {
                    return Err("reference result changes its original referent");
                };
                if !admits(*stored) || !input_access.admits_referent(*ceiling) {
                    return Err("reference result changes its input type or access");
                }
                path.push(ReferenceOriginProjection::Exact(
                    StructuralPathSegment::Referent,
                ));
            } else if !input_access.admits(parameter.access) {
                return Err("reference result exceeds its input storage access");
            }
            if extent != ReferenceOriginExtent::WithinRegion
                && parameter.access == StructuralAccess::Owned
                && !path.iter().any(|step| {
                    matches!(
                        step,
                        ReferenceOriginProjection::Exact(StructuralPathSegment::Referent)
                    )
                })
            {
                return Err(
                    "reference result escapes owned input storage rather than its carried backing",
                );
            }
            // Check the whole path's access, not only its endpoint.
            // A mutable result cannot cross a shared ancestor. Every
            // element of one array has the same access, so the first
            // element stands for an unknown one; an empty array has
            // no element and fails closed.
            if !input_path_accessible(type_index, parameter, &path, input_access) {
                return Err("reference result exceeds an input path's access");
            }
            let source = ReferenceOriginSource {
                place: parameter.place,
                path,
                extent,
                access: input_access,
            };
            sources.push(if upgraded {
                terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source)
            } else {
                terminal_psi::StructuralReferenceOrigin::Parameter(source)
            });
        }
        if sources.len() > 1 && !sources.windows(2).all(|pair| pair[0] < pair[1]) {
            sources.sort_unstable();
            sources.dedup();
        }
        mappings.push(terminal_psi::StructuralReferenceResultSource {
            path: leaf.path,
            sources,
        });
    }
    if mappings.len() > 1 && !mappings.windows(2).all(|pair| pair[0] <= pair[1]) {
        mappings.sort_unstable();
    }
    Ok(mappings)
}

pub(crate) fn descriptor_input_origin_path(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    origin: &DescriptorStoredOrigin,
) -> Result<(usize, Vec<ReferenceOriginProjection>), &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    descriptor_input_origin_path_indexed(&type_index, parameters, origin)
}

fn descriptor_input_origin_path_indexed(
    type_index: &StructuralTypeIndex<'_>,
    parameters: &[StructuralParameterDeclaration],
    origin: &DescriptorStoredOrigin,
) -> Result<(usize, Vec<ReferenceOriginProjection>), &'static str> {
    let (position, mut path, projection) = match origin {
        DescriptorStoredOrigin::Parameter {
            position,
            projection,
        } => (*position, Vec::new(), Some(projection)),
        DescriptorStoredOrigin::IncomingSlot { position, path } => {
            let parameter = parameters
                .get(*position)
                .ok_or("returned view slot names no formal input")?;
            let path = type_index
                .descriptor_path(parameter.structural_type, path)
                .ok_or("returned view slot has no complete typed input path")?;
            (
                *position,
                path.into_iter()
                    .map(ReferenceOriginProjection::Exact)
                    .collect(),
                None,
            )
        }
        DescriptorStoredOrigin::IncomingContents {
            position,
            steps,
            projection,
        } => {
            let parameter = parameters
                .get(*position)
                .ok_or("returned view contents name no formal input")?;
            (
                *position,
                contents_path(type_index, parameter.structural_type, steps)?,
                Some(projection),
            )
        }
        _ => return Err("dynamic returned view has no public input-relative origin"),
    };
    if let Some(projection) = projection {
        append_projection(&mut path, projection)?;
    }
    Ok((position, path))
}

fn append_projection(
    path: &mut Vec<ReferenceOriginProjection>,
    projection: &Projection,
) -> Result<(), &'static str> {
    if projection.indirect {
        return Err("dynamic returned view has unresolved indirect backing");
    }
    if let Some(stripped) = projection.stripped_origin_path() {
        path.extend(stripped);
        return Ok(());
    }
    for segment in &projection.path {
        match segment {
            StructuralPathSegment::FixedRange { .. } => break,
            StructuralPathSegment::RuntimeIndex { .. } => {
                path.push(ReferenceOriginProjection::Element)
            }
            StructuralPathSegment::Field(_)
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::Referent
            | StructuralPathSegment::RepresentationView { .. } => {
                path.push(ReferenceOriginProjection::Exact(segment.clone()))
            }
            _ => return Err("dynamic returned view has an unsupported backing projection"),
        }
    }
    Ok(())
}

fn input_path_accessible(
    type_index: &StructuralTypeIndex<'_>,
    parameter: &StructuralParameterDeclaration,
    path: &[ReferenceOriginProjection],
    requested: StructuralAccess,
) -> bool {
    // Element permissions depend on the array or view, independently of the ordinal.
    let access_path = path
        .iter()
        .map(|step| match step {
            ReferenceOriginProjection::Exact(segment) => segment.clone(),
            ReferenceOriginProjection::Element => StructuralPathSegment::FixedIndex(0),
        })
        .collect::<Vec<_>>();
    crate::reference_source_projection_accessible(
        type_index,
        parameter.structural_type,
        parameter.multiplicity,
        parameter.access,
        &access_path,
        requested,
    )
}

fn contents_path(
    type_index: &StructuralTypeIndex<'_>,
    mut root: semantic_vocabulary::StructuralTypeId,
    steps: &[DescriptorContentsStep],
) -> Result<Vec<ReferenceOriginProjection>, &'static str> {
    let mut path = Vec::new();
    let mut exact = Vec::new();
    for step in steps {
        match step {
            DescriptorContentsStep::Address(segment) => exact.push(*segment),
            DescriptorContentsStep::Element { element, .. } => {
                let collection = type_index
                    .descriptor_location_type(root, &exact)
                    .ok_or("returned view contents have no typed collection")?;
                if super::collection_element_type(type_index, collection) != Some(*element) {
                    return Err("returned view contents disagree with the input element type");
                }
                path.extend(
                    type_index
                        .descriptor_path(root, &exact)
                        .ok_or("returned view contents have no typed prefix")?
                        .into_iter()
                        .map(ReferenceOriginProjection::Exact),
                );
                path.push(ReferenceOriginProjection::Element);
                exact.clear();
                root = *element;
            }
        }
    }
    path.extend(
        type_index
            .descriptor_path(root, &exact)
            .ok_or("returned view contents have no typed endpoint")?
            .into_iter()
            .map(ReferenceOriginProjection::Exact),
    );
    Ok(path)
}

fn inline_view_is_covered(
    type_index: &StructuralTypeIndex<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    actual: &ReferenceOriginSource,
    allowed: &[ReferenceOriginSource],
) -> bool {
    if !allowed.iter().any(|allowed| {
        allowed.place == actual.place
            && allowed.access == actual.access
            && allowed.path == actual.path
    }) {
        return false;
    }
    let Some(path) = actual
        .path
        .iter()
        .map(|segment| match segment {
            ReferenceOriginProjection::Exact(segment) => Some(segment.clone()),
            ReferenceOriginProjection::Element => None,
        })
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    crate::runtime_structural_field(type_index, root, &path)
        .and_then(|field| field.field_type.byte_sequence_carrier())
        .is_some_and(|carrier| {
            matches!(
                carrier,
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
            )
        })
}
