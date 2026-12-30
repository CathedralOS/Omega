// Validates declared boundary result lifetimes and writable reference outputs, builds provider lifetime debts and result slots, and compares boundary lifetimes across component modules.

use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryMachineDeclaration, BoundaryMachineResult,
    DeclaredResultLifetime, StructuralAccess, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

use crate::descriptor_lifetimes::StructuralTypeIndex;
use crate::descriptor_results::{
    DescriptorLifetimeDebt, DescriptorProviderOrigin, DescriptorProviderOutput,
    DescriptorResultSlot, DescriptorSlotKind, DescriptorStoredOrigin,
};
use crate::descriptors::row_source::DescriptorRowSource;

/// Resolve a declared stored lifetime to the descriptor locations that carry it.
/// An array family keeps every matching element's loan; the array's own
/// storage can still end when the boundary call returns.
pub fn boundary_lifetime_slots(
    types: &[StructuralTypeDeclaration],
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
) -> Result<Vec<crate::descriptor_lifetimes::DescriptorLocation>, &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    boundary_lifetime_slots_indexed(&type_index, parameter, path)
}

fn boundary_lifetime_slots_indexed(
    type_index: &StructuralTypeIndex<'_>,
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
) -> Result<Vec<crate::descriptor_lifetimes::DescriptorLocation>, &'static str> {
    if !path.contains(&StructuralPathSegment::AllElements) {
        let slot = type_index
            .descriptor_location(parameter.place, parameter.structural_type, path, None)
            .ok_or("provider lifetime input has no exact descriptor path")?;
        return Ok(vec![slot]);
    }
    let slots = DescriptorSlotKind::BorrowedStorage
        .slots(
            type_index.types(),
            parameter.place,
            parameter.structural_type,
        )
        .ok_or("provider lifetime family has no complete descriptor inventory")?;
    let mut matching = Vec::new();
    for slot in slots {
        let actual = type_index
            .descriptor_path(parameter.structural_type, &slot.path)
            .ok_or("provider lifetime family has no exact descriptor path")?;
        if family_path_covers(path, &actual) {
            matching.push(slot);
        }
    }
    if matching.is_empty() {
        return Err("provider lifetime family has no matching descriptor");
    }
    Ok(matching)
}

/// Whether a declared lifetime path names an exact storage path. A family
/// segment (`AllElements`) names every element of its fixed array.
fn family_path_covers(pattern: &[StructuralPathSegment], actual: &[StructuralPathSegment]) -> bool {
    pattern.len() == actual.len()
        && pattern.iter().zip(actual).all(|(pattern, segment)| {
            pattern == segment
                || matches!(
                    (pattern, segment),
                    (
                        StructuralPathSegment::AllElements,
                        StructuralPathSegment::FixedIndex(_)
                    )
                )
        })
}

/// The most borrowed leaves a declared result family may enumerate: a family
/// path names one leaf per array element, so its count is not the declared one.
const RESULT_FAMILY_LEAF_LIMIT: usize = 4096;

/// The exact borrowed leaves of a boundary result, each covered by exactly one
/// declared lifetime path. A family path covers each element it names.
fn declared_result_leaves(
    type_index: &StructuralTypeIndex<'_>,
    result: &terminal_psi::BoundaryStructuralResultDeclaration,
    groups: &[DeclaredResultLifetime],
    count: usize,
) -> Result<crate::borrowed_storage::SegmentPool<StructuralPathSegment>, &'static str> {
    let mut declared = Vec::with_capacity(count);
    for group in groups {
        declared.extend(group.results.iter());
    }
    let family = declared
        .iter()
        .any(|path| path.contains(&StructuralPathSegment::AllElements));
    let leaves = crate::borrowed_result_leaves(
        type_index,
        result.structural_type,
        result.multiplicity,
        if family {
            RESULT_FAMILY_LEAF_LIMIT
        } else {
            count
        },
    )?;
    if !family && leaves.len() != count {
        return Err("boundary lifetime groups do not cover its complete result frontier");
    }
    if leaves.iter().any(|leaf| {
        declared
            .iter()
            .filter(|path| family_path_covers(path, &leaf.path))
            .count()
            != 1
    }) {
        return Err("boundary result leaf has no unique declared lifetime");
    }
    if declared.iter().any(|path| {
        !leaves
            .iter()
            .any(|leaf| family_path_covers(path, &leaf.path))
    }) {
        return Err("boundary lifetime groups do not cover its complete result frontier");
    }
    let mut pool = crate::borrowed_storage::SegmentPool::default();
    for leaf in leaves {
        pool.push(&leaf.path)
            .ok_or("boundary result leaf pool overflow")?;
    }
    Ok(pool)
}

#[cfg(test)]
pub(crate) fn provider_lifetime_debts(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    dependencies: &[BoundaryLifetimeDependency],
) -> Result<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>, &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    provider_lifetime_debts_indexed(&type_index, parameters, dependencies)
}

/// A borrowed slice has no fixed list of slots to enumerate. Keep the
/// complete typed contents path so the caller must retain every possible
/// element, including loans inside nested slices. Fixed arrays still use
/// the exact slot inventory below.
fn slice_lifetime_origin(
    types: &StructuralTypeIndex<'_>,
    formal: &StructuralParameterDeclaration,
    position: usize,
    path: &[StructuralPathSegment],
) -> Option<DescriptorStoredOrigin> {
    use crate::descriptor_lifetimes::DescriptorContentsStep;

    let mut root = formal.structural_type;
    let mut remaining = path;
    let mut steps = Vec::new();
    while let Some(index) = remaining
        .iter()
        .position(|segment| *segment == StructuralPathSegment::AllElements)
    {
        let prefix = &remaining[..index];
        let carrier = crate::runtime_structural_path_tip(types, root, prefix)?;
        let StructuralTypeShape::ElementView { element, .. } = carrier.shape else {
            return None;
        };
        let location = types.descriptor_location(formal.place, root, prefix, None)?;
        steps.extend(
            location
                .path
                .into_iter()
                .map(DescriptorContentsStep::Address),
        );
        steps.push(DescriptorContentsStep::any_element(element));
        root = element;
        remaining = &remaining[index + 1..];
    }
    if steps.is_empty() {
        return None;
    }
    let leaf = types.descriptor_location(formal.place, root, remaining, None)?;
    steps.extend(leaf.path.into_iter().map(DescriptorContentsStep::Address));
    Some(DescriptorStoredOrigin::IncomingContents {
        position,
        steps,
        projection: crate::borrowed_storage::Projection::new(&[]),
    })
}

pub(crate) fn provider_lifetime_debts_indexed(
    type_index: &StructuralTypeIndex<'_>,
    parameters: &[StructuralParameterDeclaration],
    dependencies: &[BoundaryLifetimeDependency],
) -> Result<Vec<DescriptorLifetimeDebt<DescriptorStoredOrigin>>, &'static str> {
    let mut debts = Vec::with_capacity(dependencies.len());
    for dependency in dependencies {
        match dependency {
            BoundaryLifetimeDependency::Referent {
                argument_index,
                access,
            } => {
                let position = usize::try_from(*argument_index)
                    .map_err(|_| "provider lifetime input exceeds host positions")?;
                let formal = parameters
                    .get(position)
                    .filter(|formal| formal.position == *argument_index)
                    .ok_or("provider lifetime input names no structural formal")?;
                if *access == StructuralAccess::Owned || formal.access != *access {
                    return Err("provider lifetime anchor differs from formal access");
                }
                debts.push(DescriptorLifetimeDebt {
                    origin: DescriptorStoredOrigin::Parameter {
                        position,
                        projection: crate::borrowed_storage::Projection::new(&[]),
                    },
                    access: *access,
                });
            }
            BoundaryLifetimeDependency::Stored {
                argument_index,
                path,
                access,
            } => {
                let position = usize::try_from(*argument_index)
                    .map_err(|_| "provider lifetime input exceeds host positions")?;
                let formal = parameters
                    .get(position)
                    .filter(|formal| formal.position == *argument_index)
                    .ok_or("provider lifetime input names no structural formal")?;
                if formal.access == StructuralAccess::WriteOnlyBorrow {
                    return Err("provider lifetime anchor reads write-only storage");
                }
                if *access == StructuralAccess::Owned
                    || boundary_descriptor_access_indexed(type_index, formal, path) != Some(*access)
                {
                    return Err("provider stored lifetime anchor changes descriptor access");
                }
                if let Some(origin) = slice_lifetime_origin(type_index, formal, position, path) {
                    debts.push(DescriptorLifetimeDebt {
                        origin,
                        access: *access,
                    });
                    continue;
                }
                for slot in boundary_lifetime_slots_indexed(type_index, formal, path)? {
                    debts.push(DescriptorLifetimeDebt {
                        origin: DescriptorStoredOrigin::IncomingSlot {
                            position,
                            path: slot.path,
                        },
                        access: *access,
                    });
                }
            }
        }
    }
    Ok(debts)
}

/// A checked realization must establish the published slot on normal return.
pub fn validate_provider_reference_outputs(
    module: &terminal_psi::TerminalModule,
) -> Result<(), &'static str> {
    provider_reference_outputs(&DescriptorRowSource::new(module))
}

/// `validate_provider_reference_outputs`, reading the realizations'
/// borrowed-storage rows from the module's shared analyses.
pub fn validate_provider_reference_outputs_in(
    analyses: &crate::ModuleAnalyses<'_>,
) -> Result<(), &'static str> {
    provider_reference_outputs(&DescriptorRowSource::of(analyses))
}

fn provider_reference_outputs(rows: &DescriptorRowSource<'_, '_>) -> Result<(), &'static str> {
    use crate::descriptor_results::DescriptorAnalysis;
    use terminal_psi::{BoundaryReferenceDestination, StructuralAccess};

    let module = rows.module();
    let candidates = module
        .interfaces
        .provider_candidates
        .iter()
        .filter_map(|candidate| {
            let boundary = module.boundary_machine(candidate.boundary)?;
            (!boundary.reference_outputs.is_empty()).then_some((candidate.candidate, boundary))
        })
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return Ok(());
    }
    let types = &module.types.structural_types;
    let type_index = rows.type_index();
    let graph = rows
        .closure(
            DescriptorSlotKind::BorrowedStorage,
            candidates.iter().map(|(body, _)| *body),
        )
        .map_err(|_| "checked provider output has no complete descriptor graph")?;
    let mut analysis = if let Ok(analyses) = rows.analyses() {
        analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph)
    } else {
        DescriptorAnalysis::with_borrowed_storage_slots_indexed(types, type_index, &graph)
    };
    for (body, boundary) in candidates {
        let implementation = graph
            .machine(body)
            .ok_or("checked provider output has no exact implementation")?;
        if implementation.normal_exits.is_empty() {
            continue;
        }
        let effects = analysis
            .stored_effects(body)
            .ok_or("checked provider output has no complete normal storage effect")?;
        for output in &boundary.reference_outputs {
            let BoundaryReferenceDestination::Parameter(position) = output.destination;
            let ordinal = usize::try_from(position)
                .map_err(|_| "checked provider output ordinal exceeds its parameter namespace")?;
            let formal = boundary
                .structural_parameters
                .get(ordinal)
                .filter(|formal| formal.position == position)
                .ok_or("checked provider output names no exact formal")?;
            if boundary_descriptor_access_indexed(type_index, formal, &output.path)
                != Some(output.access)
                || !matches!(
                    formal.access,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                )
            {
                return Err("checked provider output changes its exact formal access");
            }
            let location = type_index
                .descriptor_location(formal.place, formal.structural_type, &output.path, None)
                .ok_or("checked provider output has no exact descriptor path")?;
            let anchors = provider_lifetime_debts_indexed(
                type_index,
                &boundary.structural_parameters,
                &output.dependencies,
            )?;
            let keeps_its_input = anchors.iter().any(|anchor| {
                matches!(
                    &anchor.origin,
                    DescriptorStoredOrigin::IncomingSlot { position, path }
                        if *position == ordinal && *path == location.path
                )
            });
            if keeps_its_input
                && analysis.preserves_descriptor_storage(body, ordinal, &location.path)?
            {
                continue;
            }
            let mut matching = effects.iter().filter(|effect| {
                effect.parameter == ordinal && effect.exact_path().as_ref() == Some(&location.path)
            });
            let effect = matching
                .next()
                .filter(|_| matching.next().is_none())
                .ok_or("checked provider has no unique normal output effect")?;
            if effect.origins.is_empty()
                || !effect.origins.iter().all(|origin| {
                    // A provider can install the borrowed argument itself as well as a
                    // reference stored inside one. Only the declared input may supply it.
                    if let DescriptorStoredOrigin::Parameter { .. } = origin {
                        return anchors.iter().any(|anchor| {
                            anchor.origin == *origin && output.access.admits_referent(anchor.access)
                        });
                    }
                    let Some((position, path)) = origin.captured_entry_slot() else {
                        return false;
                    };
                    anchors.iter().any(|anchor| {
                        matches!(
                            &anchor.origin,
                            DescriptorStoredOrigin::IncomingSlot { position: input, path: source }
                                if *input == position && source.as_slice() == path.as_ref()
                        )
                    })
                })
            {
                return Err("checked provider output exceeds its published lifetime anchors");
            }
        }
    }
    Ok(())
}

pub fn validate_declared_boundary_reference_outputs(
    types: &[StructuralTypeDeclaration],
    boundary: &BoundaryMachineDeclaration,
) -> Result<(), &'static str> {
    if boundary.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable,
            ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
                    | language_core::sealed_intrinsics::CoreResidentOperation::StackBackingOpen
                    | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut,
            ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(
                    language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut,
                )
        )
    }) {
        return if boundary.reference_outputs.is_empty() {
            Ok(())
        } else {
            Err("sealed borrow view cannot declare writable reference outputs")
        };
    }
    if !crate::descriptor_results::provider_outputs_cover_writable_slots(types, boundary) {
        return Err("boundary reference parameter contract has incomplete leaf coverage");
    }
    if boundary.reference_outputs.is_empty() {
        return Ok(());
    }
    let type_index = StructuralTypeIndex::new(types);
    let parameter = |position: u32| {
        boundary
            .structural_parameters
            .get(position as usize)
            .filter(|parameter| parameter.position == position)
            .ok_or("boundary reference contract names an absent parameter")
    };
    let check_duplicate_destinations = boundary.reference_outputs.len() > 1;
    let mut destinations = Vec::with_capacity(if check_duplicate_destinations {
        boundary.reference_outputs.len()
    } else {
        0
    });
    let mut dependencies = Vec::new();
    for output in &boundary.reference_outputs {
        if check_duplicate_destinations {
            let key = (output.destination, output.path.as_slice());
            if destinations.contains(&key) {
                return Err("boundary reference contract repeats an output destination");
            }
            destinations.push(key);
        }
        let destination = match output.destination {
            terminal_psi::BoundaryReferenceDestination::Parameter(position) => {
                let parameter = parameter(position)?;
                if !matches!(
                    parameter.access,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                ) {
                    return Err("boundary reference output has no writable parameter storage");
                }
                parameter
            }
        };
        validate_leaf(&type_index, destination, &output.path, output.access)?;
        if output.dependencies.is_empty() {
            return Err("boundary reference output has no lifetime anchor");
        }
        let check_duplicate_dependencies = output.dependencies.len() > 1;
        dependencies.clear();
        for dependency in &output.dependencies {
            if check_duplicate_dependencies {
                if dependencies.contains(&dependency) {
                    return Err("boundary reference output repeats a lifetime anchor");
                }
                dependencies.push(dependency);
            }
            match dependency {
                BoundaryLifetimeDependency::Referent {
                    argument_index,
                    access,
                } => {
                    let parameter = parameter(*argument_index)?;
                    if *access == StructuralAccess::Owned || parameter.access != *access {
                        return Err(
                            "boundary reference lifetime anchor differs from formal access",
                        );
                    }
                }
                BoundaryLifetimeDependency::Stored {
                    argument_index,
                    path,
                    access,
                } => {
                    let parameter = parameter(*argument_index)?;
                    if parameter.access == StructuralAccess::WriteOnlyBorrow {
                        return Err("boundary reference lifetime anchor reads write-only storage");
                    }
                    validate_leaf(&type_index, parameter, path, *access)?;
                }
            }
        }
    }
    Ok(())
}

fn validate_leaf(
    type_index: &StructuralTypeIndex<'_>,
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
) -> Result<(), &'static str> {
    if path.iter().any(|segment| {
        !matches!(
            segment,
            StructuralPathSegment::Field(_)
                | StructuralPathSegment::Case(_)
                | StructuralPathSegment::FixedIndex(_)
        )
    }) {
        return Err("boundary reference contract has a nonstorage projection");
    }
    let declared = boundary_descriptor_access_indexed(type_index, parameter, path);
    if access == StructuralAccess::Owned || declared != Some(access) {
        return Err(
            "boundary reference contract endpoint has different access or is not a descriptor",
        );
    }
    Ok(())
}

/// A provider result owns its provenance, while its dependencies describe
/// only what must remain live. Neither the declared group nor these debts
/// places the result inside an input's storage.
pub fn boundary_result_slots(
    types: &[StructuralTypeDeclaration],
    boundary: &BoundaryMachineDeclaration,
    kind: DescriptorSlotKind,
    result: &terminal_psi::StructuralOperationResult,
) -> Result<Vec<DescriptorResultSlot>, &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    boundary_result_slots_indexed(&type_index, boundary, kind, result)
}

pub(crate) fn boundary_result_slots_indexed(
    type_index: &StructuralTypeIndex<'_>,
    boundary: &BoundaryMachineDeclaration,
    kind: DescriptorSlotKind,
    result: &terminal_psi::StructuralOperationResult,
) -> Result<Vec<DescriptorResultSlot>, &'static str> {
    let (groups, leaves) = boundary_result_lifetimes_and_leaves_indexed(type_index, boundary)?;
    let BoundaryMachineResult::Structural(declared) = &boundary.result else {
        return Err("boundary descriptor result has no structural declaration");
    };
    if declared.structural_type != result.structural_type
        || declared.multiplicity != result.multiplicity
    {
        return Err("boundary descriptor result differs from its declaration");
    }
    let mut inventory = kind
        .slots_indexed(type_index, result.place, result.structural_type)
        .ok_or("boundary result has no complete descriptor inventory")?;
    if inventory.len() > 1 && !inventory.is_sorted() {
        inventory.sort_unstable();
    }
    let mut slots = Vec::with_capacity(inventory.len());
    let is_access_view = boundary.declaration.as_ref().is_some_and(|decl| {
        matches!(
            decl.execution,
            terminal_psi::CheckedBoundaryExecution::AccessView
                | terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                    language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                        | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                )
                | terminal_psi::CheckedBoundaryExecution::CoreResident(
                    language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                        | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                )
                | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(
                    language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                        | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut,
                )
        )
    });
    for group in groups {
        let dependencies = provider_lifetime_debts_indexed(
            type_index,
            &boundary.structural_parameters,
            &group.inputs,
        )?;
        // A family path stands for each element leaf it covers.
        for path in leaves.iter().filter(|leaf| {
            group
                .results
                .iter()
                .any(|path| family_path_covers(path, leaf))
        }) {
            let descriptor = type_index
                .descriptor_location(result.place, result.structural_type, path, None)
                .ok_or("boundary result lifetime has no exact descriptor path")?;
            if inventory.binary_search(&descriptor).is_err() {
                continue;
            }
            slots.push(DescriptorResultSlot {
                path: descriptor.path,
                origins: vec![DescriptorStoredOrigin::Provider(DescriptorProviderOrigin {
                    boundary: boundary.id,
                    output: DescriptorProviderOutput::Result(path.to_vec()),
                    invocations: Vec::new(),
                    projection: crate::borrowed_storage::Projection::new(&[]),
                    lifetime_dependencies: dependencies.clone(),
                    is_access_view,
                })],
            });
        }
    }
    if slots.len() > 1 && !slots.is_sorted_by(|left, right| left.path <= right.path) {
        slots.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    Ok(slots)
}

/// The access declared at a boundary's exact descriptor endpoint. A loan of
/// storage has its own multiplicity, independent of the stored descriptor.
pub fn boundary_descriptor_access(
    types: &[StructuralTypeDeclaration],
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
) -> Option<StructuralAccess> {
    let type_index = StructuralTypeIndex::new(types);
    boundary_descriptor_access_indexed(&type_index, parameter, path)
}

fn boundary_descriptor_access_indexed(
    type_index: &StructuralTypeIndex<'_>,
    parameter: &StructuralParameterDeclaration,
    path: &[StructuralPathSegment],
) -> Option<StructuralAccess> {
    let carrier = crate::qualification_path_carrier(type_index, parameter.structural_type, path)?;
    let selected = type_index.find(carrier)?;
    let stored = !path.is_empty() || crate::borrowed_storage_parameter(parameter, type_index);
    let declared = match selected.shape {
        StructuralTypeShape::Reference { access, .. } => Some(access),
        _ if selected.has_erased_lifetimes => Some(StructuralAccess::SharedBorrow),
        _ if stored => crate::stored_reference_access(&selected.shape),
        _ => crate::descriptor_results::descriptor_value_access(
            type_index.types().iter(),
            selected.id,
            parameter.multiplicity,
        ),
    }?;
    if parameter.access == StructuralAccess::SharedBorrow {
        match declared {
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow => {
                Some(StructuralAccess::SharedBorrow)
            }
            _ => None,
        }
    } else {
        Some(declared)
    }
}

/// An opted-in host may complete this logical result with the exact borrowed
/// input root. This candidate is sufficient to carry the entire lifetime
/// obligation, but completion must establish the result's backing independently.
pub fn mutable_result_capture_candidate<'types>(
    boundary: &BoundaryMachineDeclaration,
    lookup_type: impl Fn(
        semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'types StructuralTypeDeclaration>,
) -> Option<terminal_psi::TerminalDynamicReferenceRegion> {
    if !boundary.result_reference_regions.is_empty() {
        return None;
    }
    let [DeclaredResultLifetime { inputs, results }] = boundary.result_lifetimes.as_deref()? else {
        return None;
    };
    let [result_path] = results.as_slice() else {
        return None;
    };
    let [
        BoundaryLifetimeDependency::Referent {
            argument_index,
            access: StructuralAccess::MutableBorrow,
        },
    ] = inputs.as_slice()
    else {
        return None;
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return None;
    };
    let StructuralTypeShape::Reference {
        referent,
        access: StructuralAccess::MutableBorrow,
    } = lookup_type(result.structural_type)?.shape
    else {
        return None;
    };
    let parameter = boundary
        .structural_parameters
        .get(*argument_index as usize)?;
    if !result_path.is_empty()
        || parameter.position != *argument_index
        || parameter.access != StructuralAccess::MutableBorrow
        || parameter.structural_type != referent
    {
        return None;
    }
    Some(terminal_psi::TerminalDynamicReferenceRegion {
        path: Vec::new(),
        origin: terminal_psi::TerminalDynamicReferenceOrigin::Parameter {
            argument_index: *argument_index,
        },
        source_path: Vec::new(),
        access: StructuralAccess::MutableBorrow,
    })
}

pub fn boundary_result_lifetimes<'boundary>(
    types: &[StructuralTypeDeclaration],
    boundary: &'boundary BoundaryMachineDeclaration,
) -> Result<&'boundary [DeclaredResultLifetime], &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    boundary_result_lifetimes_and_leaves_indexed(&type_index, boundary).map(|(groups, _)| groups)
}

fn boundary_result_lifetimes_and_leaves_indexed<'boundary>(
    type_index: &StructuralTypeIndex<'_>,
    boundary: &'boundary BoundaryMachineDeclaration,
) -> Result<
    (
        &'boundary [DeclaredResultLifetime],
        crate::borrowed_storage::SegmentPool<StructuralPathSegment>,
    ),
    &'static str,
> {
    // The spatial completion protocol does not carry independent keepalive
    // debts. Neither contract may silently replace the other in its replay.
    if !boundary.result_reference_regions.is_empty() {
        return Err("boundary result needs joint spatial and logical lifetime completion");
    }
    let groups = match boundary.result_lifetimes.as_deref() {
        Some(groups) => groups,
        None => {
            return if matches!(
                &boundary.result,
                BoundaryMachineResult::Structural(result)
                    if type_index.has_borrowed_storage(result.structural_type)
            ) {
                Err("boundary result has an unresolved declared lifetime frontier")
            } else {
                Ok((&[], crate::borrowed_storage::SegmentPool::default()))
            };
        }
    };
    let count = super::validate_result_lifetime_groups(groups)?;
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return if groups.is_empty() {
            Ok((groups, crate::borrowed_storage::SegmentPool::default()))
        } else {
            Err("nonstructural boundary result advertises borrowed lifetime leaves")
        };
    };
    let leaves = declared_result_leaves(type_index, result, groups, count)?;
    for input in groups.iter().flat_map(|group| &group.inputs) {
        let (position, access) = match input {
            BoundaryLifetimeDependency::Referent {
                argument_index,
                access,
            }
            | BoundaryLifetimeDependency::Stored {
                argument_index,
                access,
                ..
            } => (*argument_index, *access),
        };
        let parameter = boundary
            .structural_parameters
            .get(
                usize::try_from(position)
                    .map_err(|_| "boundary lifetime input exceeds host positions")?,
            )
            .filter(|parameter| parameter.position == position)
            .ok_or("boundary lifetime input names no exact structural formal")?;
        match input {
            BoundaryLifetimeDependency::Referent { .. } => {
                if access == StructuralAccess::Owned || parameter.access != access {
                    return Err("boundary lifetime anchor differs from its borrowed formal");
                }
            }
            BoundaryLifetimeDependency::Stored { path, .. } => {
                if parameter.access == StructuralAccess::WriteOnlyBorrow {
                    return Err("boundary lifetime anchor reads write-only storage");
                }
                let declared = boundary_descriptor_access_indexed(type_index, parameter, path);
                if declared != Some(access) {
                    return Err("boundary stored lifetime anchor changes descriptor access");
                }
            }
        }
    }
    Ok((groups, leaves))
}

/// Component modules number identities independently. Compare the declared
/// contract through its actual field/case identities, without changing either
/// module's storage paths or confusing a lifetime anchor with backing.
pub fn boundary_result_lifetimes_match(
    left: &terminal_psi::TerminalModule,
    left_boundary: &BoundaryMachineDeclaration,
    right: &terminal_psi::TerminalModule,
    right_boundary: &BoundaryMachineDeclaration,
) -> Result<bool, &'static str> {
    type Path<'a> = Vec<(u8, &'a str, u64)>;
    type Input<'a> = (u8, u32, StructuralAccess, Path<'a>);
    type Group<'a> = (Vec<Input<'a>>, Vec<Path<'a>>);

    fn path<'a>(
        module: &'a terminal_psi::TerminalModule,
        types: &std::cell::OnceCell<
            crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'a>,
        >,
        root: semantic_vocabulary::StructuralTypeId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Path<'a>, &'static str> {
        use terminal_psi::StructuralPathSegment;
        let mut normalized = Vec::with_capacity(path.len());
        for (position, segment) in path.iter().enumerate() {
            let (tag, identity, index) = match segment {
                StructuralPathSegment::Field(identity) => (0, Some(*identity), 0),
                StructuralPathSegment::Case(case) => {
                    let type_index = types.get_or_init(|| {
                        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
                            &module.types.structural_types,
                        )
                    });
                    let selected =
                        crate::runtime_structural_path_tip(type_index, root, &path[..position])
                            .ok_or("boundary lifetime case has no containing storage type")?;
                    let identity = selected
                        .shape
                        .sum_cases()
                        .and_then(|cases| {
                            let mut matches = cases.iter().filter(|selected| selected.id == *case);
                            matches.next().filter(|_| matches.next().is_none())
                        })
                        .map(|case| case.identity)
                        .ok_or("boundary lifetime case has no exact declaration")?;
                    (1, Some(identity), 0)
                }
                StructuralPathSegment::FixedIndex(index) => (2, None, *index),
                StructuralPathSegment::Referent => (3, None, 0),
                StructuralPathSegment::AllElements => (4, None, 0),
                _ => return Err("boundary lifetime comparison needs canonical static paths"),
            };
            let identity = match identity {
                Some(identity) => module
                    .identities
                    .text(identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or("boundary lifetime path lost its declaration identity")?,
                None => "",
            };
            normalized.push((tag, identity, index));
        }
        Ok(normalized)
    }

    fn normalize_groups<'a>(
        module: &'a terminal_psi::TerminalModule,
        boundary: &BoundaryMachineDeclaration,
        declared: &[DeclaredResultLifetime],
        types: &std::cell::OnceCell<StructuralTypeIndex<'a>>,
    ) -> Result<Vec<Group<'a>>, &'static str> {
        let mut groups = Vec::with_capacity(declared.len());
        for group in declared {
            let mut inputs = Vec::with_capacity(group.inputs.len());
            for input in &group.inputs {
                inputs.push(match input {
                    BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    } => (0, *argument_index, *access, Vec::new()),
                    BoundaryLifetimeDependency::Stored {
                        argument_index,
                        path: stored,
                        access,
                    } => {
                        let parameter = boundary
                            .structural_parameters
                            .get(*argument_index as usize)
                            .ok_or("boundary lifetime comparison lost its input")?;
                        (
                            1,
                            *argument_index,
                            *access,
                            path(module, types, parameter.structural_type, stored)?,
                        )
                    }
                });
            }
            let mut results = Vec::with_capacity(group.results.len());
            for result in &group.results {
                let BoundaryMachineResult::Structural(root) = &boundary.result else {
                    return Err("boundary lifetime comparison lost its structural result");
                };
                results.push(path(module, types, root.structural_type, result)?);
            }
            if inputs.len() > 1 && !inputs.is_sorted() {
                inputs.sort_unstable();
            }
            if results.len() > 1 && !results.is_sorted() {
                results.sort_unstable();
            }
            groups.push((inputs, results));
        }
        if groups.len() > 1 && !groups.is_sorted() {
            groups.sort_unstable();
        }
        Ok(groups)
    }
    let left_types = std::cell::OnceCell::new();
    let right_types = std::cell::OnceCell::new();
    let left_declared = boundary_result_lifetimes_and_leaves_indexed(
        left_types.get_or_init(|| StructuralTypeIndex::new(&left.types.structural_types)),
        left_boundary,
    )?
    .0;
    let right_declared = boundary_result_lifetimes_and_leaves_indexed(
        right_types.get_or_init(|| StructuralTypeIndex::new(&right.types.structural_types)),
        right_boundary,
    )?
    .0;
    if left_declared.is_empty() && right_declared.is_empty() {
        return Ok(true);
    }
    if left_declared.len() != right_declared.len() {
        return Ok(false);
    }
    Ok(
        normalize_groups(left, left_boundary, left_declared, &left_types)?
            == normalize_groups(right, right_boundary, right_declared, &right_types)?,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId};
    use terminal_psi::{StructuralMultiplicity, TerminalIdentityIndex};

    fn type_decl(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    fn param(
        position: u32,
        place: u64,
        value_type: u64,
        access: StructuralAccess,
    ) -> StructuralParameterDeclaration {
        StructuralParameterDeclaration {
            position,
            place: PlaceId::new(place).unwrap(),
            structural_type: StructuralTypeId::new(value_type).unwrap(),
            access,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }
    }

    #[test]
    fn provider_lifetime_debts_validate_referent_and_stored_formal_access() {
        let scalar = StructuralTypeId::new(1).unwrap();
        let types = vec![
            type_decl(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            type_decl(
                2,
                StructuralTypeShape::Reference {
                    referent: scalar,
                    access: StructuralAccess::SharedBorrow,
                },
            ),
        ];
        let shared_parameter = param(0, 1, 2, StructuralAccess::SharedBorrow);
        let write_only_parameter = param(1, 2, 2, StructuralAccess::WriteOnlyBorrow);
        let parameters = vec![shared_parameter, write_only_parameter];

        // Valid Referent and Stored dependencies succeed.
        let valid = provider_lifetime_debts(
            &types,
            &parameters,
            &[
                BoundaryLifetimeDependency::Referent {
                    argument_index: 0,
                    access: StructuralAccess::SharedBorrow,
                },
                BoundaryLifetimeDependency::Stored {
                    argument_index: 0,
                    path: Vec::new(),
                    access: StructuralAccess::SharedBorrow,
                },
            ],
        );
        assert!(valid.is_ok());

        // Out-of-range Referent argument_index fails closed.
        assert!(
            provider_lifetime_debts(
                &types,
                &parameters,
                &[BoundaryLifetimeDependency::Referent {
                    argument_index: 5,
                    access: StructuralAccess::SharedBorrow,
                }],
            )
            .is_err()
        );

        // Owned or mismatched Referent access fails closed.
        assert!(
            provider_lifetime_debts(
                &types,
                &parameters,
                &[BoundaryLifetimeDependency::Referent {
                    argument_index: 0,
                    access: StructuralAccess::MutableBorrow,
                }],
            )
            .is_err()
        );
        assert!(
            provider_lifetime_debts(
                &types,
                &parameters,
                &[BoundaryLifetimeDependency::Referent {
                    argument_index: 0,
                    access: StructuralAccess::Owned,
                }],
            )
            .is_err()
        );

        // Stored dependency reading a WriteOnlyBorrow parameter fails closed.
        assert!(
            provider_lifetime_debts(
                &types,
                &parameters,
                &[BoundaryLifetimeDependency::Stored {
                    argument_index: 1,
                    path: Vec::new(),
                    access: StructuralAccess::SharedBorrow,
                }],
            )
            .is_err()
        );

        // Stored dependency with mismatched access fails closed.
        assert!(
            provider_lifetime_debts(
                &types,
                &parameters,
                &[BoundaryLifetimeDependency::Stored {
                    argument_index: 0,
                    path: Vec::new(),
                    access: StructuralAccess::MutableBorrow,
                }],
            )
            .is_err()
        );
    }
}
