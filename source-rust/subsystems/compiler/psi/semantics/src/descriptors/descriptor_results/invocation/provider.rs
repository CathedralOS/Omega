// Support for descriptor_results::invocation: verifies provider reference-output coverage and builds descriptor invocations for provider and standalone owned-activation prepare calls.

use super::*;
use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use terminal_psi::BoundaryReferenceDestination;

struct WritableSlot<'a> {
    path: &'a [DescriptorPathSegment], // Borrowed slot path within one structural parameter.
    covered: bool, // Flipped once when a matching `reference_outputs` row consumes this slot.
}

// All locations for this parameter share a root. Keep only borrowed paths and
// consume each one once, even when references and views arrive in separate runs.
fn parameter_outputs_cover_slots(
    slots: &mut [WritableSlot<'_>],
    outputs: impl Iterator<Item = Option<DescriptorLocation>>,
) -> bool {
    // Duplicate writable paths across the References and Views walks would make
    // one-to-one output coverage ambiguous, so fail closed.
    if !slots.is_sorted_by(|left, right| left.path < right.path) {
        slots.sort_unstable_by_key(|slot| slot.path);
        if slots.windows(2).any(|pair| pair[0].path == pair[1].path) {
            return false;
        }
    }
    let mut matched = 0;
    for output in outputs {
        let Some(location) = output else {
            return false;
        };
        let Some(next) = slots.get(matched) else {
            return false;
        };
        let index = if next.path == location.path {
            matched
        } else if let Ok(index) =
            slots.binary_search_by_key(&location.path.as_slice(), |slot| slot.path)
        {
            index
        } else {
            return false;
        };
        if slots[index].covered {
            return false;
        }
        slots[index].covered = true;
        matched += 1;
    }
    matched == slots.len()
}

pub(crate) fn provider_outputs_cover_writable_slots_indexed(
    types: &StructuralTypeIndex<'_>,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    let mut slots = Vec::with_capacity(declaration.reference_outputs.len());
    for (position, parameter) in declaration.structural_parameters.iter().enumerate() {
        slots.clear();
        for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
            let visited = kind.visit_writable_paths_indexed(
                types,
                parameter.structural_type,
                parameter.access,
                |path, unknown| {
                    if unknown.is_some() || slots.len() == declaration.reference_outputs.len() {
                        return None;
                    }
                    slots.push(WritableSlot {
                        path,
                        covered: false,
                    });
                    Some(())
                },
            );
            if visited.is_none() {
                return false;
            }
        }
        let target = BoundaryReferenceDestination::Parameter(position as u32);
        let outputs = declaration
            .reference_outputs
            .iter()
            .filter(|output| output.destination == target)
            .map(|output| {
                types.descriptor_location(
                    parameter.place,
                    parameter.structural_type,
                    &output.path,
                    None,
                )
            });
        if !parameter_outputs_cover_slots(&mut slots, outputs) {
            return false;
        }
    }
    true
}

pub(crate) fn provider_outputs_cover_writable_slots(
    types: &[StructuralTypeDeclaration],
    declaration: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    if declaration.structural_parameters.is_empty() {
        return true;
    }
    let type_index = StructuralTypeIndex::new(types);
    provider_outputs_cover_writable_slots_indexed(&type_index, declaration)
}

pub fn provider_invocation(
    operation: semantic_vocabulary::OperationId,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    provider_invocation_with_write_effect(
        operation,
        types,
        slot_kind,
        declaration,
        actuals,
        result,
        |place| place_types.get(&place).copied(),
        ProviderWriteEffect::Opaque,
    )
}

pub fn provider_invocation_indexed(
    operation: semantic_vocabulary::OperationId,
    types: &StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    provider_invocation_with_write_effect_indexed(
        operation,
        types,
        slot_kind,
        declaration,
        actuals,
        result,
        |place| place_types.get(&place).copied(),
        ProviderWriteEffect::Opaque,
    )
}

fn provider_shape_matches(
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
) -> bool {
    slot_kind != DescriptorSlotKind::AccessOrigins
        && actuals.len() == declaration.structural_parameters.len()
        && (declaration.result_reference_regions.is_empty() || result.is_some())
}

pub(crate) fn provider_invocation_with_write_effect(
    operation: semantic_vocabulary::OperationId,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
    write_effect: ProviderWriteEffect,
) -> Option<DescriptorInvocation> {
    if !provider_shape_matches(slot_kind, declaration, actuals, result) {
        return None;
    }
    let type_index = StructuralTypeIndex::new(types);
    provider_invocation_with_write_effect_indexed(
        operation,
        &type_index,
        slot_kind,
        declaration,
        actuals,
        result,
        place_type,
        write_effect,
    )
}

pub(crate) fn provider_invocation_with_write_effect_indexed(
    operation: semantic_vocabulary::OperationId,
    types: &StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
    write_effect: ProviderWriteEffect,
) -> Option<DescriptorInvocation> {
    if !provider_shape_matches(slot_kind, declaration, actuals, result) {
        return None;
    }
    let mut arguments = Vec::with_capacity(actuals.len());
    let mut argument_contents = Vec::with_capacity(actuals.len());
    let mut invalidates_contents = false;
    for (actual, formal) in actuals.iter().zip(&declaration.structural_parameters) {
        if actual.access != formal.access {
            return None;
        }
        let root = place_type(actual.place)?;
        let (location, contents) =
            super::invocation::actual_argument_descriptors(types, actual, root);
        arguments.push(location);
        argument_contents.push(contents);
        if !invalidates_contents && write_effect != ProviderWriteEffect::None {
            invalidates_contents =
                slot_kind.may_write_indirect_contents_indexed(types, root, actual);
        }
    }
    let mut effects = Vec::new();
    for (output_index, output) in declaration.reference_outputs.iter().enumerate() {
        let BoundaryReferenceDestination::Parameter(position) = output.destination;
        let parameter = usize::try_from(position).ok()?;
        let formal = declaration
            .structural_parameters
            .get(parameter)
            .filter(|formal| formal.position == position)?;
        let location =
            types.descriptor_location(formal.place, formal.structural_type, &output.path, None)?;
        if !slot_kind.contains_owned_slot_indexed(types, formal.structural_type, &location.path)? {
            continue;
        }
        let lifetime_dependencies =
            crate::references::boundary_results::provider_lifetime_debts_indexed(
                types,
                &declaration.structural_parameters,
                &output.dependencies,
            )
            .ok()?;
        let origins = vec![DescriptorStoredOrigin::Provider(DescriptorProviderOrigin {
            boundary: declaration.id,
            output: DescriptorProviderOutput::Stored(u32::try_from(output_index).ok()?),
            invocations: Vec::new(),
            projection: Projection::new(&[]),
            lifetime_dependencies,
            is_access_view: false,
        })];
        effects.push(DescriptorStoredEffect {
            parameter,
            steps: location
                .path
                .into_iter()
                .map(DescriptorContentsStep::Address)
                .collect(),
            origins,
        });
    }
    let results = if !declaration.result_reference_regions.is_empty() {
        super::public_result_slots_indexed(types, slot_kind, declaration, result?.place)?
    } else if let Some(result) = result {
        crate::references::boundary_results::boundary_result_slots_indexed(
            types,
            declaration,
            slot_kind,
            result,
        )
        .ok()?
    } else {
        Vec::new()
    };
    let result = result
        .filter(|_| !results.is_empty())
        .map(|result| DescriptorLocation::whole(result.place));
    Some(DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner: DescriptorInvocationOwner::Operation(operation),
        target: DescriptorInvocationTarget::Provider {
            results,
            effects,
            invalidates_contents,
            write_effect,
        },
        arguments,
        argument_contents,
        result,
    })
}

/// Descriptor-flow invocation for a checked `|activation|::prepare` boundary
/// call inside an optimization unit (where only the structural type catalog
/// and boundary declarations are in scope).
///
/// The `Rejected` case forwards its `arguments` and `retained` inputs intact;
/// the `Ready` case carries the borrowing-opaque owner backed by `retained`.
pub fn owned_activation_prepare_invocation(
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    let type_index = StructuralTypeIndex::new(types);
    owned_activation_prepare_invocation_indexed(
        machine,
        operation,
        &type_index,
        slot_kind,
        declaration,
        actuals,
        result,
        place_type,
    )
}

pub fn owned_activation_prepare_invocation_indexed(
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
    type_index: &StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    if !matches!(
        declaration.declaration.as_ref().map(|head| head.execution),
        Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::Prepare
        ))
    ) || slot_kind == DescriptorSlotKind::AccessOrigins
    {
        return None;
    }
    let out = result?;
    let terminal_psi::BoundaryMachineResult::Structural(expected) = &declaration.result else {
        return None;
    };
    if out.structural_type != expected.structural_type
        || out.multiplicity != expected.multiplicity
        || actuals.len() != declaration.structural_parameters.len()
        || declaration.parameter_order.len() != 2
    {
        return None;
    }
    let structural_positions =
        declaration
            .parameter_order
            .iter()
            .enumerate()
            .filter_map(|(position, kind)| {
                (*kind == terminal_psi::BoundaryParameterKind::Structural).then_some(position)
            });
    if structural_positions.clone().count() != declaration.structural_parameters.len() {
        return None;
    }
    let result_declaration = type_index.find(out.structural_type)?;
    let terminal_psi::StructuralTypeShape::Sum { cases } = &result_declaration.shape else {
        return None;
    };
    let is_mutable_byte_view = |field: &terminal_psi::StructuralFieldDeclaration| {
        if matches!(
            field.field_type.byte_sequence_carrier(),
            Some(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::MutableBorrow)
            })
        ) {
            return true;
        }
        field.field_type.as_structural().is_some_and(|ty| {
            type_index.find(ty).is_some_and(|row| {
                matches!(
                    row.shape,
                    terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::MutableBorrow)
                        }
                    )
                )
            })
        })
    };
    let mut ready_case = None;
    let mut rejected_case = None;
    for case in cases {
        let mut non_erased = case
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased());
        match (non_erased.next(), non_erased.next(), non_erased.next()) {
            (Some(owner), None, None)
                if ready_case.is_none()
                    && owner.field_type.as_structural().is_some_and(|ty| {
                        type_index.find(ty).is_some_and(|row| {
                            matches!(
                                row.shape,
                                terminal_psi::StructuralTypeShape::BorrowingOpaque {
                                    lifetime_count
                                } if lifetime_count.get() == 1
                            )
                        })
                    }) =>
            {
                ready_case = Some((case.id, owner.id, owner.field_type.as_structural()?));
            }
            (Some(first), Some(second), None)
                if rejected_case.is_none() && is_mutable_byte_view(second) =>
            {
                rejected_case = Some((case.id, first.id, second.id));
            }
            (Some(first), Some(second), None)
                if rejected_case.is_none() && is_mutable_byte_view(first) =>
            {
                rejected_case = Some((case.id, second.id, first.id));
            }
            _ => return None,
        }
    }
    let (ready_id, owner_field, owner_type) = ready_case?;
    let (rejected_id, args_field, retained_field) = rejected_case?;
    let formals = &declaration.structural_parameters;
    let mut arguments = Vec::with_capacity(formals.len());
    let mut argument_contents = Vec::with_capacity(formals.len());
    let mut results = Vec::new();
    let mut contents = Vec::new();
    for (position, ((actual, formal), source_position)) in actuals
        .iter()
        .zip(formals)
        .zip(structural_positions)
        .enumerate()
    {
        if actual.access != formal.access {
            return None;
        }
        let root = place_type(actual.place)?;
        let tip = crate::runtime_structural_path_tip(type_index, root, &actual.path)?;
        if formal.structural_type != tip.id {
            return None;
        }
        arguments.push(Some(type_index.descriptor_location(
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        argument_contents.push(Some(super::contents::descriptor_contents_query_indexed(
            type_index,
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        let base = match source_position {
            0 => [
                DescriptorPathSegment::Case(rejected_id),
                DescriptorPathSegment::Field(args_field),
            ],
            1 => [
                DescriptorPathSegment::Case(rejected_id),
                DescriptorPathSegment::Field(retained_field),
            ],
            _ => return None,
        };
        let forward = |tail: Vec<DescriptorPathSegment>| {
            let mut destination = Vec::with_capacity(base.len() + tail.len());
            destination.extend_from_slice(&base);
            destination.extend_from_slice(&tail);
            DescriptorResultSlot {
                path: destination,
                origins: vec![DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: tail,
                }],
            }
        };
        let inputs =
            slot_kind.owned_inventory_indexed(type_index, formal.place, formal.structural_type)?;
        results.extend(inputs.slots.into_iter().map(|slot| forward(slot.path)));
        contents.extend(
            inputs
                .unknown_contents
                .into_iter()
                .map(|slot| forward(slot.location.path)),
        );
    }
    let owner = DescriptorInvocationOwner::Operation(operation);
    let mut stack_sources = Vec::new();
    if slot_kind.tracks_views() {
        stack_sources.push(DescriptorStoredOrigin::IncomingSlot {
            position: formals.len().checked_sub(1)?,
            path: Vec::new(),
        });
    }
    let activation_backing = (!stack_sources.is_empty()).then_some(dataflow::ActivationBacking {
        preparation: declaration.id,
        sources: stack_sources,
        worker_result: Default::default(),
    });
    let hidden = vec![
        DescriptorPathSegment::Case(ready_id),
        DescriptorPathSegment::Field(owner_field),
        DescriptorPathSegment::UnknownContents,
    ];
    let packet = dataflow::ProducedContents {
        producer: DescriptorInvocationSite { machine, owner },
        path: hidden.clone(),
        structural_type: owner_type,
        activation_backing,
        lifetime_dependencies: dataflow::retained_parameter_debts_indexed(
            type_index,
            formals.iter().enumerate(),
        )?,
    };
    contents.push(DescriptorResultSlot {
        path: hidden,
        origins: vec![DescriptorStoredOrigin::ProducedContents(packet)],
    });
    Some(DescriptorInvocation {
        owner,
        arguments,
        argument_contents,
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        target: DescriptorInvocationTarget::Public {
            effects_machine: None,
            realizations: Vec::new(),
            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
            results,
            contents,
            invalidates_contents: false,
        },
        result: Some(DescriptorLocation::whole(out.place)),
    })
}

#[test]
fn provider_coverage_requires_one_distinct_output_per_writable_path() {
    let covers = |indices: &[u64], outputs: &[u64]| {
        let paths = indices
            .iter()
            .map(|&index| [DescriptorPathSegment::FixedIndex(index)])
            .collect::<Vec<_>>();
        let mut slots = paths
            .iter()
            .map(|path| WritableSlot {
                path,
                covered: false,
            })
            .collect::<Vec<_>>();
        let locations = outputs.iter().map(|&index| {
            Some(DescriptorLocation {
                root: PlaceId::new(1).unwrap(),
                path: vec![DescriptorPathSegment::FixedIndex(index)],
            })
        });
        parameter_outputs_cover_slots(&mut slots, locations)
    };
    assert!(covers(&[], &[]));
    assert!(covers(&[20, 10, 30], &[30, 10, 20]));
    assert!(!covers(&[20, 10, 10], &[10, 20, 30]));
    assert!(!covers(&[10, 20], &[20, 20]));
    assert!(!covers(&[10, 20], &[10]));
    assert!(!covers(&[10], &[10, 20]));
}
