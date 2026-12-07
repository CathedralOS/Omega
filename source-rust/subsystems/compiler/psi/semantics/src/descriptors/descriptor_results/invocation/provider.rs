use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_location;
use terminal_psi::BoundaryReferenceDestination;

pub(crate) fn provider_outputs_cover_writable_slots_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    declaration
        .structural_parameters
        .iter()
        .enumerate()
        .all(|(position, parameter)| {
            let mut slots = Vec::new();
            for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
                let Some(writable) = kind.writable_slots_indexed(
                    types,
                    parameter.place,
                    parameter.structural_type,
                    parameter.access,
                ) else {
                    return false;
                };
                slots.extend(writable);
            }
            let outputs = declaration
                .reference_outputs
                .iter()
                .filter(|output| {
                    output.destination == BoundaryReferenceDestination::Parameter(position as u32)
                })
                .collect::<Vec<_>>();
            slots.len() == outputs.len()
                && slots.iter().all(|slot| {
                    outputs
                        .iter()
                        .filter(|output| {
                            types
                                .descriptor_location(
                                    parameter.place,
                                    parameter.structural_type,
                                    &output.path,
                                    None,
                                )
                                .as_ref()
                                == Some(slot)
                        })
                        .count()
                        == 1
                })
        })
}

pub(crate) fn provider_outputs_cover_writable_slots(
    types: &[StructuralTypeDeclaration],
    declaration: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    declaration
        .structural_parameters
        .iter()
        .enumerate()
        .all(|(position, parameter)| {
            let mut slots = Vec::new();
            for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
                let Some(writable) = kind.writable_slots(
                    types,
                    parameter.place,
                    parameter.structural_type,
                    parameter.access,
                ) else {
                    return false;
                };
                slots.extend(writable);
            }
            let outputs = declaration
                .reference_outputs
                .iter()
                .filter(|output| {
                    output.destination == BoundaryReferenceDestination::Parameter(position as u32)
                })
                .collect::<Vec<_>>();
            slots.len() == outputs.len()
                && slots.iter().all(|slot| {
                    outputs
                        .iter()
                        .filter(|output| {
                            descriptor_location(
                                types,
                                parameter.place,
                                parameter.structural_type,
                                &output.path,
                                None,
                            )
                            .as_ref()
                                == Some(slot)
                        })
                        .count()
                        == 1
                })
        })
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

#[allow(clippy::too_many_arguments)]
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
    if actuals.len() != declaration.structural_parameters.len()
        || slot_kind == DescriptorSlotKind::AccessOrigins
    {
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
        arguments.push(descriptor_location(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        ));
        argument_contents.push(descriptor_contents_query(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        ));
        if write_effect != ProviderWriteEffect::None {
            invalidates_contents |= slot_kind.may_write_indirect_contents(types, root, actual);
        }
    }
    let mut effects = Vec::new();
    for (output_index, output) in declaration.reference_outputs.iter().enumerate() {
        let (place, root_type) = match output.destination {
            BoundaryReferenceDestination::Parameter(position) => {
                let formal = declaration
                    .structural_parameters
                    .get(usize::try_from(position).ok()?)?;
                (formal.place, formal.structural_type)
            }
        };
        let location = descriptor_location(types, place, root_type, &output.path, None)?;
        if !slot_kind
            .owned_slots(types, place, root_type)?
            .contains(&location)
        {
            continue;
        }
        let lifetime_dependencies = crate::references::provider_lifetime_debts(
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
        match output.destination {
            BoundaryReferenceDestination::Parameter(position) => {
                effects.push(DescriptorStoredEffect {
                    parameter: usize::try_from(position).ok()?,
                    steps: location
                        .path
                        .into_iter()
                        .map(DescriptorContentsStep::Address)
                        .collect(),
                    origins,
                })
            }
        }
    }
    let results = if !declaration.result_reference_regions.is_empty() {
        super::public_result_slots(types, slot_kind, declaration, result?.place)?
    } else if let Some(result) = result {
        crate::boundary_result_slots(types, declaration, slot_kind, result).ok()?
    } else {
        Vec::new()
    };
    let result = (!results.is_empty())
        .then(|| crate::descriptor_lifetimes::DescriptorLocation::whole(result.unwrap().place));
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

#[allow(clippy::too_many_arguments)]
pub(crate) fn provider_invocation_with_write_effect_indexed(
    operation: semantic_vocabulary::OperationId,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
    write_effect: ProviderWriteEffect,
) -> Option<DescriptorInvocation> {
    if actuals.len() != declaration.structural_parameters.len()
        || slot_kind == DescriptorSlotKind::AccessOrigins
    {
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
        arguments.push(types.descriptor_location(actual.place, root, &actual.path, None));
        argument_contents.push(super::contents::descriptor_contents_query_indexed(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        ));
        if write_effect != ProviderWriteEffect::None {
            invalidates_contents |=
                slot_kind.may_write_indirect_contents_indexed(types, root, actual);
        }
    }
    let mut effects = Vec::new();
    for (output_index, output) in declaration.reference_outputs.iter().enumerate() {
        let (place, root_type) = match output.destination {
            BoundaryReferenceDestination::Parameter(position) => {
                let formal = declaration
                    .structural_parameters
                    .get(usize::try_from(position).ok()?)?;
                (formal.place, formal.structural_type)
            }
        };
        let location = types.descriptor_location(place, root_type, &output.path, None)?;
        if !slot_kind
            .owned_slots_indexed(types, place, root_type)?
            .contains(&location)
        {
            continue;
        }
        let lifetime_dependencies = crate::references::provider_lifetime_debts(
            types.types(),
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
        match output.destination {
            BoundaryReferenceDestination::Parameter(position) => {
                effects.push(DescriptorStoredEffect {
                    parameter: usize::try_from(position).ok()?,
                    steps: location
                        .path
                        .into_iter()
                        .map(DescriptorContentsStep::Address)
                        .collect(),
                    origins,
                })
            }
        }
    }
    let results = if !declaration.result_reference_regions.is_empty() {
        super::public_result_slots_indexed(types, slot_kind, declaration, result?.place)?
    } else if let Some(result) = result {
        crate::boundary_result_slots(types.types(), declaration, slot_kind, result).ok()?
    } else {
        Vec::new()
    };
    let result = (!results.is_empty())
        .then(|| crate::descriptor_lifetimes::DescriptorLocation::whole(result.unwrap().place));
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
#[allow(clippy::too_many_arguments)]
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
    let result_decl = types.iter().find(|row| row.id == out.structural_type)?;
    let terminal_psi::StructuralTypeShape::Sum { cases } = &result_decl.shape else {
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
            types.iter().any(|row| {
                row.id == ty
                    && matches!(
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
        let fields = case
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect::<Vec<_>>();
        match fields.as_slice() {
            [owner]
                if ready_case.is_none()
                    && owner.field_type.as_structural().is_some_and(|ty| {
                        types.iter().any(|row| {
                            row.id == ty
                                && matches!(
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
            [first, second] if rejected_case.is_none() && is_mutable_byte_view(second) => {
                rejected_case = Some((case.id, first.id, second.id));
            }
            [first, second] if rejected_case.is_none() && is_mutable_byte_view(first) => {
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
        let root = place_type(actual.place)?;
        let tip = crate::runtime_structural_path_tip(types.iter(), root, &actual.path)?;
        if formal.structural_type != tip.id || actual.access != formal.access {
            return None;
        }
        arguments.push(Some(descriptor_location(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        argument_contents.push(Some(descriptor_contents_query(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        let base = match source_position {
            0 => vec![
                DescriptorPathSegment::Case(rejected_id),
                DescriptorPathSegment::Field(args_field),
            ],
            1 => vec![
                DescriptorPathSegment::Case(rejected_id),
                DescriptorPathSegment::Field(retained_field),
            ],
            _ => return None,
        };
        let forward = |tail: Vec<DescriptorPathSegment>| {
            let mut destination = base.clone();
            destination.extend_from_slice(&tail);
            DescriptorResultSlot {
                path: destination,
                origins: vec![DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: tail,
                }],
            }
        };
        let inputs = slot_kind.owned_inventory(types, formal.place, formal.structural_type)?;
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
    let activation_backing = (!stack_sources.is_empty()).then_some(replay::ActivationBacking {
        preparation: declaration.id,
        sources: stack_sources,
        worker_result: BTreeMap::new(),
    });
    let hidden = vec![
        DescriptorPathSegment::Case(ready_id),
        DescriptorPathSegment::Field(owner_field),
        DescriptorPathSegment::UnknownContents,
    ];
    let packet = replay::ProducedContents {
        producer: DescriptorInvocationSite { machine, owner },
        path: hidden.clone(),
        structural_type: owner_type,
        activation_backing,
        lifetime_dependencies: replay::retained_parameter_debts(types, formals.iter().enumerate())?,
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
