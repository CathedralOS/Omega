use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_location;
use terminal_psi::BoundaryMachineResult;
use terminal_psi::TerminalDynamicReferenceOrigin;

pub struct DescriptorMachineSignature<'a> {
    pub machine: MachineId,
    pub structural_parameters: &'a [terminal_psi::StructuralParameterDeclaration],
    pub result: Option<&'a terminal_psi::StructuralResultDeclaration>,
}

pub(crate) fn machine_invocation(
    owner: DescriptorInvocationOwner,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    callee: &TerminalMachine,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    actual_root_types: impl IntoIterator<Item = Option<StructuralTypeId>>,
) -> Option<DescriptorInvocation> {
    machine_invocation_for_signature_indexed(
        owner,
        types,
        slot_kind,
        DescriptorMachineSignature {
            machine: callee.id,
            structural_parameters: &callee.structural_parameters,
            result: callee.result.structural(),
        },
        actuals,
        result,
        actual_root_types,
    )
}

pub fn machine_invocation_for_signature(
    owner: DescriptorInvocationOwner,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    callee: DescriptorMachineSignature<'_>,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    actual_root_types: impl IntoIterator<Item = Option<StructuralTypeId>>,
) -> Option<DescriptorInvocation> {
    if callee.structural_parameters.len() != actuals.len() {
        return None;
    }
    let mut arguments = Vec::with_capacity(actuals.len());
    let mut argument_contents = Vec::with_capacity(actuals.len());
    let mut actual_root_types = actual_root_types.into_iter();
    for (actual, formal) in actuals.iter().zip(callee.structural_parameters) {
        if actual.access != formal.access {
            return None;
        }
        let root = actual_root_types.next()??;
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
    }
    if actual_root_types.next().is_some() {
        return None;
    }
    let result = result.filter(|result| {
        slot_kind.tracks_returned_value(types, result.place, result.structural_type)
    });
    if let Some(result) = result {
        let expected = callee.result?;
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
            || result.qualifications != expected.qualifications
            || !expected
                .projected_qualifications
                .iter()
                .all(|row| result.projected_qualifications.contains(row))
        {
            return None;
        }
    }
    Some(DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Machine(callee.machine),
        arguments,
        argument_contents,
        result: result.map(|result| DescriptorLocation::whole(result.place)),
    })
}

fn machine_invocation_for_signature_indexed(
    owner: DescriptorInvocationOwner,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    callee: DescriptorMachineSignature<'_>,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    actual_root_types: impl IntoIterator<Item = Option<StructuralTypeId>>,
) -> Option<DescriptorInvocation> {
    if callee.structural_parameters.len() != actuals.len() {
        return None;
    }
    let mut arguments = Vec::with_capacity(actuals.len());
    let mut argument_contents = Vec::with_capacity(actuals.len());
    let mut actual_root_types = actual_root_types.into_iter();
    for (actual, formal) in actuals.iter().zip(callee.structural_parameters) {
        if actual.access != formal.access {
            return None;
        }
        let root = actual_root_types.next()??;
        arguments.push(types.descriptor_location(actual.place, root, &actual.path, None));
        argument_contents.push(super::contents::descriptor_contents_query_indexed(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        ));
    }
    if actual_root_types.next().is_some() {
        return None;
    }
    let result = result.filter(|result| {
        slot_kind.tracks_returned_value_indexed(types, result.place, result.structural_type)
    });
    if let Some(result) = result {
        let expected = callee.result?;
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
            || result.qualifications != expected.qualifications
            || !expected
                .projected_qualifications
                .iter()
                .all(|row| result.projected_qualifications.contains(row))
        {
            return None;
        }
    }
    Some(DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Machine(callee.machine),
        arguments,
        argument_contents,
        result: result.map(|result| DescriptorLocation::whole(result.place)),
    })
}

impl DescriptorMachine {
    /// Record the backing of scalar actuals when the callee can publish a
    /// reference through its result or a writable structural parameter.
    pub fn bind_native_address_arguments<S: std::borrow::Borrow<StructuralArgument>>(
        &self,
        call: &mut DescriptorInvocation,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: Option<&terminal_psi::StructuralOperationResult>,
        scalar_bindings: impl IntoIterator<Item = (ValueId, ValueId)>,
        mut address_origin: impl FnMut(
            ValueId,
        )
            -> crate::storage::native_borrows::NativeAddressOrigin<S>,
        tracks_native_addresses: bool,
    ) -> Option<()> {
        let returns_reference = result.is_some_and(|result| {
            terminal_psi::structural_type_contains_reference(types, result.structural_type)
        });
        let writes_reference = structural_parameters.iter().any(|formal| {
            matches!(
                formal.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) && terminal_psi::structural_type_contains_reference(types, formal.structural_type)
        });
        if returns_reference || writes_reference || tracks_native_addresses {
            for (formal, actual) in scalar_bindings {
                let origin = address_origin(actual);
                call.native_address_arguments.push(
                    self.native_address_actual(
                        types,
                        position,
                        formal,
                        origin
                            .observed_sources()
                            .map(|(at, source)| (at, source.borrow())),
                        origin.exact,
                        origin.parameters.clone(),
                        origin.opaque,
                    )?,
                );
            }
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_native_address_arguments_indexed<S: std::borrow::Borrow<StructuralArgument>>(
        &self,
        call: &mut DescriptorInvocation,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: Option<&terminal_psi::StructuralOperationResult>,
        scalar_bindings: impl IntoIterator<Item = (ValueId, ValueId)>,
        mut address_origin: impl FnMut(
            ValueId,
        )
            -> crate::storage::native_borrows::NativeAddressOrigin<S>,
        tracks_native_addresses: bool,
    ) -> Option<()> {
        let returns_reference = result.is_some_and(|result| {
            terminal_psi::structural_type_contains_reference_by(
                |id| types.find(id),
                result.structural_type,
            )
        });
        let writes_reference = structural_parameters.iter().any(|formal| {
            matches!(
                formal.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) && terminal_psi::structural_type_contains_reference_by(
                |id| types.find(id),
                formal.structural_type,
            )
        });
        if returns_reference || writes_reference || tracks_native_addresses {
            for (formal, actual) in scalar_bindings {
                let origin = address_origin(actual);
                call.native_address_arguments.push(
                    self.native_address_actual_indexed(
                        types,
                        position,
                        formal,
                        origin
                            .observed_sources()
                            .map(|(at, source)| (at, source.borrow())),
                        origin.exact,
                        origin.parameters.clone(),
                        origin.opaque,
                    )?,
                );
            }
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_terminal_native_addresses(
        &self,
        tracks_native_addresses: bool,
        call: &mut DescriptorInvocation,
        module: &TerminalModule,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        caller: &TerminalMachine,
        callee: &TerminalMachine,
        position: DescriptorPosition,
        arguments: &[ValueId],
        result: Option<&terminal_psi::StructuralOperationResult>,
    ) -> Option<()> {
        self.bind_native_address_arguments_indexed(
            call,
            types,
            position,
            &callee.structural_parameters,
            result,
            callee
                .parameters
                .iter()
                .map(|formal| formal.id)
                .zip(arguments.iter().copied()),
            |actual| crate::storage::native_borrows::address_origin(module, caller, actual),
            tracks_native_addresses,
        )
    }

    // A call that never returns can still read or write its arguments.
    // Both call forms use the shared signature checks and retain the
    // complete parameter list and supplied arguments at the pre-call cut.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn direct_invocation(
        &self,
        tracks_native_addresses: bool,
        caller: &TerminalMachine,
        position: DescriptorPosition,
        module: &TerminalModule,
        types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
        callee: &TerminalMachine,
        slot_kind: DescriptorSlotKind,
        site: semantic_vocabulary::InvocationSite,
        inputs: terminal_psi::ModuleInvocationInputs<'_>,
        result: Option<&terminal_psi::StructuralOperationResult>,
        selector: impl Fn(ValueId) -> Option<ScalarTerm>,
    ) -> Option<DescriptorInvocation> {
        if callee.id != inputs.callee || callee.parameters.len() != inputs.arguments.len() {
            return None;
        }
        let owner = match site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                DescriptorInvocationOwner::Operation(operation)
            }
            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
                DescriptorInvocationOwner::InvokeNoNormal(edge)
            }
            _ => return None,
        };
        // A witness can retain only the checked header of a non-returning
        // callee. Its arguments are still observed at the terminal edge,
        // but there is no callee body from which to infer writes.
        let mut call = if matches!(owner, DescriptorInvocationOwner::InvokeNoNormal(_))
            && callee.blocks.is_empty()
        {
            let header = crate::requirement_reference_result_for_machine(
                &module.types.structural_types,
                callee,
            )
            .ok()??;
            public_invocation_at_indexed(
                owner,
                types,
                slot_kind,
                &header,
                Vec::new(),
                inputs.structural_arguments,
                result,
                |place| self.place_types.get(&place).copied(),
            )?
        } else {
            machine_invocation(
                owner,
                types,
                slot_kind,
                callee,
                inputs.structural_arguments,
                result,
                inputs
                    .structural_arguments
                    .iter()
                    .map(|actual| self.place_types.get(&actual.place).copied()),
            )?
        };
        self.bind_terminal_native_addresses(
            tracks_native_addresses,
            &mut call,
            module,
            types,
            caller,
            callee,
            position,
            inputs.arguments,
            result,
        )?;
        call.scalar_arguments = descriptor_scalar_arguments(
            callee
                .parameters
                .iter()
                .map(|formal| (formal.id, formal.scalar_type)),
            inputs.arguments,
            selector,
        );
        Some(call)
    }
}

pub fn public_invocation(
    operation: semantic_vocabulary::OperationId,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    realizations: Vec<MachineId>,
    actuals: &[terminal_psi::StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    public_invocation_at(
        DescriptorInvocationOwner::Operation(operation),
        types,
        slot_kind,
        slot,
        realizations,
        actuals,
        result,
        |place| place_types.get(&place).copied(),
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn public_invocation_indexed(
    operation: semantic_vocabulary::OperationId,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    realizations: Vec<MachineId>,
    actuals: &[terminal_psi::StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    public_invocation_at_indexed(
        DescriptorInvocationOwner::Operation(operation),
        types,
        slot_kind,
        slot,
        realizations,
        actuals,
        result,
        |place| place_types.get(&place).copied(),
    )
}

fn public_invocation_at(
    owner: DescriptorInvocationOwner,
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    realizations: Vec<MachineId>,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    if actuals.len() != slot.structural_parameter_count() {
        return None;
    }
    let mut arguments = Vec::with_capacity(actuals.len());
    let mut argument_contents = Vec::with_capacity(actuals.len());
    let mut invalidates_contents = false;
    for (index, actual) in actuals.iter().enumerate() {
        let (_, access) = slot.structural_parameter(index)?;
        if actual.access != access {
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
        invalidates_contents |= slot_kind.may_write_indirect_contents(types, root, actual);
    }
    let mut results = Vec::new();
    if let Some(result) = result {
        let declared_result = slot.result();
        let BoundaryMachineResult::Structural(expected) = declared_result.as_ref() else {
            return None;
        };
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
            || result.qualifications != expected.qualifications
            || result.projected_qualifications != expected.projected_qualifications
        {
            return None;
        }
        results = public_result_slots(types, slot_kind, slot, result.place)?;
    } else if matches!(owner, DescriptorInvocationOwner::Operation(_))
        && matches!(slot.result().as_ref(), BoundaryMachineResult::Structural(_))
    {
        return None;
    }
    Some(DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Public {
            effects_machine: None,
            realizations,
            extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
            results,
            contents: Vec::new(),
            invalidates_contents,
        },
        arguments,
        argument_contents,
        result: result.map(|result| {
            crate::descriptors::descriptor_lifetimes::DescriptorLocation::whole(result.place)
        }),
    })
}

#[allow(clippy::too_many_arguments)]
fn public_invocation_at_indexed(
    owner: DescriptorInvocationOwner,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    realizations: Vec<MachineId>,
    actuals: &[StructuralArgument],
    result: Option<&terminal_psi::StructuralOperationResult>,
    place_type: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> Option<DescriptorInvocation> {
    if actuals.len() != slot.structural_parameter_count() {
        return None;
    }
    let mut arguments = Vec::with_capacity(actuals.len());
    let mut argument_contents = Vec::with_capacity(actuals.len());
    let mut invalidates_contents = false;
    for (index, actual) in actuals.iter().enumerate() {
        let (_, access) = slot.structural_parameter(index)?;
        if actual.access != access {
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
        invalidates_contents |= slot_kind.may_write_indirect_contents_indexed(types, root, actual);
    }
    let mut results = Vec::new();
    if let Some(result) = result {
        let declared_result = slot.result();
        let BoundaryMachineResult::Structural(expected) = declared_result.as_ref() else {
            return None;
        };
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
            || result.qualifications != expected.qualifications
            || result.projected_qualifications != expected.projected_qualifications
        {
            return None;
        }
        results = public_result_slots_indexed(types, slot_kind, slot, result.place)?;
    } else if matches!(owner, DescriptorInvocationOwner::Operation(_))
        && matches!(slot.result().as_ref(), BoundaryMachineResult::Structural(_))
    {
        return None;
    }
    Some(DescriptorInvocation {
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        owner,
        target: DescriptorInvocationTarget::Public {
            effects_machine: None,
            realizations,
            extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
            results,
            contents: Vec::new(),
            invalidates_contents,
        },
        arguments,
        argument_contents,
        result: result.map(|result| {
            crate::descriptors::descriptor_lifetimes::DescriptorLocation::whole(result.place)
        }),
    })
}

pub(crate) fn public_result_slots(
    types: &[StructuralTypeDeclaration],
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    place: PlaceId,
) -> Option<Vec<DescriptorResultSlot>> {
    let declared_result = slot.result();
    let BoundaryMachineResult::Structural(result) = declared_result.as_ref() else {
        return Some(Vec::new());
    };
    let mut results = Vec::new();
    let leaves = crate::borrowed_result_leaves(
        types.iter(),
        result.structural_type,
        result.multiplicity,
        slot.maximum_reference_leaves(),
    )
    .ok()?;
    for leaf in leaves {
        let selected_kind = matches!(
            (&leaf.kind, slot_kind),
            (
                crate::BorrowedResultLeafKind::View,
                DescriptorSlotKind::Views | DescriptorSlotKind::BorrowedStorage
            ) | (
                crate::BorrowedResultLeafKind::LifetimeRetainer,
                DescriptorSlotKind::BorrowedStorage
            ) | (
                crate::BorrowedResultLeafKind::Reference(_),
                DescriptorSlotKind::References
                    | DescriptorSlotKind::BorrowedStorage
                    | DescriptorSlotKind::AccessOrigins,
            )
        );
        if !selected_kind {
            continue;
        }
        let leaf_kind = leaf.kind;
        let path = leaf.path;
        let tip_is_shared_byte_view = matches!(leaf_kind, crate::BorrowedResultLeafKind::View)
            && crate::runtime_structural_path_tip(types.iter(), result.structural_type, &path)
                .is_some_and(|tip| {
                    matches!(
                        tip.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            }
                        )
                    )
                });
        let leaf = descriptor_location(types, place, result.structural_type, &path, None)?;
        let mut origins = Vec::new();
        for region in slot.reference_regions(&path) {
            let region = region.ok()?;
            let destination =
                descriptor_location(types, place, result.structural_type, &region.path, None)?;
            if destination.path != leaf.path {
                continue;
            }
            let index = match region.origin {
                TerminalDynamicReferenceOrigin::Parameter { argument_index } => argument_index,
                TerminalDynamicReferenceOrigin::Invocation { carrier_type } => {
                    let projection = Projection::declared_reference_region(&region.source_path);
                    origins.push(DescriptorStoredOrigin::Invocation {
                        carrier_type,
                        projection,
                    });
                    continue;
                }
            };
            let parameter = usize::try_from(index).ok()?;
            let (formal, _) = slot.structural_parameter(parameter)?;
            origins.push(public_input_origin(
                types,
                formal,
                parameter,
                place,
                &region.source_path,
            )?);
        }
        if origins.is_empty() {
            let no_borrowed_inputs = (0..slot.structural_parameter_count()).all(|index| {
                slot.structural_parameter(index)
                    .is_some_and(|(formal, access)| {
                        access == terminal_psi::StructuralAccess::Owned
                            && crate::borrowed_result_leaves(
                                types.iter(),
                                formal,
                                terminal_psi::StructuralMultiplicity::Unrestricted,
                                0,
                            )
                            .is_ok()
                    })
            });
            if tip_is_shared_byte_view && no_borrowed_inputs {
                origins.push(DescriptorStoredOrigin::Empty);
            } else {
                return None;
            }
        }
        results.push(DescriptorResultSlot {
            path: leaf.path,
            origins,
        });
    }
    Some(results)
}

pub(crate) fn public_result_slots_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    slot_kind: DescriptorSlotKind,
    slot: &impl terminal_psi::ReferenceResultShape,
    place: PlaceId,
) -> Option<Vec<DescriptorResultSlot>> {
    let declared_result = slot.result();
    let BoundaryMachineResult::Structural(result) = declared_result.as_ref() else {
        return Some(Vec::new());
    };
    let mut results = Vec::new();
    let leaves =
        crate::references::reference_origins::borrowed_leaves::borrowed_result_leaves_indexed(
            types,
            result.structural_type,
            result.multiplicity,
            slot.maximum_reference_leaves(),
        )
        .ok()?;
    for leaf in leaves {
        let selected_kind = matches!(
            (&leaf.kind, slot_kind),
            (
                crate::BorrowedResultLeafKind::View,
                DescriptorSlotKind::Views | DescriptorSlotKind::BorrowedStorage
            ) | (
                crate::BorrowedResultLeafKind::LifetimeRetainer,
                DescriptorSlotKind::BorrowedStorage
            ) | (
                crate::BorrowedResultLeafKind::Reference(_),
                DescriptorSlotKind::References
                    | DescriptorSlotKind::BorrowedStorage
                    | DescriptorSlotKind::AccessOrigins,
            )
        );
        if !selected_kind {
            continue;
        }
        let leaf_kind = leaf.kind;
        let path = leaf.path;
        let tip_is_shared_byte_view = matches!(leaf_kind, crate::BorrowedResultLeafKind::View)
            && crate::runtime_structural_path_tip(types, result.structural_type, &path)
                .is_some_and(|tip| {
                    matches!(
                        tip.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            }
                        )
                    )
                });
        let leaf = types.descriptor_location(place, result.structural_type, &path, None)?;
        let mut origins = Vec::new();
        for region in slot.reference_regions(&path) {
            let region = region.ok()?;
            let destination =
                types.descriptor_location(place, result.structural_type, &region.path, None)?;
            if destination.path != leaf.path {
                continue;
            }
            let index = match region.origin {
                TerminalDynamicReferenceOrigin::Parameter { argument_index } => argument_index,
                TerminalDynamicReferenceOrigin::Invocation { carrier_type } => {
                    let projection = Projection::declared_reference_region(&region.source_path);
                    origins.push(DescriptorStoredOrigin::Invocation {
                        carrier_type,
                        projection,
                    });
                    continue;
                }
            };
            let parameter = usize::try_from(index).ok()?;
            let (formal, _) = slot.structural_parameter(parameter)?;
            origins.push(public_input_origin_indexed(
                types,
                formal,
                parameter,
                place,
                &region.source_path,
            )?);
        }
        if origins.is_empty() {
            let no_borrowed_inputs = (0..slot.structural_parameter_count()).all(|index| {
                slot.structural_parameter(index)
                    .is_some_and(|(formal, access)| {
                        access == terminal_psi::StructuralAccess::Owned
                            && crate::references::reference_origins::borrowed_leaves::borrowed_result_leaves_indexed(
                                types,
                                formal,
                                terminal_psi::StructuralMultiplicity::Unrestricted,
                                0,
                            )
                            .is_ok()
                    })
            });
            if tip_is_shared_byte_view && no_borrowed_inputs {
                origins.push(DescriptorStoredOrigin::Empty);
            } else {
                return None;
            }
        }
        results.push(DescriptorResultSlot {
            path: leaf.path,
            origins,
        });
    }
    Some(results)
}

fn public_input_origin(
    types: &[StructuralTypeDeclaration],
    formal: StructuralTypeId,
    parameter: usize,
    scratch_place: PlaceId,
    source_path: &[StructuralPathSegment],
) -> Option<DescriptorStoredOrigin> {
    let path = crate::reference_source_storage_path(types.iter(), formal, source_path);
    let mut supplying = None;
    for position in 0..=path.len() {
        let prefix = &path[..position];
        let shape = crate::runtime_structural_path_tip(types.iter(), formal, prefix);
        let stored_view = !prefix.is_empty()
            && (shape
                .as_ref()
                .is_some_and(|row| is_descriptor(types.iter(), row.id))
                || crate::runtime_structural_field(types.iter(), formal, prefix)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .is_some_and(|carrier| carrier.is_borrowed()));
        let pointer_crossing = shape
            .as_ref()
            .is_some_and(|row| matches!(row.shape, StructuralTypeShape::Reference { .. }))
            && path.get(position) == Some(&StructuralPathSegment::Referent);
        if stored_view || pointer_crossing {
            supplying = Some((position, position + usize::from(pointer_crossing)));
        }
    }
    let suffix = supplying.map_or(path, |(_, suffix)| &path[suffix..]);
    let mut projection = Projection::new(suffix);
    projection.forget_address();
    match supplying {
        Some((prefix, _)) => {
            let selected =
                descriptor_location(types, scratch_place, formal, &path[..prefix], None)?;
            Some(DescriptorStoredOrigin::IncomingContents {
                position: parameter,
                steps: selected
                    .path
                    .into_iter()
                    .map(DescriptorContentsStep::Address)
                    .collect(),
                projection,
            })
        }
        None => Some(DescriptorStoredOrigin::Parameter {
            position: parameter,
            projection,
        }),
    }
}

fn public_input_origin_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    formal: StructuralTypeId,
    parameter: usize,
    scratch_place: PlaceId,
    source_path: &[StructuralPathSegment],
) -> Option<DescriptorStoredOrigin> {
    let path = crate::reference_source_storage_path(types, formal, source_path);
    let mut supplying = None;
    for position in 0..=path.len() {
        let prefix = &path[..position];
        let shape = crate::runtime_structural_path_tip(types, formal, prefix);
        let stored_view = !prefix.is_empty()
            && (shape
                .as_ref()
                .is_some_and(|row| types.is_descriptor(row.id))
                || crate::runtime_structural_field(types, formal, prefix)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .is_some_and(|carrier| carrier.is_borrowed()));
        let pointer_crossing = shape
            .as_ref()
            .is_some_and(|row| matches!(row.shape, StructuralTypeShape::Reference { .. }))
            && path.get(position) == Some(&StructuralPathSegment::Referent);
        if stored_view || pointer_crossing {
            supplying = Some((position, position + usize::from(pointer_crossing)));
        }
    }
    let suffix = supplying.map_or(path, |(_, suffix)| &path[suffix..]);
    let mut projection = Projection::new(suffix);
    projection.forget_address();
    match supplying {
        Some((prefix, _)) => {
            let selected =
                types.descriptor_location(scratch_place, formal, &path[..prefix], None)?;
            Some(DescriptorStoredOrigin::IncomingContents {
                position: parameter,
                steps: selected
                    .path
                    .into_iter()
                    .map(DescriptorContentsStep::Address)
                    .collect(),
                projection,
            })
        }
        None => Some(DescriptorStoredOrigin::Parameter {
            position: parameter,
            projection,
        }),
    }
}

pub fn writable_descriptor_slots(
    types: &[StructuralTypeDeclaration],
    place_types: &FlatIdMap<PlaceId, semantic_vocabulary::StructuralTypeId>,
    actual: &terminal_psi::StructuralArgument,
    slot_kind: DescriptorSlotKind,
) -> Option<Vec<DescriptorLocation>> {
    let ty = *place_types.get(&actual.place)?;
    let selected = descriptor_location(types, actual.place, ty, &actual.path, None);
    let inventory = slot_kind.inventory(types, actual.place, ty)?;
    // A whole owned argument moves its hidden loans with it. A borrowed
    // argument or an unknown referent cannot establish that transfer.
    if !inventory.unknown_contents.is_empty() {
        let argument_type = crate::runtime_structural_path_tip(types.iter(), ty, &actual.path)?;
        if actual.access != StructuralAccess::Owned
            || selected.is_none()
            || argument_type.is_copyable()
            || inventory
                .unknown_contents
                .iter()
                .any(|packet| packet.kind != UnknownContentsKind::Value)
        {
            return None;
        }
    }
    Some(
        inventory
            .into_observations()
            .filter(|slot| {
                !slot.path.is_empty()
                    && selected
                        .as_ref()
                        .is_none_or(|selected| selected.contains(slot))
            })
            .collect(),
    )
}

pub(crate) fn writable_descriptor_slots_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    place_types: &FlatIdMap<PlaceId, semantic_vocabulary::StructuralTypeId>,
    actual: &terminal_psi::StructuralArgument,
    slot_kind: DescriptorSlotKind,
) -> Option<Vec<DescriptorLocation>> {
    let ty = *place_types.get(&actual.place)?;
    let selected = types.descriptor_location(actual.place, ty, &actual.path, None);
    let inventory = slot_kind.inventory_indexed(types, actual.place, ty)?;
    if !inventory.unknown_contents.is_empty() {
        let argument_type = crate::runtime_structural_path_tip(types, ty, &actual.path)?;
        if actual.access != StructuralAccess::Owned
            || selected.is_none()
            || argument_type.is_copyable()
            || inventory
                .unknown_contents
                .iter()
                .any(|packet| packet.kind != UnknownContentsKind::Value)
        {
            return None;
        }
    }
    Some(
        inventory
            .into_observations()
            .filter(|slot| {
                !slot.path.is_empty()
                    && selected
                        .as_ref()
                        .is_none_or(|selected| selected.contains(slot))
            })
            .collect(),
    )
}

#[cfg(test)]
#[test]
fn moving_an_opaque_owner_invalidates_the_loans_inside_that_value() {
    let ty = StructuralTypeId::new(1).unwrap();
    let home = PlaceId::new(1).unwrap();
    let mut types = [StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty,
        identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        owns_linear_claim: true,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Linear,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::BorrowingOpaque {
            lifetime_count: std::num::NonZeroU32::MIN,
        },
        scalar_restriction: None,
    }];
    let places = FlatIdMap::from([(home, ty)]);
    let mut argument = StructuralArgument {
        place: home,
        path: Vec::new(),
        access: StructuralAccess::Owned,
    };
    let kind = DescriptorSlotKind::References;
    let hidden = DescriptorLocation {
        root: home,
        path: vec![DescriptorPathSegment::UnknownContents],
    };
    assert_eq!(
        writable_descriptor_slots(&types, &places, &argument, kind),
        Some(vec![hidden])
    );
    argument.access = StructuralAccess::MutableBorrow;
    assert!(writable_descriptor_slots(&types, &places, &argument, kind).is_none());
    argument.access = StructuralAccess::Owned;
    types[0].multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    types[0].owns_linear_claim = false;
    assert!(writable_descriptor_slots(&types, &places, &argument, kind).is_none());
}
