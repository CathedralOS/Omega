// Call-site `DescriptorInvocation` construction for direct machine calls and
// public-contract calls.
//
// We match actual arguments against callee signatures, resolve exact locations
// and `DescriptorContentsQuery` entries for each structural argument, record
// indexed inline argument storage in `DescriptorMachine::indexed_call_storage`,
// bind native-address scalar actuals whenever the callee can publish a
// reference, and expand public `ReferenceResultShape` contracts into
// `DescriptorResultSlot` frontiers (`public_result_slots_indexed`). Sibling
// files handle boundary write-effect classification (`boundary.rs`), provider
// calls (`provider.rs`), owned-activation execution owners (`prepared_owner.rs`),
// and private caller storage (`private_parameters.rs`).
//
// Scope boundary: this module constructs per-call-site descriptors and static
// slot/write classifications; propagating origins and invalidations across the
// interprocedural call graph lives in `super::dataflow`.

use super::*;
use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use terminal_psi::BoundaryMachineResult;
use terminal_psi::TerminalDynamicReferenceOrigin;

pub struct DescriptorMachineSignature<'a> {
    pub machine: MachineId, // Callee machine identity placed in `DescriptorInvocationTarget::Machine`.
    pub structural_parameters: &'a [terminal_psi::StructuralParameterDeclaration], // Positional structural formals; must match actual count and access.
    pub result: Option<&'a terminal_psi::StructuralResultDeclaration>, // Declared structural return contract, if any.
}

/// Resolves the descriptor location and contents query for a structural call
/// argument. When an argument projects into an `[erased]` linear custody field
/// (such as `@mutable buffer.live` passed to `borrow_slice_mut`), the erased
/// field itself has no runtime storage slot, so we resolve its enclosing
/// runtime owner prefix to preserve conservative lifetime dependency tracking.
pub(super) fn actual_argument_descriptors(
    types: &StructuralTypeIndex<'_>,
    actual: &StructuralArgument,
    root: StructuralTypeId,
) -> (Option<DescriptorLocation>, Option<DescriptorContentsQuery>) {
    let location = types.descriptor_location(actual.place, root, &actual.path, None);
    let contents = super::contents::descriptor_contents_query_indexed(
        types,
        actual.place,
        root,
        &actual.path,
        None,
    );
    if location.is_some() || contents.is_some() {
        return (location, contents);
    }
    let Some(runtime_prefix) = erased_argument_runtime_prefix(types, root, &actual.path) else {
        return (None, None);
    };
    (
        types.descriptor_location(actual.place, root, runtime_prefix, None),
        super::contents::descriptor_contents_query_indexed(
            types,
            actual.place,
            root,
            runtime_prefix,
            None,
        ),
    )
}

pub(in crate::descriptors::descriptor_results) fn erased_argument_runtime_prefix<'path>(
    types: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
) -> Option<&'path [StructuralPathSegment]> {
    if path.is_empty() {
        return None;
    }
    let mut current_type = root;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for (index, segment) in path.iter().enumerate() {
        let decl = types.find(current_type)?;
        match segment {
            StructuralPathSegment::Referent if case_fields.is_none() => {
                let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                    return None;
                };
                current_type = referent;
            }
            StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }
                if case_fields.is_none() =>
            {
                current_type = match decl.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
            }
            StructuralPathSegment::Case(case_id) if case_fields.is_none() => {
                let cases = decl.shape.sum_cases()?;
                let case = exactly_one(cases.iter(), |candidate| candidate.id == *case_id)?;
                case_fields = Some(case.fields.as_slice());
            }
            StructuralPathSegment::Field(field_identity) => {
                let fields: &[terminal_psi::StructuralFieldDeclaration] = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &decl.shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = exactly_one(fields.iter(), |candidate| {
                    candidate.identity == *field_identity
                })?;
                if field.relevance.is_erased() {
                    let mut tail_type = match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(id) => Some(id),
                        terminal_psi::StructuralFieldType::Erased { .. } => None,
                        _ => None,
                    };
                    for tail_segment in &path[index + 1..] {
                        let StructuralPathSegment::Field(next_identity) = tail_segment else {
                            return None;
                        };
                        let next_decl = types.find(tail_type?)?;
                        let next_fields = match &next_decl.shape {
                            terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                                fields.as_slice()
                            }
                            _ => return None,
                        };
                        let next_field = exactly_one(next_fields.iter(), |candidate| {
                            candidate.identity == *next_identity
                        })?;
                        tail_type = match next_field.field_type {
                            terminal_psi::StructuralFieldType::Structural(id) => Some(id),
                            _ => None,
                        };
                    }
                    return Some(&path[..index]);
                }
                let terminal_psi::StructuralFieldType::Structural(next_type) = field.field_type
                else {
                    return None;
                };
                current_type = next_type;
            }
            _ => return None,
        }
    }
    None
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
    let types = StructuralTypeIndex::new(types);
    machine_invocation_for_signature_indexed(
        owner,
        &types,
        slot_kind,
        callee,
        actuals,
        result,
        actual_root_types,
    )
}

pub fn machine_invocation_for_signature_indexed(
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
        let (location, contents) = actual_argument_descriptors(types, actual, root);
        arguments.push(location);
        argument_contents.push(contents);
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
    pub(crate) fn indexed_argument_storage(
        &self,
        types: &StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        argument: &StructuralArgument,
    ) -> Result<Option<(DescriptorLocation, Projection)>, &'static str> {
        let Some(index) = argument
            .path
            .iter()
            .position(|step| step.runtime_index().is_some())
        else {
            return Ok(None);
        };
        let root_type = *self
            .place_types
            .get(&argument.place)
            .ok_or("indexed argument has no declared type")?;
        let descriptor = types
            .descriptor_location(argument.place, root_type, &argument.path[..index], None)
            .ok_or("indexed argument has no exact descriptor prefix")?;
        Ok(Some((
            descriptor,
            Projection::new(&argument.path[index..]).at(position),
        )))
    }

    /// A borrowed inline argument supplies its evaluated address to the
    /// callee. A descriptor argument supplies the payload it carries instead.
    pub fn capture_indexed_arguments(
        &mut self,
        types: &StructuralTypeIndex<'_>,
        position: DescriptorPosition,
        call: &DescriptorInvocation,
        arguments: &[StructuralArgument],
        parameters: &[terminal_psi::StructuralParameterDeclaration],
    ) -> Option<()> {
        if call.arguments.len() != arguments.len() || arguments.len() != parameters.len() {
            return None;
        }
        for (index, (argument, parameter)) in arguments.iter().zip(parameters).enumerate() {
            if call.arguments[index].is_some()
                || parameter.access == StructuralAccess::Owned
                || dataflow::engine::carries_backing(
                    &types.unique(parameter.structural_type)?.shape,
                )
            {
                continue;
            }
            if let Some(storage) = self
                .indexed_argument_storage(types, position, argument)
                .ok()?
                && self
                    .indexed_call_storage
                    .insert((call.owner, index), storage)
                    .is_some()
            {
                return None;
            }
        }
        Some(())
    }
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
        address_origin: impl FnMut(ValueId) -> crate::storage::native_borrows::NativeAddressOrigin<S>,
        tracks_native_addresses: bool,
    ) -> Option<()> {
        let types = StructuralTypeIndex::new(types);
        self.bind_native_address_arguments_indexed(
            call,
            &types,
            position,
            structural_parameters,
            result,
            scalar_bindings,
            address_origin,
            tracks_native_addresses,
        )
    }

    fn bind_native_address_arguments_indexed<S: std::borrow::Borrow<StructuralArgument>>(
        &self,
        call: &mut DescriptorInvocation,
        types: &StructuralTypeIndex<'_>,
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
        let needs_native_addresses = tracks_native_addresses
            || result.is_some_and(|result| {
                terminal_psi::structural_type_contains_reference_by(
                    |id| types.find(id),
                    result.structural_type,
                )
            })
            || structural_parameters.iter().any(|formal| {
                matches!(
                    formal.access,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                ) && terminal_psi::structural_type_contains_reference_by(
                    |id| types.find(id),
                    formal.structural_type,
                )
            });
        if needs_native_addresses {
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
    let types = StructuralTypeIndex::new(types);
    public_invocation_indexed(
        operation,
        &types,
        slot_kind,
        slot,
        realizations,
        actuals,
        result,
        place_types,
    )
}

pub fn public_invocation_indexed(
    operation: semantic_vocabulary::OperationId,
    types: &StructuralTypeIndex<'_>,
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

fn public_invocation_at_indexed(
    owner: DescriptorInvocationOwner,
    types: &StructuralTypeIndex<'_>,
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
        let (location, contents) = actual_argument_descriptors(types, actual, root);
        arguments.push(location);
        argument_contents.push(contents);
        if !invalidates_contents {
            invalidates_contents =
                slot_kind.may_write_indirect_contents_indexed(types, root, actual);
        }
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
    let types = StructuralTypeIndex::new(types);
    public_result_slots_indexed(&types, slot_kind, slot, place)
}

pub(crate) fn public_result_slots_indexed(
    types: &StructuralTypeIndex<'_>,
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
    let mut no_borrowed_inputs: Option<bool> = None;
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
            if !tip_is_shared_byte_view {
                return None;
            }
            let formals_have_no_borrows = *no_borrowed_inputs.get_or_insert_with(|| {
                (0..slot.structural_parameter_count()).all(|index| {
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
                })
            });
            if formals_have_no_borrows {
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

fn public_input_origin_indexed(
    types: &StructuralTypeIndex<'_>,
    formal: StructuralTypeId,
    parameter: usize,
    scratch_place: PlaceId,
    source_path: &[StructuralPathSegment],
) -> Option<DescriptorStoredOrigin> {
    let path = crate::reference_source_storage_path(types, formal, source_path);
    let mut supplying = None;
    for position in (0..=path.len()).rev() {
        let prefix = &path[..position];
        let next_is_referent = path.get(position) == Some(&StructuralPathSegment::Referent);
        if position == 0 && !next_is_referent {
            continue;
        }
        let shape = crate::runtime_structural_path_tip(types, formal, prefix);
        let stored_view = !prefix.is_empty()
            && (shape
                .as_ref()
                .is_some_and(|row| types.is_descriptor(row.id))
                || crate::runtime_structural_field(types, formal, prefix)
                    .and_then(|field| field.field_type.byte_sequence_carrier())
                    .is_some_and(|carrier| carrier.is_borrowed()));
        let pointer_crossing = next_is_referent
            && shape
                .as_ref()
                .is_some_and(|row| matches!(row.shape, StructuralTypeShape::Reference { .. }));
        if stored_view || pointer_crossing {
            supplying = Some((position, position + usize::from(pointer_crossing)));
            break;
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
    let types = StructuralTypeIndex::new(types);
    writable_descriptor_slots_indexed(&types, place_types, actual, slot_kind)
}

pub fn writable_descriptor_slots_indexed(
    types: &StructuralTypeIndex<'_>,
    place_types: &FlatIdMap<PlaceId, semantic_vocabulary::StructuralTypeId>,
    actual: &terminal_psi::StructuralArgument,
    slot_kind: DescriptorSlotKind,
) -> Option<Vec<DescriptorLocation>> {
    let ty = *place_types.get(&actual.place)?;
    let selected = types.descriptor_location(actual.place, ty, &actual.path, None);
    let inventory = slot_kind.inventory_indexed(types, actual.place, ty)?;
    // A whole owned argument moves its hidden loans with it. A borrowed
    // argument or an unknown referent cannot establish that transfer.
    if !inventory.unknown_contents.is_empty() {
        if actual.access != StructuralAccess::Owned
            || selected.is_none()
            || inventory
                .unknown_contents
                .iter()
                .any(|packet| packet.kind != UnknownContentsKind::Value)
        {
            return None;
        }
        let argument_type = crate::runtime_structural_path_tip(types, ty, &actual.path)?;
        if argument_type.is_copyable() {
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
