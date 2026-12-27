// We validate storage-facing operations during wire ingress: access references, native
// borrows (`BorrowAt` and `UpgradeMutability`), reference establishment and release,
// hardware-array loans (GDT, FX state, task/segment descriptor operations), and shared
// field-store carrier resolution. Specialized operation families live in sibling submodules:
// `byte_sequences`, `element_views`, `structural_fields`, and `structural_transfers`.

// These checks verify declared carrier shapes, access modes, qualification preservation, and
// conserved-content rules from the wire tables. Flow-sensitive case establishment and affine
// availability across blocks are checked separately in `case_path_foundations`.

use super::super::{structural_place_type, validate_structural_path_in};
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::{
    IntegerSign, IntegerType, PlaceId, ScalarType, StructuralFieldId, StructuralPlaceKind,
    StructuralTypeId,
};

pub(crate) mod byte_sequences;
pub(crate) mod element_views;
pub(crate) mod structural_fields;
pub(crate) mod structural_transfers;
use self::structural_fields::declared_memberships;
use super::super::scalar_fields::{
    validate_primitive_reference_presentation, validate_storage_interpretation,
};
pub(crate) use byte_sequences::*;
pub(crate) use element_views::*;
pub(crate) use structural_fields::*;
pub(crate) use structural_transfers::*;
use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralFieldType, StructuralMultiplicity, StructuralPathSegment, StructuralTypeShape,
    TerminalMachine, is_static_structural_scalar_store_path, is_structural_scalar_store_path,
};
use terminal_semantics::{
    ModuleAnalyses, StructuralDeclarations, access_reference_correspondence, arrival_parameter,
    arrival_parameter_canonical, borrowed_primitive_projection_declaration,
    projected_field_declaration, reference_preserves_ancestor_qualifications,
    reference_source_projection_accessible, reference_source_projection_compatible,
    reference_source_storage_path, resident_reference_plan, runtime_structural_field,
    scalar_field_store_preserves_content, scalar_field_store_preserves_domain_content,
    store_preserves_content, structural_memberships_disjoint_from_write,
};

fn reference_store_carrier<'path>(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    destination: PlaceId,
    path: &'path [StructuralPathSegment],
    field: StructuralFieldId,
    canonical_ids: bool,
) -> Option<(StructuralTypeId, &'path [StructuralPathSegment])> {
    let types = analyses.types();
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)?;
    let suffix = &path[crossing + 1..];
    let structural_type = structural_place_type(machine, destination)?;
    let member = projected_field_declaration(types, structural_type, path, field)?;
    let preserves = |whole: &[_], projected: &[_]| {
        if whole.is_empty() && projected.is_empty() {
            return true;
        }
        let mut written = Vec::with_capacity(path.len() + 1);
        written.extend_from_slice(path);
        written.push(StructuralPathSegment::Field(member.identity));
        structural_memberships_disjoint_from_write(whole, projected, &written)
    };
    let (multiplicity, access) = if let Some(parameter) = machine.structural_parameter(destination)
    {
        if !preserves(
            &parameter.qualifications,
            &parameter.projected_qualifications,
        ) {
            return None;
        }
        (parameter.multiplicity, parameter.access)
    } else {
        let result = match machine
            .structural_place(destination)
            .map(|place| place.kind)
        {
            Some(StructuralPlaceKind::OperationResult { producer, .. }) => machine
                .operation(producer)
                .and_then(|operation| operation.result.structural())
                .filter(|result| {
                    result.place == destination
                        && result.structural_type == structural_type
                        && preserves(&result.qualifications, &result.projected_qualifications)
                        && result.claims.is_empty()
                }),
            _ => None,
        }
        .or_else(|| {
            (!canonical_ids).then(|| {
                machine
                    .operations()
                    .filter_map(|operation| operation.result.structural())
                    .find(|result| {
                        result.place == destination
                            && result.structural_type == structural_type
                            && preserves(&result.qualifications, &result.projected_qualifications)
                            && result.claims.is_empty()
                    })
            })?
        })?;
        (result.multiplicity, StructuralAccess::Owned)
    };
    if !reference_source_projection_accessible(
        types,
        structural_type,
        multiplicity,
        access,
        path,
        StructuralAccess::WriteOnlyBorrow,
    ) {
        return None;
    }
    let StructuralTypeShape::Reference {
        referent,
        access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
    } = types
        .find_declaration(
            validate_structural_path_in(analyses, structural_type, &path[..crossing]).ok()?,
        )?
        .shape
    else {
        return None;
    };
    types.find_declaration(referent).map(|_| (referent, suffix))
}

fn owned_store_carrier(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    destination: PlaceId,
    path: &[StructuralPathSegment],
    canonical_ids: bool,
) -> Option<StructuralTypeId> {
    let parameter = if canonical_ids {
        arrival_parameter_canonical(machine, destination)
    } else {
        arrival_parameter(machine, destination)
    };
    let (structural_type, multiplicity) = if let Some(parameter) = parameter {
        if parameter.access != StructuralAccess::Owned
            || !parameter.qualifications.is_empty()
            || !parameter.projected_qualifications.is_empty()
        {
            return None;
        }
        (parameter.structural_type, parameter.multiplicity)
    } else {
        let StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } = machine.structural_place(destination)?.kind
        else {
            return None;
        };
        let result = if canonical_ids {
            machine.operation(producer)?.result.structural()?
        } else {
            let mut producers = machine
                .operations()
                .filter(|operation| operation.id == producer);
            let result = producers.next()?.result.structural()?;
            if producers.next().is_some() {
                return None;
            }
            result
        };
        if result.place != destination || result.structural_type != structural_type {
            return None;
        }
        (structural_type, result.multiplicity)
    };
    reference_source_projection_accessible(
        analyses.types(),
        structural_type,
        multiplicity,
        StructuralAccess::Owned,
        path,
        StructuralAccess::WriteOnlyBorrow,
    )
    .then_some(structural_type)
}

pub(crate) fn validate_unsigned_result(
    operation: &Operation,
    bits: u16,
    malformed_label: &'static str,
) -> Result<(), CodecError> {
    let expected =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).expect("valid width"));
    if !operation
        .result
        .scalar()
        .is_some_and(|result| result.scalar_type == expected)
    {
        return malformed(malformed_label);
    }
    Ok(())
}

pub(crate) fn validate_establish_access_reference(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::EstablishAccessReference { source, resident } = &operation.kind else {
        unreachable!("dispatched validate_establish_access_reference")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("placed establishment requires a structural reference result");
    };
    let Some(source_type) = structural_place_type(machine, source.place) else {
        return malformed("placed establishment source is unknown");
    };
    let source_type = validate_structural_path_in(analyses, source_type, &source.path)?;
    if result.multiplicity != StructuralMultiplicity::Affine
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.claims.is_empty()
    {
        return malformed("placed establishment cannot introduce owned content or qualifications");
    }
    if let Some(resident) = resident {
        return resident_reference_plan(
            module,
            source_type,
            result.structural_type,
            source.access,
            *resident,
        )
        .map(|_| ())
        .map_err(CodecError::MalformedStructuralFoundation);
    }
    if let Err(reason) =
        access_reference_correspondence(module, source_type, result.structural_type, source.access)
    {
        return Err(CodecError::AccessRamCorrespondence(reason.into()));
    }
    Ok(())
}

pub(crate) fn validate_native_borrow(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let scalar_type = |value| {
        terminal_semantics::ValueTypes::value_type(scalar_index, value).or_else(|| {
            machine
                .result
                .scalar_ref()
                .filter(|result| result.id == value)
                .map(|result| result.scalar_type)
        })
    };
    let Some(result) = operation.result.structural() else {
        return malformed("native borrow requires a structural result");
    };
    let Some(destination) = analyses
        .types()
        .find_declaration(result.structural_type)
        .map(|ty| &ty.shape)
    else {
        return malformed("native borrow result type is undeclared");
    };
    use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};
    if result.multiplicity != terminal_psi::StructuralMultiplicity::Affine
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.additional_input_qualifications.is_empty()
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
    {
        return malformed("native borrow requires an affine unqualified descriptor without claims");
    }
    if let OperationKind::BorrowAt {
        address,
        element_count: Some(element_count),
    } = &operation.kind
    {
        let unsigned_count =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a supported integer type");
        if destination.native_slice_access().is_none()
            || scalar_type(*address) != Some(ScalarType::Integer(unsigned_count))
            || scalar_type(*element_count) != Some(ScalarType::Integer(unsigned_count))
        {
            return malformed(
                "native slice borrow requires a base address and element count of type u64 and a borrowed slice result",
            );
        }
    } else if let OperationKind::BorrowAt {
        address,
        element_count: None,
    } = &operation.kind
    {
        if !matches!(
            destination,
            StructuralTypeShape::Reference {
                access: SharedBorrow | MutableBorrow,
                ..
            }
        ) || !matches!(scalar_type(*address), Some(ScalarType::Integer(ty)) if ty.is_address())
        {
            return malformed(
                "native borrow requires an address and a shared or mutable reference result",
            );
        }
    } else if let OperationKind::UpgradeMutability { source } = &operation.kind {
        if terminal_semantics::mutability_upgrade_source(
            machine,
            &module.types.structural_types,
            source,
            destination,
        )
        .is_none()
        {
            return malformed(
                "mutability upgrade requires a shared borrow of the same referent or view geometry",
            );
        }
    } else {
        unreachable!("dispatched native borrow");
    }
    Ok(())
}

pub(crate) fn validate_establish_reference(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let OperationKind::EstablishReference { source, storage } = &operation.kind else {
        unreachable!("dispatched validate_establish_reference")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("reference establishment requires a structural result");
    };
    let Some(StructuralTypeShape::Reference { access, .. }) = types
        .find_declaration(result.structural_type)
        .map(|row| &row.shape)
    else {
        return malformed("reference establishment requires a reference carrier type");
    };
    let Some(source_type) = structural_place_type(machine, source.place) else {
        return malformed("reference establishment source is unknown");
    };
    let source_path = reference_source_storage_path(types, source_type, &source.path);
    validate_primitive_reference_presentation(
        analyses,
        machine,
        source.place,
        source_path,
        *access,
    )?;
    if let Some(storage) = storage {
        terminal_semantics::validate_reference_view_source(module, machine, source.place)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        if storage.window_end.is_none() {
            let producer = scalar_index.unique_scalar_operation(storage.byte_offset);
            if !producer.is_some_and(|producer| {
                terminal_semantics::reference_view_offset_is_zero(producer, storage.byte_offset)
            }) {
                return malformed("reference storage view requires its captured zero offset");
            }
        }
    }
    let compatible = match storage {
        Some(storage) if storage.window_end.is_some() => {
            let value_types = |id| {
                terminal_semantics::ValueTypes::value_type(scalar_index, id).or_else(|| {
                    machine
                        .result
                        .scalar_ref()
                        .filter(|result| result.id == id)
                        .map(|result| result.scalar_type)
                })
            };
            terminal_semantics::reference_byte_window_goal(
                module,
                source_type,
                operation,
                value_types,
            )
            .map_err(CodecError::MalformedStructuralFoundation)?;
            validate_storage_interpretation(
                analyses,
                validate_structural_path_in(analyses, source_type, source_path)?,
                result.structural_type,
                *access,
            )?;
            true
        }
        Some(storage)
            if matches!(
                source_path.last(),
                Some(StructuralPathSegment::FixedRange { .. })
            ) =>
        {
            let (_, prefix) = source_path.split_last().expect("matched range");
            let array = validate_structural_path_in(analyses, source_type, prefix)?;
            validate_storage_interpretation(analyses, array, result.structural_type, *access)?;
            terminal_semantics::reference_view_compatible(
                module,
                source_type,
                source_path,
                result.structural_type,
                storage.stored_scalar,
            )
            .map_err(CodecError::MalformedStructuralFoundation)?
        }
        Some(_) => {
            let observed = (*access == StructuralAccess::SharedBorrow)
                .then(|| {
                    borrowed_primitive_projection_declaration(types, source_type, source_path, None)
                })
                .flatten();
            let presentation = match observed {
                Some(observed) => observed,
                None => validate_structural_path_in(analyses, source_type, source_path)?,
            };
            validate_storage_interpretation(
                analyses,
                presentation,
                result.structural_type,
                *access,
            )?;
            // A field's displayed type can be wider than its stored codec.
            // Keep the original coordinates when measuring its backing.
            terminal_semantics::reference_formation_view_compatible(
                module,
                machine,
                operation,
                source_type,
                source_path,
            )
            .map_err(CodecError::MalformedStructuralFoundation)?
        }
        None => terminal_semantics::shared_direct_byte_descriptor_source(
            module,
            machine,
            source,
            result.structural_type,
        )
        .unwrap_or_else(|| {
            reference_source_projection_compatible(
                types,
                source_type,
                source_path,
                result.structural_type,
            )
        }),
    };
    let ancestors_preserved = *access == StructuralAccess::SharedBorrow
        || declared_memberships(machine, source.place, canonical_ids).is_some_and(
            |(whole, projected)| {
                ((whole.is_empty() && projected.is_empty())
                    || reference_preserves_ancestor_qualifications(
                        types,
                        module.types.structural_domains.iter(),
                        &module.identities,
                        whole,
                        projected,
                        source_path,
                        *access,
                    ))
                    && (machine.content_entry_claims.is_empty()
                        || store_preserves_content(
                            types,
                            module.types.structural_domains.iter(),
                            &module.identities,
                            source_type,
                            source.place,
                            machine
                                .content_entry_claims
                                .iter()
                                .filter(|claim| claim.input.segments.len() < source_path.len()),
                            source_path,
                        ))
            },
        );
    if !ancestors_preserved {
        return malformed("reference establishment cannot preserve source ancestor obligations");
    }
    if !compatible {
        return malformed("reference establishment has incompatible source storage geometry");
    }
    // A shared reference can be copied while each copy keeps its loan.
    // Exclusive references still require a single affine descriptor.
    let valid_multiplicity = result.multiplicity == StructuralMultiplicity::Affine
        || result.multiplicity == StructuralMultiplicity::Unrestricted
            && *access == StructuralAccess::SharedBorrow
            && terminal_semantics::is_copyable_carrier(types, result.structural_type);
    if !valid_multiplicity
        || !result.qualifications.is_empty()
        || !result.claims.is_empty()
        || *access != source.access
        || source.access == StructuralAccess::Owned
    {
        return malformed("reference establishment has inconsistent carrier ownership or access");
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn validate_release_reference(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    validate_release_reference_in(analyses, machine, operation, false)
}

pub(crate) fn validate_release_reference_in(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let OperationKind::ReleaseReference { source, path } = &operation.kind else {
        unreachable!("dispatched validate_release_reference")
    };
    let Some(source_type) = structural_place_type(machine, *source) else {
        return malformed("reference release source is absent");
    };
    let owner = if canonical_ids {
        terminal_semantics::structural_argument_source_canonical(machine, *source, 0)
    } else {
        terminal_semantics::structural_argument_source(machine, *source, 0)
    };
    if operation.result != OperationResult::Unit
        || !owner.is_some_and(|owner| owner.access == StructuralAccess::Owned)
        || path.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return malformed("reference release requires an owned descriptor path and Unit result");
    }
    if terminal_semantics::inline_descriptor_type(analyses.types(), source_type, path).is_none() {
        return malformed("reference release requires a borrowed descriptor");
    }
    Ok(())
}

fn field_store_carrier<'path>(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    destination: PlaceId,
    path: &'path [StructuralPathSegment],
    field: StructuralFieldId,
    canonical_ids: bool,
) -> Result<(StructuralTypeId, &'path [StructuralPathSegment]), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let preserves = |root, whole: &[_], projected: &[_]| {
        if whole.is_empty() && projected.is_empty() {
            return projected_field_declaration(types, root, path, field).is_some();
        }
        scalar_field_store_preserves_domain_content(
            types,
            module.types.structural_domains.iter(),
            &module.identities,
            root,
            whole,
            projected,
            path,
            field,
        )
    };
    let reference =
        reference_store_carrier(analyses, machine, destination, path, field, canonical_ids);
    let destination_type = if let Some((referent, _)) = reference {
        referent
    } else if let Some(parameter) = machine.structural_parameter(destination) {
        if !matches!(
            parameter.access,
            StructuralAccess::Owned
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
        ) || !preserves(
            parameter.structural_type,
            &parameter.qualifications,
            &parameter.projected_qualifications,
        ) {
            return malformed("structural field store cannot preserve destination custody");
        }
        parameter.structural_type
    } else {
        let local_result = machine
            .producing_operation(destination)
            .and_then(|(producer, _)| producer.result.structural())
            .filter(|result| result.place == destination)
            .or_else(|| {
                (!canonical_ids).then(|| {
                    machine
                        .operations()
                        .filter_map(|producer| producer.result.structural())
                        .find(|result| result.place == destination)
                })?
            });
        let Some(result) = local_result else {
            return malformed("structural field store destination has no record home");
        };
        if !preserves(
            result.structural_type,
            &result.qualifications,
            &result.projected_qualifications,
        ) {
            return malformed("structural field store has invalid local custody");
        }
        result.structural_type
    };
    let Some(content_root) = structural_place_type(machine, destination) else {
        return malformed("structural field store has no declared content root");
    };
    let content_ok = if machine.content_entry_claims.is_empty() {
        projected_field_declaration(types, content_root, path, field).is_some()
    } else {
        scalar_field_store_preserves_content(
            types,
            module.types.structural_domains.iter(),
            &module.identities,
            content_root,
            destination,
            machine.content_entry_claims.iter(),
            path,
            field,
        )
    };
    if !content_ok {
        return malformed("structural scalar field store changes conserved content");
    }
    let carrier_path = reference.map_or(path, |(_, suffix)| suffix);
    if !is_structural_scalar_store_path(carrier_path) {
        return malformed("structural field store has invalid destination custody");
    }
    Ok((destination_type, carrier_path))
}

pub(crate) fn validate_global_descriptor_table(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::GlobalDescriptorTable {
        service,
        operation: action,
        source,
    } = &operation.kind
    else {
        return malformed("descriptor-table validator received another operation");
    };
    let writes = action.writes_operand();
    let access_matches = if writes {
        matches!(
            source.access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        )
    } else {
        matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
    };
    if operation.result != OperationResult::Unit
        || !super::super::has_service(module, *service)
        || !access_matches
    {
        return malformed(
            "descriptor-table operation requires Unit, service authority, and the declared byte borrow",
        );
    }
    validate_hardware_array_loan(analyses, machine, source, writes, 8, 10, canonical_ids)
}

pub(crate) fn validate_fx_state(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let OperationKind::FxState {
        operation: action,
        source,
    } = &operation.kind
    else {
        return malformed("fx-state validator received another operation");
    };
    let writes = action.writes_operand();
    let access_matches = if writes {
        matches!(
            source.access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        )
    } else {
        matches!(
            source.access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        )
    };
    if operation.result != OperationResult::Unit || !access_matches {
        return malformed(
            "fx-state operation requires Unit and the declared 512-byte buffer borrow",
        );
    }
    validate_hardware_array_loan(analyses, machine, source, writes, 8, 512, canonical_ids)
}

pub(crate) fn validate_hardware_array_loan(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    source: &terminal_psi::StructuralArgument,
    writes: bool,
    bits: u16,
    extent: u64,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let types = analyses.types();
    let root = structural_place_type(machine, source.place).ok_or(
        CodecError::MalformedStructuralFoundation(
            "descriptor-table operand has no declared storage",
        ),
    )?;
    let preserves = |whole: &[_], projected: &[_]| {
        !writes
            || (whole.is_empty() && projected.is_empty())
            || structural_memberships_disjoint_from_write(whole, projected, &source.path)
    };
    let parameter = if canonical_ids {
        arrival_parameter_canonical(machine, source.place)
    } else {
        arrival_parameter(machine, source.place)
    };
    let (multiplicity, access) = if let Some(parameter) = parameter {
        if !preserves(
            &parameter.qualifications,
            &parameter.projected_qualifications,
        ) {
            return malformed(
                "descriptor-table store cannot preserve a predicate on the overwritten bytes",
            );
        }
        (parameter.multiplicity, parameter.access)
    } else {
        let result = match machine
            .structural_place(source.place)
            .map(|place| place.kind)
        {
            Some(StructuralPlaceKind::OperationResult { producer, .. }) => machine
                .operation(producer)
                .and_then(|row| row.result.structural())
                .filter(|result| result.place == source.place && result.structural_type == root),
            _ => None,
        }
        .or_else(|| {
            (!canonical_ids).then(|| {
                machine
                    .operations()
                    .filter_map(|row| row.result.structural())
                    .find(|result| result.place == source.place && result.structural_type == root)
            })?
        })
        .ok_or(CodecError::MalformedStructuralFoundation(
            "descriptor-table operand has no retained producer",
        ))?;
        if !preserves(&result.qualifications, &result.projected_qualifications)
            || (writes && !result.claims.is_empty())
        {
            return malformed(
                "descriptor-table store cannot overwrite retained content obligations",
            );
        }
        (result.multiplicity, StructuralAccess::Owned)
    };
    if writes
        && !machine.content_entry_claims.is_empty()
        && !store_preserves_content(
            types,
            module.types.structural_domains.iter(),
            &module.identities,
            root,
            source.place,
            machine.content_entry_claims.iter(),
            &source.path,
        )
    {
        return malformed("descriptor-table store changes conserved content");
    }
    if !terminal_semantics::descriptor_source_projection_accessible(
        types,
        root,
        multiplicity,
        access,
        &source.path,
        source.access,
    ) {
        return malformed("descriptor-table byte borrow exceeds its source access");
    }
    if writes
        && runtime_structural_field(types, root, &source.path)
            .is_some_and(|field| !field.field_type.byte_predicates().is_empty())
    {
        return malformed("descriptor-table store cannot preserve a predicate on its byte field");
    }
    let selected = validate_structural_path_in(analyses, root, &source.path)?;
    let declaration =
        types
            .find_declaration(selected)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "descriptor-table byte array declaration is absent",
            ))?;
    let plain = |declaration: &terminal_psi::StructuralTypeDeclaration| {
        declaration.quotient_carrier.is_none()
            && declaration.scalar_restriction.is_none()
            && !declaration.owns_linear_claim
    };
    let exact_bytes = plain(declaration)
        && match &declaration.shape {
            StructuralTypeShape::ByteSequence(
                ByteSequenceCarrier::BoundedOwned { capacity }
                | ByteSequenceCarrier::BoundedView { capacity, .. },
            ) => bits == 8 && *capacity == extent,
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if *length == extent => types.find_declaration(*element).is_some_and(|element| {
                plain(element)
                    && matches!(
                        element.shape,
                        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                            if !integer.is_address()
                                && integer.bits() == Some(bits)
                                && integer.sign() == IntegerSign::Unsigned
                    )
            }),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        };
    if !exact_bytes {
        return malformed(if bits == 8 && extent == 10 {
            "descriptor-table operand must be an exact unqualified ten-byte array"
        } else {
            "hardware operand must be an exact unqualified array of the declared element width and extent"
        });
    }
    Ok(())
}

pub(crate) fn validate_descriptor_operation(
    analyses: &ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    scalar_index: &terminal_semantics::MachineScalarIndex<'_>,
    canonical_ids: bool,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let scalar_type = |value| {
        terminal_semantics::ValueTypes::value_type(scalar_index, value).or_else(|| {
            machine
                .result
                .scalar_ref()
                .filter(|result| result.id == value)
                .map(|result| result.scalar_type)
        })
    };
    let unsigned = |bits| {
        ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, bits).expect("fixed scalar width"),
        )
    };
    let (service, result_bits) = if let OperationKind::ReadTaskRegister { service }
    | OperationKind::ReadSegmentSelector { service, .. } =
        &operation.kind
    {
        (*service, 16)
    } else if let OperationKind::ReloadSegmentDescriptors {
        service,
        entries,
        gdt,
        selector,
        scratch,
        ..
    } = &operation.kind
    {
        if !(1..=8192).contains(entries)
            || gdt.access != StructuralAccess::MutableBorrow
            || scratch.access != StructuralAccess::MutableBorrow
            || scalar_type(*selector) != Some(unsigned(16))
        {
            return malformed(
                "selector reload requires a mutable GDT, mutable ten-byte scratch and u16 selector",
            );
        }
        validate_hardware_array_loan(
            analyses,
            machine,
            gdt,
            true,
            64,
            u64::from(*entries),
            canonical_ids,
        )?;
        validate_hardware_array_loan(analyses, machine, scratch, true, 8, 10, canonical_ids)?;
        (*service, 8)
    } else if let OperationKind::ActivateTaskRegister {
        service,
        entries,
        gdt,
        task_state,
        selector,
        scratch,
    } = &operation.kind
    {
        if !(2..=8192).contains(entries)
            || gdt.access != StructuralAccess::MutableBorrow
            || scratch.access != StructuralAccess::MutableBorrow
            || !matches!(
                task_state.access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
            || scalar_type(*selector) != Some(unsigned(16))
        {
            return malformed(
                "task activation requires a mutable GDT, readable 104-byte task state, mutable ten-byte scratch and u16 selector",
            );
        }
        validate_hardware_array_loan(
            analyses,
            machine,
            gdt,
            true,
            64,
            u64::from(*entries),
            canonical_ids,
        )?;
        validate_hardware_array_loan(analyses, machine, task_state, false, 8, 104, canonical_ids)?;
        validate_hardware_array_loan(analyses, machine, scratch, true, 8, 10, canonical_ids)?;
        (*service, 8)
    } else {
        return malformed("descriptor validator received another operation");
    };
    if !super::super::has_service(module, service)
        || !operation
            .result
            .scalar()
            .is_some_and(|result| result.value_type() == unsigned(result_bits).into())
    {
        return malformed(
            "descriptor operation requires service authority and its exact unsigned result",
        );
    }
    Ok(())
}
#[cfg(test)]
mod reference_view_receiving_tests;
