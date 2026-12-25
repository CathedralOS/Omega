// Validates case-membership queries, write-only primitive stores, scalar and structural field
// stores/moves, and scalar field reads against custody and membership preservation rules.

use super::*;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, PlaceId, ScalarType, StructuralDomainId, StructuralFieldId,
    StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralPathQualification, StructuralPathSegment,
    StructuralStoreDisposition, StructuralTypeShape, element_view_establish_pair_pattern,
    mutating_access_pair_pattern, nonlinear_multiplicity_pair_pattern,
};
use terminal_semantics::{
    observed_field_backing_access, observed_field_declaration, primitive_projection_type,
    primitive_store_preserves_scalar_memberships, primitive_store_restriction,
    projected_field_declaration, scalar_field_requires_evidence, structural_store_value_admitted,
    structural_window_projection, structural_window_selects_child,
};

pub(crate) fn validate_structural_case_membership(operation: &Operation) -> Result<(), CodecError> {
    let OperationKind::StructuralCaseMembership { .. } = &operation.kind else {
        unreachable!("dispatched validate_structural_case_membership")
    };
    if !operation.result.scalar().is_some_and(|result| {
        result.scalar_type == ScalarType::Boolean && result.qualifications.is_empty()
    }) {
        return malformed("case membership requires an unqualified Boolean result");
    }
    Ok(())
}

pub(crate) fn validate_write_only_primitive_store(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::WriteOnlyPrimitiveStore {
        destination,
        value,
        path,
        range_obligation,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_write_only_primitive_store")
    };
    if operation.result != OperationResult::Unit {
        return malformed("write-only primitive store declares a non-Unit result");
    }
    let projected = !path.is_empty();
    let (destination_type, qualifications, projected_qualifications, additional_input) =
        if let Some(parameter) = machine.structural_parameter(*destination) {
            let declaration_matches =
                machine
                    .structural_place(*destination)
                    .is_some_and(|place| match place.kind {
                        StructuralPlaceKind::Parameter { position } => {
                            position == parameter.position
                                && machine.structural_parameters.get(position as usize)
                                    == Some(parameter)
                        }
                        StructuralPlaceKind::BlockParameter { block, position } => {
                            position == parameter.position
                                && machine.block(&block).and_then(|block| {
                                    block.structural_parameters.get(position as usize)
                                }) == Some(parameter)
                        }
                        StructuralPlaceKind::Result
                        | StructuralPlaceKind::OperationResult { .. }
                        | StructuralPlaceKind::ByteSequenceLiteral { .. }
                        | StructuralPlaceKind::ProviderAttachment { .. }
                        | StructuralPlaceKind::TrivialAffineLocal { .. } => false,
                    });
            let writable = matches!(
                parameter.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) || (projected && parameter.access == StructuralAccess::Owned);
            let multiplicity = parameter.multiplicity == StructuralMultiplicity::Unrestricted
                || (projected && parameter.multiplicity == StructuralMultiplicity::Affine);
            if !writable
                || !multiplicity
                || !declaration_matches
                || super::super::super::has_entry_claims(machine, *destination)
            {
                return malformed("write-only primitive store has invalid destination custody");
            }
            (
                parameter.structural_type,
                parameter.qualifications.as_slice(),
                parameter.projected_qualifications.as_slice(),
                parameter.additional_input_qualifications.as_slice(),
            )
        } else {
            let Some(result) = machine
                .operations()
                .filter(|producer| {
                    projected
                        || matches!(producer.kind, OperationKind::EstablishPrimitiveLocal { .. })
                })
                .filter_map(|producer| producer.result.structural())
                .find(|result| {
                    result.place == *destination
                        && result.claims.is_empty()
                        && (result.multiplicity == StructuralMultiplicity::Unrestricted
                            || (projected && result.multiplicity == StructuralMultiplicity::Affine))
                })
            else {
                return malformed(
                    "primitive store destination is neither a parameter nor an initialized local",
                );
            };
            if super::super::super::has_entry_claims(machine, *destination) {
                return malformed("primitive local store cannot carry entry claims");
            }
            (
                result.structural_type,
                result.qualifications.as_slice(),
                result.projected_qualifications.as_slice(),
                result.additional_input_qualifications.as_slice(),
            )
        };
    let Some(expected) =
        primitive_projection_type(module.types.structural_types.iter(), destination_type, path)
    else {
        return malformed("write-only primitive store requires a primitive-scalar root");
    };
    let Some(restriction) = primitive_store_restriction(
        module.types.structural_types.iter(),
        module.types.structural_domains.iter(),
        destination_type,
        qualifications,
        projected_qualifications,
        additional_input,
        path,
    ) else {
        return malformed("primitive store does not preserve enclosing qualification");
    };
    if restriction.is_some() != range_obligation.is_some() {
        return malformed("primitive store receiving obligation does not match its declaration");
    }
    let Some(source) = super::super::super::values(machine).find(|source| source.id == *value)
    else {
        return malformed("primitive store lost its completed SSA source");
    };
    if !primitive_store_preserves_scalar_memberships(
        module.types.structural_types.iter(),
        module.types.structural_domains.iter(),
        &module.types.scalar_qualifications,
        destination_type,
        qualifications,
        projected_qualifications,
        additional_input,
        path,
        source,
    ) {
        return malformed("primitive store value lacks its exact receiving domain provenance");
    }
    if source.scalar_type != expected {
        return malformed("write-only primitive store value type does not match referent");
    }
    Ok(())
}

pub(crate) fn validate_structural_scalar_field_store(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    package_sites: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
    let OperationKind::StructuralScalarFieldStore {
        destination,
        path,
        field,
        value,
        range_obligation,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_structural_scalar_field_store")
    };
    if operation.result != OperationResult::Unit {
        return malformed("structural scalar field store declares a non-Unit result");
    }
    let (root_type, carrier_path) =
        field_store_carrier(module, machine, *destination, path, *field)?;
    let Some(declaration) = projected_field_declaration(
        module.types.structural_types.iter(),
        root_type,
        carrier_path,
        *field,
    ) else {
        return malformed("structural scalar field store does not select a relevant scalar field");
    };
    let expected = match &declaration.field_type {
        StructuralFieldType::Scalar(scalar_type) if range_obligation.is_none() => {
            Some(*scalar_type)
        }
        field_type if scalar_field_requires_evidence(field_type) && range_obligation.is_some() => {
            field_type.scalar_type()
        }
        StructuralFieldType::IeeeFloat(format) if range_obligation.is_none() => {
            Some(ScalarType::IeeeFloat(*format))
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_)
        | StructuralFieldType::Erased { .. } => None,
    };
    let Some(expected) = expected else {
        return malformed("structural scalar field store does not select a relevant scalar field");
    };
    let expected = package_sites
        .stored_field_type(machine.id, operation.id)
        .and_then(StructuralFieldType::scalar_type)
        .unwrap_or(expected);
    if declared_scalar_type(machine, *value) != Some(expected) {
        return malformed("structural scalar field store value type does not match field");
    }
    Ok(())
}

pub(crate) fn validate_move_structural_field(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
    let OperationKind::MoveStructuralField {
        source,
        path,
        field,
    } = &operation.kind
    else {
        unreachable!("dispatched validate_move_structural_field")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("structural field move has no structural result");
    };
    let Some(root_type) = window_root_type(
        module,
        machine,
        *source,
        path,
        *field,
        StructuralAccess::MutableBorrow,
    ) else {
        return malformed("structural field move requires a mutable-borrowed parameter");
    };
    if result.structural_type != window_field_type(module, root_type, path, *field)?
        && packages.projected_structural_type(machine.id, operation.id)
            != Some(result.structural_type)
    {
        return malformed("structural field move result type does not match field");
    }
    Ok(())
}

pub(crate) fn validate_store_structural_field(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    package_sites: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<(), CodecError> {
    let OperationKind::StoreStructuralField {
        disposition,
        destination,
        path,
        field,
        value,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_store_structural_field")
    };
    if operation.result != OperationResult::Unit {
        return malformed("structural field store declares a non-Unit result");
    }
    if value.access != StructuralAccess::Owned
        || !value.path.is_empty()
        || !structural_store_value_admitted(
            machine,
            module.types.structural_types.iter(),
            *disposition,
            value.place,
        )
    {
        return malformed("structural field store value must be a whole owned place");
    }
    let owned_root = (path.is_empty() && field.is_none())
        .then(|| owned_store_root_type(machine, *destination))
        .flatten();
    // The incoming value's eligibility cannot discharge a whole owned
    // destination's previous cleanup or conserved claims.
    if let Some(owned) = owned_root
        && *disposition == StructuralStoreDisposition::ReplaceDiscardable
        && (!module.structural_type(owned).is_some_and(|declared| {
            declared.nominal_cleanup.is_none() && !declared.owns_linear_claim
        }) || !structural_store_value_admitted(
            machine,
            module.types.structural_types.iter(),
            *disposition,
            *destination,
        ))
    {
        return malformed("owned structural replacement cannot discard the destination's contents");
    }
    let Some(root_type) = owned_root.or_else(|| {
        window_root_type(
            module,
            machine,
            *destination,
            path,
            *field,
            disposition.required_access(),
        )
    }) else {
        return malformed(
            "structural field store requires an owned root or an accessible borrowed window",
        );
    };
    let projection = structural_window_projection(
        module.types.structural_types.iter(),
        root_type,
        path,
        *field,
    )
    .ok_or(CodecError::MalformedStructuralFoundation(
        "structural field move does not select a structural field",
    ))?;
    let field_type = package_sites
        .stored_type(machine.id, operation.id)
        .unwrap_or(projection.structural_type);
    if structural_place_type(machine, value.place) != Some(field_type) {
        return malformed("structural field store value type does not match field");
    }
    let Some((whole, projected)) = declared_memberships(machine, *destination) else {
        return malformed("structural window has no membership declaration");
    };
    if whole.is_empty() && projected.is_empty() {
        if declared_memberships(machine, value.place).is_none() {
            return malformed("structural field store value has no membership declaration");
        }
        return Ok(());
    }
    let (required, required_projected) =
        StructuralPathQualification::select_restorable(whole, projected, &projection.path).ok_or(
            CodecError::MalformedStructuralFoundation(
                "structural window cannot restore an ancestor's qualification",
            ),
        )?;
    let Some((offered, offered_projected)) = declared_memberships(machine, value.place) else {
        return malformed("structural field store value has no membership declaration");
    };
    if !required.iter().all(|domain| offered.contains(domain))
        || !required_projected
            .iter()
            .all(|row| offered_projected.contains(row))
    {
        return malformed("structural field store does not restore the selected memberships");
    }
    Ok(())
}

fn owned_store_root_type(machine: &TerminalMachine, place: PlaceId) -> Option<StructuralTypeId> {
    let declaration = machine.structural_place(place)?;
    match declaration.kind {
        StructuralPlaceKind::Parameter { position } => {
            let parameter = machine.structural_parameters.get(position as usize)?;
            (parameter.place == place
                && parameter.position == position
                && parameter.access == StructuralAccess::Owned)
                .then_some(parameter.structural_type)
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            let parameter = machine
                .block(&block)?
                .structural_parameters
                .get(position as usize)?;
            (block != machine.entry
                && parameter.place == place
                && parameter.position == position
                && parameter.access == StructuralAccess::Owned
                && !machine
                    .content_entry_claims
                    .iter()
                    .any(|claim| claim.input.root == place))
            .then_some(parameter.structural_type)
        }
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            let result = machine.operation(producer)?.result.structural()?;
            (result.place == place
                && result.structural_type == structural_type
                && !machine
                    .content_entry_claims
                    .iter()
                    .any(|claim| claim.input.root == place))
            .then_some(structural_type)
        }
        StructuralPlaceKind::Result
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
    }
}

fn window_root_type(
    module: &TerminalModule,
    machine: &TerminalMachine,
    place: PlaceId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    required_access: StructuralAccess,
) -> Option<StructuralTypeId> {
    if !structural_window_selects_child(path, field) {
        if path.is_empty() {
            return mutable_borrowed_parameter_type(machine, place, required_access);
        }
        let (StructuralPathSegment::Referent, carrier_path) = path.split_last()? else {
            return None;
        };
        let root_type = borrowed_field_store_root_type(machine, place, required_access)?;
        let carrier = structural_window_projection(
            module.types.structural_types.iter(),
            root_type,
            carrier_path,
            None,
        )?;
        module
            .structural_type(carrier.structural_type)
            .is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::Reference { access, .. }
                        if required_access.admits_referent(access)
                )
            })
            .then_some(root_type)
    } else {
        borrowed_field_store_root_type(machine, place, required_access)
    }
}

fn borrowed_field_store_root_type(
    machine: &TerminalMachine,
    place: PlaceId,
    required_access: StructuralAccess,
) -> Option<StructuralTypeId> {
    if let Some(parameter) = machine.structural_parameter(place)
        && required_access.admits(parameter.access)
        && (parameter.access == StructuralAccess::Owned
            || matches!(
                parameter.multiplicity,
                nonlinear_multiplicity_pair_pattern!()
            ))
    {
        return Some(parameter.structural_type);
    }
    machine
        .producing_operation(place)
        .and_then(|(producer, _)| producer.result.structural())
        .filter(|result| result.place == place)
        .or_else(|| {
            machine
                .operations()
                .filter_map(|producer| producer.result.structural())
                .find(|result| result.place == place)
        })
        .map(|result| result.structural_type)
}

fn mutable_borrowed_parameter_type(
    machine: &TerminalMachine,
    place: PlaceId,
    required_access: StructuralAccess,
) -> Option<StructuralTypeId> {
    machine
        .structural_parameter(place)
        .filter(|parameter| {
            required_access.admits_referent(parameter.access)
                && matches!(
                    parameter.multiplicity,
                    nonlinear_multiplicity_pair_pattern!()
                )
                && !super::super::super::has_entry_claims(machine, place)
        })
        .map(|parameter| parameter.structural_type)
}

pub(crate) fn declared_memberships(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<(&[StructuralDomainId], &[StructuralPathQualification])> {
    machine
        .structural_parameter(place)
        .map(|parameter| {
            (
                parameter.qualifications.as_slice(),
                parameter.projected_qualifications.as_slice(),
            )
        })
        .or_else(|| {
            machine
                .producing_operation(place)
                .and_then(|(operation, _)| operation.result.structural())
                .filter(|result| result.place == place)
                .or_else(|| {
                    machine
                        .operations()
                        .filter_map(|operation| operation.result.structural())
                        .find(|result| result.place == place)
                })
                .map(|result| {
                    (
                        result.qualifications.as_slice(),
                        result.projected_qualifications.as_slice(),
                    )
                })
        })
}

fn window_field_type(
    module: &TerminalModule,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> Result<StructuralTypeId, CodecError> {
    structural_window_projection(module.types.structural_types.iter(), root_type, path, field)
        .map(|projection| projection.structural_type)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "structural field move does not select a structural field",
        ))
}

fn owns_observed_storage(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
) -> bool {
    access == StructuralAccess::Owned
        && module
            .structural_type(structural_type)
            .is_some_and(|declaration| declaration.shape.is_composite_shape())
}

pub(crate) fn validate_scalar_structural_field(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let (OperationKind::ScalarStructuralField {
        source,
        path,
        field,
    }
    | OperationKind::BooleanStructuralField {
        source,
        path,
        field,
    }) = &operation.kind
    else {
        unreachable!("dispatched validate_scalar_structural_field")
    };
    let Some(result) = operation.result.scalar_ref() else {
        return malformed("scalar structural field has no scalar result");
    };
    if !matches!(
        (&operation.kind, result.scalar_type),
        (
            OperationKind::ScalarStructuralField { .. },
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_)
        ) | (
            OperationKind::BooleanStructuralField { .. },
            ScalarType::Boolean
        )
    ) {
        return malformed("scalar structural field has an invalid result type");
    }
    let local_producer = machine
        .producing_operation(*source)
        .and_then(|(producer, _)| {
            producer
                .result
                .structural()
                .filter(|local| local.place == *source)
                .map(|local| (producer, local))
        })
        .or_else(|| {
            machine
                .operations()
                .filter_map(|producer| producer.result.structural().map(|local| (producer, local)))
                .find(|(_, local)| local.place == *source)
        });
    let (observed_root, access, custody_ok, err_msg) = if let Some((producer, local)) =
        local_producer
    {
        let (root, access) = match module
            .structural_type(local.structural_type)
            .map(|declaration| &declaration.shape)
        {
            Some(StructuralTypeShape::Reference { referent, access }) => (*referent, *access),
            _ => (
                local.structural_type,
                if let OperationKind::EstablishReference { source, .. }
                | OperationKind::EstablishAccessReference { source, .. }
                | element_view_establish_pair_pattern!(source, ..) = &producer.kind
                {
                    source.access
                } else {
                    StructuralAccess::Owned
                },
            ),
        };
        let ok = owns_observed_storage(module, local.structural_type, access)
            || (local.multiplicity != StructuralMultiplicity::Linear && local.claims.is_empty());
        (
            root,
            access,
            ok,
            "scalar record field has invalid local result custody",
        )
    } else if let Some(parameter) = machine.signature_structural_parameter(*source).or_else(|| {
        let StructuralPlaceKind::BlockParameter { block, position } =
            machine.structural_place(*source)?.kind
        else {
            return None;
        };
        machine
            .block(&block)?
            .structural_parameters
            .get(position as usize)
            .filter(|parameter| parameter.place == *source && parameter.position == position)
    }) {
        let owned = owns_observed_storage(module, parameter.structural_type, parameter.access);
        let ok = (owned || parameter.multiplicity != StructuralMultiplicity::Linear)
            && matches!(
                parameter.access,
                StructuralAccess::Owned
                    | StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
            )
            && (owned || !super::super::super::has_entry_claims(machine, *source));
        (
            parameter.structural_type,
            parameter.access,
            ok,
            "scalar structural field has invalid source custody",
        )
    } else {
        return malformed("scalar structural field source is not a parameter");
    };
    let matching = observed_field_declaration(
        module.types.structural_types.iter(),
        observed_root,
        path,
        *field,
    )
    .is_some_and(|candidate| {
        candidate.field_type.scalar_type() == Some(result.scalar_type)
            && scalar_observation_authorized(
                module,
                observed_root,
                path,
                &candidate.field_type,
                access,
            )
    });
    if !custody_ok || !matching {
        return malformed(err_msg);
    }
    Ok(())
}

fn scalar_observation_authorized(
    module: &TerminalModule,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
    field: &StructuralFieldType,
    access: StructuralAccess,
) -> bool {
    let Some(access) =
        observed_field_backing_access(module.types.structural_types.iter(), root, path, access)
    else {
        return false;
    };
    access != StructuralAccess::WriteOnlyBorrow
        && (!matches!(
            field,
            StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
        ) || matches!(access, mutating_access_pair_pattern!()))
}
