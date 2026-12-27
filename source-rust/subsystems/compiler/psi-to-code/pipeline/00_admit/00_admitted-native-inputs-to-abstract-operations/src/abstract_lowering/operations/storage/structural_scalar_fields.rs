// Support module for `abstract_lowering::operations::storage`: lowers `StructuralScalarFieldStore` and `ScalarStructuralField` reads while enforcing write authority, conserved content, opened callable contracts, and atomic access rules.

use abstract_operations::{AbstractOperation, AbstractResult, StructuralScalarStoreDestination};
use semantic_vocabulary::{
    PlaceId, ScalarType, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{
    BindingRelevance, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
};
use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;

use crate::abstract_lowering::operations::LoweringError;

use super::unique_row;

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &StructuralTypeIndex<'_>,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    match &operation.kind {
        OperationKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            range_obligation,
        } => lower_store(
            operation,
            machine,
            type_index,
            module,
            packages,
            value_types,
            *destination,
            path,
            *field,
            *value,
            *range_obligation,
        ),
        OperationKind::ScalarStructuralField {
            source,
            path,
            field,
        } => lower_scalar_read(operation, machine, type_index, *source, path, *field),
        _ => unreachable!("structural scalar-field router is exhaustive"),
    }
}

pub(crate) fn store_destination(
    machine: &TerminalMachine,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    destination: PlaceId,
) -> Option<StructuralScalarStoreDestination> {
    let declaration = machine.structural_place(destination)?;
    match declaration.kind {
        StructuralPlaceKind::Parameter { position } => {
            let parameter = if let Some(parameter) =
                machine.structural_parameters.get(position as usize)
                && parameter.place == destination
                && parameter.position == position
            {
                parameter
            } else {
                let parameter = unique_row(&machine.structural_parameters, |parameter| {
                    parameter.place == destination
                })?;
                if parameter.position != position {
                    return None;
                }
                parameter
            };
            Some(StructuralScalarStoreDestination::Parameter(
                parameter.clone(),
            ))
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            // Entry-block storage is represented as machine `structural_parameters`, not block parameters.
            if block == machine.entry {
                return None;
            }
            let parameter = machine
                .block(&block)?
                .structural_parameters
                .get(position as usize)?;
            if parameter.place != destination || parameter.position != position {
                return None;
            }
            match parameter.access {
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    if machine
                        .structural_parameters
                        .iter()
                        .any(|row| row.place == destination)
                    {
                        return None;
                    }
                    let is_unique = if value_types.block_param_places_unique() {
                        true
                    } else {
                        unique_row(
                            machine
                                .blocks
                                .iter()
                                .flat_map(|row| row.structural_parameters.iter()),
                            |candidate| candidate.place == destination,
                        )
                        .is_some()
                    };
                    is_unique
                        .then(|| StructuralScalarStoreDestination::Parameter(parameter.clone()))
                }
                StructuralAccess::Owned => {
                    Some(StructuralScalarStoreDestination::OwnedBlockParameter {
                        block,
                        parameter: parameter.clone(),
                    })
                }
                StructuralAccess::SharedBorrow => None,
            }
        }
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => owned_storage_destination_for(
            machine,
            value_types,
            destination,
            producer,
            structural_type,
        ),
        StructuralPlaceKind::Result
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_store(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &StructuralTypeIndex<'_>,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    destination: PlaceId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
    value: semantic_vocabulary::ValueId,
    range_obligation: Option<semantic_vocabulary::ObligationId>,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = |reason| LoweringError::InvalidStructuralScalarFieldStore {
        machine: machine.id,
        operation: operation.id,
        reason,
    };
    if operation.result != OperationResult::Unit {
        return Err(invalid(
            "store result, access, path or selector type is incompatible",
        ));
    }
    let destination = store_destination(machine, value_types, destination)
        .ok_or_else(|| invalid("destination has no exact writable storage declaration"))?;
    let scalar_type = value_types
        .get(&value)
        .copied()
        .ok_or_else(|| invalid("stored value has no scalar declaration"))?;
    // Split at the last referent crossing so write-authority and field-offset resolution anchor on the innermost dereferenced carrier.
    let (storage_type, storage_path) = if let Some(crossing) = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
    {
        let suffix = &path[crossing + 1..];
        let carrier_type = destination.structural_type();
        let Some(StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
        }) = terminal_semantics::runtime_structural_path_tip(
            type_index,
            carrier_type,
            &path[..crossing],
        )
        .map(|declaration| &declaration.shape)
        else {
            return Err(invalid(
                "referent crossing has no exclusive reference carrier",
            ));
        };
        if type_index.find(*referent).is_none()
            || !terminal_semantics::reference_source_projection_accessible(
                type_index,
                carrier_type,
                destination.multiplicity(),
                destination
                    .parameter()
                    .map_or(StructuralAccess::Owned, |parameter| parameter.access),
                path,
                StructuralAccess::WriteOnlyBorrow,
            )
        {
            return Err(invalid("referent projection has no write authority"));
        }
        (*referent, suffix)
    } else {
        (destination.structural_type(), path)
    };
    if !terminal_semantics::scalar_field_store_preserves_domain_content(
        type_index,
        module.types.structural_domains.iter(),
        &module.identities,
        destination.structural_type(),
        destination.qualifications(),
        destination.projected_qualifications(),
        path,
        field,
    ) {
        return Err(invalid(
            "field write changes a conserved domain Content definition",
        ));
    }
    if !terminal_semantics::scalar_field_store_preserves_content(
        type_index,
        module.types.structural_domains.iter(),
        &module.identities,
        destination.structural_type(),
        destination.place(),
        machine.content_entry_claims.iter(),
        path,
        field,
    ) {
        return Err(invalid("field write changes conserved entry content"));
    }
    // @Cleanup: `operation.result != OperationResult::Unit` is already checked at the top of `lower_store`.
    if operation.result != OperationResult::Unit
        || destination.parameter().is_some_and(|parameter| {
            !matches!(
                parameter.access,
                StructuralAccess::Owned
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
            )
        })
        || !terminal_psi::is_structural_scalar_store_path(storage_path)
        || !path
            .iter()
            .filter_map(StructuralPathSegment::runtime_index)
            .all(|(index, _)| {
                super::primitive_projection::runtime_selector(value_types.get(&index).copied())
            })
    {
        return Err(invalid(
            "store result, access, path or selector type is incompatible",
        ));
    }
    let declaration = terminal_semantics::projected_field_declaration(
        type_index,
        storage_type,
        storage_path,
        field,
    )
    .ok_or_else(|| invalid("selected path has no exact field declaration"))?;
    let opened_callable = opened_store_contract(
        &declaration.field_type,
        packages.stored_field_type(machine.id, operation.id),
        scalar_type,
    )
    .map_err(invalid)?;
    if terminal_semantics::scalar_field_requires_evidence(&declaration.field_type)
        != range_obligation.is_some()
    {
        return Err(invalid(
            "stored scalar type or receiving obligation differs from the field",
        ));
    }
    Ok(AbstractOperation::StructuralScalarFieldStore {
        psi_operation: operation.id,
        destination,
        path: path.to_vec(),
        field,
        opened_callable,
        value: AbstractResult { value, scalar_type },
        range_obligation,
    })
}

fn opened_store_contract(
    declared: &StructuralFieldType,
    checked: Option<&StructuralFieldType>,
    value: ScalarType,
) -> Result<Option<semantic_vocabulary::CallableContractId>, &'static str> {
    match checked {
        None if declared.scalar_type() == Some(value) => Ok(None),
        Some(StructuralFieldType::Scalar(ScalarType::Callable(opened)))
            if matches!(
                declared,
                StructuralFieldType::Scalar(ScalarType::Callable(_))
            ) && value == ScalarType::Callable(*opened) =>
        {
            Ok(Some(*opened))
        }
        _ => Err("stored scalar type or receiving obligation differs from the field"),
    }
}

fn owned_storage_destination_for(
    machine: &TerminalMachine,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    place: PlaceId,
    producer: semantic_vocabulary::OperationId,
    structural_type: StructuralTypeId,
) -> Option<StructuralScalarStoreDestination> {
    if !machine
        .content_entry_claims
        .iter()
        .all(|claim| claim.input.root != place)
    {
        return None;
    }
    let operation = if value_types.operations_strictly_increasing() {
        machine.operation(producer)?
    } else {
        unique_row(machine.operations(), |operation| operation.id == producer)?
    };
    let result = operation.result.structural()?;
    (result.place == place && result.structural_type == structural_type).then(|| {
        StructuralScalarStoreDestination::OwnedResult {
            producer,
            result: result.clone(),
        }
    })
}

pub(crate) fn owned_storage_destination(
    machine: &TerminalMachine,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    place: PlaceId,
) -> Option<StructuralScalarStoreDestination> {
    let declaration = if value_types.places_strictly_increasing() {
        machine.structural_place(place)?
    } else {
        unique_row(&machine.structural_places, |row| row.id == place)?
    };
    let (producer, structural_type) = declaration.kind.as_operation_result()?;
    owned_storage_destination_for(machine, value_types, place, producer, structural_type)
}

fn lower_scalar_read(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &StructuralTypeIndex<'_>,
    source: PlaceId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = || LoweringError::InvalidScalarStructuralField(operation.id);
    let (structural_type, access) =
        readable_source_type(machine, type_index, source).ok_or_else(invalid)?;
    let result = operation.result.scalar().ok_or_else(invalid)?;
    let (observed_root, access) = match type_index
        .find(structural_type)
        .map(|declaration| &declaration.shape)
    {
        Some(StructuralTypeShape::Reference { referent, access }) => (*referent, *access),
        _ => (structural_type, access),
    };
    let access =
        terminal_semantics::observed_field_backing_access(type_index, observed_root, path, access)
            .ok_or_else(invalid)?;
    let declaration =
        terminal_semantics::observed_field_declaration(type_index, observed_root, path, field)
            .ok_or_else(invalid)?;
    // Atomic fields cannot be read through a plain shared borrow as an ordinary scalar; require mutating backing access.
    if matches!(
        declaration.field_type,
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
    ) && !matches!(access, terminal_psi::mutating_access_pair_pattern!())
    {
        return Err(invalid());
    }
    if observed_scalar_field(type_index, observed_root, path, field) != Some(result.scalar_type) {
        return Err(invalid());
    }
    Ok(AbstractOperation::StructuralScalarFieldRead {
        psi_operation: operation.id,
        result: result.into(),
        source,
        path: path.to_vec(),
        field,
    })
}

fn readable_source_type(
    machine: &TerminalMachine,
    type_index: &StructuralTypeIndex<'_>,
    source: PlaceId,
) -> Option<(StructuralTypeId, StructuralAccess)> {
    let owned_storage = |structural_type, access| {
        access == StructuralAccess::Owned
            && type_index
                .find(structural_type)
                .is_some_and(|declaration| declaration.shape.is_composite_shape())
    };
    let has_entry_claim = || {
        machine
            .entry_claims
            .iter()
            .any(|claim| claim.input == source)
            || machine
                .content_entry_claims
                .iter()
                .any(|claim| claim.input.root == source)
    };
    let check_parameter = |parameter: &StructuralParameterDeclaration| {
        (parameter.access != StructuralAccess::WriteOnlyBorrow
            && (owned_storage(parameter.structural_type, parameter.access)
                || (parameter.multiplicity != StructuralMultiplicity::Linear
                    && !has_entry_claim())))
        .then_some((parameter.structural_type, parameter.access))
    };
    let check_result = |result: &terminal_psi::StructuralOperationResult| {
        (owned_storage(result.structural_type, StructuralAccess::Owned)
            || (result.multiplicity != StructuralMultiplicity::Linear
                && result.claims.is_empty()
                && !has_entry_claim()))
        .then_some((result.structural_type, StructuralAccess::Owned))
    };
    if let Some(declaration) = machine.structural_place(source) {
        match declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                if let Some(parameter) = machine.structural_parameters.get(position as usize)
                    && parameter.place == source
                {
                    return check_parameter(parameter);
                }
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if let Some(parameter) = machine
                    .block(&block)
                    .and_then(|row| row.structural_parameters.get(position as usize))
                    && parameter.place == source
                    && parameter.position == position
                {
                    return check_parameter(parameter);
                }
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                if let Some(result) = machine
                    .operation(producer)
                    .and_then(|operation| operation.result.structural())
                    .filter(|result| result.place == source)
                {
                    return check_result(result);
                }
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
        }
    }
    if let Some(parameter) = machine.parameter(source) {
        return check_parameter(parameter);
    }
    let result = machine
        .operations()
        .filter_map(|operation| operation.result.structural())
        .find(|result| result.place == source)?;
    check_result(result)
}

pub(crate) fn exact_parameter_ref(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&StructuralParameterDeclaration> {
    let declaration = machine.structural_place(place)?;
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return None;
    };
    if let Some(parameter) = machine.structural_parameters.get(position as usize)
        && parameter.place == place
        && parameter.position == position
    {
        return Some(parameter);
    }
    let parameter = unique_row(&machine.structural_parameters, |parameter| {
        parameter.place == place
    })?;
    (parameter.position == position).then_some(parameter)
}

fn observed_scalar_field(
    type_index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Option<ScalarType> {
    if let Some(carrier) = terminal_semantics::case_payload_carrier(type_index, root, path) {
        exact_structural_type(type_index, carrier.sum)?;
        return unique_relevant_scalar_field(carrier.fields, field, true);
    }
    let carrier = terminal_semantics::record_field_carrier(type_index, root, path)?;
    let declaration = exact_structural_type(type_index, carrier.structural_type)?;
    let fields = declaration.shape.direct_fields()?;
    unique_relevant_scalar_field(fields, field, true)
}

fn unique_relevant_scalar_field(
    fields: &[terminal_psi::StructuralFieldDeclaration],
    field: StructuralFieldId,
    allow_refined_scalar: bool,
) -> Option<ScalarType> {
    let mut matching = fields.iter().filter(|candidate| {
        candidate.id == field && candidate.relevance == BindingRelevance::Relevant
    });
    let field = matching.next()?;
    if matching.next().is_some() {
        return None;
    }
    match &field.field_type {
        StructuralFieldType::Scalar(scalar_type) | StructuralFieldType::Atomic(scalar_type) => {
            Some(*scalar_type)
        }
        StructuralFieldType::AtomicBoundedInteger(bounds) => {
            Some(ScalarType::Integer(bounds.integer_type()))
        }
        StructuralFieldType::IeeeFloat(format) => Some(ScalarType::IeeeFloat(*format)),
        StructuralFieldType::BoundedInteger(bounds) if allow_refined_scalar => {
            Some(ScalarType::Integer(bounds.integer_type()))
        }
        StructuralFieldType::RefinedScalar(refinement) if allow_refined_scalar => {
            Some(refinement.carrier())
        }
        StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::Structural(_)
        | StructuralFieldType::Erased { .. } => None,
    }
}

fn exact_structural_type<'types>(
    type_index: &StructuralTypeIndex<'types>,
    structural_type: StructuralTypeId,
) -> Option<&'types StructuralTypeDeclaration> {
    type_index.find(structural_type)
}

#[cfg(test)]
mod package_store_tests;
