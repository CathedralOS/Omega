use std::collections::BTreeMap;

use abstract_operations::{AbstractOperation, AbstractResult, StructuralScalarStoreDestination};
use semantic_vocabulary::{
    PlaceId, ScalarType, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{
    BindingRelevance, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
    find_structural_type,
};

use crate::operations::LoweringError;

use super::unique_row;

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &BTreeMap<semantic_vocabulary::ValueId, ScalarType>,
) -> Result<AbstractOperation, LoweringError> {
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
            structural_types,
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
        } => lower_scalar_read(operation, machine, structural_types, *source, path, *field),
        _ => unreachable!("structural scalar-field router is exhaustive"),
    }
}

pub(crate) fn store_destination(
    machine: &TerminalMachine,
    destination: PlaceId,
) -> Option<StructuralScalarStoreDestination> {
    exact_parameter(machine, destination)
        .or_else(|| {
            let (owner, position, parameter) = unique_row(
                machine.blocks.iter().flat_map(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .enumerate()
                        .map(move |(position, parameter)| (block.id, position, parameter))
                }),
                |(_, _, parameter)| parameter.place == destination,
            )?;
            let expected_kind = StructuralPlaceKind::BlockParameter {
                block: owner,
                position: parameter.position,
            };
            if owner == machine.entry
                || parameter.position as usize != position
                || !matches!(
                    parameter.access,
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                )
                || machine
                    .structural_parameters
                    .iter()
                    .any(|row| row.place == destination)
            {
                return None;
            }
            let declaration = unique_row(&machine.structural_places, |row| row.id == destination)?;
            if declaration.kind != expected_kind {
                return None;
            }
            Some(parameter.clone())
        })
        .map(StructuralScalarStoreDestination::Parameter)
        .or_else(|| owned_storage_destination(machine, destination))
        .or_else(|| {
            let (block, parameter) =
                super::primitive_storage::owned_state_storage_parameter(machine, destination)?;
            (block != machine.entry).then(|| {
                StructuralScalarStoreDestination::OwnedBlockParameter {
                    block,
                    parameter: parameter.clone(),
                }
            })
        })
}

#[allow(clippy::too_many_arguments)]
fn lower_store(
    operation: &Operation,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &BTreeMap<semantic_vocabulary::ValueId, ScalarType>,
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
    let destination = store_destination(machine, destination)
        .or_else(|| owned_storage_destination(machine, destination))
        .ok_or_else(|| invalid("destination has no exact writable storage declaration"))?;
    let scalar_type = value_types
        .get(&value)
        .copied()
        .ok_or_else(|| invalid("stored value has no scalar declaration"))?;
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
            structural_types.iter(),
            carrier_type,
            &path[..crossing],
        )
        .map(|declaration| &declaration.shape)
        else {
            return Err(invalid(
                "referent crossing has no exclusive reference carrier",
            ));
        };
        if find_structural_type(structural_types, *referent).is_none()
            || !terminal_semantics::reference_source_projection_accessible(
                structural_types.iter(),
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
        structural_types.iter(),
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
        structural_types.iter(),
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
        structural_types.iter(),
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

pub(crate) fn owned_storage_destination(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<StructuralScalarStoreDestination> {
    let declaration = unique_row(&machine.structural_places, |row| row.id == place)?;
    let (producer, structural_type) = declaration.kind.as_operation_result()?;
    let operation = unique_row(machine.operations(), |operation| operation.id == producer)?;
    let result = operation.result.structural()?;
    (result.place == place
        && result.structural_type == structural_type
        && machine
            .content_entry_claims
            .iter()
            .all(|claim| claim.input.root != place))
    .then(|| StructuralScalarStoreDestination::OwnedResult {
        producer,
        result: result.clone(),
    })
}

fn lower_scalar_read(
    operation: &Operation,
    machine: &TerminalMachine,
    structural_types: &[StructuralTypeDeclaration],
    source: PlaceId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = || LoweringError::InvalidScalarStructuralField(operation.id);
    let (structural_type, access) =
        readable_source_type(machine, structural_types, source).ok_or_else(invalid)?;
    let result = operation.result.scalar().ok_or_else(invalid)?;
    let (observed_root, access) = match find_structural_type(structural_types, structural_type)
        .map(|declaration| &declaration.shape)
    {
        Some(StructuralTypeShape::Reference { referent, access }) => (*referent, *access),
        _ => (structural_type, access),
    };
    let access = terminal_semantics::observed_field_backing_access(
        structural_types.iter(),
        observed_root,
        path,
        access,
    )
    .ok_or_else(invalid)?;
    let declaration = terminal_semantics::observed_field_declaration(
        structural_types.iter(),
        observed_root,
        path,
        field,
    )
    .ok_or_else(invalid)?;
    if matches!(
        declaration.field_type,
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
    ) && !matches!(access, terminal_psi::mutating_access_pair_pattern!())
    {
        return Err(invalid());
    }
    if observed_scalar_field(structural_types, observed_root, path, field)
        != Some(result.scalar_type)
    {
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
    structural_types: &[StructuralTypeDeclaration],
    source: PlaceId,
) -> Option<(StructuralTypeId, StructuralAccess)> {
    let owned_storage = |structural_type, access| {
        access == StructuralAccess::Owned
            && structural_types.iter().any(|declaration| {
                declaration.id == structural_type && (declaration.shape).is_composite_shape()
            })
    };
    let has_entry_claim = machine
        .entry_claims
        .iter()
        .any(|claim| claim.input == source)
        || machine
            .content_entry_claims
            .iter()
            .any(|claim| claim.input.root == source);
    if let Some(parameter) = machine.parameter(source) {
        return (parameter.access != StructuralAccess::WriteOnlyBorrow
            && (owned_storage(parameter.structural_type, parameter.access)
                || (parameter.multiplicity != StructuralMultiplicity::Linear
                    && !has_entry_claim)))
            .then_some((parameter.structural_type, parameter.access));
    }
    let result = machine
        .operations()
        .filter_map(|operation| operation.result.structural())
        .find(|result| result.place == source)?;
    (owned_storage(result.structural_type, StructuralAccess::Owned)
        || (result.multiplicity != StructuralMultiplicity::Linear
            && result.claims.is_empty()
            && !has_entry_claim))
        .then_some((result.structural_type, StructuralAccess::Owned))
}

pub(crate) fn exact_parameter(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<StructuralParameterDeclaration> {
    let parameter = unique_row(&machine.structural_parameters, |parameter| {
        parameter.place == place
    })?;
    let declaration = unique_row(&machine.structural_places, |declaration| {
        declaration.id == place
    })?;
    matches!(
        declaration.kind,
        StructuralPlaceKind::Parameter { position } if position == parameter.position
    )
    .then(|| parameter.clone())
}

fn observed_scalar_field(
    structural_types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Option<ScalarType> {
    if let Some(carrier) =
        terminal_semantics::case_payload_carrier(structural_types.iter(), root, path)
    {
        exact_structural_type(structural_types, carrier.sum)?;
        return unique_relevant_scalar_field(carrier.fields, field, true);
    }
    let carrier = terminal_semantics::record_field_carrier(structural_types.iter(), root, path)?;
    let declaration = exact_structural_type(structural_types, carrier.structural_type)?;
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

fn exact_structural_type(
    structural_types: &[StructuralTypeDeclaration],
    structural_type: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    let mut matching = structural_types
        .iter()
        .filter(|declaration| declaration.id == structural_type);
    let declaration = matching.next()?;
    matching.next().is_none().then_some(declaration)
}

#[cfg(test)]
mod package_store_tests;
