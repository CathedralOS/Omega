// Support module in `operations::storage` that lowers `MoveStructuralField` and `StoreStructuralField` borrowed-window operations and resolves structural place signatures.

use abstract_operations::{AbstractOperation, StructuralScalarStoreDestination};
use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralTypeShape, TerminalMachine,
};

use crate::abstract_lowering::operations::LoweringError;

use super::structural_scalar_fields::{exact_parameter_ref, owned_storage_destination};

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    match &operation.kind {
        OperationKind::MoveStructuralField {
            source,
            path,
            field,
        } => lower_move(
            operation,
            machine,
            type_index,
            value_types,
            *source,
            path,
            *field,
        ),
        OperationKind::StoreStructuralField {
            streaming,
            disposition,
            destination,
            path,
            field,
            value,
        } => lower_store(
            operation,
            machine,
            type_index,
            value_types,
            packages.stored_type(machine.id, operation.id),
            *destination,
            *disposition,
            *streaming,
            path,
            *field,
            value,
        ),
        _ => unreachable!("borrowed-window router is exhaustive"),
    }
}

fn lower_move(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    source: PlaceId,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = |reason: &str| LoweringError::InvalidBorrowedStorageWindow {
        machine: machine.id,
        operation: operation.id,
        place: source,
        reason: std::sync::Arc::from(reason),
    };
    let result = operation
        .result
        .structural()
        .ok_or_else(|| invalid("window extraction has no structural result"))?;
    if !matches!(
        machine.structural_place(result.place)
            .map(|place| place.kind),
        Some(StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        }) if producer == operation.id && structural_type == result.structural_type
    ) {
        return Err(invalid(
            "extracted result does not name its exact producer and carrier",
        ));
    }
    let source = borrowed_window_root(machine, value_types, source, StructuralAccess::MutableBorrow)
    .ok_or_else(|| {
        invalid(&format!(
            "extraction root has no admitted mutable storage: declaration={:?}, signature={:?}, block={:?}, block_claims={:?}",
            machine.structural_place(source),
            machine.structural_parameter(source),
            block_parameter(machine, source),
            machine.block_entry_claims.iter().filter(|claim| claim.input == source).collect::<Vec<_>>(),
        ))
    })?;
    let projection = declared_window_projection(
        type_index,
        &source,
        path,
        field,
        StructuralAccess::MutableBorrow,
    )
    .ok_or_else(|| invalid("extraction path has no admitted structural window"))?;
    let signature = source_signature(machine, value_types, source.place())
        .ok_or_else(|| invalid("extraction root has no declared source signature"))?;
    let (qualifications, projected) = terminal_psi::StructuralPathQualification::select_restorable(
        signature.qualifications,
        signature.projected_qualifications,
        &projection.path,
    )
    .ok_or_else(|| invalid("extraction memberships have no exact restorable projection"))?;
    if projection.structural_type != result.structural_type {
        return Err(invalid(&format!(
            "extracted carrier {:?} differs from window carrier {:?}",
            result.structural_type, projection.structural_type,
        )));
    }
    if result.qualifications != qualifications {
        return Err(invalid(
            "extracted memberships differ from the declared window",
        ));
    }
    if result.projected_qualifications != projected {
        return Err(invalid(
            "extracted child memberships differ from the declared window",
        ));
    }
    if !result.qualification_establishments.is_empty() {
        return Err(invalid("extraction attempts to establish new memberships"));
    }
    if !root_window_loan(&source, path, field) {
        return Err(invalid(
            "extraction has no admitted child or whole-referent loan",
        ));
    }
    Ok(AbstractOperation::MoveStructuralField {
        psi_operation: operation.id,
        result: result.clone(),
        source,
        path: path.to_vec(),
        field,
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_store(
    operation: &Operation,
    machine: &TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    opened_value_type: Option<StructuralTypeId>,
    destination: PlaceId,
    disposition: terminal_psi::StructuralStoreDisposition,
    streaming: bool,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    value: &StructuralArgument,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = |reason: &str| LoweringError::InvalidBorrowedStorageWindow {
        machine: machine.id,
        operation: operation.id,
        place: destination,
        reason: std::sync::Arc::from(reason),
    };
    if operation.result != OperationResult::Unit {
        return Err(invalid("window store must produce Unit"));
    }
    if !terminal_semantics::structural_store_value_admitted(
        machine,
        type_index,
        disposition,
        value.place,
    ) {
        return Err(invalid(
            "stored value has no admitted custody for this disposition",
        ));
    }
    if value.access != StructuralAccess::Owned {
        return Err(invalid("window store must consume an owned value"));
    }
    if !value.path.is_empty() {
        return Err(invalid(
            "window store must consume a complete value occurrence",
        ));
    }
    let destination = borrowed_window_root(
        machine,
        value_types,
        destination,
        disposition.required_access(),
    )
    .ok_or_else(|| invalid("store root has no admitted storage access"))?;
    let projection = declared_window_projection(
        type_index,
        &destination,
        path,
        field,
        disposition.required_access(),
    )
    .ok_or_else(|| invalid("store path has no admitted structural window"))?;
    let signature = source_signature(machine, value_types, destination.place())
        .ok_or_else(|| invalid("store root has no declared source signature"))?;
    let (required, required_projected) =
        terminal_psi::StructuralPathQualification::select_restorable(
            signature.qualifications,
            signature.projected_qualifications,
            &projection.path,
        )
        .ok_or_else(|| invalid("store memberships have no exact restorable projection"))?;
    let Some(source) = source_signature(machine, value_types, value.place) else {
        return Err(invalid("stored value has no declared source signature"));
    };
    let opened_value_type =
        opened_value_type.filter(|opened| *opened != projection.structural_type);
    let expected = opened_value_type.unwrap_or(projection.structural_type);
    if source.structural_type != expected {
        return Err(invalid(&format!(
            "stored carrier {:?} differs from window carrier {:?}",
            source.structural_type, expected,
        )));
    }
    if !required
        .iter()
        .all(|domain| source.qualifications.contains(domain))
    {
        return Err(invalid("stored value lacks required window memberships"));
    }
    if !required_projected
        .iter()
        .all(|row| source.projected_qualifications.contains(row))
    {
        return Err(invalid("stored value lacks required child memberships"));
    }
    // A whole store into owned local storage either fills its vacancy or
    // replaces its discardable contents; whole record assignment is the
    // latter (structural_access.md: root destinations do not change
    // construction semantics).
    let whole_owned_store = path.is_empty() && field.is_none() && destination.parameter().is_none();
    if !root_window_loan(&destination, path, field) && !whole_owned_store {
        return Err(invalid(
            "store has no admitted child or whole-referent loan",
        ));
    }
    Ok(AbstractOperation::StoreStructuralField {
        streaming,
        disposition,
        psi_operation: operation.id,
        destination,
        path: path.to_vec(),
        field,
        value: value.clone(),
        opened_value_type,
    })
}

fn borrowed_window_root(
    machine: &TerminalMachine,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    place: PlaceId,
    required_access: StructuralAccess,
) -> Option<StructuralScalarStoreDestination> {
    let parameter_candidate = exact_parameter_ref(machine, place)
        .map(|parameter| (true, parameter))
        .or_else(|| block_parameter(machine, place).map(|parameter| (false, parameter)));
    if let Some((is_entry_parameter, parameter)) = parameter_candidate
        && ((parameter.access == StructuralAccess::Owned && is_entry_parameter)
            || (required_access.admits_referent(parameter.access)
                && matches!(
                    parameter.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                && !machine
                    .entry_claims
                    .iter()
                    .any(|claim| claim.input == place)
                && !machine
                    .content_entry_claims
                    .iter()
                    .any(|claim| claim.input.root == place)))
    {
        return Some(StructuralScalarStoreDestination::Parameter(
            parameter.clone(),
        ));
    }
    if let Some((block, parameter)) =
        super::primitive_storage::owned_state_storage_parameter(machine, place)
        && block != machine.entry
        && !machine
            .content_entry_claims
            .iter()
            .any(|claim| claim.input.root == place)
    {
        return Some(StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter: parameter.clone(),
        });
    }
    let StructuralScalarStoreDestination::OwnedResult { producer, result } =
        owned_storage_destination(machine, value_types, place)?
    else {
        return None;
    };
    Some(StructuralScalarStoreDestination::OwnedResult { producer, result })
}

fn root_window_loan(
    root: &StructuralScalarStoreDestination,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
) -> bool {
    terminal_semantics::structural_window_selects_child(path, field)
        || path.contains(&StructuralPathSegment::Referent)
        || (path.is_empty() && root.parameter().is_some())
}

fn declared_window_projection(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: &StructuralScalarStoreDestination,
    path: &[StructuralPathSegment],
    field: Option<StructuralFieldId>,
    required_access: StructuralAccess,
) -> Option<terminal_semantics::StructuralCarrier> {
    // When the path crosses a `Referent` segment, check the last crossed
    // reference carrier's access right and forbid owned-result roots that still
    // carry pending qualification establishments.
    if let Some(crossing) = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)
    {
        let carrier = terminal_semantics::structural_window_projection(
            type_index,
            root.structural_type(),
            &path[..crossing],
            None,
        )?;
        let StructuralTypeShape::Reference { access, .. } =
            type_index.find(carrier.structural_type)?.shape
        else {
            return None;
        };
        if !required_access.admits_referent(access)
            || matches!(root, StructuralScalarStoreDestination::OwnedResult { result, .. } if !result.qualification_establishments.is_empty())
        {
            return None;
        }
    }
    terminal_semantics::structural_window_projection(
        type_index,
        root.structural_type(),
        path,
        field,
    )
}

pub(crate) struct SourceSignature<'declaration> {
    pub(crate) structural_type: StructuralTypeId, // Declared structural type of the place.
    access: StructuralAccess, // Access mode (owned or borrowed) as declared on the parameter or operation result.
    multiplicity: StructuralMultiplicity, // Linear/affine/unrestricted multiplicity carried by the place.
    qualifications: &'declaration [semantic_vocabulary::StructuralDomainId], // Direct domain memberships held on the place.
    projected_qualifications: &'declaration [terminal_psi::StructuralPathQualification], // Child-path memberships retained for restorable window checks.
}

impl<'declaration> SourceSignature<'declaration> {
    fn from_parameter(parameter: &'declaration StructuralParameterDeclaration) -> Self {
        Self {
            structural_type: parameter.structural_type,
            access: parameter.access,
            multiplicity: parameter.multiplicity,
            qualifications: &parameter.qualifications,
            projected_qualifications: &parameter.projected_qualifications,
        }
    }

    fn from_operation_result(
        result: &'declaration terminal_psi::StructuralOperationResult,
    ) -> Self {
        Self {
            structural_type: result.structural_type,
            access: StructuralAccess::Owned,
            multiplicity: result.multiplicity,
            qualifications: &result.qualifications,
            projected_qualifications: &result.projected_qualifications,
        }
    }

    pub(crate) fn access(&self) -> StructuralAccess {
        self.access
    }

    pub(crate) fn descriptor_access(
        &self,
        type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    ) -> StructuralAccess {
        if self.access != StructuralAccess::Owned {
            return self.access;
        }
        terminal_semantics::descriptor_results::descriptor_value_access_in(
            type_index,
            self.structural_type,
            self.multiplicity,
        )
        .unwrap_or(self.access)
    }
}

pub(crate) fn source_signature<'machine>(
    machine: &'machine TerminalMachine,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
    place: PlaceId,
) -> Option<SourceSignature<'machine>> {
    if let Some(declaration) = machine.structural_place(place) {
        match declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                if let Some(parameter) = machine.structural_parameters.get(position as usize)
                    && parameter.place == place
                {
                    return Some(SourceSignature::from_parameter(parameter));
                }
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if let Some(parameter) = machine
                    .block(&block)
                    .and_then(|row| row.structural_parameters.get(position as usize))
                    && parameter.place == place
                    && parameter.position == position
                {
                    return Some(SourceSignature::from_parameter(parameter));
                }
            }
            StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => {
                if let Some(parameter) = machine.structural_parameter(place) {
                    return Some(SourceSignature::from_parameter(parameter));
                }
                let mut establishments = value_types
                    .byte_sequence_establishments()
                    .iter()
                    .filter(|&&(destination, _, _)| destination == place)
                    .filter_map(|&(_, block_index, operation_index)| {
                        let operation = &machine.blocks[block_index].operations[operation_index];
                        let OperationKind::EstablishByteSequenceLiteral { qualifications, .. } =
                            &operation.kind
                        else {
                            return None;
                        };
                        matches!(operation.result, OperationResult::Unit).then_some(qualifications)
                    });
                let qualifications = establishments.next()?;
                return establishments.next().is_none().then_some(SourceSignature {
                    structural_type,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications,
                    projected_qualifications: &[],
                });
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                if let Some(result) = machine
                    .operation(producer)
                    .and_then(|operation| operation.result.structural())
                    .filter(|result| result.place == place)
                {
                    return Some(SourceSignature::from_operation_result(result));
                }
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
        }
    }
    if let Some(parameter) = machine.structural_parameter(place) {
        return Some(SourceSignature::from_parameter(parameter));
    }
    if let Some(parameter) = block_parameter(machine, place) {
        return Some(SourceSignature::from_parameter(parameter));
    }
    machine.structural_place(place)?;
    machine.operations().find_map(|operation| {
        operation
            .result
            .structural()
            .filter(|result| result.place == place)
            .map(SourceSignature::from_operation_result)
    })
}

pub(crate) fn block_parameter(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&StructuralParameterDeclaration> {
    let declaration = machine.structural_place(place)?;
    let StructuralPlaceKind::BlockParameter { block, position } = declaration.kind else {
        return None;
    };
    machine
        .block(&block)?
        .structural_parameters
        .get(position as usize)
        .filter(|parameter| parameter.place == place && parameter.position == position)
}
