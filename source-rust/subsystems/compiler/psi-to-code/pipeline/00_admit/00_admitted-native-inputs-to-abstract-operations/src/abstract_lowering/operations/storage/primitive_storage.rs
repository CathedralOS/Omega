// Support module for `abstract_lowering::operations::storage`: resolves primitive structural places and lowers `EstablishPrimitiveLocal` and `PrimitiveScalarRead`.

use abstract_operations::{AbstractOperation, AbstractResult};
use semantic_vocabulary::{PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
    StructuralTypeShape, TerminalMachine,
};

use crate::abstract_lowering::operations::LoweringError;

// Fast-path indexed lookup via the place table, falling back to a scan of machine parameters when no matching place entry exists.
pub(crate) fn parameter(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&terminal_psi::StructuralParameterDeclaration> {
    if let Some(declaration) = machine.structural_place(place) {
        match declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                if let Some(parameter) = machine.structural_parameters.get(position as usize)
                    && parameter.place == place
                {
                    return Some(parameter);
                }
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if let Some(parameter) = machine
                    .block(&block)
                    .and_then(|row| row.structural_parameters.get(position as usize))
                    && parameter.place == place
                    && parameter.position == position
                {
                    return Some(parameter);
                }
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {}
        }
    }
    machine
        .structural_parameters
        .iter()
        .find(|row| row.place == place)
}

pub(crate) fn owned_state_storage_parameter(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<(
    semantic_vocabulary::BlockId,
    &terminal_psi::StructuralParameterDeclaration,
)> {
    let declaration = machine.structural_place(place)?;
    let StructuralPlaceKind::BlockParameter { block, position } = declaration.kind else {
        return None;
    };
    let parameter = machine
        .block(&block)?
        .structural_parameters
        .get(position as usize)?;
    (parameter.place == place
        && parameter.position == position
        && parameter.access == StructuralAccess::Owned)
        .then_some((block, parameter))
}

pub(crate) fn local(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&StructuralOperationResult> {
    let (operation, result) = owned_result(machine, place)?;
    (result.multiplicity == StructuralMultiplicity::Unrestricted
        && matches!(
            operation.kind,
            OperationKind::EstablishPrimitiveLocal { .. }
        ))
    .then_some(result)
}

fn owned_result(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<(&Operation, &StructuralOperationResult)> {
    let declaration = machine.structural_place(place)?;
    let (producer, structural_type) = declaration.kind.as_operation_result()?;
    let operation = machine.operation(producer)?;
    let result = operation.result.structural()?;
    (result.place == place && result.structural_type == structural_type)
        .then_some((operation, result))
}

pub(crate) fn scalar_type(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    identity: StructuralTypeId,
) -> Option<ScalarType> {
    match type_index.find(identity)?.shape {
        StructuralTypeShape::PrimitiveScalar(scalar_type) => Some(scalar_type),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    packages: &terminal_semantics::packages::CheckedPackageSites,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    values: &crate::abstract_lowering::operations::ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    match operation.kind {
        OperationKind::EstablishPrimitiveLocal {
            value,
            range_obligation,
        } => {
            let invalid = || LoweringError::InvalidPrimitiveLocalEstablishment(operation.id);
            let result = operation.result.structural().ok_or_else(invalid)?;
            if local(machine, result.place) != Some(result) {
                return Err(invalid());
            }
            let scalar_type =
                scalar_type(type_index, result.structural_type).ok_or_else(invalid)?;
            if values.get(&value) != Some(&scalar_type) {
                return Err(invalid());
            }
            Ok(AbstractOperation::EstablishPrimitiveLocal {
                psi_operation: operation.id,
                result: result.clone(),
                value: AbstractResult { value, scalar_type },
                range_obligation,
            })
        }
        OperationKind::PrimitiveScalarRead { source, ref path } => {
            let invalid = || LoweringError::InvalidPrimitiveScalarRead(operation.id);
            let result = operation.result.scalar().ok_or_else(invalid)?;
            let identity = owned_result(machine, source)
                .map(|(_, result)| result.structural_type)
                .or_else(|| {
                    parameter(machine, source)
                        .filter(|parameter| {
                            matches!(
                                parameter.access,
                                terminal_psi::reading_borrow_pair_pattern!()
                            ) || parameter.access == StructuralAccess::Owned
                        })
                        .map(|parameter| parameter.structural_type)
                })
                .ok_or_else(invalid)?;
            let storage_scalar =
                super::primitive_projection::read_leaf_type(type_index, identity, path, |index| {
                    values.get(&index).copied()
                })
                .ok_or_else(invalid)?;
            // A checked package projection can expose a different scalar view than the raw backing storage; validate the result against the projected type while preserving `storage_scalar` for downstream loads.
            let expected = match packages.projected_field(machine.id, operation.id) {
                Some(field) => packages
                    .field_type(machine.id, operation.id, field)
                    .and_then(terminal_psi::StructuralFieldType::scalar_type)
                    .ok_or_else(invalid)?,
                None => storage_scalar,
            };
            if expected != result.scalar_type {
                return Err(invalid());
            }
            Ok(AbstractOperation::PrimitiveScalarRead {
                storage_scalar,
                psi_operation: operation.id,
                source,
                path: path.clone(),
                result: result.into(),
            })
        }
        _ => Err(LoweringError::InvalidPrimitiveLocalEstablishment(
            operation.id,
        )),
    }
}
