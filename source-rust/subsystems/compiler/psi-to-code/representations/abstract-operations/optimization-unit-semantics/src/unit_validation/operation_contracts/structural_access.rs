// Resolves the structural type, multiplicity, and access granted by a place's defining parameter or operation.

use abstract_operations::AbstractOperation as O;

use abstract_operations::element_view_or_byte_subslice_pattern;
use optimization_unit::PsiOptimizationFunction;
use semantic_vocabulary::{PlaceId, StructuralTypeId};

use terminal_psi::StructuralAccess;

#[derive(Debug, Clone, Copy)]
pub(crate) struct StructuralSourceContract {
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) multiplicity: terminal_psi::StructuralMultiplicity,
    pub(crate) access: StructuralAccess, // Maximum access level this source can legally supply.
}

pub(crate) fn structural_source_contract(
    caller: &PsiOptimizationFunction,
    place: PlaceId,
) -> Option<StructuralSourceContract> {
    if let Some(parameter) = caller.arrival_parameter(place) {
        return Some(StructuralSourceContract {
            structural_type: parameter.structural_type,
            multiplicity: parameter.multiplicity,
            access: parameter.access,
        });
    }
    let mut trivial_affine_type = None;
    let mut byte_literal_type = None;
    for node in caller.block_nodes() {
        if let Some(metadata) = node.operation.structural_result_metadata()
            && metadata.result.place == place
            && let Some(contract) = structural_operation_result_contract(caller, &node.operation)
        {
            return Some(contract);
        }
        if let O::EstablishTrivialAffineLocal {
            place: declaration,
            structural_type,
            ..
        } = &node.operation
            && declaration.id == place
            && trivial_affine_type.is_none()
        {
            trivial_affine_type = Some(structural_type.id);
        } else if let O::EstablishByteSequenceLiteral {
            place: declaration,
            structural_type,
            ..
        } = &node.operation
            && declaration.id == place
            && byte_literal_type.is_none()
        {
            byte_literal_type = Some(structural_type.id);
        }
    }
    if let Some(structural_type) = trivial_affine_type {
        return Some(StructuralSourceContract {
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
        });
    }
    byte_literal_type.map(|structural_type| StructuralSourceContract {
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
    })
}

pub(crate) fn structural_operation_result_contract(
    caller: &PsiOptimizationFunction,
    operation: &O,
) -> Option<StructuralSourceContract> {
    let metadata = operation.structural_result_metadata()?;
    let access = match metadata.role {
        abstract_operations::StructuralResultRole::OwnedValue => StructuralAccess::Owned,
        abstract_operations::StructuralResultRole::PrimitiveLocalStorage => {
            StructuralAccess::MutableBorrow
        }
        abstract_operations::StructuralResultRole::ViewRecipe => view_access(caller, operation)?,
    };
    let result = metadata.result;
    Some(StructuralSourceContract {
        structural_type: result.structural_type,
        multiplicity: result.multiplicity,
        access,
    })
}

// Walks backward through chained view/subslice operations to verify that the
// originating place supplies the requested access. Bounding the loop by
// `caller.structural_places.len()` guarantees termination on cyclic graphs.
fn view_access(caller: &PsiOptimizationFunction, operation: &O) -> Option<StructuralAccess> {
    use semantic_vocabulary::StructuralPlaceKind;
    use terminal_psi::{StructuralAccess as Access, StructuralMultiplicity as Multiplicity};

    let (_, initial) = operation.structural_result()?;
    let mut place = initial.place;
    let mut current = Some(operation);
    let mut expected_type = Some(initial.structural_type);
    let mut requested = None;
    let mut required = Access::SharedBorrow;
    for _ in 0..caller.structural_places.len() {
        let mut declarations = caller
            .structural_places
            .iter()
            .filter(|row| row.id == place);
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        if let Some(parameter) = caller.arrival_parameter(place) {
            if expected_type.is_some_and(|identity| identity != parameter.structural_type)
                || (expected_type.is_some()
                    && !matches!(
                        parameter.access,
                        Access::SharedBorrow | Access::MutableBorrow
                    ))
                || !structural_access_can_supply(parameter.access, required)
            {
                return None;
            }
            return requested;
        }
        let (producer, structural_type) = match declaration.kind {
            StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } => (producer, structural_type),
            StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } if required == Access::SharedBorrow
                && expected_type.is_none_or(|identity| identity == structural_type) =>
            {
                return requested;
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
        };
        let recorded = caller
            .block_nodes()
            .find(|node| node.operation.psi_operation() == Some(producer))?;
        let operation = current.take().unwrap_or(&recorded.operation);
        if operation != &recorded.operation {
            return None;
        }
        let (actual_producer, result) = operation.structural_result()?;
        if producer != actual_producer
            || result.place != place
            || result.structural_type != structural_type
            || expected_type.is_some_and(|identity| identity != structural_type)
        {
            return None;
        }
        if let element_view_or_byte_subslice_pattern!(source, ..) = operation {
            if !result.qualifications.is_empty()
                || result
                    .projected_qualifications
                    .iter()
                    .any(|row| !row.is_element_membership())
                || !result.qualification_establishments.is_empty()
                || !result.claims.is_empty()
            {
                return None;
            }
            let access = match result.multiplicity {
                Multiplicity::Unrestricted => Access::SharedBorrow,
                Multiplicity::Affine => Access::MutableBorrow,
                _ => return None,
            };
            if !structural_access_can_supply(access, required) {
                return None;
            }
            requested.get_or_insert(access);
            required = access;
            if !structural_access_can_supply(source.access, required) {
                return None;
            }
            expected_type = if source.path.is_empty() {
                Some(
                    if let Some(parameter) = caller.arrival_parameter(source.place) {
                        parameter.structural_type
                    } else {
                        let declaration = caller
                            .structural_places
                            .iter()
                            .find(|declaration| declaration.id == source.place)?;
                        match declaration.kind {
                            StructuralPlaceKind::OperationResult {
                                structural_type, ..
                            }
                            | StructuralPlaceKind::ByteSequenceLiteral {
                                structural_type, ..
                            } => structural_type,
                            StructuralPlaceKind::Parameter { .. }
                            | StructuralPlaceKind::BlockParameter { .. }
                            | StructuralPlaceKind::Result
                            | StructuralPlaceKind::ProviderAttachment { .. }
                            | StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
                        }
                    },
                )
            } else {
                None
            };
            place = source.place;
        } else if let O::EstablishElementView {
            source,
            destination,
            ..
        } = operation
        {
            if *destination != result.place
                || !matches!(
                    (source.access, result.multiplicity),
                    (Access::SharedBorrow, Multiplicity::Unrestricted)
                        | (Access::MutableBorrow, Multiplicity::Affine)
                )
                || !structural_access_can_supply(source.access, required)
                || !result.qualifications.is_empty()
                || result
                    .projected_qualifications
                    .iter()
                    .any(|row| !row.is_element_membership())
                || !result.qualification_establishments.is_empty()
                || !result.claims.is_empty()
            {
                return None;
            }
            requested.get_or_insert(source.access);
            required = source.access;
            expected_type = None;
            place = source.place;
        } else {
            let source = structural_operation_result_contract(caller, operation)?;
            let access = if expected_type.is_some() && source.access == Access::Owned {
                operation.materialized_structural_result()?;
                match source.multiplicity {
                    Multiplicity::Unrestricted => Access::SharedBorrow,
                    Multiplicity::Affine => Access::MutableBorrow,
                    Multiplicity::Linear => return None,
                }
            } else {
                source.access
            };
            return if structural_access_can_supply(access, required) {
                requested
            } else {
                None
            };
        }
    }
    None
}

pub(crate) fn structural_access_can_supply(
    source: StructuralAccess,
    presented: StructuralAccess,
) -> bool {
    match source {
        StructuralAccess::Owned => true,
        StructuralAccess::SharedBorrow => presented == StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow => matches!(
            presented,
            StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
        ),
        StructuralAccess::WriteOnlyBorrow => presented == StructuralAccess::WriteOnlyBorrow,
    }
}
