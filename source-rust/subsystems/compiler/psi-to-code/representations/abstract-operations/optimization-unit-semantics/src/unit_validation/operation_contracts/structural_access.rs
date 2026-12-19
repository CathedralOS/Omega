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
        match &node.operation {
            O::EstablishTrivialAffineLocal {
                place: declaration,
                structural_type,
                ..
            } if declaration.id == place && trivial_affine_type.is_none() => {
                trivial_affine_type = Some(structural_type.id);
            }
            O::EstablishByteSequenceLiteral {
                place: declaration,
                structural_type,
                ..
            } if declaration.id == place && byte_literal_type.is_none() => {
                byte_literal_type = Some(structural_type.id);
            }
            O::EstablishActivationClaim { .. }
            | O::ReleaseActivationClaim { .. }
            | O::SplitActivationClaim { .. }
            | O::MergeActivationClaim { .. }
            | O::EstablishNativeCodeLayout { .. }
            | O::MachineAddress { .. }
            | O::ActivateTaskRegister { .. }
            | O::ReloadSegmentDescriptors { .. }
            | O::ReadSegmentSelector { .. }
            | O::ReadTaskRegister { .. }
            | O::GlobalDescriptorTable { .. }
            | O::FxState { .. }
            | O::ObserveStorageLocation { .. }
            | O::EstablishScalarArray { .. }
            | O::EstablishStructuralArray { .. }
            | O::EstablishPrimitiveLocal { .. }
            | O::PrimitiveLocalStore { .. }
            | O::PrimitiveScalarRead { .. }
            | O::StructuralCaseMembership { .. }
            | O::ByteSequenceSubslice { .. }
            | O::ByteSequenceRead { .. }
            | O::ByteSequencePredicate { .. }
            | O::ByteSequenceEqual { .. }
            | O::ByteSequenceWrite { .. }
            | O::StructuralByteSequenceFieldByteStore { .. }
            | O::ByteSequenceStore { .. }
            | O::StructuralByteSequenceFieldStore { .. }
            | O::StructuralByteViewFieldStore { .. }
            | O::StructuralByteSequenceFieldRead { .. }
            | O::StructuralByteSequenceFieldLength { .. }
            | O::ByteSequenceLength { .. }
            | O::EstablishElementView { .. }
            | O::ElementViewLength { .. }
            | O::ElementViewRead { .. }
            | O::ElementViewWrite { .. }
            | O::ElementViewSubslice { .. }
            | O::ElementViewFixedArray { .. }
            | O::WriteOnlyPrimitiveStore { .. }
            | O::StructuralScalarFieldStore { .. }
            | O::MoveStructuralField { .. }
            | O::MoveStructuralValue { .. }
            | O::DecomposeStructuralValue { .. }
            | O::TransformContent { .. }
            | O::PackedIntegerUnary { .. }
            | O::PackedIntegerBinary { .. }
            | O::PackedFloatUnary { .. }
            | O::PackedFloatBinary { .. }
            | O::PackedIntegerTernary { .. }
            | O::PackedFloatTernary { .. }
            | O::StructuralLeafCopy { .. }
            | O::StoreStructuralField { .. }
            | O::AtomicEvent { .. }
            | O::EstablishCase { .. }
            | O::EstablishByteSequenceConcatenation { .. }
            | O::EstablishByteSequenceLiteral { .. }
            | O::EstablishTrivialAffineLocal { .. }
            | O::EstablishZeroedStructural { .. }
            | O::EstablishStructuralLocal { .. }
            | O::EstablishRecord { .. }
            | O::CallStructural { .. }
            | O::SelectMachine { .. }
            | O::BoundaryCall { .. }
            | O::PortWrite { .. }
            | O::RegisterAccess { .. }
            | O::Call { .. }
            | O::IntegerConstant { .. }
            | O::IeeeFloatConstant { .. }
            | O::FloatResultPolicy { .. }
            | O::NearestIeeeFloatFusedMultiplyAdd { .. }
            | O::IeeeFloatCompare { .. }
            | O::BooleanConstant { .. }
            | O::StructuralScalarFieldRead { .. }
            | O::BooleanNot { .. }
            | O::BooleanEqual { .. }
            | O::IntegerEqual { .. }
            | O::IntegerLessThan { .. }
            | O::IntegerLessOrEqual { .. }
            | O::IntegerBitwiseNot { .. }
            | O::IntegerBitOp { .. }
            | O::IntegerWiden { .. }
            | O::IntegerExactCast { .. }
            | O::ScalarRepresentationView { .. }
            | O::IntegerBitwiseAnd { .. }
            | O::IntegerBitwiseOr { .. }
            | O::IntegerBitwiseXor { .. }
            | O::IntegerShift { .. }
            | O::IntegerArithmetic { .. }
            | O::TrappingInteger { .. }
            | O::Jump { .. }
            | O::Conditional { .. }
            | O::StructuralCase { .. }
            | O::Return { .. }
            | O::ReturnUnit { .. }
            | O::ReturnStructural { .. }
            | O::EstablishAccessReference { .. }
            | O::BorrowAt { .. }
            | O::UpgradeMutability { .. }
            | O::EstablishReference { .. }
            | O::ReleaseReference { .. }
            | O::EliminateEmpty { .. }
            | O::InvokeNoNormal { .. }
            | O::ExternalCompletion { .. }
            | O::Crash { .. }
            | O::PrivilegeExit { .. } => {}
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
        match operation {
            element_view_or_byte_subslice_pattern!(source, ..) => {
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
                                    structural_type,
                                    ..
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
            }
            O::EstablishElementView {
                source,
                destination,
                ..
            } => {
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
            }
            abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
            | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
            | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
            | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
            | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
            | abstract_operations::AbstractOperation::MachineAddress { .. }
            | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
            | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
            | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
            | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
            | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
            | abstract_operations::AbstractOperation::FxState { .. }
            | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
            | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
            | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
            | abstract_operations::AbstractOperation::EstablishPrimitiveLocal { .. }
            | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
            | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
            | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
            | abstract_operations::AbstractOperation::ByteSequenceRead { .. }
            | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
            | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
            | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore {
                ..
            }
            | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
            | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength {
                ..
            }
            | abstract_operations::AbstractOperation::ByteSequenceLength { .. }
            | abstract_operations::AbstractOperation::ElementViewLength { .. }
            | abstract_operations::AbstractOperation::ElementViewRead { .. }
            | abstract_operations::AbstractOperation::ElementViewWrite { .. }
            | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
            | abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore { .. }
            | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
            | abstract_operations::AbstractOperation::MoveStructuralField { .. }
            | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
            | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
            | abstract_operations::AbstractOperation::TransformContent { .. }
            | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
            | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
            | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
            | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
            | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
            | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
            | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
            | abstract_operations::AbstractOperation::StoreStructuralField { .. }
            | abstract_operations::AbstractOperation::AtomicEvent { .. }
            | abstract_operations::AbstractOperation::EstablishCase { .. }
            | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation {
                ..
            }
            | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
            | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
            | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
            | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
            | abstract_operations::AbstractOperation::EstablishRecord { .. }
            | abstract_operations::AbstractOperation::CallStructural { .. }
            | abstract_operations::AbstractOperation::SelectMachine { .. }
            | abstract_operations::AbstractOperation::BoundaryCall { .. }
            | abstract_operations::AbstractOperation::PortWrite { .. }
            | abstract_operations::AbstractOperation::RegisterAccess { .. }
            | abstract_operations::AbstractOperation::Call { .. }
            | abstract_operations::AbstractOperation::IntegerConstant { .. }
            | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
            | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
            | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
            | abstract_operations::AbstractOperation::BooleanConstant { .. }
            | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
            | abstract_operations::AbstractOperation::BooleanNot { .. }
            | abstract_operations::AbstractOperation::BooleanEqual { .. }
            | abstract_operations::AbstractOperation::IntegerEqual { .. }
            | abstract_operations::AbstractOperation::IntegerLessThan { .. }
            | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
            | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
            | abstract_operations::AbstractOperation::IntegerBitOp { .. }
            | abstract_operations::AbstractOperation::IntegerWiden { .. }
            | abstract_operations::AbstractOperation::IntegerExactCast { .. }
            | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
            | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
            | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
            | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
            | abstract_operations::AbstractOperation::IntegerShift { .. }
            | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
            | abstract_operations::AbstractOperation::TrappingInteger { .. }
            | abstract_operations::AbstractOperation::Jump { .. }
            | abstract_operations::AbstractOperation::Conditional { .. }
            | abstract_operations::AbstractOperation::StructuralCase { .. }
            | abstract_operations::AbstractOperation::Return { .. }
            | abstract_operations::AbstractOperation::ReturnUnit { .. }
            | abstract_operations::AbstractOperation::ReturnStructural { .. }
            | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
            | abstract_operations::AbstractOperation::BorrowAt { .. }
            | abstract_operations::AbstractOperation::UpgradeMutability { .. }
            | abstract_operations::AbstractOperation::EstablishReference { .. }
            | abstract_operations::AbstractOperation::ReleaseReference { .. }
            | abstract_operations::AbstractOperation::EliminateEmpty { .. }
            | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
            | abstract_operations::AbstractOperation::ExternalCompletion { .. }
            | abstract_operations::AbstractOperation::Crash { .. }
            | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {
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
