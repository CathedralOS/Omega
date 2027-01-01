// Lowers byte-sequence length, read, predicate, equality, and subslice
// operations and resolves byte-view descriptors back to their underlying
// parameters, literals, owned homes, or subslices.

use super::descriptor_operands::observes_measured_length;
use super::descriptor_operands::refusal;
use super::{KnownInteger, KnownScalar};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::scalar::expressions::{insert_value, unsigned_u64_endpoint};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractOperation, AbstractStructuralCallResult};
use calling_conventions::ValueShape;
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::{
    IntegerSign, OperationId, PlaceId, ScalarType, StructuralTypeId, ValueId,
};
use target_operations::TargetByteView;
use target_operations::{
    TargetBooleanExpression, TargetIntegerExpression, TargetStructuralParameter,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralTypeShape,
};
use terminal_semantics::descriptor_results::result_access;
use terminal_semantics::{descriptor_parameter_access, fixed_byte_extent};

pub(crate) fn block_source(
    function: &optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
    structural_types: &StructuralTypeLookup<'_>,
) -> Option<(
    target_operations::TargetStructuralArgumentSource,
    StructuralTypeId,
)> {
    function.blocks.iter().find_map(|entry| {
        let parameter = entry
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)?;
        (entry.id != function.entry && is_immutable_byte_parameter(parameter, structural_types))
            .then_some((
                target_operations::TargetStructuralArgumentSource::BlockParameter {
                    block: entry.id,
                    place,
                },
                parameter.structural_type,
            ))
    })
}

pub(crate) fn is_immutable_byte_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    parameter.access == StructuralAccess::SharedBorrow
        && is_byte_parameter(parameter, structural_types)
}

pub(crate) fn is_immutable_byte_carrier_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    structural_storage_queries::owner_loans::is_shared_byte_view(parameter, |identity| {
        structural_types.get(identity).copied()
    })
}

pub(crate) fn is_byte_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    structural_types
        .get(parameter.structural_type)
        .is_some_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
        && terminal_semantics::view_descriptor_parameter(parameter, structural_types.declarations())
}

// A `BorrowedView` stores `(ptr, len)` (16 bytes), a `BoundedView` carries
// only its base pointer (8 bytes, capacity is static), and a `BoundedOwned`
// stores an 8-byte live length header followed by `capacity` inline bytes.
pub(crate) fn byte_view_referent_size(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> Option<u32> {
    match structural_types.get(parameter.structural_type)?.shape {
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            ..
        }) => Some(16),
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
            ..
        }) => Some(8),
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity,
        }) => u32::try_from(capacity.checked_add(8)?).ok(),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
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

pub(crate) fn is_owner_loan(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    structural_storage_queries::owner_loans::is_bounded_owner_loan(parameter, |identity| {
        structural_types.get(identity).copied()
    })
}

pub(crate) fn is_owned_byte_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    structural_storage_queries::owner_loans::is_owned_bounded_byte_parameter(
        parameter,
        |identity| structural_types.get(identity).copied(),
    )
}

pub(crate) fn lower_byte_observation_with_lengths(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters: &[TargetStructuralParameter],
    backings: super::element_views::ElementViewBackings<'_>,
    values: &mut crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<ValueId, StructuralArgument>,
    provenance: &mut Vec<OperationId>,
) -> Result<bool, LoweringError> {
    if let AbstractOperation::ByteSequenceSubslice {
        psi_operation,
        result,
        ..
    } = operation
    {
        resolve_byte_view(
            function,
            structural_types,
            parameters,
            backings,
            values,
            lengths,
            result.place,
            &mut Vec::new(),
        )?;
        provenance.push(*psi_operation);
        return Ok(true);
    }
    if let AbstractOperation::ByteSequencePredicate {
        psi_operation,
        result,
        operand,
        predicate,
    } = operation
    {
        let invalid = || super::descriptor_operands::refusal(function, &operation);
        if result.scalar_type != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) {
            return Err(invalid());
        }
        validate_whole_operand(
            function,
            structural_types,
            backings,
            values,
            operand,
            &invalid,
        )?;
        insert_value(
            values,
            result.value,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::ByteSequencePredicate {
                psi_operation: *psi_operation,
                source_value: result.value,
                operand: operand.clone(),
                predicate: *predicate,
            }),
        )?;
        provenance.push(*psi_operation);
        return Ok(true);
    }
    if let AbstractOperation::ByteSequenceEqual {
        psi_operation,
        result,
        left,
        right,
    } = operation
    {
        let invalid = || super::descriptor_operands::refusal(function, &operation);
        if result.scalar_type != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) {
            return Err(invalid());
        }
        for operand in [left, right] {
            validate_whole_operand(
                function,
                structural_types,
                backings,
                values,
                operand,
                &invalid,
            )?;
        }
        insert_value(
            values,
            result.value,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::ByteSequenceEqual {
                psi_operation: *psi_operation,
                source_value: result.value,
                left: left.clone(),
                right: right.clone(),
            }),
        )?;
        provenance.push(*psi_operation);
        return Ok(true);
    }
    if let AbstractOperation::ByteSequenceLength {
        psi_operation,
        result,
        source,
    } = operation
    {
        let invalid = || super::descriptor_operands::refusal(function, &operation);
        let Some(scalar_type) = result.scalar_type.as_integer() else {
            return Err(invalid());
        };
        if scalar_type.sign() != IntegerSign::Unsigned || scalar_type.bits() != Some(64) {
            return Err(invalid());
        }
        let (selected, indices) = super::descriptor_operands::descriptor_metadata_projection(
            function,
            structural_types,
            backings,
            source,
        )?;
        let declaration = structural_types
            .get(selected)
            .copied()
            .ok_or_else(invalid)?;
        if matches!(declaration.shape, StructuralTypeShape::FixedArray { .. }) {
            let length =
                terminal_semantics::fixed_byte_extent(structural_types.declarations(), selected)
                    .ok_or_else(invalid)?;
            insert_value(
                values,
                result.value,
                KnownScalar::Integer {
                    scalar_type,
                    value: KnownInteger::Immediate(IntegerValue::Unsigned(u128::from(length))),
                },
            )?;
            provenance.push(*psi_operation);
            return Ok(true);
        }
        let StructuralTypeShape::ByteSequence(carrier) = &declaration.shape else {
            return Err(invalid());
        };
        let value = match carrier {
            terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                KnownInteger::Immediate(IntegerValue::Unsigned(u128::from(*capacity)))
            }
            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => {
                KnownInteger::Runtime(TargetIntegerExpression::ByteSequenceLength {
                    psi_operation: *psi_operation,
                    source_value: result.value,
                    source: source.clone(),
                    indices: indices.into(),
                    // `BoundedOwned` places its live length at offset 0 before
                    // inline bytes; `BorrowedView` places `(ptr, len)` so length
                    // sits at byte offset 8.
                    length_byte_offset: if matches!(
                        carrier,
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    ) {
                        0
                    } else {
                        8
                    },
                })
            }
        };
        insert_value(
            values,
            result.value,
            KnownScalar::Integer { scalar_type, value },
        )?;
        provenance.push(*psi_operation);
        return Ok(true);
    }
    let AbstractOperation::ByteSequenceRead {
        psi_operation,
        result,
        source,
        index,
        length,
        obligation,
        ..
    } = operation
    else {
        return Ok(false);
    };
    let (psi_operation, result) = (*psi_operation, *result);
    let invalid = || super::descriptor_operands::refusal(function, &operation);
    let Some(scalar_type) = result.scalar_type.as_integer() else {
        return Err(invalid());
    };
    if scalar_type.sign() != IntegerSign::Unsigned
        || !matches!(scalar_type.bits(), Some(8 | 32 | 64))
    {
        return Err(invalid());
    }
    let (selected, indices) = super::descriptor_operands::descriptor_projection(
        function,
        structural_types,
        backings,
        source,
    )?;
    if !structural_types.get(selected).is_some_and(|row| {
        row.shape.is_borrowed_byte_carrier() || row.shape.is_bounded_owned_byte_sequence()
    }) {
        return Err(invalid());
    }
    let Some(KnownScalar::Integer {
        scalar_type: index_type,
        value: index_value,
    }) = values.get(index)
    else {
        return Err(invalid());
    };
    if index_type.sign() != IntegerSign::Unsigned
        || index_type.bits() != Some(64)
        || !observes_measured_length(values, lengths, *length, source, true)
    {
        return Err(invalid());
    }
    let expression = TargetIntegerExpression::ByteSequenceRead {
        psi_operation,
        source_value: result.value,
        source: source.clone(),
        indices: indices.into(),
        index: index_value.into_operand(*index)?,
        length: *length,
        obligation: *obligation,
    };
    insert_value(
        values,
        result.value,
        KnownScalar::Integer {
            scalar_type,
            value: KnownInteger::Runtime(expression),
        },
    )?;
    provenance.push(psi_operation);
    Ok(true)
}

pub(crate) fn resolve_byte_view(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters: &[TargetStructuralParameter],
    backings: super::element_views::ElementViewBackings<'_>,
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<ValueId, StructuralArgument>,
    place: PlaceId,
    active: &mut [PlaceId],
) -> Result<(TargetByteView, StructuralAccess), LoweringError> {
    let invalid = || {
        refusal(
            function,
            &(place, backings.homes.get(&place), values, lengths),
        )
    };
    if active.contains(&place) {
        return Err(invalid());
    }
    if let Some((psi_operation, result)) =
        descriptor_result(function, place, structural_types, backings.homes)
        && structural_types
            .get(result.structural_type)
            .is_some_and(|row| row.shape.is_borrowed_byte_carrier())
    {
        if backings
            .homes
            .get(&place)
            .and_then(|home| home.operation_result())
            != Some((psi_operation, result))
        {
            return Err(invalid());
        }
        return Ok((
            TargetByteView::Result {
                psi_operation,
                place,
                structural_type: result.structural_type,
            },
            result_access(structural_types.declarations(), result).ok_or_else(invalid)?,
        ));
    }
    let mut owned_match: Option<(OperationId, &terminal_psi::StructuralOperationResult)> = None;
    let mut owned_match_count = 0usize;
    let mut literal_op = None;
    let mut establish_view_op = None;
    let mut subslice_op = None;
    for operation in function.operations() {
        match operation {
            AbstractOperation::EstablishByteSequenceConcatenation {
                psi_operation,
                result,
                ..
            }
            | AbstractOperation::CallStructural {
                psi_operation,
                result: AbstractStructuralCallResult::Structural { result, .. },
                ..
            } if result.place == place => {
                if result.multiplicity == StructuralMultiplicity::Unrestricted
                    && result.projected_qualifications.is_empty()
                    && result.qualification_establishments.is_empty()
                    && result.claims.is_empty()
                    && structural_types
                        .get(result.structural_type)
                        .is_some_and(|declaration| {
                            declaration.shape.is_bounded_owned_byte_sequence()
                        })
                {
                    owned_match_count += 1;
                    if owned_match_count == 1 {
                        owned_match = Some((*psi_operation, result));
                    } else {
                        owned_match = None;
                    }
                }
            }
            AbstractOperation::EstablishByteSequenceLiteral {
                place: declaration, ..
            } if literal_op.is_none() && declaration.id == place => {
                literal_op = Some(operation);
            }
            AbstractOperation::EstablishElementView { destination, .. }
                if establish_view_op.is_none() && *destination == place =>
            {
                establish_view_op = Some(operation);
            }
            AbstractOperation::ByteSequenceSubslice { result, .. }
                if subslice_op.is_none() && result.place == place =>
            {
                subslice_op = Some(operation);
            }
            AbstractOperation::EstablishActivationClaim { .. }
            | AbstractOperation::ReleaseActivationClaim { .. }
            | AbstractOperation::SplitActivationClaim { .. }
            | AbstractOperation::MergeActivationClaim { .. }
            | AbstractOperation::EstablishNativeCodeLayout { .. }
            | AbstractOperation::MachineAddress { .. }
            | AbstractOperation::ActivateTaskRegister { .. }
            | AbstractOperation::ReloadSegmentDescriptors { .. }
            | AbstractOperation::ReadSegmentSelector { .. }
            | AbstractOperation::ReadTaskRegister { .. }
            | AbstractOperation::GlobalDescriptorTable { .. }
            | AbstractOperation::FxState { .. }
            | AbstractOperation::ObserveStorageLocation { .. }
            | AbstractOperation::EstablishScalarArray { .. }
            | AbstractOperation::EstablishStructuralArray { .. }
            | AbstractOperation::EstablishPrimitiveLocal { .. }
            | AbstractOperation::PrimitiveLocalStore { .. }
            | AbstractOperation::PrimitiveScalarRead { .. }
            | AbstractOperation::StructuralCaseMembership { .. }
            | AbstractOperation::ByteSequenceSubslice { .. }
            | AbstractOperation::ByteSequenceRead { .. }
            | AbstractOperation::ByteSequencePredicate { .. }
            | AbstractOperation::ByteSequenceEqual { .. }
            | AbstractOperation::ByteSequenceWrite { .. }
            | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
            | AbstractOperation::ByteSequenceStore { .. }
            | AbstractOperation::StructuralByteSequenceFieldStore { .. }
            | AbstractOperation::StructuralByteViewFieldStore { .. }
            | AbstractOperation::StructuralByteSequenceFieldRead { .. }
            | AbstractOperation::StructuralByteSequenceFieldLength { .. }
            | AbstractOperation::ByteSequenceLength { .. }
            | AbstractOperation::EstablishElementView { .. }
            | AbstractOperation::ElementViewLength { .. }
            | AbstractOperation::ElementViewRead { .. }
            | AbstractOperation::ElementViewWrite { .. }
            | AbstractOperation::ElementViewSubslice { .. }
            | AbstractOperation::ElementViewFixedArray { .. }
            | AbstractOperation::WriteOnlyPrimitiveStore { .. }
            | AbstractOperation::StructuralScalarFieldStore { .. }
            | AbstractOperation::MoveStructuralField { .. }
            | AbstractOperation::MoveStructuralValue { .. }
            | AbstractOperation::DecomposeStructuralValue { .. }
            | AbstractOperation::TransformContent { .. }
            | AbstractOperation::PackedIntegerUnary { .. }
            | AbstractOperation::PackedIntegerBinary { .. }
            | AbstractOperation::PackedFloatUnary { .. }
            | AbstractOperation::PackedFloatBinary { .. }
            | AbstractOperation::PackedIntegerTernary { .. }
            | AbstractOperation::PackedFloatTernary { .. }
            | AbstractOperation::StructuralLeafCopy { .. }
            | AbstractOperation::StoreStructuralField { .. }
            | AbstractOperation::AtomicEvent { .. }
            | AbstractOperation::EstablishCase { .. }
            | AbstractOperation::EstablishByteSequenceConcatenation { .. }
            | AbstractOperation::EstablishByteSequenceLiteral { .. }
            | AbstractOperation::EstablishTrivialAffineLocal { .. }
            | AbstractOperation::EstablishZeroedStructural { .. }
            | AbstractOperation::EstablishStructuralLocal { .. }
            | AbstractOperation::EstablishRecord { .. }
            | AbstractOperation::CallStructural { .. }
            | AbstractOperation::SelectMachine { .. }
            | AbstractOperation::BoundaryCall { .. }
            | AbstractOperation::PortWrite { .. }
            | AbstractOperation::RegisterAccess { .. }
            | AbstractOperation::IntegerConstant { .. }
            | AbstractOperation::WideIntegerConstant { .. }
            | AbstractOperation::IeeeFloatConstant { .. }
            | AbstractOperation::FloatResultPolicy { .. }
            | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | AbstractOperation::IeeeFloatCompare { .. }
            | AbstractOperation::BooleanConstant { .. }
            | AbstractOperation::StructuralScalarFieldRead { .. }
            | AbstractOperation::BooleanNot { .. }
            | AbstractOperation::BooleanEqual { .. }
            | AbstractOperation::IntegerEqual { .. }
            | AbstractOperation::IntegerLessThan { .. }
            | AbstractOperation::IntegerLessOrEqual { .. }
            | AbstractOperation::IntegerBitwiseNot { .. }
            | AbstractOperation::IntegerBitOp { .. }
            | AbstractOperation::IntegerWiden { .. }
            | AbstractOperation::IntegerExactCast { .. }
            | AbstractOperation::ScalarRepresentationView { .. }
            | AbstractOperation::ScalarSelect { .. }
            | AbstractOperation::ScalarClassify { .. }
            | AbstractOperation::ScalarDeclassify { .. }
            | AbstractOperation::IntegerBitwiseAnd { .. }
            | AbstractOperation::IntegerBitwiseOr { .. }
            | AbstractOperation::IntegerBitwiseXor { .. }
            | AbstractOperation::IntegerShift { .. }
            | AbstractOperation::IntegerArithmetic { .. }
            | AbstractOperation::TrappingInteger { .. }
            | AbstractOperation::Jump { .. }
            | AbstractOperation::Conditional { .. }
            | AbstractOperation::StructuralCase { .. }
            | AbstractOperation::Return { .. }
            | AbstractOperation::ReturnUnit { .. }
            | AbstractOperation::ReturnStructural { .. }
            | AbstractOperation::EstablishAccessReference { .. }
            | AbstractOperation::BorrowAt { .. }
            | AbstractOperation::UpgradeMutability { .. }
            | AbstractOperation::EstablishReference { .. }
            | AbstractOperation::ReleaseReference { .. }
            | AbstractOperation::EliminateEmpty { .. }
            | AbstractOperation::InvokeNoNormal { .. }
            | AbstractOperation::ExternalCompletion { .. }
            | AbstractOperation::Crash { .. }
            | AbstractOperation::PrivilegeExit { .. } => {}
        }
    }
    if let Some((psi_operation, result)) = owned_match {
        return Ok((
            TargetByteView::Owned {
                psi_operation,
                place,
                structural_type: result.structural_type,
            },
            StructuralAccess::Owned,
        ));
    }
    if let Some(AbstractOperation::EstablishByteSequenceLiteral {
        psi_operation,
        place: declaration,
        structural_type,
        ..
    }) = literal_op
    {
        if !matches!(declaration.kind,
        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { structural_type: identity, .. }
            if identity == structural_type.id)
            || !structural_type.shape.is_borrowed_byte_view()
            || structural_types.get(structural_type.id).copied() != Some(structural_type)
        {
            return Err(invalid());
        }
        return Ok((
            TargetByteView::Literal {
                psi_operation: *psi_operation,
                place,
                structural_type: structural_type.id,
            },
            StructuralAccess::SharedBorrow,
        ));
    }
    if let Some(AbstractOperation::EstablishElementView {
        psi_operation,
        result,
        ..
    }) = establish_view_op
    {
        if !structural_types
            .get(result.structural_type)
            .is_some_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
        {
            return Err(invalid());
        }
        let (_, structural_type, access) = super::element_views::resolve_element_view(
            function,
            structural_types,
            parameters,
            backings,
            values,
            lengths,
            place,
            active,
        )?;
        return Ok((
            TargetByteView::Literal {
                psi_operation: *psi_operation,
                place,
                structural_type,
            },
            access,
        ));
    }
    if let Some(semantic) = function.arrival_parameter(place) {
        let declaration = structural_types
            .get(semantic.structural_type)
            .ok_or_else(invalid)?;
        let StructuralTypeShape::ByteSequence(carrier) = declaration.shape else {
            return Err(invalid());
        };
        let backing_access = match carrier {
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                if semantic.multiplicity == StructuralMultiplicity::Unrestricted =>
            {
                semantic.access
            }
            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
            | terminal_psi::ByteSequenceCarrier::BoundedView { .. } => {
                descriptor_parameter_access(semantic, structural_types.declarations())
                    .ok_or_else(invalid)?
            }
            _ => return Err(invalid()),
        };
        let owned = semantic.access == StructuralAccess::Owned;
        if !semantic.projected_qualifications.is_empty() {
            return Err(invalid());
        }
        if let Some(entry) = function
            .blocks
            .iter()
            .find(|entry| entry.structural_parameter(place).is_some())
        {
            return Ok((
                TargetByteView::BlockParameter {
                    block: entry.id,
                    place,
                    structural_type: semantic.structural_type,
                },
                backing_access,
            ));
        }
        let parameter = parameters
            .iter()
            .find(|parameter| parameter.place == place)
            .ok_or_else(invalid)?;
        let expected_shape = if owned {
            crate::target_lowering::structural_layout::structural_shape(
                semantic.structural_type,
                structural_types,
            )?
        } else {
            ValueShape::borrowed_reference(
                byte_view_referent_size(semantic, structural_types).ok_or_else(invalid)?,
                8,
            )
        };
        if parameter.structural_type != semantic.structural_type
            || parameter.access != semantic.access
            || parameter.multiplicity != semantic.multiplicity
            || parameter.projected_qualifications.as_ref()
                != semantic.projected_qualifications.as_slice()
            || parameter.shape != expected_shape
        {
            return Err(invalid());
        }
        return Ok((
            TargetByteView::Parameter {
                place,
                placement: parameter.placement.clone(),
            },
            backing_access,
        ));
    }
    let Some(AbstractOperation::ByteSequenceSubslice {
        psi_operation,
        result,
        source,
        start,
        end,
        length,
        obligation,
    }) = subslice_op
    else {
        return Err(super::descriptor_operands::refusal(
            function,
            &(
                "missing subslice producer",
                place,
                function.operations().count(),
            ),
        ));
    };
    if !matches!(
        result.multiplicity,
        terminal_psi::nonlinear_multiplicity_pair_pattern!()
    ) || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.claims.is_empty()
        || !structural_types
            .get(result.structural_type)
            .is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    )
                )
            })
    {
        return Err(super::descriptor_operands::refusal(
            function,
            &(
                "subslice result carrier",
                result,
                structural_types.get(result.structural_type),
            ),
        ));
    }
    let invalid_endpoint = || {
        super::descriptor_operands::refusal(function, &("subslice endpoint", start, end, values))
    };
    let endpoint = unsigned_u64_endpoint(values, &invalid_endpoint);
    let start = endpoint(*start)?;
    let end = endpoint(*end)?;
    if !super::descriptor_operands::observes_count(function, values, *length, source, true) {
        return Err(refusal(
            function,
            &("subslice count observation", length, source),
        ));
    }
    let (selected, indices) = super::descriptor_operands::descriptor_projection(
        function,
        structural_types,
        backings,
        source,
    )?;
    if !structural_types.get(selected).is_some_and(|declaration| {
        matches!(declaration.shape, StructuralTypeShape::ByteSequence(_))
    }) {
        return Err(invalid());
    }
    let source_access = source.access;
    let access = match result.multiplicity {
        StructuralMultiplicity::Unrestricted
            if matches!(
                source_access,
                StructuralAccess::SharedBorrow | terminal_psi::mutating_access_pair_pattern!()
            ) =>
        {
            StructuralAccess::SharedBorrow
        }
        StructuralMultiplicity::Affine if source_access == StructuralAccess::MutableBorrow => {
            StructuralAccess::MutableBorrow
        }
        StructuralMultiplicity::Unrestricted
        | StructuralMultiplicity::Affine
        | StructuralMultiplicity::Linear => return Err(invalid()),
    };
    Ok((
        TargetByteView::Subslice {
            psi_operation: *psi_operation,
            place,
            source: source.clone(),
            indices: indices.into(),
            start,
            end,
            length: *length,
            obligation: *obligation,
        },
        access,
    ))
}

fn completed_descriptor_operation<'function>(
    function: &'function optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
    types: &StructuralTypeLookup<'_>,
    homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
) -> Option<(
    &'function AbstractOperation,
    OperationId,
    &'function terminal_psi::StructuralOperationResult,
)> {
    let (producer, stored) = homes.get(&place)?.operation_result()?;
    let mut producers = function.operations().filter_map(|operation| {
        let (operation_id, result) = operation.structural_result()?;
        (result.place == place).then_some((operation, operation_id, result))
    });
    let (operation, operation_id, result) = producers.next()?;
    (producers.next().is_none()
        && operation_id == producer
        && result == stored
        && matches!(
            result.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        && result.qualification_establishments.is_empty()
        && result.claims.is_empty()
        && terminal_semantics::view_descriptor_projected_qualifications(
            types.declarations(),
            result.structural_type,
            &result.projected_qualifications,
        )
        && types
            .get(result.structural_type)
            .is_some_and(|declaration| declaration.shape.is_view_descriptor()))
    .then_some((operation, operation_id, result))
}

pub(crate) fn completed_descriptor<'function>(
    function: &'function optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
    types: &StructuralTypeLookup<'_>,
    homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
) -> Option<(
    OperationId,
    &'function terminal_psi::StructuralOperationResult,
)> {
    let (_, operation_id, result) = completed_descriptor_operation(function, place, types, homes)?;
    Some((operation_id, result))
}

pub(crate) fn descriptor_result<'function>(
    function: &'function optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
    types: &StructuralTypeLookup<'_>,
    homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
) -> Option<(
    OperationId,
    &'function terminal_psi::StructuralOperationResult,
)> {
    let (operation, producer, result) =
        completed_descriptor_operation(function, place, types, homes)?;
    (operation.materialized_structural_result() == Some((producer, result)))
        .then_some((producer, result))
}

fn validate_whole_operand(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    backings: super::element_views::ElementViewBackings<'_>,
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
    invalid: &impl Fn() -> LoweringError,
) -> Result<(), LoweringError> {
    if let terminal_psi::control_flow::ByteSequenceOperand::Whole { source, length } = operand {
        if source.access != terminal_psi::StructuralAccess::SharedBorrow {
            return Err(invalid());
        }
        let (selected, indices) = super::descriptor_operands::descriptor_projection(
            function,
            structural_types,
            backings,
            source,
        )?;
        if !indices.is_empty()
            || !structural_types.get(selected).is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ByteSequence(_))
                    || matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                        && fixed_byte_extent(structural_types.declarations(), selected).is_some()
            })
            || !super::descriptor_operands::observes_count(function, values, *length, source, true)
        {
            return Err(invalid());
        }
    }
    Ok(())
}
