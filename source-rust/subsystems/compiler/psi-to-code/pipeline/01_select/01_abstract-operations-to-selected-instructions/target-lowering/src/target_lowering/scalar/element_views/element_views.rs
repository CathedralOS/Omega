// Element-view lowering lives here and in `establishment.rs`. We resolve
// element-view descriptors (`resolve_element_view`) back to their origin—a
// materialized call/op result, an `EstablishElementView` over a collection or
// byte representation, a block or function parameter, or an
// `ElementViewSubslice`—and lower length queries and scalar/float element
// reads (`lower_element_observation_with_lengths`, `float_element_read`) with
// verified measured-length provenance and leaf byte offsets.
//
// `ElementViewBackings` bundles the live homes, view producers, address joins,
// and scalar index sources from the active control-flow block so both
// `element_views` and `byte_views` can validate descriptor origins without
// threading a long list of maps through every helper.

// This module handles element-view descriptor resolution and read-only
// observations. Element-view writes live in
// `control_flow::storage::element_view_write`, and byte-sequence-specific
// descriptors live in `scalar::byte_views`.

use super::descriptor_operands::observes_measured_length;
use super::descriptor_operands::refusal;
use super::{KnownInteger, KnownScalar};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::scalar::expressions::{insert_value, unsigned_u64_endpoint};
use crate::target_lowering::structural_layout::{direct_scalar_field_geometry, runtime_projection};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use arena::IdSet;
use semantic_vocabulary::{
    IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, StructuralTypeId, ValueId,
};
use structural_storage_queries::address_joins::is_address_join;
use target_operations::{
    TargetElementView, TargetIntegerExpression, TargetStructuralArgumentSource,
    TargetStructuralParameter,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};
use terminal_semantics::descriptor_parameter_access;
use terminal_semantics::descriptor_results::result_access;

mod establishment;

#[derive(Clone, Copy)]
pub(crate) struct ElementViewBackings<'a> {
    pub(crate) homes:
        &'a DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'a>>, // Dominating structural homes live at the current block position.
    views: &'a DenseIdMap<PlaceId, (OperationId, StructuralTypeId)>, // Live view descriptors mapped to their sole producing op and declared type.
    address_joins: &'a IdSet<PlaceId>, // Block parameters that join borrowed storage addresses across CFG edges.
    pub(crate) selectors: crate::target_lowering::control_flow::scalar_sources::ScalarSources<'a>,
}

impl<'a> ElementViewBackings<'a> {
    pub(crate) fn new(
        homes: &'a DenseIdMap<
            PlaceId,
            crate::target_lowering::control_flow::LiveStructuralHome<'a>,
        >,
        views: &'a DenseIdMap<PlaceId, (OperationId, StructuralTypeId)>,
        address_joins: &'a IdSet<PlaceId>,
        selectors: crate::target_lowering::control_flow::scalar_sources::ScalarSources<'a>,
    ) -> Self {
        Self {
            homes,
            views,
            address_joins,
            selectors,
        }
    }

    pub(crate) fn view_result(
        self,
        function: &optimization_unit::PsiOptimizationFunction,
        place: PlaceId,
    ) -> Option<&terminal_psi::StructuralOperationResult> {
        let (_, _, result) = self.view_declaration(function, place).ok()?;
        result
    }

    pub(crate) fn view_declaration(
        self,
        function: &optimization_unit::PsiOptimizationFunction,
        place: PlaceId,
    ) -> Result<
        (
            StructuralTypeId,
            StructuralMultiplicity,
            Option<&terminal_psi::StructuralOperationResult>,
        ),
        &'static str,
    > {
        let &(producer, live_type) = self
            .views
            .get(&place)
            .ok_or("the live descriptor producer is absent")?;
        // An operation ID and a place must identify the same sole owner.
        let mut owners = function.operations().filter(|operation| {
            operation.psi_operation() == Some(producer)
                || if let AbstractOperation::EstablishByteSequenceLiteral {
                    place: declaration,
                    ..
                } = operation
                {
                    declaration.id == place
                } else {
                    operation
                        .structural_result()
                        .is_some_and(|(_, result)| result.place == place)
                }
        });
        let operation = owners
            .next()
            .ok_or("the live descriptor producer is absent")?;
        if owners.next().is_some() {
            return Err("the live descriptor names duplicate producers");
        }
        if operation.psi_operation() != Some(producer) {
            return Err("the live descriptor producer is absent");
        }
        let declared = if let Some((_, result)) = operation.structural_result() {
            if result.place != place {
                return Err("the descriptor producer publishes another place");
            }
            (result.structural_type, result.multiplicity, Some(result))
        } else if let AbstractOperation::EstablishByteSequenceLiteral {
            place: declaration,
            structural_type,
            ..
        } = operation
        {
            // Literal bytes already live in their static declaration.
            // The descriptor has unrestricted custody and no result claims.
            if declaration.id != place
                || !matches!(
                    declaration.kind,
                    semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                        structural_type: declared,
                        ..
                    } if declared == structural_type.id
                )
                || !structural_type.shape.is_shared_readable_byte_view()
            {
                return Err("the literal does not publish this immutable byte descriptor");
            }
            (
                structural_type.id,
                StructuralMultiplicity::Unrestricted,
                None,
            )
        } else {
            return Err("the live descriptor producer has no value declaration");
        };
        if declared.0 != live_type {
            return Err("the descriptor producer type differs from its live declaration");
        }
        Ok(declared)
    }

    fn address(
        self,
        function: &optimization_unit::PsiOptimizationFunction,
        structural_types: &StructuralTypeLookup<'_>,
        source: &StructuralArgument,
    ) -> Option<(StructuralTypeId, TargetStructuralArgumentSource)> {
        if !self.address_joins.contains(source.place) {
            return None;
        }
        let (entry, parameter) = function.blocks.iter().find_map(|entry| {
            entry
                .structural_parameters
                .iter()
                .find(|parameter| parameter.place == source.place)
                .map(|parameter| (entry, parameter))
        })?;
        if entry.id == function.entry
            || (source.access == StructuralAccess::MutableBorrow
                && parameter.access != StructuralAccess::MutableBorrow)
            || !is_address_join(parameter, |identity| {
                structural_types.get(identity).copied()
            })
        {
            return None;
        }
        Some((
            parameter.structural_type,
            TargetStructuralArgumentSource::BlockParameter {
                block: entry.id,
                place: parameter.place,
            },
        ))
    }

    fn descriptor(
        self,
        function: &optimization_unit::PsiOptimizationFunction,
        structural_types: &StructuralTypeLookup<'_>,
        source: &StructuralArgument,
    ) -> Option<(StructuralTypeId, TargetStructuralArgumentSource)> {
        let (entry, parameter) = function.blocks.iter().find_map(|entry| {
            entry
                .structural_parameters
                .iter()
                .find(|parameter| parameter.place == source.place)
                .map(|parameter| (entry, parameter))
        })?;
        if entry.id == function.entry {
            return None;
        }
        let descriptor_access = terminal_semantics::descriptor_parameter_access(
            parameter,
            structural_types.declarations(),
        )?;
        if !source.access.admits_referent(descriptor_access)
            || !structural_storage_queries::address_joins::is_descriptor_join(
                parameter,
                |identity| structural_types.get(identity).copied(),
            )
            || !terminal_semantics::view_descriptor_projected_qualifications(
                structural_types.declarations(),
                parameter.structural_type,
                &parameter.projected_qualifications,
            )
        {
            return None;
        }
        Some((
            parameter.structural_type,
            TargetStructuralArgumentSource::BlockParameter {
                block: entry.id,
                place: parameter.place,
            },
        ))
    }

    pub(super) fn live_view(
        self,
        function: &optimization_unit::PsiOptimizationFunction,
        structural_types: &StructuralTypeLookup<'_>,
        source: &StructuralArgument,
    ) -> Option<(StructuralTypeId, TargetStructuralArgumentSource)> {
        let &(producer, live_type) = self.views.get(&source.place)?;
        let (declared_type, _, result) = self.view_declaration(function, source.place).ok()?;
        if declared_type != live_type {
            return None;
        }
        let declaration = structural_types.get(live_type)?;
        let descriptor_access = match result {
            Some(result) => terminal_semantics::descriptor_results::result_access(
                structural_types.declarations(),
                result,
            )?,
            None if declaration.shape.is_shared_readable_byte_view() => {
                StructuralAccess::SharedBorrow
            }
            None => return None,
        };
        if !source.access.admits_referent(descriptor_access) {
            return None;
        }
        let backing = if matches!(declaration.shape, StructuralTypeShape::ElementView { .. }) {
            TargetStructuralArgumentSource::EstablishedElementView {
                psi_operation: producer,
            }
        } else if declaration.shape.is_borrowed_byte_carrier() {
            TargetStructuralArgumentSource::EstablishedByteView {
                psi_operation: producer,
            }
        } else {
            return None;
        };
        Some((live_type, backing))
    }
}

pub(crate) fn is_element_view_parameter(
    parameter: &StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    parameter.qualifications.is_empty()
        && structural_types
            .get(parameter.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            })
        && terminal_semantics::view_descriptor_parameter(parameter, structural_types.declarations())
}

pub(crate) fn lower_element_observation_with_lengths(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters: &[TargetStructuralParameter],
    backings: ElementViewBackings<'_>,
    values: &mut crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<ValueId, StructuralArgument>,
    provenance: &mut Vec<OperationId>,
) -> Result<bool, LoweringError> {
    if let AbstractOperation::ElementViewSubslice {
        psi_operation,
        result,
        ..
    } = operation
    {
        resolve_element_view(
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
    if let AbstractOperation::ElementViewLength {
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
        let declaration = structural_types.get(selected).ok_or_else(invalid)?;
        if !matches!(declaration.shape, StructuralTypeShape::ElementView { .. }) {
            return Err(invalid());
        }
        insert_value(
            values,
            result.value,
            KnownScalar::Integer {
                scalar_type,
                value: KnownInteger::Runtime(TargetIntegerExpression::ElementViewLength {
                    psi_operation: *psi_operation,
                    source_value: result.value,
                    source: source.clone(),
                    indices: indices.into(),
                    length_byte_offset:
                        calling_conventions::terminal_layout::element_view_length_at(
                            &declaration.shape,
                            function
                                .arrival_parameter(source.place)
                                .filter(|_| source.path.is_empty())
                                .map(|formal| formal.access),
                        )
                        .ok_or_else(invalid)?,
                }),
            },
        )?;
        provenance.push(*psi_operation);
        return Ok(true);
    }
    let AbstractOperation::ElementViewRead {
        psi_operation,
        result,
        source,
        index,
        length,
        obligation,
        path,
        ..
    } = operation
    else {
        return Ok(false);
    };
    let (psi_operation, result) = (*psi_operation, *result);
    let invalid = || super::descriptor_operands::refusal(function, &operation);
    let (view_structural_type, indices) = super::descriptor_operands::descriptor_projection(
        function,
        structural_types,
        backings,
        source,
    )?;
    if !observes_measured_length(values, lengths, *length, source, false) {
        return Err(invalid());
    }
    let element_byte_offset = element_leaf_offset(
        structural_types,
        view_structural_type,
        path,
        result.scalar_type,
    )
    .ok_or_else(invalid)?;
    let Some(KnownScalar::Integer {
        scalar_type: index_type,
        value: index_value,
    }) = values.get(index)
    else {
        return Err(invalid());
    };
    if index_type.sign() != IntegerSign::Unsigned || index_type.bits() != Some(64) {
        return Err(invalid());
    }
    let known = match result.scalar_type {
        ScalarType::Integer(scalar_type) => KnownScalar::Integer {
            scalar_type,
            value: KnownInteger::Runtime(TargetIntegerExpression::ElementViewRead {
                psi_operation,
                source_value: result.value,
                source: source.clone(),
                indices: indices.into(),
                index: index_value.into_operand(*index)?,
                length: *length,
                obligation: *obligation,
                path: path.clone().into(),
                element_byte_offset,
            }),
        },
        ScalarType::BooleanBits(width) => KnownScalar::BooleanRuntime(
            target_operations::TargetBooleanExpression::ElementViewRead {
                width,
                psi_operation,
                source_value: result.value,
                source: source.clone(),
                indices: indices.into(),
                index: index_value.into_operand(*index)?,
                length: *length,
                obligation: *obligation,
                path: path.clone().into(),
                element_byte_offset,
            },
        ),
        ScalarType::UnsizedBoolean | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
            return Err(invalid());
        }
    };
    insert_value(values, result.value, known)?;
    provenance.push(psi_operation);
    Ok(true)
}

pub(crate) fn float_element_read(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    backings: ElementViewBackings<'_>,
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<ValueId, StructuralArgument>,
) -> Result<target_operations::TargetScalarExpression, LoweringError> {
    let invalid = || super::descriptor_operands::refusal(function, operation);
    let AbstractOperation::ElementViewRead {
        psi_operation,
        result,
        source,
        index,
        length,
        obligation,
        path,
    } = operation
    else {
        return Err(invalid());
    };
    let ScalarType::IeeeFloat(format) = result.scalar_type else {
        return Err(invalid());
    };
    let (view_type, indices) = super::descriptor_operands::descriptor_projection(
        function,
        structural_types,
        backings,
        source,
    )?;
    if !observes_measured_length(values, lengths, *length, source, false) {
        return Err(invalid());
    }
    let element_byte_offset =
        element_leaf_offset(structural_types, view_type, path, result.scalar_type)
            .ok_or_else(invalid)?;
    let Some(KnownScalar::Integer { scalar_type, value }) = values.get(index) else {
        return Err(invalid());
    };
    if scalar_type.sign() != IntegerSign::Unsigned || scalar_type.bits() != Some(64) {
        return Err(invalid());
    }
    Ok(
        target_operations::TargetScalarExpression::IeeeFloatElementViewRead {
            format,
            psi_operation: *psi_operation,
            source_value: result.value,
            source: source.clone(),
            indices: indices.into(),
            index: value.into_operand(*index)?,
            length: *length,
            obligation: *obligation,
            path: path.clone().into(),
            element_byte_offset,
        },
    )
}

fn element_leaf_offset(
    structural_types: &StructuralTypeLookup<'_>,
    view_structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
) -> Option<u32> {
    let StructuralTypeDeclaration {
        shape: StructuralTypeShape::ElementView { element, .. },
        ..
    } = structural_types.get(view_structural_type)?
    else {
        return None;
    };
    scalar_leaf_offset(structural_types, *element, path, scalar)
}

fn scalar_leaf_offset(
    structural_types: &StructuralTypeLookup<'_>,
    element: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar: ScalarType,
) -> Option<u32> {
    if terminal_semantics::element_view_leaf_scalar(
        structural_types.catalog().as_slice(),
        element,
        path,
    ) != Some(scalar)
    {
        return None;
    }
    if path.is_empty() {
        return Some(0);
    }
    if let Some((StructuralPathSegment::Field(identity), prefix)) = path.split_last() {
        let (parent, parent_offset) = if prefix.is_empty() {
            (element, 0)
        } else {
            let (parent, _, offset, _) =
                runtime_projection(element, prefix, structural_types).ok()?;
            (parent, offset)
        };
        let StructuralTypeShape::Record { fields, .. } = &structural_types.get(parent)?.shape
        else {
            return None;
        };
        let field = terminal_psi::field_by_identity(fields, *identity)?;
        if field.field_type.scalar_type() == Some(scalar) {
            return parent_offset.checked_add(
                direct_scalar_field_geometry(parent, field.id, scalar, structural_types)
                    .ok()?
                    .0,
            );
        }
    }
    runtime_projection(element, path, structural_types)
        .ok()
        .map(|(_, _, offset, _)| offset)
}

pub(crate) fn resolve_element_view(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters: &[TargetStructuralParameter],
    backings: ElementViewBackings<'_>,
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<ValueId, StructuralArgument>,
    place: PlaceId,
    active: &mut [PlaceId],
) -> Result<(TargetElementView, StructuralTypeId, StructuralAccess), LoweringError> {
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
        super::byte_views::descriptor_result(function, place, structural_types, backings.homes)
        && matches!(
            structural_types
                .get(result.structural_type)
                .map(|row| &row.shape),
            Some(StructuralTypeShape::ElementView { .. })
        )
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
            TargetElementView::Result {
                psi_operation,
                place,
                structural_type: result.structural_type,
            },
            result.structural_type,
            result_access(structural_types.declarations(), result).ok_or_else(invalid)?,
        ));
    }
    let mut establish_op = None;
    let mut subslice_op = None;
    for operation in function.operations() {
        match operation {
            AbstractOperation::EstablishElementView { destination, .. }
                if establish_op.is_none() && *destination == place =>
            {
                establish_op = Some(operation);
                break;
            }
            AbstractOperation::ElementViewSubslice { result, .. }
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
    if let Some(AbstractOperation::EstablishElementView {
        psi_operation,
        result,
        source,
        element,
        region,
        ..
    }) = establish_op
    {
        let expected_multiplicity = match source.access {
            StructuralAccess::MutableBorrow => StructuralMultiplicity::Affine,
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::WriteOnlyBorrow => StructuralMultiplicity::Unrestricted,
        };
        if result.place != place
            || result.multiplicity != expected_multiplicity
            || !result.qualifications.is_empty()
            || result
                .projected_qualifications
                .iter()
                .any(|row| !row.is_element_membership())
            || !result.claims.is_empty()
            || !structural_types
                .get(result.structural_type)
                .is_some_and(|declaration| match &declaration.shape {
                    StructuralTypeShape::ElementView {
                        element: declared, ..
                    } => declared == element,
                    StructuralTypeShape::ByteSequence(_) => {
                        declaration.shape.is_borrowed_byte_carrier()
                            && structural_types
                                .get(*element)
                                .is_some_and(|element_declaration| {
                                    matches!(
                                        element_declaration.shape,
                                        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                                            ref integer
                                        )) if *integer
                                            == IntegerType::new(IntegerSign::Unsigned, 8)
                                                .expect("u8 is a valid integer type")
                                    )
                                })
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => false,
                })
        {
            return Err(invalid());
        }
        let (
            root_structural_type,
            source_byte_offset,
            indices,
            extent,
            element_stride,
            source_home,
        ) = establishment::source(
            function,
            structural_types,
            parameters,
            backings,
            source,
            *element,
            *region,
        )?;
        let region = match region {
            terminal_psi::ElementViewRegion::WholeCollection => {
                target_operations::TargetElementViewRegion::WholeCollection
            }
            terminal_psi::ElementViewRegion::WholeRepresentation {
                source_length,
                obligation,
            } => {
                unsigned_u64_endpoint(values, &invalid)(*source_length)?;
                target_operations::TargetElementViewRegion::WholeRepresentation {
                    source_length: *source_length,
                    obligation: *obligation,
                }
            }
            terminal_psi::ElementViewRegion::RepresentationBytes {
                start,
                end,
                obligation,
            } => {
                let endpoint = unsigned_u64_endpoint(values, &invalid);
                target_operations::TargetElementViewRegion::RepresentationBytes {
                    start: endpoint(*start)?,
                    end: endpoint(*end)?,
                    obligation: *obligation,
                }
            }
        };
        return Ok((
            TargetElementView::Established {
                psi_operation: *psi_operation,
                place,
                structural_type: result.structural_type,
                element: *element,
                root_structural_type,
                source_byte_offset,
                indices: indices.into(),
                extent,
                region,
                element_stride,
                source: source_home,
                source_argument: source.clone(),
            },
            result.structural_type,
            source.access,
        ));
    }
    if let Some((entry, parameter)) = function.blocks.iter().find_map(|entry| {
        entry
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
            .map(|parameter| (entry, parameter))
    }) {
        let access = descriptor_parameter_access(parameter, structural_types.declarations())
            .ok_or_else(invalid)?;
        if entry.id == function.entry
            || !structural_types
                .get(parameter.structural_type)
                .is_some_and(|row| matches!(row.shape, StructuralTypeShape::ElementView { .. }))
        {
            return Err(invalid());
        }
        return Ok((
            TargetElementView::BlockParameter {
                block: entry.id,
                place,
                structural_type: parameter.structural_type,
            },
            parameter.structural_type,
            access,
        ));
    }
    if let Some(semantic) = function.structural_parameter(place) {
        let parameter = parameters
            .iter()
            .find(|parameter| parameter.place == place)
            .ok_or_else(invalid)?;
        let access = descriptor_parameter_access(semantic, structural_types.declarations())
            .ok_or_else(invalid)?;
        let referent = structural_types
            .formal_storage_shape(semantic.structural_type, semantic.access)
            .map_err(crate::target_lowering::structural_layout::geometry_error)?;
        let expected_shape =
            crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                crate::target_lowering::structural_signature::ParameterLane::Internal,
                semantic.structural_type,
                referent,
                semantic.access,
                structural_types,
            );
        if !structural_types
            .get(semantic.structural_type)
            .is_some_and(|row| matches!(row.shape, StructuralTypeShape::ElementView { .. }))
            || parameter.structural_type != semantic.structural_type
            || parameter.access != semantic.access
            || parameter.multiplicity != semantic.multiplicity
            || parameter.projected_qualifications.as_ref()
                != semantic.projected_qualifications.as_slice()
            || parameter.shape != expected_shape
        {
            return Err(invalid());
        }
        return Ok((
            TargetElementView::Parameter {
                place,
                placement: parameter.placement.clone(),
            },
            semantic.structural_type,
            access,
        ));
    }
    let Some(AbstractOperation::ElementViewSubslice {
        psi_operation,
        result,
        source,
        start,
        end,
        length,
        obligation,
    }) = subslice_op
    else {
        return Err(invalid());
    };
    if !matches!(
        result.multiplicity,
        terminal_psi::nonlinear_multiplicity_pair_pattern!()
    ) || !result.qualifications.is_empty()
        || result
            .projected_qualifications
            .iter()
            .any(|row| !row.is_element_membership())
        || !result.claims.is_empty()
        || !structural_types
            .get(result.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            })
    {
        return Err(invalid());
    }
    let endpoint = unsigned_u64_endpoint(values, &invalid);
    let start = endpoint(*start)?;
    let end = endpoint(*end)?;
    if !super::descriptor_operands::observes_count(function, values, *length, source, false) {
        return Err(invalid());
    }
    let (source_type, indices) = super::descriptor_operands::descriptor_projection(
        function,
        structural_types,
        backings,
        source,
    )?;
    let source_access = source.access;
    let access = match result.multiplicity {
        StructuralMultiplicity::Unrestricted => StructuralAccess::SharedBorrow,
        StructuralMultiplicity::Affine if source_access == StructuralAccess::MutableBorrow => {
            StructuralAccess::MutableBorrow
        }
        StructuralMultiplicity::Affine | StructuralMultiplicity::Linear => return Err(invalid()),
    };
    if !structural_types
        .get(source_type)
        .zip(structural_types.get(result.structural_type))
        .is_some_and(|(source, result)| {
            matches!((&source.shape, &result.shape),
        (StructuralTypeShape::ElementView { element: source, .. },
         StructuralTypeShape::ElementView { element: result, access: ceiling })
            if source == result && ceiling.is_none_or(|ceiling| ceiling == access))
        })
    {
        return Err(invalid());
    }
    Ok((
        TargetElementView::Subslice {
            psi_operation: *psi_operation,
            place,
            source: source.clone(),
            indices: indices.into(),
            start,
            end,
            length: *length,
            obligation: *obligation,
        },
        result.structural_type,
        access,
    ))
}

/// An activation claim is a linear owned descriptor of its exclusive bytes
/// (resources/activation_storage.md, "Custody"). Its bytes are lent from the
/// local home that holds the claim, which stays in place while they are lent.
pub(super) fn activation_claim_backing(
    structural_types: &StructuralTypeLookup<'_>,
    homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
    place: PlaceId,
) -> Option<(StructuralTypeId, TargetStructuralArgumentSource)> {
    let home = homes.get(&place)?;
    let declaration = structural_types.get(home.structural_type())?;
    if home.place() != place
        || home.access() != StructuralAccess::Owned
        || !declaration.owns_linear_claim
        || declaration.shape
            != StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            })
    {
        return None;
    }
    let (operation, _) = home.operation_result()?;
    Some((
        home.structural_type(),
        TargetStructuralArgumentSource::StructuralHome {
            psi_operation: operation,
        },
    ))
}

fn live_aggregate_backing(
    structural_types: &StructuralTypeLookup<'_>,
    homes: &DenseIdMap<PlaceId, crate::target_lowering::control_flow::LiveStructuralHome<'_>>,
    place: PlaceId,
    field_path: &[StructuralPathSegment],
    access: StructuralAccess,
) -> Option<(StructuralTypeId, TargetStructuralArgumentSource)> {
    let home = homes.get(&place)?;
    if home.place() != place || home.access() != StructuralAccess::Owned {
        return None;
    }
    use legalized_operations::structural_inputs::structural_reference_input::collection_views::{
        linear_array_backing, linear_collection_backing_disjoint,
    };
    let allowed = match home.multiplicity() {
        terminal_psi::StructuralMultiplicity::Linear => {
            matches!(access, terminal_psi::reading_borrow_pair_pattern!())
                && structural_types
                    .get(home.structural_type())
                    .copied()
                    .is_some_and(|declaration| match home.claims() {
                        Some(claims) => linear_collection_backing_disjoint(
                            structural_types.declarations(),
                            declaration,
                            claims,
                            field_path,
                        ),
                        None => !home.has_claims() && linear_array_backing(declaration),
                    })
        }
        terminal_psi::nonlinear_multiplicity_pair_pattern!() => !home.has_claims(),
    };
    if !allowed {
        return None;
    }
    Some((home.structural_type(), home.argument_source()))
}
