// Lower normalized foreign call structural arguments, scalar arguments, and results against the admitted `BoundaryEntryPlan` and native callback placements.

use super::super::super::control_flow::scalar_sources::{
    ScalarSources, resolved_source, runtime_indices,
};
use super::super::super::scalar_abi::fixed_native_scalar_shape;
use super::super::super::structural_layout::{
    ReferenceEndpoint, reference_referent_projection, resolve_structural_projection_path,
    structural_shape,
};
use super::{
    BoundaryMachineId, CallSignature, LoweringError, NativeTarget, OperationId,
    StructuralTypeLookup, TargetUnitScalarHomeRequirement, ValueId, ValueShape,
};
use calling_conventions::ValueClass;
use calling_conventions::{byte_size_at_offset_zero, validate_boundary_entry_plan};
use target_operations::{TargetStructuralArgument, TargetUnitScalarArgumentSource};
use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape};

pub(crate) fn lower_normalized_foreign_structural_arguments(
    boundary: BoundaryMachineId,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &crate::target_lowering::control_flow::LiveDefinitions,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    target: NativeTarget,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    structural_arguments: &[terminal_psi::StructuralArgument],
    binding: &target_operations::NormalizedForeignCallBinding,
    structural_types: &StructuralTypeLookup<'_>,
    native_callbacks: &[target_operations::TargetNativeCallbackArgument],
) -> Result<Vec<TargetStructuralArgument>, LoweringError> {
    let local_homes = &live.structural_homes;
    let scalar_sources = ScalarSources::from(live);
    let boundary_entry_plan = &binding.boundary_entry_plan;
    let operands = binding.operand_placements();
    let callback_ordinals = native_callbacks
        .iter()
        .filter(|callback| {
            matches!(
                callback.destination,
                calling_conventions::NativePlace::Parameter(_)
            )
        })
        .map(|callback| {
            usize::try_from(callback.application.native_ordinal)
                .map(|ordinal| binding.operand_for_native_ordinal(ordinal))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
    let mut sorted_ordinals = callback_ordinals;
    if sorted_ordinals.len() > 1 && !sorted_ordinals.is_sorted() {
        sorted_ordinals.sort_unstable();
    }
    let positions = operands
        .semantic_positions(&sorted_ordinals)
        .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
    if structural_arguments.len() != declaration.structural_parameters.len()
        || !declaration.has_valid_parameter_order()
        || operands.len() != declaration.parameter_order.len() + sorted_ordinals.len()
        || native_callbacks
            .iter()
            .any(|callback| callback.registrar_boundary_entry_plan != *boundary_entry_plan)
    {
        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
    }
    let pointer_size = u16::try_from(target.pointer_size)
        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
    let pointer_alignment = u16::try_from(target.pointer_alignment)
        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
    structural_arguments
            .iter()
            .zip(&declaration.structural_parameters)
            .enumerate()
            .zip(
                declaration
                    .parameter_positions(terminal_psi::BoundaryParameterKind::Structural),
            )
            .map(|((index, (argument, parameter)), semantic_position)| {
                let native_position = *positions.get(semantic_position)
                    .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
                let established = crate::target_lowering::control_flow::borrowed_calls::established_view_source(
                    argument, function, prepared, live, structural_types,
                )?;
                let (source_structural_type, source_access, source_multiplicity, source_shape, argument_source, stored_root) =
                    if let Some((identity, source)) = established {
                        (
                            identity,
                            argument.access,
                            terminal_psi::StructuralMultiplicity::Unrestricted,
                            structural_shape(identity, structural_types)?,
                            source,
                            None,
                        )
                    } else {
                        let resolved = super::super::argument_roots::resolve(
                            argument.place, function, prepared.parameters.iter(), live, structural_types,
                        )?;
                        let declaration = resolved.declaration;
                        (
                            declaration.structural_type,
                            declaration.access,
                            declaration.multiplicity,
                            resolved.backing_shape,
                            resolved.source,
                            Some(declaration),
                        )
                    };
                let permitted_access = match source_access {
                    StructuralAccess::Owned => true,
                    StructuralAccess::SharedBorrow => {
                        argument.access == StructuralAccess::SharedBorrow
                    }
                    StructuralAccess::MutableBorrow => {
                        argument.access != StructuralAccess::Owned || !argument.path.is_empty()
                    }
                    StructuralAccess::WriteOnlyBorrow => {
                        argument.access == StructuralAccess::WriteOnlyBorrow
                    }
                };
                if !permitted_access
                    || local_homes.get(&argument.place).is_some_and(|home| {
                        home.place() != argument.place
                            || home.access() != StructuralAccess::Owned
                    })
                {
                    return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                }
                if usize::try_from(parameter.position).ok() != Some(index) {
                    return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                }
                let descriptor_formal = argument.access != StructuralAccess::Owned
                    && structural_types
                        .get(parameter.structural_type)
                        .is_some_and(|row| {
                            matches!(
                                row.shape,
                                StructuralTypeShape::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                                )
                            )
                        });
                if descriptor_formal {
                    let destination = operands
                        .get(native_position)
                        .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
                    let carrier = structural_shape(parameter.structural_type, structural_types)
                        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
                    let shape =
                        crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                            crate::target_lowering::structural_signature::ParameterLane::Foreign,
                            parameter.structural_type,
                            carrier,
                            parameter.access,
                            structural_types,
                        );
                    let bounded = matches!(
                        structural_types
                            .get(parameter.structural_type)
                            .map(|row| &row.shape),
                        Some(StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                        ))
                    );
                    if argument.access != parameter.access
                        || parameter.multiplicity
                            != terminal_psi::StructuralMultiplicity::Unrestricted
                        || destination.shape.byte_size != carrier.byte_size
                        || destination.shape.alignment != carrier.alignment
                        || if bounded {
                            destination.shape
                                != ValueShape::integer(u32::from(pointer_size), pointer_size)
                                || calling_conventions::byte_size_at_offset_zero(
                                    &destination.locations,
                                ) != Some(u32::from(pointer_size))
                        } else {
                            destination.shape.class == ValueClass::BorrowedReference
                        }
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                    }
                    if let Some(root) = &stored_root
                        && let Some(presentation) =
                        super::super::roster_arguments::fixed_array_view_argument(
                            argument,
                            parameter,
                            shape,
                            destination,
                            function.machine,
                            root,
                            source_shape.byte_size,
                            argument_source.clone(),
                            structural_types,
                        )
                        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?
                    {
                        if local_homes
                            .get(&argument.place)
                            .is_some_and(|home| home.has_claims())
                        {
                            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                        }
                        return Ok(presentation);
                    }
                    if let Some(root) = &stored_root
                        && argument.access == StructuralAccess::SharedBorrow
                        && root.multiplicity
                            == terminal_psi::StructuralMultiplicity::Unrestricted
                        && matches!(
                            root.access,
                            StructuralAccess::Owned
                                | terminal_psi::borrowed_access_pair_pattern!()
                        )
                        && let Some(capacity) =
                            terminal_semantics::shared_boundary_buffer_capacity(
                                structural_types.declarations(),
                                root.structural_type,
                                argument,
                                parameter,
                            )
                    {
                        let geometry = if argument.path.is_empty() {
                            Some((0, capacity))
                        } else {
                            super::super::super::structural_layout::bounded_byte_field_geometry(
                                root.structural_type,
                                &argument.path,
                                structural_types,
                            )
                            .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?
                        };
                        let (offset, actual_capacity) = geometry
                            .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
                        if actual_capacity != capacity
                            || u64::from(offset)
                                .checked_add(8)
                                .and_then(|end| end.checked_add(capacity))
                                .is_none_or(|end| end > u64::from(source_shape.byte_size))
                            || local_homes
                                .get(&argument.place)
                                .is_some_and(|home| home.has_claims())
                        {
                            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                        }
                        return Ok(TargetStructuralArgument {
                            opened_referent: None,
                            place: argument.place,
                            access: argument.access,
                            path: argument.path.clone(),
                            root_structural_type: root.structural_type,
                            structural_type: parameter.structural_type,
                            shape,
                            source_byte_offset: offset,
                            fixed_array_length: None,
                            element_stride: None,
                            indices: Vec::new(),
                            source: argument_source,
                            destination: destination.clone(),
                        });
                    }
                }
                let mut index_runs = Vec::new();
                let (projected_type, projected_shape, source_byte_offset) = if parameter.access
                    == StructuralAccess::Owned
                {
                    if argument.path.is_empty() {
                        (
                            source_structural_type,
                            structural_shape(source_structural_type, structural_types)
                                .map_err(|_| {
                                    LoweringError::BoundaryRealizationMismatch(boundary)
                                })?,
                            0,
                        )
                    } else {
                        if argument.path.iter().any(|segment| {
                            !matches!(
                                segment,
                                StructuralPathSegment::Field(_)
                                    | StructuralPathSegment::FixedIndex(_)
                            )
                        }) {
                            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                        }
                        resolve_structural_projection_path(
                            source_structural_type,
                            &argument.path,
                            structural_types,
                        )
                        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?
                    }
                } else if argument.path.is_empty()
                    && source_structural_type == parameter.structural_type
                    && structural_types.get(source_structural_type).is_some_and(|row| {
                        calling_conventions::terminal_layout::borrowed_slice_element(
                            &row.shape,
                            source_access,
                        ).is_some()
                    })
                {
                    // The incoming formal already transports a descriptor. Its
                    // element type has no inline storage geometry to project.
                    (source_structural_type, source_shape, 0)
                } else {
                    let (selected, shape, offset, indices) = reference_referent_projection(
                        source_structural_type,
                        &argument.path,
                        argument.access,
                        ReferenceEndpoint::Storage(Some(parameter.structural_type)),
                        structural_types,
                    )
                    .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
                    index_runs = indices;
                    (selected, shape, offset)
                };
                let multiplicity_matches = if argument.access != StructuralAccess::Owned {
                    parameter.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
                } else if argument.path.is_empty() {
                    parameter.multiplicity == source_multiplicity
                } else {
                    parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
                };
                let projects_view_backing = argument.access != StructuralAccess::Owned
                    && !argument.path.is_empty()
                    && structural_types
                        .get(source_structural_type)
                        .is_some_and(|row| {
                            row.shape.is_borrowed_byte_carrier()
                                || matches!(row.shape, StructuralTypeShape::ElementView { .. })
                        });
                let unchanged_presentation = argument.access != StructuralAccess::Owned
                    && terminal_semantics::borrowed_referent_presentation(
                        structural_types.declarations(),
                        projected_type,
                        parameter.structural_type,
                    ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged);
                if (projected_type != parameter.structural_type && !unchanged_presentation)
                    || argument.access != parameter.access
                    || !multiplicity_matches
                    || (!projects_view_backing
                        && !argument.path.contains(&StructuralPathSegment::Referent)
                        && projected_shape
                            .byte_size
                            .checked_add(source_byte_offset)
                            .is_none_or(|end| end > source_shape.byte_size))
                {
                    return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                }
                let parameter_shape =
                    crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                        crate::target_lowering::structural_signature::ParameterLane::Foreign,
                        parameter.structural_type,
                        projected_shape,
                        parameter.access,
                        structural_types,
                    );
                let destination = operands
                    .get(native_position)
                    .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
                match parameter.access {
                    StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow => {
                        // Only actual borrowed slices cross as a pointer and element
                        // count. A two-word record is still passed by address.
                        if structural_types.get(parameter.structural_type).is_some_and(|row| {
                            calling_conventions::terminal_layout::direct_slice_parameter(
                                &row.shape,
                                parameter.access,
                                parameter_shape,
                            )
                        }) {
                            if destination.locations.is_empty()
                                || destination.shape.byte_size != projected_shape.byte_size
                                || destination.shape.alignment != projected_shape.alignment
                                || destination.shape.class == ValueClass::BorrowedReference
                            {
                                return Err(LoweringError::BoundaryRealizationMismatch(
                                    boundary,
                                ));
                            }
                        } else {
                            let Some(access_pointer_word) =
                                byte_size_at_offset_zero(destination.locations.as_slice())
                            else {
                                return Err(LoweringError::BoundaryRealizationMismatch(
                                    boundary,
                                ));
                            };
                            if destination.shape
                                != ValueShape::integer(
                                    u32::from(pointer_size),
                                    pointer_alignment,
                                )
                                || access_pointer_word != u32::from(pointer_size)
                            {
                                return Err(LoweringError::BoundaryRealizationMismatch(
                                    boundary,
                                ));
                            }
                        }
                    }
                    StructuralAccess::Owned => {
                        if destination.locations.is_empty()
                            || destination.shape.byte_size != projected_shape.byte_size
                            || destination.shape.alignment != projected_shape.alignment
                            || destination.shape.class == ValueClass::BorrowedReference
                        {
                            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                        }
                    }
                }
                Ok(TargetStructuralArgument {
                    opened_referent: None,
                    place: argument.place,
                    access: argument.access,
                    path: argument.path.clone(),
                    root_structural_type: source_structural_type,
                    structural_type: parameter.structural_type,
                    shape: parameter_shape,
                    source_byte_offset,
                    fixed_array_length: None,
                    element_stride: None,
                    indices: runtime_indices(
                        index_runs,
                        function,
                        &scalar_sources,
                        structural_types,
                    )?,
                    source: argument_source,
                    destination: destination.clone(),
                })
            })
            .collect()
}

pub(crate) fn lower_normalized_foreign_scalar_arguments_with_result(
    boundary: BoundaryMachineId,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    function: &optimization_unit::PsiOptimizationFunction,
    arguments: &[ValueId],
    binding: &target_operations::NormalizedForeignCallBinding,
    sources: &ScalarSources<'_>,
    result_shape: Option<ValueShape>,
    native_callbacks: &[target_operations::TargetNativeCallbackArgument],
    structural_parameter_shapes: &[ValueShape],
) -> Result<Vec<target_operations::NormalizedForeignScalarArgument>, LoweringError> {
    let boundary_entry_plan = &binding.boundary_entry_plan;
    let operands = binding.operand_placements();
    if !declaration.has_valid_parameter_order()
        || structural_parameter_shapes.len() != declaration.structural_parameters.len()
    {
        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
    }
    let scalar_parameter_shapes = declaration
        .scalar_parameters
        .iter()
        .map(|parameter| {
            fixed_native_scalar_shape(*parameter)
                .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut callback_inserts = native_callbacks
        .iter()
        .filter(|callback| {
            matches!(
                callback.destination,
                calling_conventions::NativePlace::Parameter(_)
            )
        })
        .map(|callback| {
            usize::try_from(callback.application.native_ordinal)
                .map(|ordinal| (binding.operand_for_native_ordinal(ordinal), callback))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
    if callback_inserts.len() > 1 && !callback_inserts.is_sorted_by_key(|(ordinal, _)| *ordinal) {
        callback_inserts.sort_by_key(|(ordinal, _)| *ordinal);
    }
    let mut scalar_shapes = scalar_parameter_shapes.iter();
    let mut structural_shapes = structural_parameter_shapes.iter();
    let mut parameter_shapes = declaration
        .parameter_order
        .iter()
        .map(|kind| {
            match kind {
                terminal_psi::BoundaryParameterKind::Scalar => scalar_shapes.next(),
                terminal_psi::BoundaryParameterKind::Structural => structural_shapes.next(),
            }
            .copied()
            .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))
        })
        .collect::<Result<Vec<_>, _>>()?;
    for &(insertion, callback) in &callback_inserts {
        if insertion > parameter_shapes.len() {
            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
        }
        parameter_shapes.insert(insertion, callback.application.shape);
    }
    let signature = CallSignature {
        parameters: binding.passed_operands(parameter_shapes).collect(),
        result: result_shape,
    };
    let validated = match native_callbacks.first() {
        Some(callback) => {
            for callback in native_callbacks {
                let callback_placement = usize::try_from(callback.application.native_ordinal)
                    .ok()
                    .and_then(|ordinal| boundary_entry_plan.call.parameters.get(ordinal));
                if callback.registrar_boundary_entry_plan != *boundary_entry_plan
                    || callback.application.shape != callback.application.placement.shape
                    || callback_placement != Some(&callback.application.placement)
                {
                    return Err(LoweringError::NativeCallbackArgument {
                        operation: callback.terminal_operation,
                        kind: crate::target_lowering::NativeCallbackArgumentErrorKind::Invalid,
                    });
                }
            }
            calling_conventions::validate_boundary_entry_plan_with_callback_materializations(
                boundary_entry_plan.clone(),
                &signature,
                &callback.registrar_context,
            )
        }
        None => validate_boundary_entry_plan(boundary_entry_plan.clone(), &signature),
    }
    .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
    if arguments.len() != declaration.scalar_parameters.len()
        || validated.plan() != boundary_entry_plan
        || operands.len()
            != scalar_parameter_shapes.len()
                + structural_parameter_shapes.len()
                + callback_inserts.len()
    {
        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
    }
    arguments
        .iter()
        .zip(&declaration.scalar_parameters)
        .zip(&scalar_parameter_shapes)
        .zip(declaration.parameter_positions(terminal_psi::BoundaryParameterKind::Scalar))
        .map(
            |(((source_value, parameter), shape), semantic_parameter_index)| {
                let parameter_index = semantic_parameter_index
                    + callback_inserts
                        .iter()
                        .filter(|(ordinal, _)| semantic_parameter_index >= *ordinal)
                        .count();
                let placement = operands
                    .get(parameter_index)
                    .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
                let source = resolved_source(*source_value, function, sources)
                    .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?;
                let Some(access_byte_size) =
                    calling_conventions::byte_size_at_offset_zero(placement.locations.as_slice())
                else {
                    return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                };
                if source.scalar_type() != *parameter
                    || source.source_value() != *source_value
                    || placement.shape != *shape
                    || shape.byte_size != access_byte_size
                    || match source {
                        TargetUnitScalarArgumentSource::Parameter { .. }
                        | TargetUnitScalarArgumentSource::BlockParameter(_)
                        | TargetUnitScalarArgumentSource::BooleanImmediate { .. }
                        | TargetUnitScalarArgumentSource::IeeeFloatImmediate { .. } => false,
                        TargetUnitScalarArgumentSource::IntegerImmediate {
                            scalar_type,
                            value,
                            ..
                        } => semantic_vocabulary::ScalarTerm::integer(scalar_type, value).is_err(),
                        TargetUnitScalarArgumentSource::Home(home) => home.shape != *shape,
                    }
                {
                    return Err(LoweringError::BoundaryRealizationMismatch(boundary));
                }
                Ok(target_operations::NormalizedForeignScalarArgument {
                    parameter_index: u32::try_from(parameter_index)
                        .map_err(|_| LoweringError::BoundaryRealizationMismatch(boundary))?,
                    source,
                    placement: placement.clone(),
                })
            },
        )
        .collect()
}

pub(crate) fn lower_normalized_foreign_result(
    boundary: BoundaryMachineId,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    defining_operation: OperationId,
    result: &abstract_operations::AbstractBoundaryResult,
    boundary_entry_plan: &calling_conventions::BoundaryEntryPlan,
    structural_types: &StructuralTypeLookup<'_>,
) -> Result<target_operations::TargetBoundaryResult, LoweringError> {
    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result {
        let terminal_psi::BoundaryMachineResult::Structural(expected) = &declaration.result else {
            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
        };
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
            || result.qualifications != expected.qualifications
            || result.projected_qualifications != expected.projected_qualifications
        {
            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
        }
        let home = crate::target_lowering::control_flow::aggregate_results::home(
            defining_operation,
            result,
            structural_types,
        )?;
        let placement = boundary_entry_plan
            .call
            .result
            .as_ref()
            .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
        let shape = home.layout.shape();
        if let Some(codec) = target_operations::TargetBoundaryResult::declared_reference_codec(
            result.structural_type,
            |id| structural_types.get(id).copied(),
        ) {
            let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
            if shape
                != calling_conventions::ValueShape::integer(
                    descriptor.byte_size,
                    descriptor.alignment,
                )
                || placement.shape
                    != calling_conventions::ValueShape::integer(
                        descriptor.address_byte_size,
                        descriptor.alignment,
                    )
                || !placement.is_complete_scalar_result()
            {
                return Err(LoweringError::BoundaryRealizationMismatch(boundary));
            }
            return Ok(target_operations::TargetBoundaryResult::ScalarReference { home, codec });
        }
        if placement.locations.is_empty()
            || placement.shape.byte_size != shape.byte_size
            || placement.shape.alignment != shape.alignment
            || placement.shape.class == ValueClass::BorrowedReference
        {
            return Err(LoweringError::BoundaryRealizationMismatch(boundary));
        }
        return Ok(target_operations::TargetBoundaryResult::Structural(home));
    }
    let scalar = lower_normalized_foreign_scalar_result(
        boundary,
        declaration,
        defining_operation,
        result.scalar(),
        boundary_entry_plan,
    )?;
    Ok(scalar.map_or(
        target_operations::TargetBoundaryResult::Unit,
        target_operations::TargetBoundaryResult::Scalar,
    ))
}

pub(crate) fn lower_normalized_foreign_scalar_result(
    boundary: BoundaryMachineId,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    defining_operation: OperationId,
    result: Option<abstract_operations::AbstractResult>,
    boundary_entry_plan: &calling_conventions::BoundaryEntryPlan,
) -> Result<Option<TargetUnitScalarHomeRequirement>, LoweringError> {
    let (declaration_result, source_value) = match (&declaration.result, result) {
        (terminal_psi::BoundaryMachineResult::Unit, None) => {
            if boundary_entry_plan.call.result.is_some() {
                return Err(LoweringError::BoundaryRealizationMismatch(boundary));
            }
            return Ok(None);
        }
        (terminal_psi::BoundaryMachineResult::Scalar(declaration_result), Some(result)) => {
            if result.scalar_type != declaration_result.scalar_type {
                return Err(LoweringError::BoundaryRealizationMismatch(boundary));
            }
            (declaration_result.scalar_type, result.value)
        }
        _ => return Err(LoweringError::BoundaryRealizationMismatch(boundary)),
    };
    let shape = fixed_native_scalar_shape(declaration_result)
        .ok_or(LoweringError::BoundaryRealizationMismatch(boundary))?;
    let Some(placement) = boundary_entry_plan.call.result.as_ref() else {
        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
    };
    if placement.shape != shape || !placement.is_complete_scalar_result() {
        return Err(LoweringError::BoundaryRealizationMismatch(boundary));
    }
    Ok(Some(TargetUnitScalarHomeRequirement {
        defining_operation,
        source_value,
        scalar_type: declaration_result,
        shape,
    }))
}
