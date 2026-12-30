// Validates normalized foreign calls, callback materializations, and boundary
// entry plans, and instantiates their target register constraints.

use super::{CallSignature, ValueLocation, ValueShape, scalar_shape};
use crate::instruction_selection::SelectedInstructionError;
use calling_conventions::validate_boundary_entry_plan;
use legalized_operations::{LegalizedNormalizedForeignCall, LegalizedValueDefinition};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
use semantic_vocabulary::InvocationSite;
use target_vocabulary::{
    StructuralArgumentDerivation as Derivation, TargetBoundaryResult,
    TargetStructuralArgumentSource, TargetUnitScalarArgumentSource,
};

fn entry_family(call: &LegalizedNormalizedForeignCall) -> register_model::RegisterConstraintFamily {
    match call.binding.mechanism {
        target_vocabulary::NormalizedForeignCallMechanism::FixedActivation(_)
        | target_vocabulary::NormalizedForeignCallMechanism::Import { .. }
        | target_vocabulary::NormalizedForeignCallMechanism::CompilerImport { .. }
        | target_vocabulary::NormalizedForeignCallMechanism::BuildImport { .. }
        | target_vocabulary::NormalizedForeignCallMechanism::Component { .. }
        | target_vocabulary::NormalizedForeignCallMechanism::Table { .. } => {
            register_model::RegisterConstraintFamily::Call
        }
        target_vocabulary::NormalizedForeignCallMechanism::SystemCall(_) => {
            register_model::RegisterConstraintFamily::SystemCall
        }
    }
}

// Collect operand positions occupied by compiler-materialized callback
// parameters so structural-argument iteration skips them cleanly.
fn private_callback_ordinals(call: &LegalizedNormalizedForeignCall) -> Vec<usize> {
    if call.callbacks.is_empty() {
        return Vec::new();
    }
    let mut ordinals: Vec<usize> = call
        .callbacks
        .iter()
        .filter(|callback| {
            matches!(
                callback.destination,
                calling_conventions::NativePlace::Parameter(_)
            )
        })
        .map(|callback| {
            call.binding
                .operand_for_native_ordinal(callback.application.native_ordinal as usize)
        })
        .collect();
    ordinals.sort_unstable();
    ordinals
}

pub(crate) fn structural_parameter_positions(
    call: &LegalizedNormalizedForeignCall,
) -> impl Iterator<Item = usize> + '_ {
    let private_ordinals = private_callback_ordinals(call);
    (0..call.binding.operand_placements().len()).filter(move |position| {
        private_ordinals.binary_search(position).is_err()
            && !call
                .scalar_arguments
                .iter()
                .any(|argument| argument.parameter_index as usize == *position)
    })
}

fn borrowed_block_argument_root<'source>(
    source: &'source crate::instruction_selection::native_geometry::NativeFunction<'source>,
    operation: semantic_vocabulary::OperationId,
    argument: &target_vocabulary::TargetStructuralArgument,
) -> Option<(
    semantic_vocabulary::BlockId,
    &'source terminal_psi::StructuralParameterDeclaration,
)> {
    if let Some(join) =
        crate::instruction_selection::selection::address_join_input::join(source, argument.place)
    {
        return Some(join);
    }
    let parameter = crate::instruction_selection::selection::arrival_parameter_input::parameter(
        source,
        argument.place,
    )?;
    if crate::instruction_selection::selection::established_view_input::view_type(
        source,
        argument.place,
    ) != Some(parameter.structural_type)
        && crate::instruction_selection::selection::established_view_input::element_view_type(
            source,
            argument.place,
        ) != Some(parameter.structural_type)
    {
        return None;
    }
    crate::instruction_selection::selection::established_view_input::accepts(
        source, operation, argument,
    )?;
    let block = source.blocks.iter().find(|block| {
        block
            .structural_parameters
            .iter()
            .any(|actual| actual == parameter)
    })?;
    Some((block.id, parameter))
}

pub(crate) fn call_key(
    call: &LegalizedNormalizedForeignCall,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<RegisterConstraintKey> {
    let family = entry_family(call);
    environment
        .selected_keys()
        .rows
        .call_normalized_foreign
        .into_iter()
        .find(|key| {
            key.family == family
                && environment
                    .constraint(*key)
                    .is_some_and(|row| row.operands.is_empty())
        })
}

pub(crate) fn call_constraint(
    call: &LegalizedNormalizedForeignCall,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<RegisterInstructionConstraint> {
    let key = call_key(call, environment)?;
    selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
        call,
        environment.constraint(key)?,
        environment.physical(),
        |register| environment.fixed_register_view(register),
    )
}

pub(crate) fn validate(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    backings: &crate::instruction_selection::selection::foreign_scalar_backings::ForeignScalarBackings<'_>,
    call: &LegalizedNormalizedForeignCall,
    invocation_site: InvocationSite,
    result: Option<LegalizedValueDefinition>,
    key: RegisterConstraintKey,
    constraint: &RegisterInstructionConstraint,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    macro_rules! invalid {
        () => {
            SelectedInstructionError::unsupported_shape(function)
        };
    }
    if invocation_site.operation().is_none()
        && (!matches!(call.result, TargetBoundaryResult::Unit)
            || result.is_some()
            || !call.callbacks.is_empty()
            || !call.structural_arguments.is_empty())
    {
        return Err(invalid!());
    }
    let plan = &call.binding.boundary_entry_plan;
    let operands = call.binding.operand_placements();
    // The compiler's worker adapter exchanges Omega values in their native
    // storage layout, including tagged results such as Ready or Rejected.
    // Reuse the concrete foreign ABI resolver for all arguments and the result.
    let physical = std::cell::LazyCell::new(|| source.geometry().physical());
    let call_value_shape = |ty, storage| {
        if matches!(
            &call.binding.mechanism,
            target_vocabulary::NormalizedForeignCallMechanism::FixedActivation(_)
        ) {
            Ok(storage)
        } else {
            calling_conventions::classified_boundary_shape(ty, &physical, plan.call.policy)
                .map_err(|_| invalid!())
        }
    };
    if call.binding.native_target() != Some(environment.target())
        || !call.binding.has_valid_entry_mechanism()
        || !call.binding.matches_execution(call.provider_execution)
    {
        return Err(invalid!());
    }
    let pointer_size = u16::try_from(environment.target().pointer_size).map_err(|_| invalid!())?;
    let pointer_alignment =
        u16::try_from(environment.target().pointer_alignment).map_err(|_| invalid!())?;
    if call.callbacks.len() != plan.call.callback_materializations.len() {
        return Err(invalid!());
    }
    let mut private_ordinals = Vec::new();
    for (index, callback) in call.callbacks.iter().enumerate() {
        let ordinal =
            usize::try_from(callback.application.native_ordinal).map_err(|_| invalid!())?;
        let placed = plan.call.parameters.get(ordinal) == Some(&callback.application.placement);
        let destination_admitted = match &callback.destination {
            calling_conventions::NativePlace::Parameter(parameter) => {
                *parameter == callback.application.parameter
                    && callback.field_placements.is_none()
                    && placed
            }
            calling_conventions::NativePlace::Field { parameter, .. } => {
                *parameter == callback.application.parameter
                    && callback.field_placements.is_some()
                    && placed
                    && matches!(
                        callback.application.placement.locations.as_slice(),
                        [ValueLocation::Register { value_byte_offset: 0, byte_size, .. }]
                            if *byte_size == u32::from(pointer_size)
                    )
            }
        };
        if Some(callback.terminal_operation) != invocation_site.operation()
            || callback.registrar_boundary_entry_plan != *plan
            || callback.registrar_context != call.callbacks[0].registrar_context
            || !callback.callback_function.is_valid()
            || callback.callback_function.callback_thunk_placement_index()
                != Some(callback.placement_index)
            || callback.application.shape != callback.application.placement.shape
            || callback.application.shape
                != ValueShape::integer(u32::from(pointer_size), pointer_alignment)
            || !destination_admitted
            || !plan
                .call
                .callback_materializations
                .iter()
                .any(|materialization| materialization.destination == callback.destination)
            || call.callbacks[..index].iter().any(|prior| {
                prior.placement_index == callback.placement_index
                    || prior.destination == callback.destination
            })
        {
            return Err(invalid!());
        }
        if matches!(
            callback.destination,
            calling_conventions::NativePlace::Parameter(_)
        ) {
            private_ordinals.push(call.binding.operand_for_native_ordinal(ordinal));
        }
    }
    if operands.len()
        != call.scalar_arguments.len() + call.structural_arguments.len() + private_ordinals.len()
    {
        return Err(invalid!());
    }
    for (index, argument) in call.scalar_arguments.iter().enumerate() {
        if index.checked_sub(1).is_some_and(|previous| {
            call.scalar_arguments[previous].parameter_index >= argument.parameter_index
        }) || private_ordinals.contains(&(argument.parameter_index as usize))
            || operands.get(argument.parameter_index as usize) != Some(&argument.placement)
            || scalar_shape(argument.source.scalar_type()) != Some(argument.placement.shape)
            || match &argument.source {
                TargetUnitScalarArgumentSource::IntegerImmediate {
                    scalar_type, value, ..
                } => semantic_vocabulary::ScalarTerm::integer(*scalar_type, *value).is_err(),
                TargetUnitScalarArgumentSource::IeeeFloatImmediate { .. }
                | TargetUnitScalarArgumentSource::BlockParameter(_)
                | TargetUnitScalarArgumentSource::Parameter { .. }
                | TargetUnitScalarArgumentSource::BooleanImmediate { .. }
                | TargetUnitScalarArgumentSource::Home(_) => false,
            }
        {
            return Err(invalid!());
        }
    }
    if call.structural_arguments.len() != call.structural_indices.len() {
        return Err(invalid!());
    }
    let mut structural_shapes = Vec::new();
    for ((index, argument), indices) in structural_parameter_positions(call)
        .zip(call.structural_arguments.iter())
        .zip(call.structural_indices.iter())
    {
        if argument.opened_referent.is_some() {
            return Err(invalid!());
        }
        let signature = source.structural.as_ref().ok_or_else(|| invalid!())?;
        let parameter = signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == argument.place);
        let (root_type, root_access, expected_source, root, presentation_debt) =
            if let Some(parameter) = parameter {
                (
                    parameter.semantic.structural_type,
                    parameter.semantic.access,
                    TargetStructuralArgumentSource::Placement(parameter.target.placement.clone()),
                    Some(parameter.semantic.clone()),
                    false,
                )
            } else if let Some((producer, result)) =
                crate::instruction_selection::selection::aggregate_result_input::home(
                    source,
                    argument.place,
                )
            {
                (
                    result.structural_type,
                    terminal_psi::StructuralAccess::Owned,
                    TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: producer,
                    },
                    Some(terminal_psi::StructuralParameterDeclaration {
                        place: result.place,
                        position: 0,
                        structural_type: result.structural_type,
                        access: terminal_psi::StructuralAccess::Owned,
                        multiplicity: result.multiplicity,
                        qualifications: result.qualifications.clone(),
                        projected_qualifications: result.projected_qualifications.clone(),
                        additional_input_qualifications: result
                            .additional_input_qualifications
                            .clone(),
                    }),
                    !result.claims.is_empty() || !result.qualification_establishments.is_empty(),
                )
            } else if matches!(
                argument.source,
                TargetStructuralArgumentSource::EstablishedByteView { .. }
                    | TargetStructuralArgumentSource::EstablishedElementView { .. }
            ) {
                use crate::instruction_selection::selection::established_view_input;
                if !argument.path.is_empty()
                    || !matches!(
                        argument.access,
                        terminal_psi::reading_borrow_pair_pattern!()
                    )
                {
                    return Err(invalid!());
                }
                established_view_input::accepts_at(source, invocation_site, argument)
                    .ok_or_else(|| invalid!())?;
                let identity = established_view_input::view_type(source, argument.place)
                    .or_else(|| established_view_input::element_view_type(source, argument.place))
                    .ok_or_else(|| invalid!())?;
                (
                    identity,
                    argument.access,
                    argument.source.clone(),
                    None,
                    false,
                )
            } else if let Some((block, parameter)) = invocation_site
                .operation()
                .and_then(|operation| borrowed_block_argument_root(source, operation, argument))
            {
                (
                    parameter.structural_type,
                    parameter.access,
                    TargetStructuralArgumentSource::BlockParameter {
                        block,
                        place: parameter.place,
                    },
                    Some(parameter.clone()),
                    false,
                )
            } else if let Some((block, parameter)) =
                crate::instruction_selection::selection::aggregate_result_input::block_home(
                    source,
                    argument.place,
                )
            {
                (
                    parameter.structural_type,
                    parameter.access,
                    TargetStructuralArgumentSource::BlockParameter {
                        block,
                        place: parameter.place,
                    },
                    Some(parameter.clone()),
                    false,
                )
            } else {
                return Err(invalid!());
            };
        let semantic = terminal_psi::StructuralArgument {
            place: argument.place,
            path: argument.path.as_ref().into(),
            access: argument.access,
        };
        let slice = argument.path.is_empty()
            && root_type == argument.structural_type
            && source
                .geometry()
                .declaration(root_type)
                .is_ok_and(|declaration| {
                    calling_conventions::terminal_layout::borrowed_slice_element(
                        &declaration.shape,
                        root_access,
                    )
                    .is_some()
                });
        use crate::instruction_selection::structural_inputs::structural_reference_input as geometry;
        let (projected_type, source_byte_offset, elements) = match &argument.derivation {
            Derivation::Owned => {
                if argument.access != terminal_psi::StructuralAccess::Owned {
                    return Err(invalid!());
                }
                geometry::runtime_projection(root_type, &argument.path, source.geometry())
                    .ok_or_else(|| invalid!())?
            }
            Derivation::WholeBorrow => {
                if !argument.path.is_empty()
                    || argument.access == terminal_psi::StructuralAccess::Owned
                    || !terminal_psi::structural_access_covers(root_access, argument.access)
                    || terminal_semantics::borrowed_referent_presentation(
                        source.declarations(),
                        root_type,
                        argument.structural_type,
                    ) != Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                {
                    return Err(invalid!());
                }
                (argument.structural_type, 0, Vec::new())
            }
            Derivation::InlineLoan | Derivation::IndirectLoan(_) => {
                let elements =
                    crate::instruction_selection::selection::reference_input::validate_loan(
                        source,
                        root.as_ref().ok_or_else(|| invalid!())?,
                        &semantic,
                        argument,
                        indices,
                    )
                    .ok_or_else(|| invalid!())?;
                if let Derivation::IndirectLoan(slots) = &argument.derivation
                    && slots.last().is_some_and(|slot| slot.scalar_descriptor)
                {
                    let scalar =
                        geometry::scalar_storage_type(argument.structural_type, source.geometry())
                            .ok_or_else(|| invalid!())?;
                    crate::instruction_selection::selection::reference_input::validate_scalar_foreign_export(
                        source, backings, &semantic, scalar, argument.shape.byte_size,
                    )?;
                }
                (
                    argument.structural_type,
                    argument.source_byte_offset,
                    elements,
                )
            }
            Derivation::FixedByteView | Derivation::ByteOwnerView => {
                if presentation_debt || argument.access == terminal_psi::StructuralAccess::Owned {
                    return Err(invalid!());
                }
                let root = root.as_ref().ok_or_else(|| invalid!())?;
                let offset = if argument.derivation == Derivation::FixedByteView {
                    let (offset, length) = geometry::fixed_byte_array_view(
                        root,
                        &semantic,
                        argument.structural_type,
                        source.geometry(),
                    )
                    .ok_or_else(|| invalid!())?;
                    if argument.fixed_array_length != Some(length)
                        || argument.element_stride != Some(1)
                    {
                        return Err(invalid!());
                    }
                    offset
                } else {
                    geometry::bounded_byte_view(
                        root,
                        &semantic,
                        argument.structural_type,
                        source.geometry(),
                    )
                    .filter(|geometry| geometry.elements.is_empty())
                    .ok_or_else(|| invalid!())?
                    .offset
                };
                (argument.structural_type, offset, Vec::new())
            }
            Derivation::FixedElementView | Derivation::PrimitiveLocal => return Err(invalid!()),
        };
        let opaque = source
            .geometry()
            .iter()
            .find(|ty| ty.id == projected_type)
            .and_then(|ty| {
                calling_conventions::terminal_layout::opaque_borrow_transport(
                    &ty.shape,
                    argument.access,
                )
            });
        let projected_shape = match opaque {
            Some(pointer) => pointer,
            None if slice => source
                .geometry()
                .formal_storage_shape(root_type, root_access)
                .map_err(|_| invalid!())?,
            None => {
                crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                    projected_type,
                    source.geometry(),
                )
                .ok_or_else(|| invalid!())?
            }
        };
        let (storage_shape, abi_shape) = match argument.access {
            terminal_psi::StructuralAccess::Owned => {
                let admitted_root = if argument.path.is_empty() {
                    root_access == terminal_psi::StructuralAccess::Owned
                } else {
                    matches!(
                        root_access,
                        terminal_psi::StructuralAccess::Owned
                            | terminal_psi::StructuralAccess::MutableBorrow
                    )
                };
                if !admitted_root {
                    return Err(invalid!());
                }
                let classified = call_value_shape(projected_type, projected_shape)?;
                (projected_shape, classified)
            }
            terminal_psi::StructuralAccess::SharedBorrow
            | terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                let descriptor = source
                    .geometry()
                    .declaration(projected_type)
                    .is_ok_and(|declaration| declaration.shape.is_borrowed_view_byte_sequence());
                if descriptor || slice {
                    let classified = if slice {
                        projected_shape
                    } else {
                        call_value_shape(projected_type, projected_shape)?
                    };
                    (
                        ValueShape::borrowed_reference(
                            projected_shape.byte_size,
                            projected_shape.alignment,
                        ),
                        classified,
                    )
                } else {
                    if !matches!(argument.destination.locations.as_slice(),
                    [ValueLocation::Register { value_byte_offset: 0, byte_size, .. }]
                    | [ValueLocation::Stack { value_byte_offset: 0, byte_size, .. }]
                        if *byte_size == u32::from(pointer_size))
                    {
                        return Err(invalid!());
                    }
                    (
                        opaque.unwrap_or_else(|| {
                            ValueShape::borrowed_reference(
                                projected_shape.byte_size,
                                projected_shape.alignment,
                            )
                        }),
                        ValueShape::integer(u32::from(pointer_size), pointer_alignment),
                    )
                }
            }
        };
        if (argument.derivation != Derivation::FixedByteView
            && argument.path.iter().any(|segment| match segment {
                terminal_psi::StructuralPathSegment::Case(_)
                | terminal_psi::StructuralPathSegment::Field(_)
                | terminal_psi::StructuralPathSegment::FixedIndex(_) => false,
                terminal_psi::StructuralPathSegment::RuntimeIndex { .. } => false,
                terminal_psi::StructuralPathSegment::Referent => {
                    argument.access == terminal_psi::StructuralAccess::Owned
                }
                terminal_psi::StructuralPathSegment::AllElements
                | terminal_psi::StructuralPathSegment::FixedRange { .. }
                | terminal_psi::StructuralPathSegment::RepresentationView { .. } => true,
            }))
            || argument.root_structural_type != root_type
            || argument.structural_type != projected_type
            || argument.source_byte_offset != source_byte_offset
            || argument.shape != storage_shape
            || (argument.derivation != Derivation::FixedByteView
                && (argument.fixed_array_length.is_some() || argument.element_stride.is_some()))
            || !crate::instruction_selection::structural_inputs::runtime_indices_match(
                indices, &elements,
            )
            || argument.indices.len() != indices.len()
            || argument
                .indices
                .iter()
                .zip(indices.iter())
                .any(|(target, selected)| !selected.matches_target(target))
            || argument.source != expected_source
            || operands.get(index) != Some(&argument.destination)
            || argument.destination.shape != abi_shape
        {
            return Err(invalid!());
        }
        structural_shapes.push((index, abi_shape));
    }
    let result_shape = match (&call.result, &plan.call.result, result) {
        (TargetBoundaryResult::Unit, None, None) => None,
        (TargetBoundaryResult::Scalar(home), Some(placement), Some(result)) => {
            if scalar_shape(result.scalar_type).is_none()
                || Some(home.defining_operation) != invocation_site.operation()
                || home.source_value != result.value
                || home.scalar_type != result.scalar_type.as_checking()
                || scalar_shape(result.scalar_type) != Some(home.shape)
                || placement.shape != home.shape
            {
                return Err(invalid!());
            }
            if !placement.is_complete_scalar_result() {
                return Err(invalid!());
            }
            Some(home.shape)
        }
        (
            TargetBoundaryResult::Structural(home)
            | TargetBoundaryResult::ScalarReference { home, .. },
            Some(placement),
            None,
        ) => {
            let (producer, result) = home.operation_result().ok_or_else(|| invalid!())?;
            source.structural.as_ref().ok_or_else(|| invalid!())?;
            let storage = home
                .layout
                .checked_shape(result.structural_type, &physical)
                .ok_or_else(|| invalid!())?;
            let expected_codec =
                TargetBoundaryResult::declared_reference_codec(result.structural_type, |id| {
                    source.geometry().declaration(id).ok()
                });
            let shape = if expected_codec.is_some() {
                // The foreign result carries the address. The canonical
                // codec is initialized in its internal descriptor home.
                let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
                ValueShape::integer(descriptor.address_byte_size, descriptor.alignment)
            } else {
                call_value_shape(result.structural_type, storage)?
            };
            if Some(producer) != invocation_site.operation()
                || call.result.scalar_reference_codec() != expected_codec
                || crate::instruction_selection::selection::aggregate_result_input::home(
                    source,
                    result.place,
                ) != Some((producer, result))
                || placement.shape != shape
            {
                return Err(invalid!());
            }
            Some(shape)
        }
        _ => return Err(invalid!()),
    };
    let mut parameters =
        vec![ValueShape::integer(u32::from(pointer_size), pointer_alignment); operands.len()];
    for argument in call.scalar_arguments.iter() {
        *parameters
            .get_mut(argument.parameter_index as usize)
            .ok_or_else(|| invalid!())? =
            scalar_shape(argument.source.scalar_type()).ok_or_else(|| invalid!())?;
    }
    for (position, shape) in structural_shapes {
        *parameters.get_mut(position).ok_or_else(|| invalid!())? = shape;
    }
    let signature = CallSignature {
        parameters: call.binding.passed_operands(parameters).collect(),
        result: result_shape,
    };
    let validated = match call.callbacks.first() {
        Some(callback) => {
            calling_conventions::validate_boundary_entry_plan_with_callback_materializations(
                plan.clone(),
                &signature,
                &callback.registrar_context,
            )
        }
        None => validate_boundary_entry_plan(plan.clone(), &signature),
    }
    .map_err(|_| invalid!())?;
    if validated.plan() != plan {
        return Err(invalid!());
    }
    if call_key(call, environment) != Some(key)
        || call_constraint(call, environment).as_ref() != Some(constraint)
    {
        return Err(invalid!());
    }
    Ok(())
}
