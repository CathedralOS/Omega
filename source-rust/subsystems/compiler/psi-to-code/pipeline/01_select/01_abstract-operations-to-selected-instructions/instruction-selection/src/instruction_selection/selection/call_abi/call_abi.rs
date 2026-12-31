// Anchor for call ABI validation and constraint-key lookup during instruction
// selection. We map a legalized call's stored `CallPlan` placements onto the
// target's canonical `RegisterConstraintKey` rows, validate owned, borrowed,
// installation, no-normal, and normalized-foreign call arguments, and select
// integer/float carrier normalization instructions for call boundaries.
//
// Operand ordering follows the target constraint catalog's bank layout:
// `register_argument_order` emits integer/pointer register inputs before
// floating-point and 128-bit vector register inputs, followed by any hidden
// indirect-result pointer (`Use`) and direct result registers (`Def`).
// `invocation_key` and `tail_call_key` require a unique matching row in the
// target environment so ambiguous ABI encodings fail closed.

// Scope boundary: legalization already computed and stored each call's
// `CallPlan`. This module checks that the call's arguments, result, and
// retained source geometry agree with that stored plan and selects the matching
// register constraint row; it never recomputes calling-convention placement.

use crate::instruction_selection::selection::aggregate_result_input::indirect_result;
use crate::instruction_selection::selection::model::SelectedInstructionError;
use crate::instruction_selection::structural_inputs::structural_reference_input::owned_storage_shape;
use calling_conventions::{IndirectPointerLocation, ValueLocation};
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{SelectedConstraintKeys, SelectedInstructionKind};
use semantic_vocabulary::{IntegerSign, ScalarType};
use terminal_psi::StructuralAccess;
pub(crate) mod borrowed_argument;
pub(crate) mod function_tables;
pub(crate) mod input_site;
pub(crate) mod key_index;
pub(crate) mod normalized_foreign;
pub(crate) mod owned_argument;
use borrowed_argument::validate_borrowed_argument;
use calling_conventions::{CallSignature, CallingPolicy, ValueShape};

use legalized_operations::{LegalizedScalarArgument, LegalizedScalarCall};
use register_environment::ValidatedTargetRegisterEnvironment;

use crate::instruction_selection::structural_inputs::structural_reference_input::stack_pointer_offset;

pub(crate) fn owned_value_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> Option<ValueShape> {
    owned_transport_shape(source, structural_type, source.call_plan.policy)
}

fn owned_transport_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    structural_type: semantic_vocabulary::StructuralTypeId,
    policy: CallingPolicy,
) -> Option<ValueShape> {
    let types = source.geometry();
    let referent = owned_storage_shape(structural_type, types)?;
    Some(types.internal_owned_value_shape(structural_type, policy, referent))
}

pub(crate) fn accepts_stack_parameter_entry(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
) -> bool {
    source.call_plan.result.is_none()
        || (source.structural.is_none()
            && source.parameters.len() == source.call_plan.parameters.len()
            && source
                .parameters
                .iter()
                .zip(&source.call_plan.parameters)
                .all(|(parameter, placement)| {
                    parameter.placement == *placement
                        && ValueShape::for_internal_scalar(parameter.scalar_type)
                            == Some(placement.shape)
                }))
        || (source.structural.is_some()
            && crate::instruction_selection::selection::place_declaration::active_graph_accepted(
                source,
            ))
}

pub(crate) fn scalar_stack_placement(
    placement: &calling_conventions::ValuePlacement,
) -> Option<(u32, u16, u16)> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                alignment,
            },
        ] if matches!(
            placement.shape.class,
            calling_conventions::ValueClass::Float
                | calling_conventions::ValueClass::Integer
                | calling_conventions::ValueClass::IntegerAggregate
        ) && (matches!(*byte_size, 4 | 8)
            || placement.shape.class.is_integer() && matches!(*byte_size, 1 | 2))
            && *byte_size == placement.shape.byte_size
            && *alignment >= placement.shape.alignment
            && alignment.is_power_of_two()
            && stack_byte_offset.is_multiple_of(u32::from(*alignment)) =>
        {
            Some((*stack_byte_offset, *byte_size as u16, *alignment))
        }
        _ => None,
    }
}

pub(crate) fn register_argument_count(call: &LegalizedScalarCall) -> usize {
    call.arguments
        .iter()
        .map(|argument| placement_register_count(argument.placement()))
        .sum()
}

// Constraint catalog rows list all integer/pointer register inputs before
// floating-point and 128-bit vector register inputs, regardless of source
// parameter order, so we partition argument indices into those two passes.
const INLINE_ARG_CAP: usize = 16;

fn register_argument_indices(call: &LegalizedScalarCall) -> impl Iterator<Item = usize> + '_ {
    let is_fp_or_vec = |argument: &LegalizedScalarArgument| {
        matches!(
            argument.placement().shape.class,
            calling_conventions::ValueClass::Float | calling_conventions::ValueClass::Vector128
        )
    };
    let int_arguments = call
        .arguments
        .iter()
        .enumerate()
        .filter(move |(_, argument)| {
            placement_register_count(argument.placement()) != 0 && !is_fp_or_vec(argument)
        })
        .map(|(index, _)| index);
    let fp_args = call
        .arguments
        .iter()
        .enumerate()
        .filter(move |(_, argument)| {
            placement_register_count(argument.placement()) != 0 && is_fp_or_vec(argument)
        })
        .map(|(index, _)| index);
    int_arguments.chain(fp_args)
}

pub(crate) fn register_argument_order(call: &LegalizedScalarCall) -> Vec<usize> {
    let mut order = Vec::with_capacity(call.arguments.len());
    let is_fp_or_vec = |argument: &LegalizedScalarArgument| {
        matches!(
            argument.placement().shape.class,
            calling_conventions::ValueClass::Float | calling_conventions::ValueClass::Vector128
        )
    };
    for (index, argument) in call.arguments.iter().enumerate() {
        if placement_register_count(argument.placement()) != 0 && !is_fp_or_vec(argument) {
            order.push(index);
        }
    }
    for (index, argument) in call.arguments.iter().enumerate() {
        if placement_register_count(argument.placement()) != 0 && is_fp_or_vec(argument) {
            order.push(index);
        }
    }
    order
}

pub(crate) fn call_uses_vector128_arg_bank(call: &LegalizedScalarCall) -> bool {
    call.arguments.iter().any(|argument| {
        argument.placement().shape.class == calling_conventions::ValueClass::Vector128
            && placement_register_count(argument.placement()) != 0
    })
}

fn argument_fixed_view(
    environment: &ValidatedTargetRegisterEnvironment,
    register: target_vocabulary::MachineRegister,
    placement: &calling_conventions::ValuePlacement,
    use_vector128_bank: bool,
) -> Option<register_model::RegisterViewId> {
    if placement.shape.class == calling_conventions::ValueClass::Vector128
        || (use_vector128_bank && placement.shape.class == calling_conventions::ValueClass::Float)
    {
        environment.fixed_vector128_register_view(register)
    } else {
        environment.fixed_register_view(register)
    }
}

fn result_fixed_view(
    environment: &ValidatedTargetRegisterEnvironment,
    register: target_vocabulary::MachineRegister,
    placement: &calling_conventions::ValuePlacement,
) -> Option<register_model::RegisterViewId> {
    if placement.shape.class == calling_conventions::ValueClass::Vector128 {
        environment.fixed_vector128_register_view(register)
    } else {
        environment.fixed_register_view(register)
    }
}

fn is_register_location(location: &&ValueLocation) -> bool {
    matches!(
        location,
        ValueLocation::Register { .. }
            | ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(_),
                ..
            }
    )
}

fn placement_register_count(placement: &calling_conventions::ValuePlacement) -> usize {
    placement
        .locations
        .iter()
        .filter(is_register_location)
        .count()
}

fn placement_register(
    placement: &calling_conventions::ValuePlacement,
) -> Option<target_vocabulary::MachineRegister> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                ..
            },
        ]
        | [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(register),
                copy_stack_byte_offset: None,
                ..
            },
        ] => Some(*register),
        _ => None,
    }
}

pub(crate) fn unit_key_indexed(
    call: &LegalizedScalarCall,
    environment: &ValidatedTargetRegisterEnvironment,
    key_index: &key_index::CallKeyIndex,
) -> Option<RegisterConstraintKey> {
    invocation_key_indexed(call, None, environment, key_index)
}

pub(crate) fn tail_call_key_indexed(
    call: &LegalizedScalarCall,
    environment: &ValidatedTargetRegisterEnvironment,
    key_index: &key_index::CallKeyIndex,
) -> Option<RegisterConstraintKey> {
    let use_vector128_bank = call_uses_vector128_arg_bank(call);
    let mut inline_views = [register_model::RegisterViewId(0); INLINE_ARG_CAP];
    let mut inline_len = 0usize;
    let mut overflow_views = Vec::new();
    let push_view = |view: register_model::RegisterViewId,
                     inline_views: &mut [register_model::RegisterViewId; INLINE_ARG_CAP],
                     inline_len: &mut usize,
                     overflow_views: &mut Vec<register_model::RegisterViewId>| {
        if overflow_views.is_empty() && *inline_len < INLINE_ARG_CAP {
            inline_views[*inline_len] = view;
            *inline_len += 1;
        } else {
            if overflow_views.is_empty() {
                overflow_views.extend_from_slice(&inline_views[..*inline_len]);
            }
            overflow_views.push(view);
        }
    };
    for index in register_argument_indices(call) {
        let placement = call.arguments[index].placement();
        if matches!(&call.arguments[index], LegalizedScalarArgument::Structural { semantic, .. } if semantic.access == StructuralAccess::Owned)
            || placement.shape.byte_size > 8
        {
            for location in &placement.locations {
                let Some(register) = location.direct_register() else {
                    continue;
                };
                let view =
                    argument_fixed_view(environment, register, placement, use_vector128_bank)?;
                push_view(
                    view,
                    &mut inline_views,
                    &mut inline_len,
                    &mut overflow_views,
                );
            }
        } else {
            let view = argument_fixed_view(
                environment,
                placement_register(placement)?,
                placement,
                use_vector128_bank,
            )?;
            push_view(
                view,
                &mut inline_views,
                &mut inline_len,
                &mut overflow_views,
            );
        }
    }
    let views = if overflow_views.is_empty() {
        &inline_views[..inline_len]
    } else {
        overflow_views.as_slice()
    };
    let keys = environment.call_keys(call.call_plan.policy, call.target.machine().is_some())?;
    key_index.lookup(
        keys,
        key_index::CallKeyFamily::TailCall,
        views.len(),
        views,
        false,
    )
}

pub(crate) fn no_normal_key_indexed(
    call: &LegalizedScalarCall,
    declared_result: &operation_operands::values::AbstractFunctionResult,
    environment: &ValidatedTargetRegisterEnvironment,
    key_index: &key_index::CallKeyIndex,
) -> Option<RegisterConstraintKey> {
    invocation_key_indexed(
        call,
        Some(matches!(
            declared_result,
            operation_operands::values::AbstractFunctionResult::Structural(_)
        )),
        environment,
        key_index,
    )
}

pub(crate) fn work_no_normal_key_indexed(
    call: &LegalizedScalarCall,
    environment: &ValidatedTargetRegisterEnvironment,
    key_index: &key_index::CallKeyIndex,
) -> Option<RegisterConstraintKey> {
    invocation_key_indexed(
        call,
        Some(
            call.result_placement
                .as_ref()
                .is_some_and(empty_aggregate_placement),
        ),
        environment,
        key_index,
    )
}

fn invocation_key_indexed(
    call: &LegalizedScalarCall,
    declared_no_normal_structural: Option<bool>,
    environment: &ValidatedTargetRegisterEnvironment,
    key_index: &key_index::CallKeyIndex,
) -> Option<RegisterConstraintKey> {
    let use_vector128_bank = call_uses_vector128_arg_bank(call);
    let mut inline_views = [register_model::RegisterViewId(0); INLINE_ARG_CAP];
    let mut inline_len = 0usize;
    let mut overflow_views = Vec::new();
    let push_view = |view: register_model::RegisterViewId,
                     inline_views: &mut [register_model::RegisterViewId; INLINE_ARG_CAP],
                     inline_len: &mut usize,
                     overflow_views: &mut Vec<register_model::RegisterViewId>| {
        if overflow_views.is_empty() && *inline_len < INLINE_ARG_CAP {
            inline_views[*inline_len] = view;
            *inline_len += 1;
        } else {
            if overflow_views.is_empty() {
                overflow_views.extend_from_slice(&inline_views[..*inline_len]);
            }
            overflow_views.push(view);
        }
    };
    for index in register_argument_indices(call) {
        let placement = call.arguments[index].placement();
        if matches!(&call.arguments[index], LegalizedScalarArgument::Structural { semantic, .. } if semantic.access == StructuralAccess::Owned)
            || placement.shape.byte_size > 8
        {
            for location in &placement.locations {
                let Some(register) = location.direct_register() else {
                    continue;
                };
                let view =
                    argument_fixed_view(environment, register, placement, use_vector128_bank)?;
                push_view(
                    view,
                    &mut inline_views,
                    &mut inline_len,
                    &mut overflow_views,
                );
            }
        } else {
            let view = argument_fixed_view(
                environment,
                placement_register(placement)?,
                placement,
                use_vector128_bank,
            )?;
            push_view(
                view,
                &mut inline_views,
                &mut inline_len,
                &mut overflow_views,
            );
        }
    }
    let mut inputs = if overflow_views.is_empty() {
        inline_len
    } else {
        overflow_views.len()
    };
    let hidden = call.result_placement.as_ref().and_then(indirect_result);
    if let Some(hidden) = hidden {
        let view = environment.fixed_register_view(hidden)?;
        push_view(
            view,
            &mut inline_views,
            &mut inline_len,
            &mut overflow_views,
        );
        inputs += 1;
    } else if let Some(result) = &call.result_placement {
        for location in &result.locations {
            let ValueLocation::Register { register, .. } = location else {
                return None;
            };
            let view = result_fixed_view(environment, *register, result)?;
            push_view(
                view,
                &mut inline_views,
                &mut inline_len,
                &mut overflow_views,
            );
        }
    }
    let views = if overflow_views.is_empty() {
        &inline_views[..inline_len]
    } else {
        overflow_views.as_slice()
    };
    let keys = environment.call_keys(call.call_plan.policy, call.target.machine().is_some())?;
    let wide_scalar_result = call
        .result_placement
        .as_ref()
        .is_some_and(|placement| placement.shape.byte_size > 8);
    let structural_result = declared_no_normal_structural
        .unwrap_or(call.structural_result.is_some() || wide_scalar_result);
    let empty_result = structural_result
        && call
            .result_placement
            .as_ref()
            .is_some_and(empty_aggregate_placement)
        && call.result_placement == call.call_plan.result;
    let family = if structural_result && !empty_result {
        key_index::CallKeyFamily::Aggregate
    } else if call.result_placement.is_some() && !empty_result {
        key_index::CallKeyFamily::Scalar
    } else {
        key_index::CallKeyFamily::Unit
    };
    key_index.lookup(
        keys,
        family,
        inputs,
        views,
        declared_no_normal_structural.is_some(),
    )
}

pub(crate) fn empty_aggregate_placement(placement: &calling_conventions::ValuePlacement) -> bool {
    placement.shape == calling_conventions::ValueShape::integer(0, 1)
        && placement.locations.is_empty()
}

#[derive(Clone, Copy)]
pub(crate) struct ResolvedCallValidation<'a> {
    pub(crate) owner: target_vocabulary::CallSiteOwner,
    pub(crate) key: RegisterConstraintKey,
    pub(crate) row: &'a RegisterInstructionConstraint,
    pub(crate) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(crate) key_index: &'a key_index::CallKeyIndex,
    pub(crate) call_tables: &'a function_tables::FunctionCallTables,
    pub(crate) key_already_verified: bool,
}

pub(crate) fn validate_with_resolved_key(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &LegalizedScalarCall,
    validation: ResolvedCallValidation<'_>,
) -> Result<(), SelectedInstructionError> {
    let ResolvedCallValidation {
        owner,
        key,
        row,
        environment,
        key_index,
        call_tables,
        key_already_verified,
    } = validation;
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let installation_role = if let target_vocabulary::CallSiteOwner::Installation {
        operation,
        role,
    } = owner
    {
        if input_site::installation_call(source, operation, role) != Some(call) {
            return Err(SelectedInstructionError::custody_because(
                "installation call differs from its exact source operation and helper role",
            ));
        }
        let result_matches = match role {
            target_vocabulary::InstallationCallRole::Validate => {
                call.result_placement
                    .as_ref()
                    .map(|placement| placement.shape)
                    == scalar_shape(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))
            }
            target_vocabulary::InstallationCallRole::Work => call
                .result_placement
                .as_ref()
                .is_none_or(empty_aggregate_placement),
        };
        if !result_matches
            || call.structural_result.is_some()
            || !call.descriptor_origins.is_empty()
        {
            return Err(SelectedInstructionError::custody_because(
                "installation validator must return Boolean and work must have no receiving result",
            ));
        }
        Some(role)
    } else {
        None
    };
    let no_normal = matches!(owner, target_vocabulary::CallSiteOwner::InvokeNoNormal(_))
        || installation_role == Some(target_vocabulary::InstallationCallRole::Work);
    if no_normal {
        call.validate_no_normal_shape()
    } else {
        call.validate_shape()
    }
    .map_err(|_| invalid())?;
    // Legalization already stored this call's calling-convention plan. Selection
    // checks the roles and arguments it is about to encode; it does not compute
    // the plan again.
    if call
        .arguments
        .iter()
        .any(|argument| matches!(argument, LegalizedScalarArgument::Structural { .. }))
    {
        let operation = match owner {
            target_vocabulary::CallSiteOwner::Operation(operation)
            | target_vocabulary::CallSiteOwner::Installation { operation, .. } => {
                semantic_vocabulary::InvocationSite::Operation(operation)
            }
            target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
            }
            target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
            }
            target_vocabulary::CallSiteOwner::CleanupAction {
                edge,
                action_ordinal,
            } => {
                let site = semantic_vocabulary::InvocationSite::Cleanup {
                    edge,
                    action_ordinal,
                };
                if input_site::cleanup_call(source, site) != Some(call) {
                    return Err(invalid());
                }
                site
            }
        };
        if environment
            .call_keys(source.call_plan.policy, true)
            .is_none()
        {
            return Err(invalid());
        }
        let mut has_owned_structural = false;
        let mut has_borrowed_structural = false;
        for argument in call.arguments.iter() {
            if let LegalizedScalarArgument::Structural { semantic, .. } = argument {
                if semantic.access == StructuralAccess::Owned {
                    has_owned_structural = true;
                } else {
                    has_borrowed_structural = true;
                }
            }
        }
        if has_owned_structural {
            owned_argument::validate_owned_arguments(source, call, operation)
                .ok_or_else(invalid)?;
        }
        if has_borrowed_structural {
            call.stored_plan_placements(source.call_plan.policy)
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "borrowed call argument does not match its retained source geometry and ABI",
                    )
                })?;
            for argument in call.arguments.iter() {
                if let LegalizedScalarArgument::Scalar {
                    source: value,
                    placement,
                } = argument
                    && scalar_argument_shape_indexed(call_tables, *value) != Some(placement.shape)
                {
                    return Err(SelectedInstructionError::custody_because(
                        "borrowed call argument does not match its retained source geometry and ABI",
                    ));
                }
            }
        }
        let mut structural_ordinal = 0usize;
        for (argument_index, argument) in call.arguments.iter().enumerate() {
            if let LegalizedScalarArgument::Structural {
                semantic, target, ..
            } = argument
            {
                if target.opened_referent.is_some()
                    && (!matches!(owner, target_vocabulary::CallSiteOwner::Operation(_))
                        || !matches!(call.source, target_vocabulary::NativeCallOrigin::Authored)
                        || !matches!(
                            call.target,
                            target_vocabulary::AbstractCallTarget::Callable { .. }
                        )
                        || semantic.access == StructuralAccess::Owned
                        || semantic.path.last()
                            != Some(&terminal_psi::StructuralPathSegment::Referent))
                {
                    return Err(SelectedInstructionError::custody_because(
                        "an opened reference belongs to an authored indirect call argument",
                    ));
                }
                if semantic.access != StructuralAccess::Owned {
                    validate_borrowed_argument(
                        source,
                        call,
                        operation,
                        argument_index,
                        structural_ordinal,
                        call_tables,
                    )
                    .ok_or_else(|| {
                        SelectedInstructionError::custody_because(
                            "borrowed call argument does not match its retained source geometry and ABI",
                        )
                    })?;
                }
                structural_ordinal += 1;
            }
        }
    }
    if no_normal {
        if !key_already_verified {
            let expected = match owner {
                target_vocabulary::CallSiteOwner::Installation {
                    role: target_vocabulary::InstallationCallRole::Work,
                    ..
                } => work_no_normal_key_indexed(call, environment, key_index),
                target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                    let declared_result = input_site::no_normal_result(
                        source,
                        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                        call,
                    )
                    .ok_or_else(|| {
                        SelectedInstructionError::custody_because(
                            "no-normal call has no exact retained edge and declared result",
                        )
                    })?;
                    no_normal_key_indexed(call, declared_result, environment, key_index)
                }
                target_vocabulary::CallSiteOwner::Operation(_)
                | target_vocabulary::CallSiteOwner::ExternalCompletion(_)
                | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                | target_vocabulary::CallSiteOwner::Installation { .. } => return Err(invalid()),
            }
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "no-normal declared ABI has no unique canonical constraint in its result family",
                )
            })?;
            if expected != key {
                return Err(invalid());
            }
        }
        if row.key != key
            || environment.constraint(key) != Some(row)
            || call.structural_result.is_some()
            || !call.descriptor_origins.is_empty()
        {
            return Err(invalid());
        }
        return Ok(());
    }
    if call
        .result_placement
        .as_ref()
        .and_then(indirect_result)
        .is_some()
    {
        if call.structural_result.is_some() {
            crate::instruction_selection::selection::aggregate_result_input::call_result(
                source, call,
            )
            .ok_or_else(invalid)?;
        }
        if (!key_already_verified && unit_key_indexed(call, environment, key_index) != Some(key))
            || environment.constraint(key) != Some(row)
            || row.key != key
        {
            return Err(invalid());
        }
        return Ok(());
    }
    let count = call.arguments.len();
    let register_count = register_argument_count(call);
    let result = call.call_plan.result.as_ref();
    let aggregate = if call.structural_result.is_some() {
        Some(
            crate::instruction_selection::selection::aggregate_result_input::call_result(
                source, call,
            )
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "structural call result does not match its declared result home and ABI",
                )
            })?
            .1,
        )
    } else {
        None
    };
    if (!key_already_verified && unit_key_indexed(call, environment, key_index) != Some(key))
        || environment.constraint(key) != Some(row)
        || row.key != key
        || call.call_plan.parameters.len() != count
        || row.operands.len()
            != register_count + result.map_or(0, |placement| placement.locations.len())
    {
        return Err(invalid());
    }
    if result != call.result_placement.as_ref() {
        return Err(invalid());
    }
    let mut inline_starts = [None; INLINE_ARG_CAP];
    let mut overflow_starts = Vec::new();
    let operand_starts: &mut [Option<usize>] = if count <= INLINE_ARG_CAP {
        &mut inline_starts[..count]
    } else {
        overflow_starts.resize(count, None);
        overflow_starts.as_mut_slice()
    };
    let mut running_operand = 0usize;
    for argument_index in register_argument_indices(call) {
        operand_starts[argument_index] = Some(running_operand);
        running_operand += placement_register_count(call.arguments[argument_index].placement());
    }
    let use_vector128_bank = call_uses_vector128_arg_bank(call);
    for (index, placement) in call.call_plan.parameters.iter().chain(result).enumerate() {
        if index == count && placement.locations.is_empty() {
            continue;
        }
        if matches!(call.arguments.get(index), Some(LegalizedScalarArgument::Structural { semantic, .. }) if semantic.access == StructuralAccess::Owned)
            || (index < count && placement.shape.byte_size > 8)
        {
            let start = operand_starts[index].unwrap_or(0);
            if call.arguments[index].placement() != placement {
                return Err(invalid());
            }
            for (fragment, location) in placement
                .locations
                .iter()
                .filter(is_register_location)
                .enumerate()
            {
                let register = location.direct_register().ok_or_else(invalid)?;
                let operand = row.operands.get(start + fragment).ok_or_else(invalid)?;
                if operand.access != RegisterOperandAccess::Use
                    || operand.fixed_view.is_none()
                    || operand.fixed_view
                        != argument_fixed_view(environment, register, placement, use_vector128_bank)
                {
                    return Err(invalid());
                }
            }
            continue;
        }
        if index == count && (aggregate.is_some() || placement.shape.byte_size > 8) {
            for (fragment, location) in placement.locations.iter().enumerate() {
                let ValueLocation::Register { register, .. } = location else {
                    return Err(invalid());
                };
                let operand = row
                    .operands
                    .get(register_count + fragment)
                    .ok_or_else(invalid)?;
                if operand.access != RegisterOperandAccess::Def
                    || operand.fixed_view.is_none()
                    || operand.fixed_view != result_fixed_view(environment, *register, placement)
                {
                    return Err(invalid());
                }
            }
            continue;
        }
        if matches!(
            call.arguments.get(index),
            Some(LegalizedScalarArgument::Scalar { .. })
        ) && scalar_stack_placement(placement).is_some()
        {
            if !matches!(call.arguments.get(index), Some(LegalizedScalarArgument::Scalar { source: value, placement: actual })
                if actual == placement && scalar_argument_shape_indexed(call_tables, *value) == Some(placement.shape))
            {
                return Err(invalid());
            }
            continue;
        }
        if stack_pointer_offset(placement).is_some() {
            if !matches!(call.arguments.get(index), Some(LegalizedScalarArgument::Structural { target, .. }) if target.destination == *placement)
            {
                return Err(invalid());
            }
            continue;
        }
        let operand_index = if index == count {
            register_count
        } else {
            operand_starts[index].ok_or_else(invalid)?
        };
        let operand = row.operands.get(operand_index).ok_or_else(invalid)?;
        let register = match placement.locations.as_slice() {
            [
                ValueLocation::Register {
                    register,
                    value_byte_offset: 0,
                    byte_size: 8,
                },
            ] if matches!(
                placement.shape.class,
                calling_conventions::ValueClass::BorrowedReference
                    | calling_conventions::ValueClass::BorrowedScalarReference
            ) && matches!(
                call.arguments.get(index),
                Some(LegalizedScalarArgument::Structural { .. })
            ) =>
            {
                register
            }
            [
                ValueLocation::Register {
                    register,
                    value_byte_offset: 0,
                    byte_size,
                },
            ] if *byte_size == placement.shape.byte_size && matches!(*byte_size, 1 | 2 | 4 | 8) => {
                register
            }
            [
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(register),
                    copy_stack_byte_offset: None,
                    byte_size,
                    alignment,
                },
            ] if matches!(
                placement.shape.class,
                calling_conventions::ValueClass::BorrowedReference
                    | calling_conventions::ValueClass::BorrowedScalarReference
            ) && *byte_size == placement.shape.byte_size
                && *alignment == placement.shape.alignment
                && matches!(
                    call.arguments.get(index),
                    Some(LegalizedScalarArgument::Structural { .. })
                ) =>
            {
                register
            }
            _ => return Err(invalid()),
        };
        let expected_view = if index == count {
            result_fixed_view(environment, *register, placement)
        } else {
            argument_fixed_view(environment, *register, placement, use_vector128_bank)
        };
        if operand.fixed_view.is_none()
            || operand.fixed_view != expected_view
            || operand.access
                != if index == count {
                    RegisterOperandAccess::Def
                } else {
                    RegisterOperandAccess::Use
                }
        {
            return Err(invalid());
        }
        if let Some(argument) = call.arguments.get(index) {
            if argument.placement() != placement {
                return Err(invalid());
            }
            if let LegalizedScalarArgument::Scalar { source: value, .. } = argument
                && scalar_argument_shape_indexed(call_tables, *value) != Some(placement.shape)
            {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

pub(crate) fn scalar_shape(scalar_type: impl Into<ScalarType>) -> Option<ValueShape> {
    ValueShape::for_scalar(scalar_type.into())
}

pub(crate) fn integer_carrier_normalization(
    scalar_type: semantic_vocabulary::ClosedScalarType,
) -> SelectedInstructionKind {
    match scalar_type {
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean => {
            SelectedInstructionKind::ZeroExtendU8
        }
        semantic_vocabulary::ClosedScalarType::BooleanBits(width) => match width.bytes() {
            1 => SelectedInstructionKind::ZeroExtendU8,
            2 => SelectedInstructionKind::ZeroExtendU16,
            3..=4 => SelectedInstructionKind::ZeroExtendU32,
            _ => SelectedInstructionKind::CopyI64,
        },
        semantic_vocabulary::ClosedScalarType::Integer(integer) => {
            match (integer.sign(), integer.bits()) {
                (IntegerSign::Unsigned, 8) => SelectedInstructionKind::ZeroExtendU8,
                (IntegerSign::Unsigned, 16) => SelectedInstructionKind::ZeroExtendU16,
                (IntegerSign::Unsigned, 32) => SelectedInstructionKind::ZeroExtendU32,
                (IntegerSign::Signed, 8) => SelectedInstructionKind::SignExtendI8,
                (IntegerSign::Signed, 16) => SelectedInstructionKind::SignExtendI16,
                (IntegerSign::Signed, 32) => SelectedInstructionKind::SignExtendI32,
                _ => selected_instructions::IntegerWordExtension::for_integer(integer).map_or(
                    SelectedInstructionKind::CopyI64,
                    SelectedInstructionKind::ExtendIntegerWord,
                ),
            }
        }
        semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => SelectedInstructionKind::CopyI64,
    }
}

pub(crate) fn normalization_constraint(
    kind: SelectedInstructionKind,
    keys: &SelectedConstraintKeys,
) -> RegisterConstraintKey {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::ExtendIntegerWord(_) => keys.extend_integer_word,
        _ => keys.copy_i64,
    }
}

pub(crate) fn integer_carrier_transfer(
    scalar_type: semantic_vocabulary::ClosedScalarType,
    keys: &SelectedConstraintKeys,
) -> (SelectedInstructionKind, RegisterConstraintKey) {
    let kind = integer_carrier_normalization(scalar_type);
    (kind, normalization_constraint(kind, keys))
}

pub(crate) fn incoming_float_transfer(
    scalar_type: ScalarType,
    keys: &SelectedConstraintKeys,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    match scalar_type {
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some((
            SelectedInstructionKind::Float32ToBits,
            keys.float32_to_bits?,
        )),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some((
            SelectedInstructionKind::Float64ToBits,
            keys.float64_to_bits?,
        )),
        ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::Integer(_)
        | ScalarType::Callable(_) => None,
    }
}

pub(crate) fn outgoing_float_transfer(
    scalar_type: ScalarType,
    keys: &SelectedConstraintKeys,
) -> Option<(SelectedInstructionKind, RegisterConstraintKey)> {
    match scalar_type {
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some((
            SelectedInstructionKind::BitsToFloat32,
            keys.bits_to_float32?,
        )),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some((
            SelectedInstructionKind::BitsToFloat64,
            keys.bits_to_float64?,
        )),
        ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::Integer(_)
        | ScalarType::Callable(_) => None,
    }
}

pub(crate) fn load_transfer(
    keys: &SelectedConstraintKeys,
    byte_size: u32,
    byte_offset: u32,
) -> Option<(SelectedInstructionKind, Option<RegisterConstraintKey>)> {
    Some(match byte_size {
        1 => (SelectedInstructionKind::Load8 { byte_offset }, keys.load8),
        2 => (SelectedInstructionKind::Load16 { byte_offset }, keys.load16),
        4 => (SelectedInstructionKind::Load32 { byte_offset }, keys.load32),
        8 => (SelectedInstructionKind::Load64 { byte_offset }, keys.load64),
        _ => return None,
    })
}

pub(crate) fn scalar_argument_shape_indexed(
    call_tables: &function_tables::FunctionCallTables,
    argument: operation_operands::values::AbstractResult,
) -> Option<ValueShape> {
    let declared = call_tables.scalar_type(argument.value)?;
    (declared.as_checking() == argument.scalar_type).then_some(())?;
    ValueShape::for_internal_scalar(declared)
}
