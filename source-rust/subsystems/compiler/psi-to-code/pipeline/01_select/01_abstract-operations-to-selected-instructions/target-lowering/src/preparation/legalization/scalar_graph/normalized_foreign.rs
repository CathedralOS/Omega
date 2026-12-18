// Validates native callback rosters and resolves per-operation callback arguments for normalized foreign calls.

use super::{TargetOperationPlan, TargetUnitOperation};
use crate::preparation::LegalizationError;
use calling_conventions::{BoundaryEntryPlan, ValueShape};
use semantic_vocabulary::{MachineId, OperationId};
use target_operations::TargetNativeCallbackArgument;

pub(crate) fn validate_native_callback_roster(
    native: &TargetOperationPlan,
) -> Result<(), LegalizationError> {
    for (index, callback) in native.native_callback_arguments.iter().enumerate() {
        if native.native_callback_arguments[..index]
            .iter()
            .any(|prior| {
                prior.terminal_operation == callback.terminal_operation
                    && prior.placement_index == callback.placement_index
            })
        {
            return Err(LegalizationError::custody());
        }
        let function = native
            .function(callback.registrar_machine)
            .ok_or_else(LegalizationError::custody)?;
        let row = super::unique_row(function, |row| {
            matches!(
                row,
                TargetUnitOperation::NormalizedForeignCall { psi_operation, .. }
                    if *psi_operation == callback.terminal_operation
            )
        })?;
        let Some(TargetUnitOperation::NormalizedForeignCall { binding, .. }) = row else {
            return Err(LegalizationError::custody());
        };
        if binding.boundary_entry_plan != callback.registrar_boundary_entry_plan {
            return Err(LegalizationError::custody());
        }
    }
    Ok(())
}

pub(crate) fn native_callbacks_at<'a>(
    native: &'a TargetOperationPlan,
    machine: MachineId,
    operation: OperationId,
    boundary_entry_plan: &BoundaryEntryPlan,
) -> Result<Vec<&'a TargetNativeCallbackArgument>, LegalizationError> {
    let materializations = &boundary_entry_plan.call.callback_materializations;
    let matching: Vec<&'a TargetNativeCallbackArgument> = native
        .native_callback_arguments
        .iter()
        .filter(|callback| {
            callback.registrar_machine == machine && callback.terminal_operation == operation
        })
        .collect();
    if materializations.is_empty() {
        return if matching.is_empty() {
            Ok(Vec::new())
        } else {
            Err(LegalizationError::custody())
        };
    }
    if matching.len() != materializations.len() {
        return Err(LegalizationError::custody());
    }
    let pointer_size = u16::try_from(native.target.pointer_size)
        .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
    let pointer_alignment = u16::try_from(native.target.pointer_alignment)
        .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
    for (index, callback) in matching.iter().enumerate() {
        let ordinal = usize::try_from(callback.application.native_ordinal)
            .map_err(|cause| LegalizationError::custody_with_cause(cause))?;
        let access_root = boundary_entry_plan.call.parameters.get(ordinal)
            == Some(&callback.application.placement);
        let destination_admitted = match &callback.destination {
            calling_conventions::NativePlace::Parameter(parameter) => {
                *parameter == callback.application.parameter
                    && callback.field_placements.is_none()
                    && access_root
            }
            calling_conventions::NativePlace::Field { parameter, .. } => {
                *parameter == callback.application.parameter
                    && callback.field_placements.is_some()
                    && access_root
            }
        };
        if callback.registrar_boundary_entry_plan != *boundary_entry_plan
            || !callback.callback_function.is_valid()
            || callback.callback_function.callback_thunk_placement_index()
                != Some(callback.placement_index)
            || callback.application.shape != callback.application.placement.shape
            || callback.application.shape
                != ValueShape::integer(u32::from(pointer_size), pointer_alignment)
            || !destination_admitted
            || !materializations
                .iter()
                .any(|materialization| materialization.destination == callback.destination)
            || matching[..index].iter().any(|prior| {
                prior.placement_index == callback.placement_index
                    || prior.destination == callback.destination
            })
        {
            return Err(LegalizationError::custody());
        }
    }
    // At most one direct parameter slot may carry a callback thunk; any additional
    // callbacks on the same foreign call must be placed in struct fields.
    if matching
        .iter()
        .filter(|callback| {
            matches!(
                callback.destination,
                calling_conventions::NativePlace::Parameter(_)
            )
        })
        .count()
        > 1
    {
        return Err(LegalizationError::custody());
    }
    Ok(matching)
}
