// Validates admitted native callback argument bindings against registrar
// boundary entry plans and indexes them by `(registrar_machine, operation)`
// in placement order.

use crate::target_lowering::dense_id_map::{DenseIdMap, SortedMap};
use crate::target_lowering::{LoweringError, NativeCallbackArgumentErrorKind};
use abstract_operations::AbstractOperation;
use calling_conventions::validate_boundary_entry_plan_with_callback_materializations;
use calling_conventions::{CallSignature, NativePlace, ValueShape};
use semantic_vocabulary::{MachineId, OperationId};
use target::NativeTarget;

pub(crate) type NativeCallbacksByOperation =
    SortedMap<(MachineId, OperationId), Vec<target_operations::TargetNativeCallbackArgument>>;

pub(crate) fn bind_native_callback_arguments(
    functions_by_machine: &DenseIdMap<MachineId, &optimization_unit::PsiOptimizationFunction>,
    target: NativeTarget,
    admitted_rows: &[crate::target_lowering::AdmittedNativeCallbackArgument],
) -> Result<NativeCallbacksByOperation, LoweringError> {
    let mut seen_keys = Vec::with_capacity(admitted_rows.len());
    for admitted in admitted_rows {
        seen_keys.push((admitted.terminal_operation, admitted.placement_index));
    }
    if seen_keys.len() > 1 {
        if !seen_keys.is_sorted() {
            seen_keys.sort_unstable();
        }
        if let Some(pair) = seen_keys.windows(2).find(|pair| pair[0] == pair[1]) {
            return Err(LoweringError::NativeCallbackArgument {
                operation: pair[0].0,
                kind: NativeCallbackArgumentErrorKind::Duplicate,
            });
        }
    }
    let mut native_callbacks_by_operation = NativeCallbacksByOperation::new();
    for admitted in admitted_rows {
        let matching_calls = functions_by_machine
            .get(&admitted.registrar_machine)
            .map_or(0, |function| {
                function
                    .operations()
                    .filter(|operation| {
                        matches!(operation,
                        AbstractOperation::BoundaryCall { psi_operation, .. }
                            if *psi_operation == admitted.terminal_operation)
                    })
                    .count()
            });
        if matching_calls != 1 {
            return Err(LoweringError::NativeCallbackArgument {
                operation: admitted.terminal_operation,
                kind: NativeCallbackArgumentErrorKind::Unknown,
            });
        }
        // A zeroed commitment means the callback binding was never sealed
        // against a concrete registrar application; reject it before trusting
        // the entry plan.
        if admitted.callback_function.callback_thunk_placement_index()
            != Some(admitted.placement_index)
            || !admitted.callback_function.is_valid()
            || admitted.registrar_application_commitment == [0; 32]
            || !native_callback_application_is_exact(admitted, target)
        {
            return Err(LoweringError::NativeCallbackArgument {
                operation: admitted.terminal_operation,
                kind: NativeCallbackArgumentErrorKind::Invalid,
            });
        }
        native_callbacks_by_operation
            .get_or_insert_with(
                (admitted.registrar_machine, admitted.terminal_operation),
                Vec::new,
            )
            .push(target_operations::TargetNativeCallbackArgument {
                registrar_invokes_callback: admitted.registrar_invokes_callback,
                registrar_machine: admitted.registrar_machine,
                terminal_operation: admitted.terminal_operation,
                placement_index: admitted.placement_index,
                callback_function: admitted.callback_function,
                destination: admitted.destination.clone(),
                field_placements: admitted.field_placements.clone(),
                application: admitted.application.clone(),
                registrar_boundary_entry_plan: admitted.registrar_boundary_entry_plan.clone(),
                registrar_context: admitted.registrar_context.clone(),
                registrar_application_commitment: admitted.registrar_application_commitment,
            });
    }
    for callbacks in native_callbacks_by_operation.values_mut() {
        if callbacks.len() > 1 && !callbacks.is_sorted_by_key(|callback| callback.placement_index) {
            callbacks.sort_unstable_by_key(|callback| callback.placement_index);
        }
    }
    Ok(native_callbacks_by_operation)
}

fn sole_match<T>(mut iter: impl Iterator<Item = T>) -> Option<T> {
    let first = iter.next()?;
    if iter.next().is_some() {
        return None;
    }
    Some(first)
}

fn native_callback_application_is_exact(
    admitted: &crate::target_lowering::AdmittedNativeCallbackArgument,
    target: NativeTarget,
) -> bool {
    if admitted.registrar_application.target != target {
        return false;
    }
    let application = &admitted.application;
    let Ok(ordinal) = usize::try_from(application.native_ordinal) else {
        return false;
    };
    let expected_shape = u16::try_from(target.pointer_size)
        .ok()
        .zip(u16::try_from(target.pointer_alignment).ok())
        .map(|(size, alignment)| ValueShape::integer(u32::from(size), alignment));
    let signature = CallSignature {
        parameters: admitted
            .registrar_boundary_entry_plan
            .call
            .parameters
            .iter()
            .map(|placement| placement.shape)
            .collect(),
        result: admitted
            .registrar_boundary_entry_plan
            .call
            .result
            .as_ref()
            .map(|result| result.shape),
    };
    let Ok(validated) = validate_boundary_entry_plan_with_callback_materializations(
        admitted.registrar_boundary_entry_plan.clone(),
        &signature,
        &admitted.registrar_context,
    ) else {
        return false;
    };
    if validated.plan() != &admitted.registrar_boundary_entry_plan
        || application.shape != application.placement.shape
        || Some(application.shape) != expected_shape
        || admitted
            .registrar_boundary_entry_plan
            .call
            .parameters
            .get(ordinal)
            != Some(&application.placement)
    {
        return false;
    }
    let Some(materialization) = sole_match(
        admitted
            .registrar_boundary_entry_plan
            .call
            .callback_materializations
            .iter()
            .filter(|row| row.destination == admitted.destination),
    ) else {
        return false;
    };
    let Some(binder) = sole_match(
        admitted
            .registrar_context
            .binders
            .iter()
            .filter(|binder| binder.binder == materialization.binder),
    ) else {
        return false;
    };
    let demand_count = admitted
        .registrar_context
        .demands
        .iter()
        .filter(|demand| {
            demand.destination == materialization.destination
                && demand.requirement == binder.requirement
        })
        .count();
    if demand_count != 1 {
        return false;
    }
    match &admitted.destination {
        NativePlace::Parameter(parameter) => {
            admitted.field_placements.is_none() && *parameter == application.parameter
        }
        NativePlace::Field { parameter, .. } => {
            admitted.field_placements.is_some() && *parameter == application.parameter
        }
    }
}
