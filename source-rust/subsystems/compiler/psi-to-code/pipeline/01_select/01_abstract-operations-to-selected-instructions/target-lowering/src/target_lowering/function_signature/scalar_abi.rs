// Derives fixed scalar and mixed structural-scalar function ABIs from abstract
// function signatures and target calling policies.

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractFunctionResult};
use calling_conventions::ValueShape;
use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
use semantic_vocabulary::{IntegerType, ScalarType};
use target::NativeTarget;
use target_operations::{MixedStructuralScalarFunctionAbi, ScalarAbiValue, ScalarFunctionAbi};

pub(crate) fn derive_mixed_structural_scalar_function_abi(
    function: &AbstractFunction,
    target: NativeTarget,
    structural_types: &StructuralTypeLookup<'_>,
) -> Result<Option<MixedStructuralScalarFunctionAbi>, LoweringError> {
    if function.structural_parameters.is_empty() {
        return Ok(None);
    }
    let Some(result) = function.result.scalar() else {
        return Ok(None);
    };
    if ValueShape::for_internal_scalar(result.scalar_type).is_none() {
        return Ok(None);
    }
    let Ok(prepared) = crate::target_lowering::function_signature::prepare_function_signature(
        function,
        target,
        structural_types,
        None,
    ) else {
        return Ok(None);
    };
    let result_placement = prepared.call_plan.result.clone().ok_or(
        LoweringError::FixedIntegerScalarAbiPlanMissingResult(function.machine),
    )?;
    Ok(Some(MixedStructuralScalarFunctionAbi {
        call_plan: prepared.call_plan.into_call_plan(),
        scalar_parameters: prepared.scalar_parameters,
        structural_parameters: prepared.parameters,
        result: ScalarAbiValue {
            value: result.value,
            scalar_type: result.scalar_type,
            placement: result_placement,
        },
    }))
}

pub(crate) fn derive_fixed_scalar_function_abi(
    function: &AbstractFunction,
    target: NativeTarget,
    selected: Option<&calling_conventions::CallPlan>,
    direct_only: bool,
) -> Result<Option<ScalarFunctionAbi>, LoweringError> {
    if !function.structural_parameters.is_empty() || !function.entry_claims.is_empty() {
        return Ok(None);
    }
    let result_shape = match function.result {
        AbstractFunctionResult::Unit => None,
        AbstractFunctionResult::Scalar(result) => {
            let Some(shape) = ValueShape::for_internal_scalar(result.scalar_type) else {
                return Ok(None);
            };
            Some(shape)
        }
        AbstractFunctionResult::Structural(_) => return Ok(None),
    };

    let parameter_types_and_shapes = function
        .parameters
        .iter()
        .map(|parameter| {
            let scalar_type = parameter.scalar_type;
            Some((scalar_type, ValueShape::for_internal_scalar(scalar_type)?))
        })
        .collect::<Option<Vec<_>>>();
    let Some(parameter_types_and_shapes) = parameter_types_and_shapes else {
        return Ok(None);
    };
    let call_plan = match selected {
        // The register return was admitted against this exact plan before inlining.
        Some(plan) => plan.clone(),
        None => {
            let evaluate = if direct_only {
                calling_conventions::evaluate_direct_only_call_plan
            } else {
                evaluate_call_plan
            };
            evaluate(
                CallingPolicy::for_machine(target, direct_only),
                &CallSignature {
                    parameters: parameter_types_and_shapes
                        .iter()
                        .map(|(_, shape)| *shape)
                        .collect(),
                    result: result_shape,
                },
            )
            .map_err(LoweringError::AbiPlan)?
        }
    };
    let result = match (function.result.scalar(), call_plan.result.as_ref()) {
        (None, None) => None,
        (Some(result), Some(placement)) if Some(placement.shape) == result_shape => {
            Some(ScalarAbiValue {
                value: result.value,
                scalar_type: result.scalar_type,
                placement: placement.clone(),
            })
        }
        _ => {
            return Err(LoweringError::FixedIntegerScalarAbiPlanMissingResult(
                function.machine,
            ));
        }
    };
    if call_plan.parameters.len() != function.parameters.len() {
        return Err(LoweringError::AbiParameterCountMismatch {
            expected: function.parameters.len(),
            actual: call_plan.parameters.len(),
        });
    }
    let parameters = function
        .parameters
        .iter()
        .zip(parameter_types_and_shapes)
        .zip(&call_plan.parameters)
        .map(|((parameter, (scalar_type, expected_shape)), placement)| {
            if placement.shape != expected_shape {
                return Err(LoweringError::UnsupportedScalarParameterPlacement(
                    parameter.value,
                ));
            }
            Ok(ScalarAbiValue {
                value: parameter.value,
                scalar_type,
                placement: placement.clone(),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(ScalarFunctionAbi {
        call_plan,
        parameters,
        result,
    }))
}

pub(crate) fn fixed_native_scalar_shape(scalar_type: ScalarType) -> Option<ValueShape> {
    ValueShape::for_scalar(scalar_type)
}
pub(crate) fn fixed_native_integer_shape(scalar_type: IntegerType) -> Option<ValueShape> {
    ValueShape::for_integer(scalar_type)
}
