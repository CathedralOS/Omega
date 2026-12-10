use abstract_operations::{AbstractCallSignature, StructuralCallFormal};
use calling_conventions::{ValuePlacement, ValueShape};
use semantic_vocabulary::ScalarType;
use target::NativeTarget;

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_signature::{StructuralCallPlan, StructuralCallSignature};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;

pub(crate) struct PreparedScalarCallFormal {
    pub(crate) scalar_type: ScalarType,
    pub(crate) placement: ValuePlacement,
}

pub(crate) struct PreparedStructuralCallFormal {
    pub(crate) shape: ValueShape,
    pub(crate) placement: ValuePlacement,
}

pub(crate) struct PreparedCallSignature {
    pub(crate) call_plan: StructuralCallPlan,
    pub(crate) scalar_parameters: Vec<PreparedScalarCallFormal>,
    pub(crate) parameters: Vec<PreparedStructuralCallFormal>,
}

pub(crate) fn prepare(
    machine: semantic_vocabulary::MachineId,
    declaration: AbstractCallSignature<'_>,
    abi: Option<&target_operations::ScalarFunctionAbi>,
    target: NativeTarget,
    types: &StructuralTypeLookup<'_>,
) -> Result<PreparedCallSignature, LoweringError> {
    let scalar_types = (0..declaration.scalar_parameter_count())
        .map(|position| {
            declaration
                .scalar_parameter(position)
                .ok_or(LoweringError::AbiParameterCountMismatch {
                    expected: declaration.scalar_parameter_count(),
                    actual: position,
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let scalar_shapes = scalar_types
        .iter()
        .map(|scalar_type| {
            ValueShape::for_internal_scalar(*scalar_type)
                .ok_or_else(|| LoweringError::unsupported_control_flow(machine))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let formals = (0..declaration.structural_parameter_count())
        .map(|position| {
            declaration
                .structural_parameter(position)
                .map(|parameter: StructuralCallFormal<'_>| {
                    (parameter.structural_type, parameter.access)
                })
                .ok_or(LoweringError::AbiParameterCountMismatch {
                    expected: declaration.structural_parameter_count(),
                    actual: position,
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let policy = calling_conventions::CallingPolicy::native_for_target(target);
    let result = if let Some(result) = declaration.structural_result() {
        let storage =
            super::aggregate_results::value_home_layout(result.structural_type, types)?.shape();
        Some(types.internal_owned_value_shape(result.structural_type, policy, storage))
    } else {
        declaration
            .scalar_result()
            .map(|scalar_type| {
                ValueShape::for_internal_scalar(scalar_type)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(machine))
            })
            .transpose()?
    };
    let signature =
        StructuralCallSignature::derive(&scalar_shapes, formals, result, types, policy)?;
    let call_plan = match (declaration, abi) {
        (AbstractCallSignature::Machine(callee), Some(abi)) => {
            signature.bind_scalar_plan(&abi.call_plan, target).ok_or(
                LoweringError::UnitScalarCallTargetAbiMismatch(callee.machine),
            )?
        }
        (AbstractCallSignature::Machine(callee), None) => {
            signature.plan(target, types.permits_extended_arguments(callee.machine))?
        }
        (AbstractCallSignature::Callable(_), _) => signature.plan(target, false)?,
    };
    let shapes = [scalar_shapes.as_slice(), signature.structural_shapes()].concat();
    if call_plan.parameters.len() != shapes.len() {
        return Err(LoweringError::AbiParameterCountMismatch {
            expected: shapes.len(),
            actual: call_plan.parameters.len(),
        });
    }
    let scalar_parameters = scalar_types
        .into_iter()
        .zip(&call_plan.parameters)
        .map(|(scalar_type, placement)| PreparedScalarCallFormal {
            scalar_type,
            placement: placement.clone(),
        })
        .collect();
    let parameters = shapes
        .into_iter()
        .zip(&call_plan.parameters)
        .skip(declaration.scalar_parameter_count())
        .map(|(shape, placement)| PreparedStructuralCallFormal {
            shape,
            placement: placement.clone(),
        })
        .collect();
    Ok(PreparedCallSignature {
        call_plan,
        scalar_parameters,
        parameters,
    })
}

impl From<crate::target_lowering::function_signature::PreparedFunctionSignature>
    for PreparedCallSignature
{
    fn from(
        signature: crate::target_lowering::function_signature::PreparedFunctionSignature,
    ) -> Self {
        Self {
            call_plan: signature.call_plan,
            scalar_parameters: signature
                .scalar_parameters
                .into_iter()
                .map(|parameter| PreparedScalarCallFormal {
                    scalar_type: parameter.scalar_type,
                    placement: parameter.placement,
                })
                .collect(),
            parameters: signature
                .parameters
                .into_iter()
                .map(|parameter| PreparedStructuralCallFormal {
                    shape: parameter.shape,
                    placement: parameter.placement,
                })
                .collect(),
        }
    }
}
