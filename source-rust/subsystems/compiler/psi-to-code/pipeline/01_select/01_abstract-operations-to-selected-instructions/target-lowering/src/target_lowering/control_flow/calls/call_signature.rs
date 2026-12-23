// Derives a target `PreparedCallSignature` (call plan plus per-parameter
// shapes and placements) for static machine and indirect callable call sites.

use abstract_operations::{AbstractCallSignature, StructuralCallFormal};
use calling_conventions::{ValuePlacement, ValueShape};
use semantic_vocabulary::ScalarType;
use target::NativeTarget;

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_signature::{StructuralCallPlan, StructuralCallSignature};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;

pub(crate) struct PreparedScalarCallFormal {
    pub(crate) scalar_type: ScalarType, // Declared scalar type of this parameter.
    pub(crate) placement: ValuePlacement, // ABI register/stack slot assigned by the call plan.
}

pub(crate) struct PreparedStructuralCallFormal {
    pub(crate) policy: calling_conventions::CallingPolicy,
    pub(crate) shape: ValueShape, // ABI transport shape (owned value or borrow pointer/view).
    pub(crate) placement: ValuePlacement, // ABI register/stack slot assigned by the call plan.
}

pub(crate) struct PreparedCallSignature {
    pub(crate) call_plan: StructuralCallPlan, // Full target call plan (scalars precede structural formals).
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
    let scalar_count = declaration.scalar_parameter_count();
    let mut scalar_types = Vec::with_capacity(scalar_count);
    let mut scalar_shapes = Vec::with_capacity(scalar_count);
    for position in 0..scalar_count {
        let scalar_type = declaration.scalar_parameter(position).ok_or(
            LoweringError::AbiParameterCountMismatch {
                expected: scalar_count,
                actual: position,
            },
        )?;
        let shape = ValueShape::for_internal_scalar(scalar_type)
            .ok_or_else(|| LoweringError::unsupported_control_flow(machine))?;
        scalar_types.push(scalar_type);
        scalar_shapes.push(shape);
    }
    let structural_count = declaration.structural_parameter_count();
    let mut formals = Vec::with_capacity(structural_count);
    for position in 0..structural_count {
        let parameter: StructuralCallFormal<'_> = declaration
            .structural_parameter(position)
            .ok_or(LoweringError::AbiParameterCountMismatch {
                expected: structural_count,
                actual: position,
            })?;
        formals.push((parameter.structural_type, parameter.access));
    }
    let direct_only = match declaration {
        AbstractCallSignature::Machine(callee) => types.permits_extended_arguments(callee.machine),
        AbstractCallSignature::Callable(_) => false,
    };
    let policy = calling_conventions::CallingPolicy::for_machine(target, direct_only);
    let result = if let Some(result) = declaration.structural_result() {
        let storage =
            super::aggregate_results::lookup_home_layout(result.structural_type, types)?.shape();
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
            signature.bind_scalar_plan(&abi.call_plan).ok_or(
                LoweringError::UnitScalarCallTargetAbiMismatch(callee.machine),
            )?
        }
        (AbstractCallSignature::Machine(_), None) | (AbstractCallSignature::Callable(_), _) => {
            signature.plan(target, direct_only)?
        }
    };
    let structural_shapes = signature.structural_shapes();
    let total_parameters = scalar_shapes.len() + structural_shapes.len();
    if call_plan.parameters.len() != total_parameters {
        return Err(LoweringError::AbiParameterCountMismatch {
            expected: total_parameters,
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
    let parameters = structural_shapes
        .iter()
        .copied()
        .zip(&call_plan.parameters[scalar_count..])
        .map(|(shape, placement)| PreparedStructuralCallFormal {
            policy,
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
        let policy = signature.call_plan.policy;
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
                    policy,
                    shape: parameter.shape,
                    placement: parameter.placement,
                })
                .collect(),
        }
    }
}
