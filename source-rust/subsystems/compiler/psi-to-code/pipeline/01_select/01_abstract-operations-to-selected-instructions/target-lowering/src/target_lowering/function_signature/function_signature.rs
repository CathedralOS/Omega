// Function signature preparation lives here and in its submodules
// (`scalar_abi`, `structural_signature`, `structural_type_lookup`). Given an
// `AbstractFunction`, a `NativeTarget`, and a `StructuralTypeLookup`,
// `prepare_function_signature` computes `ValueShape`s for every scalar
// parameter, structural parameter, and return value, then either binds a
// pre-derived `ScalarFunctionAbi` or evaluates a fresh `StructuralCallPlan`
// through `calling_conventions`. Owned structural parameters keep their
// internal owned value shape, while borrowed formals become pointer-sized
// borrowed-reference descriptors.

// This module derives target calling plans and lookup caches for stage 01
// selection; it does not emit prologue/epilogue moves or validate foreign
// boundary ABI compatibility beyond shape agreement.

// Unit tests for opaque borrow transport, extended AArch64 register inputs,
// and native region geometry live in `native_region_geometry_tests.rs`.

use super::control_flow::aggregate_results::result_home_layout;
use super::structural_signature::{StructuralCallPlan, StructuralCallSignature};
use super::unit::known_integers::KnownUnitInteger;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractFunctionResult};
use calling_conventions::ValueShape;
use semantic_vocabulary::{MachineId, PlaceId, ScalarType, ValueId};
use target::NativeTarget;
use target_operations::{ScalarAbiValue, TargetStructuralParameter};

pub(crate) fn integer_parameters(
    machine: MachineId,
    parameters: &[ScalarAbiValue],
) -> Result<DenseIdMap<ValueId, KnownUnitInteger>, LoweringError> {
    parameters
        .iter()
        .enumerate()
        .filter_map(|(parameter_index, parameter)| match parameter.scalar_type {
            ScalarType::Callable(_)
            | ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::IeeeFloat(_) => None,
            ScalarType::Integer(scalar_type) => Some(
                u32::try_from(parameter_index)
                    .map(|parameter_index| {
                        (
                            parameter.value,
                            KnownUnitInteger::Parameter {
                                parameter_index,
                                scalar_type,
                            },
                        )
                    })
                    .map_err(|_| LoweringError::UnitFunctionHasScalarParameters(machine)),
            ),
        })
        .collect()
}

pub(crate) struct PreparedFunctionSignature {
    pub(crate) call_plan: StructuralCallPlan, // `parameters` holds `scalar_parameters` first, followed by structural `parameters` in order.
    pub(crate) scalar_parameters: Vec<ScalarAbiValue>,
    pub(crate) parameters: Vec<TargetStructuralParameter>,
}

impl PreparedFunctionSignature {
    pub(crate) fn parameter(&self, place: PlaceId) -> Option<&TargetStructuralParameter> {
        self.parameters
            .iter()
            .find(|parameter| parameter.place == place)
    }
}

pub(crate) fn parameters_by_place(
    parameters: &[TargetStructuralParameter],
) -> DenseIdMap<PlaceId, &TargetStructuralParameter> {
    parameters
        .iter()
        .map(|parameter| (parameter.place, parameter))
        .collect()
}

pub(crate) fn prepare_function_signature(
    function: &AbstractFunction,
    target: NativeTarget,
    structural_types: &StructuralTypeLookup<'_>,
    scalar_abi: Option<&target_operations::ScalarFunctionAbi>,
) -> Result<PreparedFunctionSignature, LoweringError> {
    let scalar_parameter_shapes = function
        .parameters
        .iter()
        .map(|parameter| {
            let closed = structural_types
                .closed_scalar(parameter.scalar_type)
                .ok_or(LoweringError::ValueTypeMismatch(parameter.value))?;
            ValueShape::for_internal_scalar(closed.as_checking()).ok_or(
                LoweringError::UnitFunctionHasScalarParameters(function.machine),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let direct_only = structural_types.permits_extended_arguments(function.machine);
    let policy = calling_conventions::CallingPolicy::for_machine(target, direct_only);
    let signature = StructuralCallSignature::derive(
        &scalar_parameter_shapes,
        function
            .structural_parameters
            .iter()
            .map(|parameter| (parameter.structural_type, parameter.access)),
        match &function.result {
            AbstractFunctionResult::Structural(result) => {
                let storage = result_home_layout(result, structural_types)?.shape();
                Some(structural_types.internal_owned_value_shape(
                    result.structural_type,
                    policy,
                    storage,
                ))
            }
            AbstractFunctionResult::Unit | AbstractFunctionResult::Scalar(_) => function
                .result
                .scalar()
                .map(|result| {
                    let closed = structural_types
                        .closed_scalar(result.scalar_type)
                        .ok_or(LoweringError::ValueTypeMismatch(result.value))?;
                    match ValueShape::for_internal_scalar(closed) {
                        Some(carrier) => Ok(carrier),
                        None => super::scalar::scalar_shape(
                            result.value,
                            result.scalar_type,
                            false,
                            structural_types,
                        ),
                    }
                })
                .transpose()?,
        },
        structural_types,
        policy,
    )?;
    let call_plan = match scalar_abi {
        Some(abi) => signature.bind_scalar_plan(&abi.call_plan).ok_or(
            LoweringError::UnitScalarCallTargetAbiMismatch(function.machine),
        )?,
        None => signature.plan(target, direct_only)?,
    };
    let expected_parameter_count = function.parameters.len() + function.structural_parameters.len();
    if call_plan.parameters.len() != expected_parameter_count {
        return Err(LoweringError::AbiParameterCountMismatch {
            expected: expected_parameter_count,
            actual: call_plan.parameters.len(),
        });
    }
    let scalar_parameters = function
        .parameters
        .iter()
        .zip(&scalar_parameter_shapes)
        .zip(&call_plan.parameters)
        .map(|((parameter, expected_shape), placement)| {
            if placement.shape != *expected_shape {
                return Err(LoweringError::UnsupportedScalarParameterPlacement(
                    parameter.value,
                ));
            }
            Ok(ScalarAbiValue {
                value: parameter.value,
                scalar_type: parameter.scalar_type,
                placement: placement.clone(),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let parameters = function
        .structural_parameters
        .iter()
        .zip(signature.structural_shapes().iter().copied())
        .zip(call_plan.parameters.iter().skip(function.parameters.len()))
        .map(
            |((parameter, shape), placement)| TargetStructuralParameter {
                place: parameter.place,
                structural_type: parameter.structural_type,
                multiplicity: parameter.multiplicity,
                access: parameter.access,
                projected_qualifications: parameter.projected_qualifications.clone().into(),
                shape,
                placement: placement.clone(),
            },
        )
        .collect();
    Ok(PreparedFunctionSignature {
        call_plan,
        scalar_parameters,
        parameters,
    })
}

pub(crate) mod scalar_abi;

pub(crate) mod structural_signature;

pub(crate) mod structural_type_lookup;

#[cfg(test)]
mod native_region_geometry_tests;
