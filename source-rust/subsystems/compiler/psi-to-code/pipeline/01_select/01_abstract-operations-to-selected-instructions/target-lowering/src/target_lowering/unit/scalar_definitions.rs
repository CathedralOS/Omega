// Lower integer widens and integer/boolean/IEEE-float constants inside unit functions while recording their dominating definitions.

use super::known_integers::{KnownUnitInteger, insert_known_unit_integer};
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::PendingInstructions;
use crate::target_lowering::dense_id_map::{DenseIdMap, ScopedDenseIdMap};
use abstract_operations::{AbstractOperation, AbstractParameter};
use semantic_vocabulary::{IntegerType, IntegerValue, MachineId, OperationId, ScalarType, ValueId};
use target_operations::{
    ScalarAbiValue, TargetIntegerExpression, TargetIntegerOperand, TargetScalarExpression,
    TargetUnitOperation, TargetUnitScalarHomeRequirement,
};

pub(crate) fn lower_integer_widen(
    operation: &AbstractOperation,
    machine: MachineId,
    parameters: &[ScalarAbiValue],
    nonreturning_boundary: bool,
    values: &mut ScopedDenseIdMap<ValueId, KnownUnitInteger>,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<(), LoweringError> {
    let AbstractOperation::IntegerWiden {
        psi_operation,
        result,
        source_type,
        target_type,
        operand,
    } = operation
    else {
        return Err(LoweringError::UnsupportedOperationInUnitFunction(machine));
    };
    let invalid = || LoweringError::IntegerOperandTypeMismatch {
        operation: crate::target_lowering::IntegerOperandMismatchKind::Widen,
        value: *result,
    };
    if nonreturning_boundary
        || !source_type.can_widen_to(*target_type)
        || types.closed_integer(*source_type).is_none()
        || types.closed_integer(*target_type).is_none()
    {
        return Err(invalid());
    }
    let source_shape =
        calling_conventions::ValueShape::for_internal_scalar(ScalarType::Integer(*source_type))
            .ok_or_else(invalid)?;
    let result_shape =
        calling_conventions::ValueShape::for_internal_scalar(ScalarType::Integer(*target_type))
            .ok_or_else(invalid)?;
    let known = values
        .get(operand)
        .copied()
        .ok_or(LoweringError::UnknownValue(*operand))?;
    let operand_expression = match known {
        KnownUnitInteger::BlockParameter {
            block,
            value,
            scalar_type,
        } => {
            if value != *operand || scalar_type != *source_type {
                return Err(invalid());
            }
            TargetIntegerOperand::BlockParameter(target_operations::TargetScalarBlockValue {
                block,
                value,
                scalar_type: ScalarType::Integer(scalar_type),
            })
        }
        KnownUnitInteger::Parameter {
            parameter_index,
            scalar_type,
        } => {
            let parameter_index = usize::try_from(parameter_index).map_err(|_| invalid())?;
            let parameter = parameters.get(parameter_index).ok_or_else(invalid)?;
            if scalar_type != *source_type
                || parameter.value != *operand
                || parameter.scalar_type != ScalarType::Integer(*source_type)
            {
                return Err(invalid());
            }
            TargetIntegerOperand::Parameter {
                source_value: *operand,
                parameter_index,
                location: super::super::scalar::scalar_parameter_location(
                    &AbstractParameter {
                        value: *operand,
                        scalar_type: parameter.scalar_type,
                    },
                    &parameter.placement,
                    types,
                )?,
            }
        }
        KnownUnitInteger::Immediate {
            scalar_type, value, ..
        } => {
            if scalar_type != *source_type {
                return Err(invalid());
            }
            TargetIntegerOperand::Immediate {
                source_value: *operand,
                value,
            }
        }
        KnownUnitInteger::Home(home) => {
            if home.source_value != *operand
                || home.scalar_type != ScalarType::Integer(*source_type)
                || home.shape != source_shape
            {
                return Err(invalid());
            }
            TargetIntegerOperand::ScalarHome(home)
        }
    };
    let result_home = TargetUnitScalarHomeRequirement {
        defining_operation: *psi_operation,
        source_value: *result,
        scalar_type: ScalarType::Integer(*target_type),
        shape: result_shape,
    };
    insert_known_unit_integer(values, *result, KnownUnitInteger::Home(result_home))?;
    operations.push(TargetUnitOperation::ScalarDefinition {
        result_home,
        expression: TargetScalarExpression::Integer {
            scalar_type: *target_type,
            expression: TargetIntegerExpression::IntegerWiden {
                psi_operation: *psi_operation,
                source_type: *source_type,
                operand: operand_expression,
            },
        },
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn lower_integer_constant(
    machine: MachineId,
    psi_operation: OperationId,
    result: ValueId,
    scalar_type: IntegerType,
    value: IntegerValue,
    nonreturning_boundary: bool,
    integer_constants: &mut DenseIdMap<ValueId, (OperationId, IntegerType, IntegerValue)>,
    scalar_values: &mut ScopedDenseIdMap<ValueId, KnownUnitInteger>,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<(), LoweringError> {
    if nonreturning_boundary {
        return Err(LoweringError::UnsupportedOperationInUnitFunction(machine));
    }
    if !scalar_type.admits(value) {
        return Err(LoweringError::IntegerConstantOutsideType(result));
    }
    if scalar_values.get(&result).is_some() || integer_constants.get(&result).is_some() {
        return Err(LoweringError::DuplicateValue(result));
    }
    scalar_values.insert(
        result,
        KnownUnitInteger::Immediate {
            defining_operation: psi_operation,
            scalar_type,
            value,
        },
    );
    integer_constants.insert(result, (psi_operation, scalar_type, value));
    operations.push(TargetUnitOperation::IntegerConstant {
        psi_operation,
        result,
        scalar_type,
        value,
    });
    provenance.operations.push(psi_operation);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_wide_integer_constant(
    machine: MachineId,
    psi_operation: OperationId,
    result: ValueId,
    scalar_type: IntegerType,
    limbs: std::sync::Arc<[u64]>,
    nonreturning_boundary: bool,
    scalar_values: &mut ScopedDenseIdMap<ValueId, KnownUnitInteger>,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<(), LoweringError> {
    if nonreturning_boundary {
        return Err(LoweringError::UnsupportedOperationInUnitFunction(machine));
    }
    if !abstract_operations::wide_integer_limbs_valid(scalar_type, &limbs)
        || types.closed_integer(scalar_type).is_none()
    {
        return Err(LoweringError::IntegerConstantOutsideType(result));
    }
    let shape =
        calling_conventions::ValueShape::for_internal_scalar(ScalarType::Integer(scalar_type))
            .ok_or(LoweringError::IntegerConstantOutsideType(result))?;
    let home = TargetUnitScalarHomeRequirement {
        defining_operation: psi_operation,
        source_value: result,
        scalar_type: ScalarType::Integer(scalar_type),
        shape,
    };
    insert_known_unit_integer(scalar_values, result, KnownUnitInteger::Home(home))?;
    operations.push(TargetUnitOperation::WideIntegerConstant {
        psi_operation,
        result,
        scalar_type,
        limbs,
    });
    provenance.operations.push(psi_operation);
    Ok(())
}

pub(crate) fn lower_boolean_constant(
    machine: MachineId,
    psi_operation: OperationId,
    result: ValueId,
    result_type: ScalarType,
    value: bool,
    nonreturning_boundary: bool,
    boolean_constants: &mut ScopedDenseIdMap<
        ValueId,
        (OperationId, bool, semantic_vocabulary::ScalarType),
    >,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<(), LoweringError> {
    if nonreturning_boundary
        || !result_type.is_boolean()
        || boolean_constants
            .insert(result, (psi_operation, value, result_type))
            .is_some()
    {
        return Err(LoweringError::UnsupportedOperationInUnitFunction(machine));
    }
    operations.push(TargetUnitOperation::BooleanConstant {
        result_type,
        psi_operation,
        result,
        value,
    });
    provenance.operations.push(psi_operation);
    Ok(())
}

pub(crate) fn lower_ieee_float_constant(
    psi_operation: OperationId,
    result: ValueId,
    value: semantic_vocabulary::IeeeFloatValue,
    nonreturning_boundary: bool,
    ieee_float_constants: &mut ScopedDenseIdMap<
        ValueId,
        (OperationId, semantic_vocabulary::IeeeFloatValue),
    >,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<(), LoweringError> {
    if nonreturning_boundary
        || ieee_float_constants
            .insert(result, (psi_operation, value))
            .is_some()
    {
        return Err(LoweringError::DuplicateValue(result));
    }
    operations.push(TargetUnitOperation::IeeeFloatConstant {
        psi_operation,
        result,
        value,
    });
    provenance.operations.push(psi_operation);
    Ok(())
}
