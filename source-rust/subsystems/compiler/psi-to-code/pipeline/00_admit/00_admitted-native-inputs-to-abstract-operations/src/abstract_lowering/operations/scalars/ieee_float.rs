// Support module in `operations::scalars` that lowers IEEE 754 floating-point constants, comparisons, result policies, and fused multiply-add operations into `AbstractOperation`.

use abstract_operations::AbstractOperation;
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    value_types: &crate::abstract_lowering::operations::ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = || LoweringError::VerifiedIeeeFloatMalformed(operation.id);
    let result = operation.result.scalar().ok_or_else(invalid)?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::FloatResultPolicy { policy } => {
            let Some(format) = result.scalar_type.as_ieee_float() else {
                return Err(invalid());
            };
            if !policy.accepts_operand_types(format, |value| value_types.get(&value).copied()) {
                return Err(invalid());
            }
            AbstractOperation::FloatResultPolicy {
                psi_operation: operation.id,
                result: result.id,
                format,
                policy: *policy,
            }
        }
        OperationKind::IeeeFloatCompare {
            comparison,
            left,
            right,
        } => {
            let Some(ScalarType::IeeeFloat(format)) = value_types.get(left).copied() else {
                return Err(invalid());
            };
            if !matches!(result.scalar_type, ScalarType::BooleanBits(_))
                || value_types.get(right) != Some(&ScalarType::IeeeFloat(format))
            {
                return Err(invalid());
            }
            AbstractOperation::IeeeFloatCompare {
                result_type: operation.result.expect_scalar().scalar_type,
                psi_operation: operation.id,
                result: result.id,
                comparison: *comparison,
                format,
                left: *left,
                right: *right,
            }
        }
        OperationKind::IeeeFloatConstant { value } => {
            if result.scalar_type != ScalarType::IeeeFloat(value.format()) {
                return Err(invalid());
            }
            AbstractOperation::IeeeFloatConstant {
                psi_operation: operation.id,
                result: result.id,
                value: *value,
            }
        }
        OperationKind::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
        } => {
            let Some(format) = result.scalar_type.as_ieee_float() else {
                return Err(invalid());
            };
            AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                psi_operation: operation.id,
                result: result.id,
                format,
                left: *left,
                right: *right,
                addend: *addend,
            }
        }
        _ => return Err(invalid()),
    })
}
