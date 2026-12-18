// Support module in `operations::scalars` that lowers trapping integer arithmetic, shifts, and conversions into `AbstractOperation::TrappingInteger` after checking operand integer types.

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::AbstractOperation;
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, OperationKind, TrappingIntegerOperation};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    value_types: &ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    let OperationKind::TrappingInteger {
        operation: primitive,
    } = operation.kind
    else {
        unreachable!("the Trapping router dispatches only TrappingInteger");
    };
    let malformed = || LoweringError::VerifiedTrappingIntegerMalformed(operation.id);
    let Some(scalar_type) = operation.result.expect_scalar().scalar_type.as_integer() else {
        return Err(malformed());
    };
    let operand_type = |value| match value_types.get(&value) {
        Some(ScalarType::Integer(integer)) => Ok(*integer),
        _ => Err(malformed()),
    };
    let operand_type = match primitive {
        terminal_psi::trapping_arith_set_pattern!(left, right, ..) => {
            if operand_type(left)? != scalar_type || operand_type(right)? != scalar_type {
                return Err(malformed());
            }
            scalar_type
        }
        TrappingIntegerOperation::ShiftLeft { value, count }
        | TrappingIntegerOperation::ShiftRight { value, count } => {
            if operand_type(value)? != scalar_type {
                return Err(malformed());
            }
            operand_type(count)?
        }
        TrappingIntegerOperation::Convert { operand } => operand_type(operand)?,
    };
    Ok(AbstractOperation::TrappingInteger {
        psi_operation: operation.id,
        result: operation.result.expect_scalar().id,
        scalar_type,
        operand_type,
        operation: primitive,
    })
}
