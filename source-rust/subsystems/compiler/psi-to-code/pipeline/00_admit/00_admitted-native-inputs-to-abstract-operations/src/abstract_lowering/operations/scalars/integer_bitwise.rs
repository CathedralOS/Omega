// Support module in `operations::scalars` that lowers integer bitwise unary, bit-counting/manipulation, and binary operations into `AbstractOperation`.

use abstract_operations::AbstractOperation;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(operation: &Operation) -> Result<AbstractOperation, LoweringError> {
    let result = operation.result.expect_scalar();
    let Some(scalar_type) = result.scalar_type.as_integer() else {
        return Err(LoweringError::VerifiedIntegerBitwiseMalformed(operation.id));
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::IntegerBitwiseNot { operand } => AbstractOperation::IntegerBitwiseNot {
            psi_operation: operation.id,
            result: result.id,
            scalar_type,
            operand: *operand,
        },
        OperationKind::IntegerBitOp {
            operation: bit_op,
            operand,
        } => AbstractOperation::IntegerBitOp {
            psi_operation: operation.id,
            result: result.id,
            scalar_type,
            operation: *bit_op,
            operand: *operand,
        },
        OperationKind::IntegerBitwiseAnd { left, right } => AbstractOperation::IntegerBitwiseAnd {
            psi_operation: operation.id,
            result: result.id,
            scalar_type,
            left: *left,
            right: *right,
        },
        OperationKind::IntegerBitwiseOr { left, right } => AbstractOperation::IntegerBitwiseOr {
            psi_operation: operation.id,
            result: result.id,
            scalar_type,
            left: *left,
            right: *right,
        },
        OperationKind::IntegerBitwiseXor { left, right } => AbstractOperation::IntegerBitwiseXor {
            psi_operation: operation.id,
            result: result.id,
            scalar_type,
            left: *left,
            right: *right,
        },
        _ => unreachable!("integer-bitwise router is exhaustive"),
    })
}
