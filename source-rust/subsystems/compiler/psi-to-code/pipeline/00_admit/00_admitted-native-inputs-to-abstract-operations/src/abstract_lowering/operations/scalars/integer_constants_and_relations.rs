// Support module in `operations::scalars` that lowers integer constants and integer equality/ordering relations into `AbstractOperation`.

use abstract_operations::AbstractOperation;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(operation: &Operation) -> Result<AbstractOperation, LoweringError> {
    let result = operation.result.expect_scalar();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::IntegerConstant { value } => AbstractOperation::IntegerConstant {
            observed: None,
            psi_operation: operation.id,
            result: result.id,
            scalar_type: result.scalar_type,
            value: *value,
        },
        OperationKind::IntegerEqual { left, right } => AbstractOperation::IntegerEqual {
            result_type: operation.result.expect_scalar().scalar_type,
            psi_operation: operation.id,
            result: result.id,
            left: *left,
            right: *right,
        },
        OperationKind::IntegerLessThan { left, right } => AbstractOperation::IntegerLessThan {
            result_type: operation.result.expect_scalar().scalar_type,
            psi_operation: operation.id,
            result: result.id,
            left: *left,
            right: *right,
        },
        OperationKind::IntegerLessOrEqual { left, right } => {
            AbstractOperation::IntegerLessOrEqual {
                result_type: operation.result.expect_scalar().scalar_type,
                psi_operation: operation.id,
                result: result.id,
                left: *left,
                right: *right,
            }
        }
        _ => unreachable!("integer constant-and-relation router is exhaustive"),
    })
}
