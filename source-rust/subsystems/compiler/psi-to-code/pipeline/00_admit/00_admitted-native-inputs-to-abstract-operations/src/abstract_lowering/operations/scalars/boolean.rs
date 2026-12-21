// Support module in `operations::scalars` that lowers Boolean constants, Boolean structural field reads, logical negation, and Boolean equality into `AbstractOperation`.

use abstract_operations::{AbstractOperation, AbstractResult};
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(operation: &Operation) -> Result<AbstractOperation, LoweringError> {
    let result = operation.result.expect_scalar().id;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::BooleanConstant { value } => AbstractOperation::BooleanConstant {
            result_type: operation.result.expect_scalar().scalar_type,
            psi_operation: operation.id,
            result,
            value: *value,
        },
        OperationKind::BooleanStructuralField {
            source,
            path,
            field,
        } => AbstractOperation::StructuralScalarFieldRead {
            psi_operation: operation.id,
            result: AbstractResult {
                value: result,
                scalar_type: operation.result.expect_scalar().scalar_type,
            },
            source: *source,
            path: path.clone(),
            field: *field,
        },
        OperationKind::BooleanNot { operand } => AbstractOperation::BooleanNot {
            result_type: operation.result.expect_scalar().scalar_type,
            psi_operation: operation.id,
            result,
            operand: *operand,
        },
        OperationKind::BooleanEqual { left, right } => AbstractOperation::BooleanEqual {
            result_type: operation.result.expect_scalar().scalar_type,
            psi_operation: operation.id,
            result,
            left: *left,
            right: *right,
        },
        _ => unreachable!("boolean router is exhaustive"),
    })
}
