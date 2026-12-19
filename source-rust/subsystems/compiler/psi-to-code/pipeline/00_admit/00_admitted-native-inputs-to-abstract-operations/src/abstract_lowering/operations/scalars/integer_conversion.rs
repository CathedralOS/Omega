// Support module in `operations::scalars` that lowers integer widening, exact integer casts, and scalar representation views into `AbstractOperation`.

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::AbstractOperation;
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    value_types: &ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    let result = operation.result.expect_scalar();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::IntegerWiden { operand } => {
            let Some(ScalarType::Integer(source_type)) = value_types.get(operand).copied() else {
                return Err(LoweringError::VerifiedIntegerWidenMalformed(operation.id));
            };
            let Some(target_type) = result.scalar_type.as_integer() else {
                return Err(LoweringError::VerifiedIntegerWidenMalformed(operation.id));
            };
            AbstractOperation::IntegerWiden {
                psi_operation: operation.id,
                result: result.id,
                source_type,
                target_type,
                operand: *operand,
            }
        }
        OperationKind::IntegerExactCast {
            operand,
            obligation,
        } => {
            let Some(ScalarType::Integer(source_type)) = value_types.get(operand).copied() else {
                return Err(LoweringError::VerifiedIntegerExactCastMalformed(
                    operation.id,
                ));
            };
            let Some(target_type) = result.scalar_type.as_integer() else {
                return Err(LoweringError::VerifiedIntegerExactCastMalformed(
                    operation.id,
                ));
            };
            AbstractOperation::IntegerExactCast {
                psi_operation: operation.id,
                obligation: *obligation,
                result: result.id,
                source_type,
                target_type,
                operand: *operand,
            }
        }
        OperationKind::ScalarRepresentationView { operand, .. } => {
            let source_type = value_types.get(operand).copied().ok_or(
                LoweringError::VerifiedScalarRepresentationViewMalformed(operation.id),
            )?;
            terminal_semantics::ScalarRepresentationViewPair::classify(
                source_type,
                result.scalar_type,
            )
            .ok_or(LoweringError::VerifiedScalarRepresentationViewMalformed(
                operation.id,
            ))?;
            AbstractOperation::ScalarRepresentationView {
                psi_operation: operation.id,
                result: result.id,
                source_type,
                target_type: result.scalar_type,
                operand: *operand,
            }
        }
        _ => unreachable!("integer-conversion router is exhaustive"),
    })
}
