// Support module in `operations::scalars` that lowers `ReadScalarApplication` into a constant `AbstractOperation` from the admitted build-time scalar values, failing closed on unmaterializable or wide results.

use abstract_operations::AbstractOperation;
use psi_scalar_applications::ScalarApplicationValues;
use semantic_vocabulary::ScalarApplicationId;
use terminal_psi::Operation;
use terminal_semantics::entry_values::TerminalScalarValue;

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    application: ScalarApplicationId,
    values: Option<&ScalarApplicationValues>,
) -> Result<AbstractOperation, LoweringError> {
    let value = values
        .and_then(|values| values.value(application))
        .ok_or(LoweringError::UnclosedScalarApplication(application))?;
    let result = operation
        .result
        .scalar()
        .filter(|result| result.scalar_type == value.scalar_type())
        .ok_or(LoweringError::ScalarApplicationCarrierMismatch(
            operation.id,
        ))?;
    Ok(match value {
        TerminalScalarValue::Callable { .. } => {
            // Source scalar applications currently publish primitive results.
            // Callable results also need retained code and call dependencies.
            return Err(LoweringError::UnadmittedCallableScalarApplication {
                operation: operation.id,
                application,
            });
        }
        TerminalScalarValue::HostAddress { .. } => {
            return Err(LoweringError::UnmaterializableScalarApplication {
                reason: "a host address names storage in the evaluating process",
                operation: operation.id,
                application,
            });
        }
        TerminalScalarValue::UndeterminedNaN(_) => {
            return Err(LoweringError::UnmaterializableScalarApplication {
                operation: operation.id,
                application,
                reason: "compile-time arithmetic did not determine NaN representation bits",
            });
        }
        TerminalScalarValue::UnsizedBoolean(value) | TerminalScalarValue::BooleanBits(value, _) => {
            AbstractOperation::BooleanConstant {
                result_type: operation.result.expect_scalar().scalar_type,
                psi_operation: operation.id,
                result: result.id,
                value,
            }
        }
        // @Incomplete: wide compile-time integer constants do not yet have native constant lowering.
        TerminalScalarValue::WideInteger { .. } => {
            return Err(LoweringError::UnmaterializableScalarApplication {
                operation: operation.id,
                application,
                reason: "wide compile-time integer constant native lowering is not yet enabled",
            });
        }
        TerminalScalarValue::Integer { value, .. } => AbstractOperation::IntegerConstant {
            observed: None,
            psi_operation: operation.id,
            result: result.id,
            scalar_type: result.scalar_type,
            value,
        },
        TerminalScalarValue::IeeeFloat(value) => AbstractOperation::IeeeFloatConstant {
            psi_operation: operation.id,
            result: result.id,
            value,
        },
    })
}
