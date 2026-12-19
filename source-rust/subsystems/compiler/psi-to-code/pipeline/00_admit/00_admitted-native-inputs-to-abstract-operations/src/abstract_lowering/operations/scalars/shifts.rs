// Support module in `operations::scalars` that lowers wrapping and exact left/right integer shifts into `AbstractOperation::IntegerShift`.

use crate::abstract_lowering::operations::ValueTypeTable;

use abstract_operations::{AbstractOperation, IntegerShiftDirection, IntegerShiftPolicy};
use semantic_vocabulary::ScalarType;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(
    operation: &Operation,
    value_types: &ValueTypeTable,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    let (policy, direction, value, count) = match &operation.kind {
        OperationKind::WrappingIntegerShiftLeft { value, count } => (
            IntegerShiftPolicy::Wrapping,
            IntegerShiftDirection::Left,
            *value,
            *count,
        ),
        OperationKind::WrappingIntegerShiftRight { value, count } => (
            IntegerShiftPolicy::Wrapping,
            IntegerShiftDirection::Right,
            *value,
            *count,
        ),
        OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        } => (
            IntegerShiftPolicy::Exact {
                obligation: *obligation,
            },
            IntegerShiftDirection::Left,
            *value,
            *count,
        ),
        OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        } => (
            IntegerShiftPolicy::Exact {
                obligation: *obligation,
            },
            IntegerShiftDirection::Right,
            *value,
            *count,
        ),
        _ => unreachable!("shift router is exhaustive"),
    };
    let malformed = match policy {
        IntegerShiftPolicy::Wrapping => LoweringError::VerifiedWrappingShiftMalformed(operation.id),
        IntegerShiftPolicy::Exact { .. } => {
            LoweringError::VerifiedExactShiftMalformed(operation.id)
        }
    };
    let result = operation.result.expect_scalar();
    let Some(value_type) = result.scalar_type.as_integer() else {
        return Err(malformed);
    };
    let Some(ScalarType::Integer(count_type)) = value_types.get(&count).copied() else {
        return Err(malformed);
    };
    Ok(AbstractOperation::IntegerShift {
        psi_operation: operation.id,
        result: result.id,
        value_type,
        count_type,
        policy,
        direction,
        value,
        count,
    })
}
