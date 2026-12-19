// Support module in `operations::scalars` that lowers wrapping, exact, and saturating integer arithmetic operations into `AbstractOperation::IntegerArithmetic`.

use abstract_operations::{
    AbstractOperation, IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy,
};
use semantic_vocabulary::OperationId;
use terminal_psi::{Operation, OperationKind};

use crate::abstract_lowering::operations::LoweringError;

pub(crate) fn lower(operation: &Operation) -> Result<AbstractOperation, LoweringError> {
    use IntegerArithmeticOperator as Operator;
    use IntegerOverflowPolicy as Policy;
    macro_rules! r {
        ($a:expr => $b:expr => $c:expr => $d:expr => $e:expr) => {
            ($a, $b, $c, $d, $e)
        };
    }
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog"
    )]
    let (policy, operator, obligation, left, right) = match &operation.kind {
        OperationKind::WrappingIntegerAdd { left, right } => {
            (Policy::Wrapping, Operator::Add, None, *left, *right)
        }
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        } => (
            Policy::Exact,
            Operator::Add,
            Some(*obligation),
            *left,
            *right,
        ),
        OperationKind::SaturatingIntegerAdd { left, right } => {
            (Policy::Saturating, Operator::Add, None, *left, *right)
        }
        OperationKind::WrappingIntegerSubtract { left, right } => {
            (Policy::Wrapping, Operator::Subtract, None, *left, *right)
        }
        OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        } => r!(Policy::Exact => Operator::Subtract => Some(*obligation) => *left => *right),
        OperationKind::SaturatingIntegerSubtract { left, right } => {
            (Policy::Saturating, Operator::Subtract, None, *left, *right)
        }
        OperationKind::WrappingIntegerMultiply { left, right } => {
            (Policy::Wrapping, Operator::Multiply, None, *left, *right)
        }
        OperationKind::ExactIntegerMultiply {
            left,
            right,
            obligation,
        } => r!(Policy::Exact => Operator::Multiply => Some(*obligation) => *left => *right),
        OperationKind::SaturatingIntegerMultiply { left, right } => {
            (Policy::Saturating, Operator::Multiply, None, *left, *right)
        }
        OperationKind::WrappingIntegerDivide {
            left,
            right,
            obligation,
        } => r!(Policy::Wrapping => Operator::Divide => Some(*obligation) => *left => *right),
        OperationKind::ExactIntegerDivide {
            left,
            right,
            obligation,
        } => r!(Policy::Exact => Operator::Divide => Some(*obligation) => *left => *right),
        OperationKind::SaturatingIntegerDivide {
            left,
            right,
            obligation,
        } => r!(Policy::Saturating => Operator::Divide => Some(*obligation) => *left => *right),
        OperationKind::WrappingIntegerRemainder {
            left,
            right,
            obligation,
        } => r!(Policy::Wrapping => Operator::Remainder => Some(*obligation) => *left => *right),
        OperationKind::ExactIntegerRemainder {
            left,
            right,
            obligation,
        } => r!(Policy::Exact => Operator::Remainder => Some(*obligation) => *left => *right),
        OperationKind::SaturatingIntegerRemainder {
            left,
            right,
            obligation,
        } => r!(Policy::Saturating => Operator::Remainder => Some(*obligation) => *left => *right),
        _ => unreachable!("arithmetic router is exhaustive"),
    };
    let result = operation.result.expect_scalar();
    let Some(scalar_type) = result.scalar_type.as_integer() else {
        return Err(malformed(policy, operator, operation.id));
    };
    let arithmetic = IntegerArithmetic::new(policy, operator, obligation)
        .ok_or_else(|| malformed(policy, operator, operation.id))?;
    Ok(AbstractOperation::IntegerArithmetic {
        psi_operation: operation.id,
        result: result.id,
        scalar_type,
        arithmetic,
        left,
        right,
    })
}

fn malformed(
    policy: IntegerOverflowPolicy,
    operator: IntegerArithmeticOperator,
    operation: OperationId,
) -> LoweringError {
    use IntegerArithmeticOperator as Operator;
    use IntegerOverflowPolicy as Policy;
    match (policy, operator) {
        (Policy::Wrapping | Policy::Exact, Operator::Add) => {
            LoweringError::VerifiedWrappingAddMalformed(operation)
        }
        (Policy::Wrapping | Policy::Exact, Operator::Subtract) => {
            LoweringError::VerifiedWrappingSubtractMalformed(operation)
        }
        (Policy::Wrapping | Policy::Exact, Operator::Multiply) => {
            LoweringError::VerifiedWrappingMultiplyMalformed(operation)
        }
        (Policy::Saturating, Operator::Add) => {
            LoweringError::VerifiedSaturatingAddMalformed(operation)
        }
        (Policy::Saturating, Operator::Subtract) => {
            LoweringError::VerifiedSaturatingSubtractMalformed(operation)
        }
        (Policy::Saturating, Operator::Multiply) => {
            LoweringError::VerifiedSaturatingMultiplyMalformed(operation)
        }
        (Policy::Exact, Operator::Divide) => LoweringError::VerifiedExactDivideMalformed(operation),
        (Policy::Exact, Operator::Remainder) => {
            LoweringError::VerifiedExactRemainderMalformed(operation)
        }
        (Policy::Wrapping, Operator::Divide) => {
            LoweringError::VerifiedWrappingDivideMalformed(operation)
        }
        (Policy::Wrapping, Operator::Remainder) => {
            LoweringError::VerifiedWrappingRemainderMalformed(operation)
        }
        (Policy::Saturating, Operator::Divide) => {
            LoweringError::VerifiedSaturatingDivideMalformed(operation)
        }
        (Policy::Saturating, Operator::Remainder) => {
            LoweringError::VerifiedSaturatingRemainderMalformed(operation)
        }
    }
}
