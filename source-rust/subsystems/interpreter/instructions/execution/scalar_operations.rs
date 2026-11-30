pub(crate) mod boolean_float;
pub mod float_result_policy;
pub(crate) mod integer;
pub(crate) mod trapping;

pub(crate) use integer::integer_scalar_type;

use crate::boundary::values::TerminalScalarValue;
use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
use semantic_vocabulary::IeeeFloatFormat;

pub(crate) fn terminal_scalar_belongs_to_type(value: &TerminalScalarValue) -> bool {
    match value {
        TerminalScalarValue::Callable { .. } | TerminalScalarValue::Boolean(_) => true,
        TerminalScalarValue::Integer { scalar_type, value } => scalar_type.admits(*value),
        TerminalScalarValue::WideInteger { scalar_type, value } => scalar_type.admits_big(value),
        TerminalScalarValue::HostAddress {
            scalar_type,
            address,
        } => {
            *address != 0
                && scalar_type.is_address()
                && scalar_type.admits(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    *address,
                )))
        }
        TerminalScalarValue::IeeeFloat(_) | TerminalScalarValue::UndeterminedNaN(_) => true,
    }
}

pub(crate) fn ieee_float_compare(
    comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
    left: FloatMeaning,
    right: FloatMeaning,
) -> bool {
    use semantic_vocabulary::IeeeFloatComparisonOperation;
    match comparison {
        IeeeFloatComparisonOperation::Equal => FloatSemantics::equal(&left, &right),
        IeeeFloatComparisonOperation::NotEqual => !FloatSemantics::equal(&left, &right),
        IeeeFloatComparisonOperation::Less => FloatSemantics::less(&left, &right),
        IeeeFloatComparisonOperation::LessOrEqual => FloatSemantics::less_or_equal(&left, &right),
        IeeeFloatComparisonOperation::Greater => FloatSemantics::greater(&left, &right),
        IeeeFloatComparisonOperation::GreaterOrEqual => {
            FloatSemantics::greater_or_equal(&left, &right)
        }
    }
}

pub(crate) fn nearest_ieee_float_fused_multiply_add(
    format: IeeeFloatFormat,
    left: FloatMeaning,
    right: FloatMeaning,
    addend: FloatMeaning,
    evaluation: float_result_policy::FloatEvaluation,
) -> TerminalScalarValue {
    let arithmetic = match format {
        IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
        IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
    };
    let meaning = FloatSemantics::fused_multiply_add(arithmetic, &left, &right, &addend);
    evaluation.arithmetic_result(format, &meaning)
}

#[cfg(test)]
mod tests;
