// Scalar operation evaluation for Terminal Psi: integers, trapping integer
// arithmetic, booleans, IEEE-754 floats, and float result policies.
//
// Each submodule handles one scalar domain against `TerminalScalarValue` in
// `TerminalExecution::values`. `integer.rs` evaluates compact (`<= 128`-bit)
// and arbitrary-precision `BigInt` integer arithmetic, shifts, casts, bitwise
// ops, and comparisons while isolating `HostAddress` provenance from integer
// values. `trapping.rs` maps unrepresentable exact integer results to
// `TerminalCrash` while rejecting malformed operands. `boolean_float.rs` and
// `float_result_policy.rs` route IEEE-754 operations through `numerics::FloatSemantics`
// and preserve `UndeterminedNaN` under `FloatEvaluation::CompileTime` so
// compile-time evaluation never leaks host-specific NaN payloads.

// Scope boundary: packed SIMD integer/float operations and structural scalar
// storage reads/writes live outside this module; we only evaluate pure scalar
// values and scalar representation views.

// Provenance: NaN observation tests live in `scalar_operations/tests.rs`;
// integer width/provenance and trapping tests live alongside their helpers in
// `integer.rs` and `trapping.rs`.

pub(crate) mod boolean_float;
pub mod float_result_policy;
pub(crate) mod integer;
pub(crate) mod trapping;

pub(crate) use integer::integer_scalar_type;

use crate::boundary::values::TerminalScalarValue;
use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
use semantic_vocabulary::IeeeFloatFormat;

#[inline]
pub(crate) fn terminal_scalar_belongs_to_type(value: &TerminalScalarValue) -> bool {
    match value {
        TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _) => true,
        TerminalScalarValue::Integer { scalar_type, value } => {
            if !scalar_type.is_address() {
                match (scalar_type.sign(), scalar_type.bits(), *value) {
                    (
                        semantic_vocabulary::IntegerSign::Signed,
                        Some(32),
                        semantic_vocabulary::IntegerValue::Signed(raw),
                    ) => return i32::try_from(raw).is_ok(),
                    (
                        semantic_vocabulary::IntegerSign::Unsigned,
                        Some(64),
                        semantic_vocabulary::IntegerValue::Unsigned(raw),
                    ) => return u64::try_from(raw).is_ok(),
                    (
                        semantic_vocabulary::IntegerSign::Signed,
                        Some(64),
                        semantic_vocabulary::IntegerValue::Signed(raw),
                    ) => return i64::try_from(raw).is_ok(),
                    (
                        semantic_vocabulary::IntegerSign::Unsigned,
                        Some(8),
                        semantic_vocabulary::IntegerValue::Unsigned(raw),
                    ) => return u8::try_from(raw).is_ok(),
                    (
                        semantic_vocabulary::IntegerSign::Unsigned,
                        Some(32),
                        semantic_vocabulary::IntegerValue::Unsigned(raw),
                    ) => return u32::try_from(raw).is_ok(),
                    _ => {}
                }
            }
            scalar_type.admits(*value)
        }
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
