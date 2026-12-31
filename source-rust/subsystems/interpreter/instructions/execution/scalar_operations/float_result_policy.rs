// Converts IEEE-754 scalar values to `FloatMeaning`, preserves undetermined NaNs at compile time, and applies trapping/saturating float result policies.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::TerminalExecutionStatus;
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue, ScalarType};
use terminal_psi::{FloatResultPolicy, Operation, OperationKind};

/// Runtime may realize unspecified NaN bits. Compiler evaluation retains
/// only what the operation determines, even when its result is later copied.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FloatEvaluation {
    #[default]
    Runtime,
    CompileTime,
}

impl FloatEvaluation {
    pub fn arithmetic_result(
        self,
        format: IeeeFloatFormat,
        meaning: &FloatMeaning,
    ) -> TerminalScalarValue {
        if self == Self::CompileTime && meaning.is_nan() {
            return TerminalScalarValue::UndeterminedNaN(format);
        }
        TerminalScalarValue::IeeeFloat(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(meaning.to_f32().to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(meaning.to_f64().to_bits()),
        })
    }
}

pub fn meaning(value: IeeeFloatValue) -> FloatMeaning {
    match value {
        IeeeFloatValue::Binary32(bits) => FloatMeaning::from_f32(f32::from_bits(bits)),
        IeeeFloatValue::Binary64(bits) => FloatMeaning::from_f64(f64::from_bits(bits)),
    }
}

pub fn operand_meaning(value: TerminalScalarValue) -> Result<FloatMeaning, TerminalInterpretError> {
    operand_meaning_ref(&value)
}

pub(crate) fn operand_meaning_ref(
    value: &TerminalScalarValue,
) -> Result<FloatMeaning, TerminalInterpretError> {
    match *value {
        TerminalScalarValue::IeeeFloat(bits) => Ok(meaning(bits)),
        TerminalScalarValue::UndeterminedNaN(_) => Ok(FloatMeaning::NaN),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. } => Err(malformed()),
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_float_result_policy(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => FloatResultPolicy { policy });
        let Some(result) = operation.result.scalar_ref() else {
            return Err(malformed());
        };
        let Some(format) = result.scalar_type.as_ieee_float() else {
            return Err(malformed());
        };
        let raw_result = self.scalar_value(policy.raw_result())?;
        if raw_result.scalar_type() != ScalarType::IeeeFloat(format) {
            return Err(malformed());
        }
        let raw_meaning = operand_meaning_ref(&raw_result)?;
        let adapted = match policy {
            FloatResultPolicy::Trapping { .. } => {
                if FloatSemantics::apply_trapping_policy(raw_meaning).is_err() {
                    return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                        self.operation_trap(operation),
                    )));
                }
                raw_result
            }
            FloatResultPolicy::Saturating { eligible, .. } => {
                let eligible = match self.values.get(eligible) {
                    Some(TerminalScalarValue::BooleanBits(eligible, _)) => *eligible,
                    Some(_) => return Err(malformed()),
                    None => {
                        return Err(TerminalInterpretError::VerifiedValueMissing(*eligible));
                    }
                };
                let semantic_format = match format {
                    IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
                    IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
                };
                let was_infinite = raw_meaning.is_infinite();
                let adapted = if eligible && was_infinite {
                    FloatSemantics::maximum_finite(semantic_format, raw_meaning.is_negative())
                } else {
                    raw_meaning
                };
                // Only clamp when the operation produced a new infinity from finite
                // eligible inputs; otherwise keep `raw_result` verbatim (including NaN payloads).
                if was_infinite && adapted.is_finite() {
                    TerminalScalarValue::IeeeFloat(match format {
                        IeeeFloatFormat::Binary32 => {
                            IeeeFloatValue::Binary32(adapted.to_f32().to_bits())
                        }
                        IeeeFloatFormat::Binary64 => {
                            IeeeFloatValue::Binary64(adapted.to_f64().to_bits())
                        }
                    })
                } else {
                    raw_result
                }
            }
        };
        self.values.insert(result.id, adapted)?;
        Ok(OperationFlow::Advance)
    }
}
