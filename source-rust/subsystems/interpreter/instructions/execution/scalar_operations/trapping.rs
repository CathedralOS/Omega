use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::{TerminalCrash, TerminalCrashSite, TerminalExecutionStatus};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use semantic_vocabulary::ValueId;
use terminal_psi::{CrashCause, OperationKind, TrappingIntegerOperation};

impl TerminalExecution<'_> {
    pub(crate) fn operation_trap(&mut self, operation: &terminal_psi::Operation) -> TerminalCrash {
        let crash = TerminalCrash {
            site: TerminalCrashSite::Operation {
                machine: self.current_machine,
                block: self.current,
                operation: operation.id,
            },
            cause: CrashCause::Trap,
            site_guard: Vec::new(),
            frontier_lower_bound: self.live_claims.keys().copied().collect(),
        };
        self.crash = Some(crash.clone());
        crash
    }

    pub(crate) fn execute_trapping_integer(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => TrappingInteger { operation: trapping });
        let result_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if result_type.bits().is_some_and(|bits| bits <= 128) {
            let compact = match trapping {
                TrappingIntegerOperation::Add { left, right }
                | TrappingIntegerOperation::Subtract { left, right }
                | TrappingIntegerOperation::Multiply { left, right }
                | TrappingIntegerOperation::Divide { left, right }
                | TrappingIntegerOperation::Remainder { left, right } => {
                    if let (
                        Some(TerminalScalarValue::Integer {
                            scalar_type: left_type,
                            value: left_value,
                        }),
                        Some(TerminalScalarValue::Integer {
                            scalar_type: right_type,
                            value: right_value,
                        }),
                    ) = (self.values.get(&left), self.values.get(&right))
                    {
                        if *left_type != result_type || *right_type != result_type {
                            return Err(malformed());
                        }
                        let (left_value, right_value) = (*left_value, *right_value);
                        Some(match trapping {
                            TrappingIntegerOperation::Add { .. } => result_type.exact_add_values(
                                result_type,
                                left_value,
                                result_type,
                                right_value,
                            ),
                            TrappingIntegerOperation::Subtract { .. } => result_type
                                .exact_subtract_values(
                                    result_type,
                                    left_value,
                                    result_type,
                                    right_value,
                                ),
                            TrappingIntegerOperation::Multiply { .. } => {
                                result_type.exact_mul(left_value, right_value)
                            }
                            TrappingIntegerOperation::Divide { .. } => {
                                result_type.exact_div(left_value, right_value)
                            }
                            TrappingIntegerOperation::Remainder { .. } => {
                                result_type.exact_rem(left_value, right_value)
                            }
                            _ => unreachable!(),
                        })
                    } else {
                        None
                    }
                }
                TrappingIntegerOperation::ShiftLeft { value, count }
                | TrappingIntegerOperation::ShiftRight { value, count } => {
                    if let (
                        Some(TerminalScalarValue::Integer {
                            scalar_type: value_type,
                            value: shifted_value,
                        }),
                        Some(TerminalScalarValue::Integer {
                            scalar_type: count_type,
                            value: shift_count,
                        }),
                    ) = (self.values.get(&value), self.values.get(&count))
                    {
                        if *value_type != result_type {
                            return Err(malformed());
                        }
                        let (shifted_value, count_type, shift_count) =
                            (*shifted_value, *count_type, *shift_count);
                        Some(
                            if matches!(trapping, TrappingIntegerOperation::ShiftLeft { .. }) {
                                result_type.exact_shift_left(shifted_value, count_type, shift_count)
                            } else {
                                result_type.exact_shift_right(
                                    shifted_value,
                                    count_type,
                                    shift_count,
                                )
                            },
                        )
                    } else {
                        None
                    }
                }
                TrappingIntegerOperation::Convert { operand } => {
                    if let Some(TerminalScalarValue::Integer {
                        scalar_type: source_type,
                        value: source_val,
                    }) = self.values.get(&operand)
                    {
                        Some(source_type.exact_cast_value_to(result_type, *source_val))
                    } else {
                        None
                    }
                }
            };
            if let Some(compact) = compact {
                let Some(value) = compact else {
                    return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                        self.operation_trap(operation),
                    )));
                };
                return self.store_scalar(
                    operation,
                    TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value,
                    },
                );
            }
        }
        let binary = |execution: &Self, left: ValueId, right: ValueId| {
            let (left_type, left) = execution.integer_operand_big(left)?;
            let (right_type, right) = execution.integer_operand_big(right)?;
            if left_type != result_type || right_type != result_type {
                return Err(malformed());
            }
            Ok((left, right))
        };
        let exact = match trapping {
            TrappingIntegerOperation::Add { left, right } => {
                let (left, right) = binary(self, left, right)?;
                result_type.exact_add_big(result_type, &left, result_type, &right)
            }
            TrappingIntegerOperation::Subtract { left, right } => {
                let (left, right) = binary(self, left, right)?;
                result_type.exact_sub_big(result_type, &left, result_type, &right)
            }
            TrappingIntegerOperation::Multiply { left, right } => {
                let (left, right) = binary(self, left, right)?;
                result_type.exact_mul_big(&left, &right)
            }
            TrappingIntegerOperation::Divide { left, right } => {
                let (left, right) = binary(self, left, right)?;
                result_type.exact_div_big(&left, &right)
            }
            TrappingIntegerOperation::Remainder { left, right } => {
                let (left, right) = binary(self, left, right)?;
                result_type.exact_rem_big(&left, &right)
            }
            TrappingIntegerOperation::ShiftLeft { value, count }
            | TrappingIntegerOperation::ShiftRight { value, count } => {
                let (value_type, value) = self.integer_operand_big(value)?;
                let (count_type, count) = self.integer_operand_big(count)?;
                if value_type != result_type {
                    return Err(malformed());
                }
                if matches!(trapping, TrappingIntegerOperation::ShiftLeft { .. }) {
                    result_type.exact_shift_left_big(&value, count_type, &count)
                } else {
                    result_type.exact_shift_right_big(&value, count_type, &count)
                }
            }
            TrappingIntegerOperation::Convert { operand } => {
                let (source_type, value) = self.integer_operand_big(operand)?;
                source_type.exact_cast_big_to(result_type, &value)
            }
        };
        let Some(value) = exact else {
            return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                self.operation_trap(operation),
            )));
        };
        let stored = TerminalScalarValue::from_integer_big(result_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }
}
