use crate::boundary::errors::{TerminalInterpretError, host_address_mixed, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarBitOperation, ScalarType};
use terminal_psi::{Operation, OperationKind, integer_less_or_equal_pair_pattern};

pub(crate) fn integer_scalar_type(
    operation: &Operation,
) -> Result<IntegerType, TerminalInterpretError> {
    let Some(scalar_type) = operation.result.expect_scalar().scalar_type.as_integer() else {
        return Err(malformed());
    };
    Ok(scalar_type)
}

// A host-returned address is comparable only with another host address
// or with null. Anything else would order a real host pointer against
// an interpreter storage identity, a comparison whose answer means
// nothing in either the Psi or the native run. `None` means neither
// operand is a host address, so the ordinary integer rules apply.
pub(crate) fn host_address_ordering(
    left: &TerminalScalarValue,
    right: &TerminalScalarValue,
) -> Result<Option<std::cmp::Ordering>, TerminalInterpretError> {
    let host =
        |value: &TerminalScalarValue| matches!(value, TerminalScalarValue::HostAddress { .. });
    if !host(left) && !host(right) {
        return Ok(None);
    }
    let side = |value: &TerminalScalarValue| match *value {
        TerminalScalarValue::HostAddress {
            scalar_type,
            address,
        } => Some((scalar_type, Some(address))),
        TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(0),
        } if scalar_type.is_address() => Some((scalar_type, None)),
        _ => None,
    };
    let (Some((left_type, left)), Some((right_type, right))) = (side(left), side(right)) else {
        return Err(host_address_mixed());
    };
    if left_type != right_type {
        return Err(malformed());
    }
    // Null sorts below every host address, which is never null.
    Ok(Some(left.cmp(&right)))
}

macro_rules! saturating_integer_op {
    ($( $name:ident : $variant:ident => $compact_method:ident, $method:ident ; )+) => {$(
pub(crate) fn $name(
    &mut self,
    operation: &terminal_psi::Operation,
) -> Result<OperationFlow, TerminalInterpretError> {
    let OperationKind::$variant { left, right } = operation.kind else {
        unreachable!("dispatched {}", stringify!($name))
    };
    let scalar_type = integer_scalar_type(operation)?;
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
        && scalar_type.bits().is_some_and(|bits| bits <= 128)
    {
        if *left_type != scalar_type || *right_type != scalar_type {
            return Err(malformed());
        }
        let value = scalar_type
            .$compact_method(*left_value, *right_value)
            .ok_or(malformed())?;
        return self.store_scalar(operation, TerminalScalarValue::Integer { scalar_type, value });
    }
    let (scalar_type, left, right, left_type, right_type) =
        self.integer_operands_big(operation, left, right)?;
    if left_type != scalar_type || right_type != scalar_type {
        return Err(malformed());
    }
    let value = scalar_type.$method(&left, &right).ok_or(malformed())?;
    let stored = TerminalScalarValue::from_integer_big(scalar_type, value)
        .ok_or(malformed())?;
    self.store_scalar(operation, stored)
}
    )+}
}

impl TerminalExecution<'_> {
    pub(crate) fn integer_operand(
        &self,
        operand: semantic_vocabulary::ValueId,
    ) -> Result<(IntegerType, IntegerValue), TerminalInterpretError> {
        match self.scalar_value(operand)? {
            TerminalScalarValue::Integer { scalar_type, value } => Ok((scalar_type, value)),
            TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
            _ => Err(malformed()),
        }
    }

    pub(crate) fn integer_operand_big(
        &self,
        operand: semantic_vocabulary::ValueId,
    ) -> Result<(IntegerType, bignum::BigInt), TerminalInterpretError> {
        match self.scalar_value(operand)? {
            TerminalScalarValue::Integer { scalar_type, value } => {
                Ok((scalar_type, IntegerType::big_from_compact(value)))
            }
            TerminalScalarValue::WideInteger { scalar_type, value } => Ok((scalar_type, *value)),
            TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
            _ => Err(malformed()),
        }
    }

    fn host_address_ordering(
        &self,
        left: semantic_vocabulary::ValueId,
        right: semantic_vocabulary::ValueId,
    ) -> Result<Option<std::cmp::Ordering>, TerminalInterpretError> {
        let left = self.scalar_value(left)?;
        let right = self.scalar_value(right)?;
        host_address_ordering(&left, &right)
    }

    fn integer_operands_big(
        &self,
        operation: &terminal_psi::Operation,
        left: semantic_vocabulary::ValueId,
        right: semantic_vocabulary::ValueId,
    ) -> Result<
        (
            IntegerType,
            bignum::BigInt,
            bignum::BigInt,
            IntegerType,
            IntegerType,
        ),
        TerminalInterpretError,
    > {
        let scalar_type = integer_scalar_type(operation)?;
        let (left_type, left) = self.integer_operand_big(left)?;
        let (right_type, right) = self.integer_operand_big(right)?;
        Ok((scalar_type, left, right, left_type, right_type))
    }

    pub(crate) fn execute_integer_constant(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerConstant { value });
        let scalar_type = integer_scalar_type(operation)?;
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer { scalar_type, value },
        )
    }

    pub(crate) fn execute_integer_equal(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerEqual { left, right });
        self.require_boolean_result(operation)?;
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
            let ordering = left_type
                .compare_with(*left_value, *right_type, *right_value)
                .ok_or(malformed())?;
            return self.store_scalar(operation, TerminalScalarValue::Boolean(ordering.is_eq()));
        }
        if let Some(ordering) = self.host_address_ordering(left, right)? {
            return self.store_scalar(operation, TerminalScalarValue::Boolean(ordering.is_eq()));
        }
        let (left_type, left) = self.integer_operand_big(left)?;
        let (right_type, right) = self.integer_operand_big(right)?;
        let ordering = left_type
            .compare_big_with(&left, right_type, &right)
            .ok_or(malformed())?;
        self.store_scalar(operation, TerminalScalarValue::Boolean(ordering.is_eq()))
    }

    pub(crate) fn execute_integer_less_than(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (integer_less_or_equal_pair_pattern!(left, right, ..)) = operation.kind else {
            unreachable!("dispatched execute_integer_less_than")
        };
        self.require_boolean_result(operation)?;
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
            let ordering = left_type
                .compare_with(*left_value, *right_type, *right_value)
                .ok_or(malformed())?;
            let result = match operation.kind {
                OperationKind::IntegerLessThan { .. } => ordering.is_lt(),
                OperationKind::IntegerLessOrEqual { .. } => !ordering.is_gt(),
                _ => unreachable!(),
            };
            return self.store_scalar(operation, TerminalScalarValue::Boolean(result));
        }
        let ordering = match self.host_address_ordering(left, right)? {
            Some(ordering) => ordering,
            None => {
                let (left_type, left_value) = self.integer_operand_big(left)?;
                let (right_type, right_value) = self.integer_operand_big(right)?;
                left_type
                    .compare_big_with(&left_value, right_type, &right_value)
                    .ok_or(malformed())?
            }
        };
        let result = match operation.kind {
            OperationKind::IntegerLessThan { .. } => ordering.is_lt(),
            OperationKind::IntegerLessOrEqual { .. } => !ordering.is_gt(),
            _ => unreachable!(),
        };
        self.store_scalar(operation, TerminalScalarValue::Boolean(result))
    }

    pub(crate) fn execute_integer_bitwise_not(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerBitwiseNot { operand });
        let scalar_type = integer_scalar_type(operation)?;
        if let Some(TerminalScalarValue::Integer {
            scalar_type: operand_type,
            value: operand_val,
        }) = self.values.get(&operand)
            && scalar_type.bits().is_some_and(|bits| bits <= 128)
        {
            if *operand_type != scalar_type {
                return Err(malformed());
            }
            let value = scalar_type.bitwise_not(*operand_val).ok_or(malformed())?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer { scalar_type, value },
            );
        }
        let (operand_type, operand) = self.integer_operand_big(operand)?;
        if operand_type != scalar_type {
            return Err(malformed());
        }
        let value = scalar_type.bitwise_not_big(&operand).ok_or(malformed())?;
        let stored = TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }

    pub(crate) fn execute_integer_bit_op(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerBitOp { operation: bit_operation, operand });
        let scalar_type = integer_scalar_type(operation)?;
        let input = self
            .values
            .get(&operand)
            .ok_or(TerminalInterpretError::VerifiedValueMissing(operand))?;
        let result = integer_bit_op(bit_operation, scalar_type, input)?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_integer_widen(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerWiden { operand });
        let target_type = integer_scalar_type(operation)?;
        if let Some(TerminalScalarValue::Integer {
            scalar_type: source_type,
            value: source_val,
        }) = self.values.get(&operand)
            && target_type.bits().is_some_and(|bits| bits <= 128)
        {
            let value = source_type
                .widen_value_to(target_type, *source_val)
                .ok_or_else(|| Self::unrepresentable_result(operation))?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type: target_type,
                    value,
                },
            );
        }
        self.execute_integer_unary_cast(operation, operand, IntegerType::widen_big_to)
    }

    pub(crate) fn execute_integer_exact_cast(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerExactCast { operand, .. });
        let target_type = integer_scalar_type(operation)?;
        if let Some(TerminalScalarValue::Integer {
            scalar_type: source_type,
            value: source_val,
        }) = self.values.get(&operand)
            && target_type.bits().is_some_and(|bits| bits <= 128)
        {
            let value = source_type
                .exact_cast_value_to(target_type, *source_val)
                .ok_or_else(|| Self::unrepresentable_result(operation))?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type: target_type,
                    value,
                },
            );
        }
        self.execute_integer_unary_cast(operation, operand, IntegerType::exact_cast_big_to)
    }

    fn execute_integer_unary_cast(
        &mut self,
        operation: &terminal_psi::Operation,
        operand: semantic_vocabulary::ValueId,
        cast: fn(IntegerType, IntegerType, &bignum::BigInt) -> Option<bignum::BigInt>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let target_type = integer_scalar_type(operation)?;
        let (source_type, value) = self
            .scalar_value(operand)?
            .integer_big()
            .ok_or(malformed())?;
        let value = cast(source_type, target_type, &value)
            .ok_or_else(|| Self::unrepresentable_result(operation))?;
        let stored = TerminalScalarValue::from_integer_big(target_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }

    pub(crate) fn execute_integer_bitwise_and(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (OperationKind::IntegerBitwiseAnd { left, right }
        | OperationKind::IntegerBitwiseOr { left, right }
        | OperationKind::IntegerBitwiseXor { left, right }) = operation.kind
        else {
            unreachable!("dispatched execute_integer_bitwise_and")
        };
        let scalar_type = integer_scalar_type(operation)?;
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
            && scalar_type.bits().is_some_and(|bits| bits <= 128)
        {
            if *left_type != scalar_type || *right_type != scalar_type {
                return Err(malformed());
            }
            let value = match operation.kind {
                OperationKind::IntegerBitwiseAnd { .. } => {
                    scalar_type.bitwise_and(*left_value, *right_value)
                }
                OperationKind::IntegerBitwiseOr { .. } => {
                    scalar_type.bitwise_or(*left_value, *right_value)
                }
                OperationKind::IntegerBitwiseXor { .. } => {
                    scalar_type.bitwise_xor(*left_value, *right_value)
                }
                _ => unreachable!(),
            }
            .ok_or(malformed())?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer { scalar_type, value },
            );
        }
        let (left_type, left_value) = self.integer_operand_big(left)?;
        let (right_type, right_value) = self.integer_operand_big(right)?;
        if left_type != scalar_type || right_type != scalar_type {
            return Err(malformed());
        }
        let value = match operation.kind {
            OperationKind::IntegerBitwiseAnd { .. } => {
                scalar_type.bitwise_and_big(&left_value, &right_value)
            }
            OperationKind::IntegerBitwiseOr { .. } => {
                scalar_type.bitwise_or_big(&left_value, &right_value)
            }
            OperationKind::IntegerBitwiseXor { .. } => {
                scalar_type.bitwise_xor_big(&left_value, &right_value)
            }
            _ => unreachable!(),
        }
        .ok_or(malformed())?;
        let stored = TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }

    pub(crate) fn execute_wrapping_integer_shift_left(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (OperationKind::WrappingIntegerShiftLeft { value, count }
        | OperationKind::WrappingIntegerShiftRight { value, count }
        | OperationKind::ExactIntegerShiftLeft { value, count, .. }
        | OperationKind::ExactIntegerShiftRight { value, count, .. }) = operation.kind
        else {
            unreachable!("dispatched execute_wrapping_integer_shift_left")
        };
        let value_type = integer_scalar_type(operation)?;
        if let (
            Some(TerminalScalarValue::Integer {
                scalar_type: actual_value_type,
                value: shifted_value,
            }),
            Some(TerminalScalarValue::Integer {
                scalar_type: count_type,
                value: shift_count,
            }),
        ) = (self.values.get(&value), self.values.get(&count))
            && value_type.bits().is_some_and(|bits| bits <= 128)
        {
            if *actual_value_type != value_type {
                return Err(malformed());
            }
            let result = match operation.kind {
                OperationKind::WrappingIntegerShiftLeft { .. } => {
                    value_type.wrapping_shift_left(*shifted_value, *count_type, *shift_count)
                }
                OperationKind::WrappingIntegerShiftRight { .. } => {
                    value_type.wrapping_shift_right(*shifted_value, *count_type, *shift_count)
                }
                OperationKind::ExactIntegerShiftLeft { .. } => {
                    value_type.exact_shift_left(*shifted_value, *count_type, *shift_count)
                }
                OperationKind::ExactIntegerShiftRight { .. } => {
                    value_type.exact_shift_right(*shifted_value, *count_type, *shift_count)
                }
                _ => unreachable!(),
            }
            .ok_or_else(|| Self::unrepresentable_result(operation))?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer {
                    scalar_type: value_type,
                    value: result,
                },
            );
        }
        let (actual_value_type, value) =
            self.scalar_value(value)?.integer_big().ok_or(malformed())?;
        let (count_type, count) = self.integer_operand_big(count)?;
        if actual_value_type != value_type {
            return Err(malformed());
        }
        let value = match operation.kind {
            OperationKind::WrappingIntegerShiftLeft { .. } => {
                value_type.wrapping_shift_left_big(&value, count_type, &count)
            }
            OperationKind::WrappingIntegerShiftRight { .. } => {
                value_type.wrapping_shift_right_big(&value, count_type, &count)
            }
            OperationKind::ExactIntegerShiftLeft { .. } => {
                value_type.exact_shift_left_big(&value, count_type, &count)
            }
            OperationKind::ExactIntegerShiftRight { .. } => {
                value_type.exact_shift_right_big(&value, count_type, &count)
            }
            _ => unreachable!(),
        }
        .ok_or_else(|| Self::unrepresentable_result(operation))?;
        let stored = TerminalScalarValue::from_integer_big(value_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }

    pub(crate) fn execute_exact_integer_add(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (OperationKind::ExactIntegerAdd { left, right, .. }
        | OperationKind::WrappingIntegerAdd { left, right }
        | OperationKind::ExactIntegerSubtract { left, right, .. }
        | OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::ExactIntegerMultiply { left, right, .. }
        | OperationKind::ExactIntegerDivide { left, right, .. }
        | OperationKind::ExactIntegerRemainder { left, right, .. }
        | OperationKind::WrappingIntegerDivide { left, right, .. }
        | OperationKind::WrappingIntegerRemainder { left, right, .. }
        | OperationKind::SaturatingIntegerDivide { left, right, .. }
        | OperationKind::SaturatingIntegerRemainder { left, right, .. }
        | OperationKind::WrappingIntegerMultiply { left, right }) = operation.kind
        else {
            unreachable!("dispatched execute_exact_integer_add")
        };
        let scalar_type = integer_scalar_type(operation)?;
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
            && scalar_type.bits().is_some_and(|bits| bits <= 128)
        {
            let (left_type, left_value, right_type, right_value) =
                (*left_type, *left_value, *right_type, *right_value);
            let operands_match = if matches!(operation.kind, OperationKind::ExactIntegerAdd { .. })
            {
                scalar_type.admits_exact_add_operands(left_type, right_type)
            } else if matches!(operation.kind, OperationKind::ExactIntegerSubtract { .. }) {
                scalar_type.admits_exact_subtract_operands(left_type, right_type)
            } else {
                left_type == scalar_type && right_type == scalar_type
            };
            if !operands_match {
                return Err(malformed());
            }
            let value =
                match operation.kind {
                    OperationKind::ExactIntegerAdd { .. } => {
                        scalar_type.exact_add_values(left_type, left_value, right_type, right_value)
                    }
                    OperationKind::WrappingIntegerAdd { .. } => {
                        scalar_type.wrapping_add(left_value, right_value)
                    }
                    OperationKind::ExactIntegerSubtract { .. } => scalar_type
                        .exact_subtract_values(left_type, left_value, right_type, right_value),
                    OperationKind::WrappingIntegerSubtract { .. } => {
                        scalar_type.wrapping_sub(left_value, right_value)
                    }
                    OperationKind::ExactIntegerMultiply { .. } => {
                        scalar_type.exact_mul(left_value, right_value)
                    }
                    OperationKind::ExactIntegerDivide { .. } => {
                        scalar_type.exact_div(left_value, right_value)
                    }
                    OperationKind::ExactIntegerRemainder { .. } => {
                        scalar_type.exact_rem(left_value, right_value)
                    }
                    OperationKind::WrappingIntegerDivide { .. } => {
                        scalar_type.wrapping_div(left_value, right_value)
                    }
                    OperationKind::WrappingIntegerRemainder { .. } => {
                        scalar_type.wrapping_rem(left_value, right_value)
                    }
                    OperationKind::SaturatingIntegerDivide { .. } => {
                        scalar_type.saturating_div(left_value, right_value)
                    }
                    OperationKind::SaturatingIntegerRemainder { .. } => {
                        scalar_type.saturating_rem(left_value, right_value)
                    }
                    OperationKind::WrappingIntegerMultiply { .. } => {
                        scalar_type.wrapping_mul(left_value, right_value)
                    }
                    _ => unreachable!(),
                }
                .ok_or_else(|| Self::unrepresentable_result(operation))?;
            return self.store_scalar(
                operation,
                TerminalScalarValue::Integer { scalar_type, value },
            );
        }
        let (scalar_type, left, right, left_type, right_type) =
            self.integer_operands_big(operation, left, right)?;
        let operands_match = if matches!(operation.kind, OperationKind::ExactIntegerAdd { .. }) {
            scalar_type.admits_exact_add_operands(left_type, right_type)
        } else if matches!(operation.kind, OperationKind::ExactIntegerSubtract { .. }) {
            scalar_type.admits_exact_subtract_operands(left_type, right_type)
        } else {
            left_type == scalar_type && right_type == scalar_type
        };
        if !operands_match {
            return Err(malformed());
        }
        let value = match operation.kind {
            OperationKind::ExactIntegerAdd { .. } => {
                scalar_type.exact_add_big(left_type, &left, right_type, &right)
            }
            OperationKind::WrappingIntegerAdd { .. } => scalar_type.wrapping_add_big(&left, &right),
            OperationKind::ExactIntegerSubtract { .. } => {
                scalar_type.exact_sub_big(left_type, &left, right_type, &right)
            }
            OperationKind::WrappingIntegerSubtract { .. } => {
                scalar_type.wrapping_sub_big(&left, &right)
            }
            OperationKind::ExactIntegerMultiply { .. } => scalar_type.exact_mul_big(&left, &right),
            OperationKind::ExactIntegerDivide { .. } => scalar_type.exact_div_big(&left, &right),
            OperationKind::ExactIntegerRemainder { .. } => scalar_type.exact_rem_big(&left, &right),
            OperationKind::WrappingIntegerDivide { .. } => {
                scalar_type.wrapping_div_big(&left, &right)
            }
            OperationKind::WrappingIntegerRemainder { .. } => {
                scalar_type.wrapping_rem_big(&left, &right)
            }
            OperationKind::SaturatingIntegerDivide { .. } => {
                scalar_type.saturating_div_big(&left, &right)
            }
            OperationKind::SaturatingIntegerRemainder { .. } => {
                scalar_type.saturating_rem_big(&left, &right)
            }
            OperationKind::WrappingIntegerMultiply { .. } => {
                scalar_type.wrapping_mul_big(&left, &right)
            }
            _ => unreachable!(),
        }
        .ok_or_else(|| Self::unrepresentable_result(operation))?;
        let stored = TerminalScalarValue::from_integer_big(scalar_type, value).ok_or(malformed())?;
        self.store_scalar(operation, stored)
    }

    saturating_integer_op! {
        execute_saturating_integer_add : SaturatingIntegerAdd => saturating_add, saturating_add_big ;
        execute_saturating_integer_subtract : SaturatingIntegerSubtract => saturating_sub, saturating_sub_big ;
        execute_saturating_integer_multiply : SaturatingIntegerMultiply => saturating_mul, saturating_mul_big ;
    }

    pub(crate) fn require_boolean_result(
        &self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        if operation.result.expect_scalar().scalar_type != ScalarType::Boolean {
            return Err(malformed());
        }
        Ok(())
    }

    /// The error for an integer operation whose result does not exist for
    /// its operands. A proof-bearing operation names the range obligation
    /// the checker discharged, because reaching here means that proof was
    /// false; any other operation's result always exists for well-typed
    /// operands, so its absence is a malformed artifact.
    #[track_caller]
    pub(crate) fn unrepresentable_result(
        operation: &terminal_psi::Operation,
    ) -> TerminalInterpretError {
        match operation.kind {
            OperationKind::IntegerExactCast { obligation, .. }
            | OperationKind::ExactIntegerShiftLeft { obligation, .. }
            | OperationKind::ExactIntegerShiftRight { obligation, .. }
            | OperationKind::ExactIntegerAdd { obligation, .. }
            | OperationKind::ExactIntegerSubtract { obligation, .. }
            | OperationKind::ExactIntegerMultiply { obligation, .. }
            | OperationKind::ExactIntegerDivide { obligation, .. }
            | OperationKind::ExactIntegerRemainder { obligation, .. }
            | OperationKind::WrappingIntegerDivide { obligation, .. }
            | OperationKind::WrappingIntegerRemainder { obligation, .. }
            | OperationKind::SaturatingIntegerDivide { obligation, .. }
            | OperationKind::SaturatingIntegerRemainder { obligation, .. } => {
                TerminalInterpretError::ScalarObligationViolated { obligation }
            }
            _ => malformed(),
        }
    }

    pub(crate) fn store_scalar(
        &mut self,
        operation: &terminal_psi::Operation,
        value: TerminalScalarValue,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        self.values
            .insert(operation.result.expect_scalar().id, value)?;
        Ok(OperationFlow::Advance)
    }
}

fn integer_bit_op(
    operation: ScalarBitOperation,
    scalar_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    use ScalarBitOperation::{LeadingZeros, SwapBytes, TrailingZeros};

    let bits = match operand {
        TerminalScalarValue::HostAddress { .. } => return Err(host_address_mixed()),
        TerminalScalarValue::Integer {
            scalar_type: operand_type,
            value: IntegerValue::Unsigned(bits),
        } if *operand_type == scalar_type => *bits,
        TerminalScalarValue::WideInteger {
            scalar_type: operand_type,
            value,
        } if *operand_type == scalar_type => u128::from(value.to_u64().ok_or_else(malformed)?),
        _ => return Err(malformed()),
    };
    if !scalar_type.is_computational() || scalar_type.sign() != IntegerSign::Unsigned {
        return Err(malformed());
    }
    let result = match scalar_type.bits() {
        Some(32) => {
            let word = u32::try_from(bits).map_err(|_| malformed())?;
            u64::from(match operation {
                TrailingZeros => word.trailing_zeros(),
                LeadingZeros => word.leading_zeros(),
                SwapBytes => word.swap_bytes(),
            })
        }
        Some(64) => {
            let word = u64::try_from(bits).map_err(|_| malformed())?;
            match operation {
                TrailingZeros => u64::from(word.trailing_zeros()),
                LeadingZeros => u64::from(word.leading_zeros()),
                SwapBytes => word.swap_bytes(),
            }
        }
        _ => return Err(malformed()),
    };
    Ok(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(result)),
    })
}

#[cfg(test)]
mod tests {
    use super::{host_address_ordering, integer_bit_op};
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::TerminalScalarValue;
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{
        IntegerType, IntegerValue, ObligationId, OperationId, ScalarType, ValueId,
    };
    use terminal_psi::{Operation, OperationKind, OperationResult, ValueDeclaration};

    fn operation(kind: OperationKind) -> Operation {
        Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: OperationId::new(1).unwrap(),
            result: OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(3).unwrap(),
                scalar_type: ScalarType::Boolean,
                qualifications: Default::default(),
            }),
            kind,
        }
    }

    #[test]
    fn exact_arithmetic_without_a_result_reports_its_false_obligation() {
        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let obligation = ObligationId::new(7).unwrap();
        for kind in [
            OperationKind::ExactIntegerAdd {
                left,
                right,
                obligation,
            },
            OperationKind::ExactIntegerMultiply {
                left,
                right,
                obligation,
            },
            OperationKind::ExactIntegerDivide {
                left,
                right,
                obligation,
            },
            OperationKind::WrappingIntegerDivide {
                left,
                right,
                obligation,
            },
            OperationKind::IntegerExactCast {
                operand: left,
                obligation,
            },
        ] {
            let error = TerminalExecution::unrepresentable_result(&operation(kind));
            assert_eq!(
                error,
                TerminalInterpretError::ScalarObligationViolated { obligation }
            );
            assert!(error.to_string().contains("proof does not hold"));
        }
    }

    #[test]
    fn wrapping_arithmetic_without_a_result_is_malformed() {
        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let error = TerminalExecution::unrepresentable_result(&operation(
            OperationKind::WrappingIntegerAdd { left, right },
        ));
        assert!(matches!(
            error,
            TerminalInterpretError::VerifiedOperationMalformed { .. }
        ));
    }

    #[test]
    fn bit_operations_enforce_word_widths() {
        use semantic_vocabulary::IntegerSign::Unsigned;
        use semantic_vocabulary::ScalarBitOperation::{LeadingZeros, SwapBytes, TrailingZeros};

        let word = IntegerType::new(Unsigned, 32).unwrap();
        let double_word = IntegerType::new(Unsigned, 64).unwrap();
        let integer = |scalar_type, bits| TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(bits),
        };
        let oversized = integer(word, 1 << 32);
        for operation in [TrailingZeros, LeadingZeros, SwapBytes] {
            assert!(matches!(
                integer_bit_op(operation, word, &oversized),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
        }
        assert_eq!(
            integer_bit_op(TrailingZeros, word, &integer(word, 0)),
            Ok(integer(word, 32))
        );
        let high_bit = integer(double_word, 1 << 63);
        assert_eq!(
            integer_bit_op(LeadingZeros, double_word, &high_bit),
            Ok(integer(double_word, 0))
        );
        assert_eq!(
            integer_bit_op(SwapBytes, double_word, &high_bit),
            Ok(integer(double_word, 0x80))
        );
        assert!(integer_bit_op(SwapBytes, word, &high_bit).is_err());
        let wide = TerminalScalarValue::WideInteger {
            scalar_type: double_word,
            value: Box::new(bignum::BigInt::from_u64(1).shl_bits(64)),
        };
        assert!(integer_bit_op(LeadingZeros, double_word, &wide).is_err());
        let host = TerminalScalarValue::HostAddress {
            scalar_type: IntegerType::address(64).unwrap(),
            address: 0x7000,
        };
        assert_eq!(
            integer_bit_op(SwapBytes, double_word, &host),
            Err(TerminalInterpretError::HostAddressMixed)
        );
    }

    #[test]
    fn host_addresses_compare_only_with_host_addresses_and_null() {
        let address = IntegerType::address(64).unwrap();
        let host = |value| TerminalScalarValue::HostAddress {
            scalar_type: address,
            address: value,
        };
        let interpreter = |value| TerminalScalarValue::Integer {
            scalar_type: address,
            value: IntegerValue::Unsigned(value),
        };
        assert_eq!(
            host_address_ordering(&host(0x7000), &host(0x7000)),
            Ok(Some(std::cmp::Ordering::Equal))
        );
        assert_eq!(
            host_address_ordering(&host(0x7000), &host(0x8000)),
            Ok(Some(std::cmp::Ordering::Less))
        );
        assert_eq!(
            host_address_ordering(&host(0x7000), &interpreter(0)),
            Ok(Some(std::cmp::Ordering::Greater))
        );
        assert_eq!(
            host_address_ordering(&interpreter(0x7001), &interpreter(0x7001)),
            Ok(None)
        );
        // Same number, different provenance: no defined answer.
        assert_eq!(
            host_address_ordering(&host(0x7001), &interpreter(0x7001)),
            Err(TerminalInterpretError::HostAddressMixed)
        );
        assert_eq!(
            host_address_ordering(&interpreter(0x7001), &host(0x7001)),
            Err(TerminalInterpretError::HostAddressMixed)
        );
        let count = TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap(),
            value: IntegerValue::Unsigned(0),
        };
        assert_eq!(
            host_address_ordering(&host(0x7000), &count),
            Err(TerminalInterpretError::HostAddressMixed)
        );
    }

    #[test]
    fn each_malformed_refusal_names_its_own_check() {
        let first = malformed();
        let second = malformed();
        assert_ne!(first, second);
        // `malformed` records its caller, so the report names this file.
        let report = first.to_string();
        assert!(report.contains(concat!(file!(), ":")), "{report}");
    }
}
