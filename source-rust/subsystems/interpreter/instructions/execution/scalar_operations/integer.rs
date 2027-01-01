// Evaluates compact (`<= 128`-bit) and arbitrary-precision integer arithmetic, comparisons, bitwise ops, shifts, casts, and bit counts while isolating host-address provenance.

use crate::boundary::errors::{TerminalInterpretError, host_address_mixed, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarBitOperation, ScalarType};
use std::borrow::Cow;
use std::cmp::Ordering;
use terminal_psi::{Operation, OperationKind};

pub(crate) fn integer_scalar_type(
    operation: &Operation,
) -> Result<IntegerType, TerminalInterpretError> {
    let Some(scalar_type) = operation
        .result
        .scalar()
        .ok_or_else(malformed)?
        .scalar_type
        .as_integer()
    else {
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
) -> Result<Option<Ordering>, TerminalInterpretError> {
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
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => None,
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

pub(crate) fn compare_integer_values(
    left: &TerminalScalarValue,
    right: &TerminalScalarValue,
) -> Result<Ordering, TerminalInterpretError> {
    use TerminalScalarValue::{Integer, WideInteger};

    let ordering = match (left, right) {
        (
            Integer {
                scalar_type: left_type,
                value: left,
            },
            Integer {
                scalar_type: right_type,
                value: right,
            },
        ) => left_type.compare_with(*left, *right_type, *right),
        (
            WideInteger {
                scalar_type: left_type,
                value: left,
            },
            WideInteger {
                scalar_type: right_type,
                value: right,
            },
        ) => left_type.compare_big_with(left, *right_type, right),
        (
            WideInteger {
                scalar_type: wide_type,
                value: wide,
            },
            Integer {
                scalar_type: compact_type,
                value: compact,
            },
        ) => compare_wide_to_compact(*wide_type, wide, *compact_type, *compact),
        (
            Integer {
                scalar_type: compact_type,
                value: compact,
            },
            WideInteger {
                scalar_type: wide_type,
                value: wide,
            },
        ) => compare_wide_to_compact(*wide_type, wide, *compact_type, *compact)
            .map(Ordering::reverse),
        _ => host_address_ordering(left, right)?,
    };
    match ordering {
        Some(ordering) => Ok(ordering),
        None => Err(malformed()),
    }
}

fn compare_wide_to_compact(
    wide_type: IntegerType,
    wide: &bignum::BigInt,
    compact_type: IntegerType,
    compact: IntegerValue,
) -> Option<Ordering> {
    if !wide_type.admits_big(wide)
        || !compact_type.admits(compact)
        || (wide_type != compact_type && (wide_type.is_address() || compact_type.is_address()))
    {
        return None;
    }
    // If the wide value falls outside the compact operand's entire range,
    // its sign decides the order. No temporary BigInt is needed.
    let ordering = match compact {
        IntegerValue::Signed(value) => wide.to_i128().map(|bits| bits.cmp(&value)),
        IntegerValue::Unsigned(value) => wide.to_u128().map(|bits| bits.cmp(&value)),
    };
    Some(ordering.unwrap_or_else(|| {
        if wide.is_negative() {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    }))
}

impl TerminalExecution<'_> {
    pub(crate) fn integer_operand(
        &self,
        operand: semantic_vocabulary::ValueId,
    ) -> Result<(IntegerType, IntegerValue), TerminalInterpretError> {
        match self.scalar_value(operand)? {
            TerminalScalarValue::Integer { scalar_type, value } => Ok((scalar_type, value)),
            TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
            TerminalScalarValue::UnsizedBoolean(_)
            | TerminalScalarValue::BooleanBits(_, _)
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::UndeterminedNaN(_) => Err(malformed()),
        }
    }

    fn integer_ordering(
        &self,
        left: semantic_vocabulary::ValueId,
        right: semantic_vocabulary::ValueId,
    ) -> Result<Ordering, TerminalInterpretError> {
        compare_integer_values(self.scalar_value_ref(left)?, self.scalar_value_ref(right)?)
    }

    pub(crate) fn execute_integer_constant(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerConstant { value });
        let scalar_type = integer_scalar_type(operation)?;
        if !scalar_type.admits(value) {
            return Err(malformed());
        }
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
        let ordering = self.integer_ordering(left, right)?;
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(
                ordering.is_eq(),
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
        )
    }

    pub(crate) fn execute_integer_less_than(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (left, right, strict) =
            if let OperationKind::IntegerLessThan { left, right } = operation.kind {
                (left, right, true)
            } else if let OperationKind::IntegerLessOrEqual { left, right } = operation.kind {
                (left, right, false)
            } else {
                return Err(malformed());
            };
        self.require_boolean_result(operation)?;
        let ordering = self.integer_ordering(left, right)?;
        let result = if strict {
            ordering.is_lt()
        } else {
            !ordering.is_gt()
        };
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(result, semantic_vocabulary::BooleanWidth::BYTE),
        )
    }

    pub(crate) fn execute_integer_bitwise_not(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerBitwiseNot { operand });
        let result = bitwise_not(
            integer_scalar_type(operation)?,
            self.scalar_value_ref(operand)?,
        )?;
        self.store_scalar(operation, result)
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
        let result = integer_bit_operation(bit_operation, scalar_type, input)?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_integer_widen(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerWiden { operand });
        self.execute_integer_unary_cast(operation, operand)
    }

    pub(crate) fn execute_integer_exact_cast(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => IntegerExactCast { operand, .. });
        self.execute_integer_unary_cast(operation, operand)
    }

    fn execute_integer_unary_cast(
        &mut self,
        operation: &Operation,
        operand: semantic_vocabulary::ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let target_type = integer_scalar_type(operation)?;
        let result = cast_integer_value(operation, target_type, self.scalar_value_ref(operand)?)?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_integer_bitwise_binary(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (binop, left, right) = classify_bitwise_operation(&operation.kind)?;
        let result = eval_integer_binop(
            binop,
            integer_scalar_type(operation)?,
            None,
            self.scalar_value_ref(left)?,
            self.scalar_value_ref(right)?,
        )?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_integer_shift(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (binop, value, count, obligation) = classify_shift_operation(&operation.kind)?;
        let result = eval_integer_binop(
            binop,
            integer_scalar_type(operation)?,
            obligation,
            self.scalar_value_ref(value)?,
            self.scalar_value_ref(count)?,
        )?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn execute_integer_arithmetic(
        &mut self,
        operation: &Operation,
        left: semantic_vocabulary::ValueId,
        right: semantic_vocabulary::ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (binop, obligation) = classify_arithmetic_operation(&operation.kind)?;
        let result = eval_integer_binop(
            binop,
            integer_scalar_type(operation)?,
            obligation,
            self.scalar_value_ref(left)?,
            self.scalar_value_ref(right)?,
        )?;
        self.store_scalar(operation, result)
    }

    pub(crate) fn require_boolean_result(
        &self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        if !operation
            .result
            .scalar()
            .ok_or_else(malformed)?
            .scalar_type
            .is_boolean()
        {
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
        if let OperationKind::IntegerExactCast { obligation, .. }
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
        | OperationKind::SaturatingIntegerRemainder { obligation, .. } = operation.kind
        {
            TerminalInterpretError::ScalarObligationViolated { obligation }
        } else {
            malformed()
        }
    }

    pub(crate) fn store_scalar(
        &mut self,
        operation: &terminal_psi::Operation,
        value: TerminalScalarValue,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let result = operation.result.scalar().ok_or_else(malformed)?;
        let value = match (value.boolean_value(), result.scalar_type) {
            (Some(truth), ScalarType::UnsizedBoolean) => TerminalScalarValue::UnsizedBoolean(truth),
            (Some(truth), ScalarType::BooleanBits(width)) => {
                TerminalScalarValue::BooleanBits(truth, width)
            }
            _ => value,
        };
        self.values
            .insert_with_secrecy(result.id, value, result.secrecy)?;
        Ok(OperationFlow::Advance)
    }
}

fn classify_bitwise_operation(
    kind: &OperationKind,
) -> Result<
    (
        crate::instructions::vm::FastIntBinOp,
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ValueId,
    ),
    TerminalInterpretError,
> {
    use crate::instructions::vm::FastIntBinOp as Op;
    if let OperationKind::IntegerBitwiseAnd { left, right } = *kind {
        Ok((Op::BitAnd, left, right))
    } else if let OperationKind::IntegerBitwiseOr { left, right } = *kind {
        Ok((Op::BitOr, left, right))
    } else if let OperationKind::IntegerBitwiseXor { left, right } = *kind {
        Ok((Op::BitXor, left, right))
    } else {
        Err(malformed())
    }
}

fn classify_shift_operation(
    kind: &OperationKind,
) -> Result<
    (
        crate::instructions::vm::FastIntBinOp,
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ValueId,
        Option<semantic_vocabulary::ObligationId>,
    ),
    TerminalInterpretError,
> {
    use crate::instructions::vm::FastIntBinOp as Op;
    if let OperationKind::WrappingIntegerShiftLeft { value, count } = *kind {
        Ok((Op::WrapShl, value, count, None))
    } else if let OperationKind::WrappingIntegerShiftRight { value, count } = *kind {
        Ok((Op::WrapShr, value, count, None))
    } else if let OperationKind::ExactIntegerShiftLeft {
        value,
        count,
        obligation,
    } = *kind
    {
        Ok((Op::ExactShl, value, count, Some(obligation)))
    } else if let OperationKind::ExactIntegerShiftRight {
        value,
        count,
        obligation,
    } = *kind
    {
        Ok((Op::ExactShr, value, count, Some(obligation)))
    } else {
        Err(malformed())
    }
}

fn classify_arithmetic_operation(
    kind: &OperationKind,
) -> Result<
    (
        crate::instructions::vm::FastIntBinOp,
        Option<semantic_vocabulary::ObligationId>,
    ),
    TerminalInterpretError,
> {
    use crate::instructions::vm::FastIntBinOp as Op;
    if let OperationKind::ExactIntegerAdd { obligation, .. } = *kind {
        Ok((Op::ExactAdd, Some(obligation)))
    } else if let OperationKind::WrappingIntegerAdd { .. } = *kind {
        Ok((Op::WrappingAdd, None))
    } else if let OperationKind::SaturatingIntegerAdd { .. } = *kind {
        Ok((Op::SatAdd, None))
    } else if let OperationKind::ExactIntegerSubtract { obligation, .. } = *kind {
        Ok((Op::ExactSub, Some(obligation)))
    } else if let OperationKind::WrappingIntegerSubtract { .. } = *kind {
        Ok((Op::WrappingSub, None))
    } else if let OperationKind::SaturatingIntegerSubtract { .. } = *kind {
        Ok((Op::SatSub, None))
    } else if let OperationKind::ExactIntegerMultiply { obligation, .. } = *kind {
        Ok((Op::ExactMul, Some(obligation)))
    } else if let OperationKind::WrappingIntegerMultiply { .. } = *kind {
        Ok((Op::WrappingMul, None))
    } else if let OperationKind::SaturatingIntegerMultiply { .. } = *kind {
        Ok((Op::SatMul, None))
    } else if let OperationKind::ExactIntegerDivide { obligation, .. } = *kind {
        Ok((Op::ExactDiv, Some(obligation)))
    } else if let OperationKind::WrappingIntegerDivide { obligation, .. } = *kind {
        Ok((Op::WrappingDiv, Some(obligation)))
    } else if let OperationKind::SaturatingIntegerDivide { obligation, .. } = *kind {
        Ok((Op::SatDiv, Some(obligation)))
    } else if let OperationKind::ExactIntegerRemainder { obligation, .. } = *kind {
        Ok((Op::ExactRem, Some(obligation)))
    } else if let OperationKind::WrappingIntegerRemainder { obligation, .. } = *kind {
        Ok((Op::WrappingRem, Some(obligation)))
    } else if let OperationKind::SaturatingIntegerRemainder { obligation, .. } = *kind {
        Ok((Op::SatRem, Some(obligation)))
    } else {
        Err(malformed())
    }
}

pub(super) fn wide_operand(operand: &TerminalScalarValue) -> Cow<'_, bignum::BigInt> {
    match operand {
        TerminalScalarValue::Integer { value, .. } => {
            Cow::Owned(IntegerType::big_from_compact(*value))
        }
        TerminalScalarValue::WideInteger { value, .. } => Cow::Borrowed(value),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => unreachable!("validated integer operand"),
    }
}

/// Canonical evaluation of all 22 integer binary operations (arithmetic, bitwise,
/// and shifts) across compact (`<= 128`-bit) integers, arbitrary-precision
/// `WideInteger`s, and `HostAddress` provenance isolation. Shared by both the
/// compiled VM cold path and general scalar operation handlers.
pub(crate) fn eval_integer_binop(
    op: crate::instructions::vm::FastIntBinOp,
    scalar_type: IntegerType,
    obligation: Option<semantic_vocabulary::ObligationId>,
    left: &TerminalScalarValue,
    right: &TerminalScalarValue,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    use crate::instructions::vm::FastIntBinOp as Op;
    use TerminalScalarValue::{HostAddress, Integer};

    if matches!(left, HostAddress { .. }) || matches!(right, HostAddress { .. }) {
        return Err(host_address_mixed());
    }
    let unrepresentable = || match obligation {
        Some(obligation) => TerminalInterpretError::ScalarObligationViolated { obligation },
        None => malformed(),
    };
    enum BitwiseKind {
        And,
        Or,
        Xor,
    }
    enum ShiftKind {
        WrapLeft,
        WrapRight,
        ExactLeft,
        ExactRight,
    }
    enum ArithKind {
        ExactAdd,
        WrappingAdd,
        SatAdd,
        ExactSub,
        WrappingSub,
        SatSub,
        ExactMul,
        WrappingMul,
        SatMul,
        ExactDiv,
        WrappingDiv,
        SatDiv,
        ExactRem,
        WrappingRem,
        SatRem,
    }
    enum ClassifiedOp {
        Bitwise(BitwiseKind),
        Shift(ShiftKind),
        Arith(ArithKind),
    }
    let classified = match op {
        Op::BitAnd => ClassifiedOp::Bitwise(BitwiseKind::And),
        Op::BitOr => ClassifiedOp::Bitwise(BitwiseKind::Or),
        Op::BitXor => ClassifiedOp::Bitwise(BitwiseKind::Xor),
        Op::WrapShl => ClassifiedOp::Shift(ShiftKind::WrapLeft),
        Op::WrapShr => ClassifiedOp::Shift(ShiftKind::WrapRight),
        Op::ExactShl => ClassifiedOp::Shift(ShiftKind::ExactLeft),
        Op::ExactShr => ClassifiedOp::Shift(ShiftKind::ExactRight),
        Op::ExactAdd => ClassifiedOp::Arith(ArithKind::ExactAdd),
        Op::WrappingAdd => ClassifiedOp::Arith(ArithKind::WrappingAdd),
        Op::SatAdd => ClassifiedOp::Arith(ArithKind::SatAdd),
        Op::ExactSub => ClassifiedOp::Arith(ArithKind::ExactSub),
        Op::WrappingSub => ClassifiedOp::Arith(ArithKind::WrappingSub),
        Op::SatSub => ClassifiedOp::Arith(ArithKind::SatSub),
        Op::ExactMul => ClassifiedOp::Arith(ArithKind::ExactMul),
        Op::WrappingMul => ClassifiedOp::Arith(ArithKind::WrappingMul),
        Op::SatMul => ClassifiedOp::Arith(ArithKind::SatMul),
        Op::ExactDiv => ClassifiedOp::Arith(ArithKind::ExactDiv),
        Op::WrappingDiv => ClassifiedOp::Arith(ArithKind::WrappingDiv),
        Op::SatDiv => ClassifiedOp::Arith(ArithKind::SatDiv),
        Op::ExactRem => ClassifiedOp::Arith(ArithKind::ExactRem),
        Op::WrappingRem => ClassifiedOp::Arith(ArithKind::WrappingRem),
        Op::SatRem => ClassifiedOp::Arith(ArithKind::SatRem),
    };
    match classified {
        ClassifiedOp::Bitwise(kind) => {
            let expected = ScalarType::Integer(scalar_type);
            if scalar_type.bits().is_none()
                || left.scalar_type() != expected
                || right.scalar_type() != expected
            {
                return Err(malformed());
            }
            if let (Integer { value: lv, .. }, Integer { value: rv, .. }) = (left, right) {
                let value = match kind {
                    BitwiseKind::And => scalar_type.bitwise_and(*lv, *rv),
                    BitwiseKind::Or => scalar_type.bitwise_or(*lv, *rv),
                    BitwiseKind::Xor => scalar_type.bitwise_xor(*lv, *rv),
                }
                .ok_or_else(malformed)?;
                return Ok(Integer { scalar_type, value });
            }
            let lv = wide_operand(left);
            let rv = wide_operand(right);
            let result = match kind {
                BitwiseKind::And => scalar_type.bitwise_and_big(&lv, &rv),
                BitwiseKind::Or => scalar_type.bitwise_or_big(&lv, &rv),
                BitwiseKind::Xor => scalar_type.bitwise_xor_big(&lv, &rv),
            }
            .ok_or_else(malformed)?;
            TerminalScalarValue::from_integer_big(scalar_type, result).ok_or_else(malformed)
        }
        ClassifiedOp::Shift(kind) => {
            let count_type = right.scalar_type().as_integer().ok_or_else(malformed)?;
            if left.scalar_type() != ScalarType::Integer(scalar_type)
                || !scalar_type.is_computational()
                || !count_type.is_computational()
                || count_type.bits().is_none()
            {
                return Err(malformed());
            }
            let width = scalar_type.bits().ok_or_else(malformed)?;
            if let (Integer { value: lv, .. }, Integer { value: rv, .. }) = (left, right)
                && width <= 128
            {
                let value = match kind {
                    ShiftKind::WrapLeft => scalar_type.wrapping_shift_left(*lv, count_type, *rv),
                    ShiftKind::WrapRight => scalar_type.wrapping_shift_right(*lv, count_type, *rv),
                    ShiftKind::ExactLeft => scalar_type.exact_shift_left(*lv, count_type, *rv),
                    ShiftKind::ExactRight => scalar_type.exact_shift_right(*lv, count_type, *rv),
                }
                .ok_or_else(unrepresentable)?;
                return Ok(Integer { scalar_type, value });
            }
            let lv = wide_operand(left);
            let rv = wide_operand(right);
            let result = match kind {
                ShiftKind::WrapLeft => scalar_type.wrapping_shift_left_big(&lv, count_type, &rv),
                ShiftKind::WrapRight => scalar_type.wrapping_shift_right_big(&lv, count_type, &rv),
                ShiftKind::ExactLeft => scalar_type.exact_shift_left_big(&lv, count_type, &rv),
                ShiftKind::ExactRight => scalar_type.exact_shift_right_big(&lv, count_type, &rv),
            }
            .ok_or_else(unrepresentable)?;
            TerminalScalarValue::from_integer_big(scalar_type, result).ok_or_else(malformed)
        }
        ClassifiedOp::Arith(kind) => {
            let left_type = left.scalar_type().as_integer().ok_or_else(malformed)?;
            let right_type = right.scalar_type().as_integer().ok_or_else(malformed)?;
            let operands_match = match kind {
                ArithKind::ExactAdd => scalar_type.admits_exact_add_operands(left_type, right_type),
                ArithKind::ExactSub => {
                    scalar_type.admits_exact_subtract_operands(left_type, right_type)
                }
                ArithKind::WrappingAdd
                | ArithKind::SatAdd
                | ArithKind::WrappingSub
                | ArithKind::SatSub
                | ArithKind::ExactMul
                | ArithKind::WrappingMul
                | ArithKind::SatMul
                | ArithKind::ExactDiv
                | ArithKind::WrappingDiv
                | ArithKind::SatDiv
                | ArithKind::ExactRem
                | ArithKind::WrappingRem
                | ArithKind::SatRem => left_type == scalar_type && right_type == scalar_type,
            };
            if !operands_match {
                return Err(malformed());
            }
            if let (Integer { value: lv, .. }, Integer { value: rv, .. }) = (left, right)
                && scalar_type.bits().is_some_and(|width| width <= 128)
            {
                let value = match kind {
                    ArithKind::ExactAdd => {
                        scalar_type.exact_add_values(left_type, *lv, right_type, *rv)
                    }
                    ArithKind::WrappingAdd => scalar_type.wrapping_add(*lv, *rv),
                    ArithKind::SatAdd => scalar_type.saturating_add(*lv, *rv),
                    ArithKind::ExactSub => {
                        scalar_type.exact_subtract_values(left_type, *lv, right_type, *rv)
                    }
                    ArithKind::WrappingSub => scalar_type.wrapping_sub(*lv, *rv),
                    ArithKind::SatSub => scalar_type.saturating_sub(*lv, *rv),
                    ArithKind::ExactMul => scalar_type.exact_mul(*lv, *rv),
                    ArithKind::WrappingMul => scalar_type.wrapping_mul(*lv, *rv),
                    ArithKind::SatMul => scalar_type.saturating_mul(*lv, *rv),
                    ArithKind::ExactDiv => scalar_type.exact_div(*lv, *rv),
                    ArithKind::WrappingDiv => scalar_type.wrapping_div(*lv, *rv),
                    ArithKind::SatDiv => scalar_type.saturating_div(*lv, *rv),
                    ArithKind::ExactRem => scalar_type.exact_rem(*lv, *rv),
                    ArithKind::WrappingRem => scalar_type.wrapping_rem(*lv, *rv),
                    ArithKind::SatRem => scalar_type.saturating_rem(*lv, *rv),
                }
                .ok_or_else(unrepresentable)?;
                return Ok(Integer { scalar_type, value });
            }
            let lv = wide_operand(left);
            let rv = wide_operand(right);
            let result = match kind {
                ArithKind::ExactAdd => scalar_type.exact_add_big(left_type, &lv, right_type, &rv),
                ArithKind::WrappingAdd => scalar_type.wrapping_add_big(&lv, &rv),
                ArithKind::SatAdd => scalar_type.saturating_add_big(&lv, &rv),
                ArithKind::ExactSub => scalar_type.exact_sub_big(left_type, &lv, right_type, &rv),
                ArithKind::WrappingSub => scalar_type.wrapping_sub_big(&lv, &rv),
                ArithKind::SatSub => scalar_type.saturating_sub_big(&lv, &rv),
                ArithKind::ExactMul => scalar_type.exact_mul_big(&lv, &rv),
                ArithKind::WrappingMul => scalar_type.wrapping_mul_big(&lv, &rv),
                ArithKind::SatMul => scalar_type.saturating_mul_big(&lv, &rv),
                ArithKind::ExactDiv => scalar_type.exact_div_big(&lv, &rv),
                ArithKind::WrappingDiv => scalar_type.wrapping_div_big(&lv, &rv),
                ArithKind::SatDiv => scalar_type.saturating_div_big(&lv, &rv),
                ArithKind::ExactRem => scalar_type.exact_rem_big(&lv, &rv),
                ArithKind::WrappingRem => scalar_type.wrapping_rem_big(&lv, &rv),
                ArithKind::SatRem => scalar_type.saturating_rem_big(&lv, &rv),
            }
            .ok_or_else(unrepresentable)?;
            TerminalScalarValue::from_integer_big(scalar_type, result).ok_or_else(malformed)
        }
    }
}

pub(crate) fn bitwise_not(
    scalar_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if matches!(operand, TerminalScalarValue::HostAddress { .. }) {
        return Err(host_address_mixed());
    }
    if operand.scalar_type() != ScalarType::Integer(scalar_type) {
        return Err(malformed());
    }
    let width = scalar_type.bits().ok_or_else(malformed)?;
    // Only unsigned complement can set high bits beyond the compact representation.
    if let TerminalScalarValue::Integer { value, .. } = operand
        && (width <= 128 || scalar_type.sign() == IntegerSign::Signed)
    {
        let value = scalar_type.bitwise_not(*value).ok_or_else(malformed)?;
        return Ok(TerminalScalarValue::Integer { scalar_type, value });
    }
    let result = scalar_type
        .bitwise_not_big(&wide_operand(operand))
        .ok_or_else(malformed)?;
    TerminalScalarValue::from_integer_big(scalar_type, result).ok_or_else(malformed)
}

fn cast_integer_value(
    operation: &Operation,
    target_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let widen = matches!(operation.kind, OperationKind::IntegerWiden { .. });
    try_integer_cast(widen, target_type, operand)?
        .ok_or_else(|| TerminalExecution::unrepresentable_result(operation))
}

pub(crate) fn try_integer_cast(
    widen: bool,
    target_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
    let promoted;
    let (source_type, wide) = match operand {
        // A compact unsigned input can require a wide signed result.
        TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(bits),
        } if *bits > i128::MAX as u128
            && target_type.sign() == IntegerSign::Signed
            && !target_type.bits().is_some_and(|width| width <= 128) =>
        {
            promoted = bignum::BigInt::from_u128(*bits);
            (*scalar_type, &promoted)
        }
        TerminalScalarValue::Integer { scalar_type, value } => {
            let converted = if widen {
                scalar_type.widen_value_to(target_type, *value)
            } else {
                scalar_type.exact_cast_value_to(target_type, *value)
            };
            return Ok(converted.map(|value| TerminalScalarValue::Integer {
                scalar_type: target_type,
                value,
            }));
        }
        TerminalScalarValue::WideInteger { scalar_type, value } => (*scalar_type, value.as_ref()),
        TerminalScalarValue::HostAddress { .. } => return Err(host_address_mixed()),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => return Err(malformed()),
    };
    let converted = if widen {
        source_type.widen_big_to(target_type, wide)
    } else {
        source_type.exact_cast_big_to(target_type, wide)
    };
    converted
        .map(|value| {
            TerminalScalarValue::from_integer_big(target_type, value).ok_or_else(malformed)
        })
        .transpose()
}

fn integer_bit_operation(
    operation: ScalarBitOperation,
    scalar_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    use ScalarBitOperation::{CountOnes, LeadingZeros, SwapBytes, TrailingZeros};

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
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => return Err(malformed()),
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
                CountOnes => word.count_ones(),
            })
        }
        Some(64) => {
            let word = u64::try_from(bits).map_err(|_| malformed())?;
            match operation {
                TrailingZeros => u64::from(word.trailing_zeros()),
                LeadingZeros => u64::from(word.leading_zeros()),
                SwapBytes => word.swap_bytes(),
                CountOnes => u64::from(word.count_ones()),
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
    use super::{
        bitwise_not, cast_integer_value, classify_arithmetic_operation, classify_bitwise_operation,
        classify_shift_operation, compare_integer_values, eval_integer_binop,
        host_address_ordering, integer_bit_operation,
    };

    fn integer_arithmetic(
        operation: &Operation,
        scalar_type: IntegerType,
        left: &TerminalScalarValue,
        right: &TerminalScalarValue,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let (binop, obligation) = classify_arithmetic_operation(&operation.kind)?;
        eval_integer_binop(binop, scalar_type, obligation, left, right)
    }

    fn bitwise_binary(
        kind: &OperationKind,
        scalar_type: IntegerType,
        left: &TerminalScalarValue,
        right: &TerminalScalarValue,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let (binop, _, _) = classify_bitwise_operation(kind)?;
        eval_integer_binop(binop, scalar_type, None, left, right)
    }

    fn shift_integer_value(
        operation: &Operation,
        scalar_type: IntegerType,
        left: &TerminalScalarValue,
        right: &TerminalScalarValue,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let (binop, _, _, obligation) = classify_shift_operation(&operation.kind)?;
        eval_integer_binop(binop, scalar_type, obligation, left, right)
    }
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
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: Default::default(),
                secrecy: Default::default(),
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
    fn integer_arithmetic_agrees_across_storage_widths() {
        use OperationKind::*;
        use semantic_vocabulary::IntegerSign::Unsigned;

        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let obligation = ObligationId::new(7).unwrap();
        let cases = [
            (
                ExactIntegerAdd {
                    left,
                    right,
                    obligation,
                },
                22,
            ),
            (WrappingIntegerAdd { left, right }, 22),
            (SaturatingIntegerAdd { left, right }, 22),
            (
                ExactIntegerSubtract {
                    left,
                    right,
                    obligation,
                },
                12,
            ),
            (WrappingIntegerSubtract { left, right }, 12),
            (SaturatingIntegerSubtract { left, right }, 12),
            (
                ExactIntegerMultiply {
                    left,
                    right,
                    obligation,
                },
                85,
            ),
            (WrappingIntegerMultiply { left, right }, 85),
            (SaturatingIntegerMultiply { left, right }, 85),
            (
                ExactIntegerDivide {
                    left,
                    right,
                    obligation,
                },
                3,
            ),
            (
                WrappingIntegerDivide {
                    left,
                    right,
                    obligation,
                },
                3,
            ),
            (
                SaturatingIntegerDivide {
                    left,
                    right,
                    obligation,
                },
                3,
            ),
            (
                ExactIntegerRemainder {
                    left,
                    right,
                    obligation,
                },
                2,
            ),
            (
                WrappingIntegerRemainder {
                    left,
                    right,
                    obligation,
                },
                2,
            ),
            (
                SaturatingIntegerRemainder {
                    left,
                    right,
                    obligation,
                },
                2,
            ),
        ];
        for width in [8, 256] {
            let scalar_type = IntegerType::new(Unsigned, width).unwrap();
            let integer = |bits| TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(bits),
            };
            let calculate = |kind, left: &TerminalScalarValue, right: &TerminalScalarValue| {
                integer_arithmetic(&operation(kind), scalar_type, left, right)
            };
            for (kind, expected) in &cases {
                assert_eq!(
                    calculate(kind.clone(), &integer(17), &integer(5)),
                    Ok(integer(*expected)),
                    "{kind:?} at width {width}"
                );
            }
            let maximum = TerminalScalarValue::from_integer_big(
                scalar_type,
                scalar_type.maximum_big().unwrap(),
            )
            .unwrap();
            assert_eq!(
                calculate(
                    ExactIntegerAdd {
                        left,
                        right,
                        obligation
                    },
                    &maximum,
                    &integer(1)
                ),
                Err(TerminalInterpretError::ScalarObligationViolated { obligation })
            );
            assert_eq!(
                calculate(WrappingIntegerAdd { left, right }, &maximum, &integer(1)),
                Ok(integer(0))
            );
            assert_eq!(
                calculate(SaturatingIntegerAdd { left, right }, &maximum, &integer(1)).unwrap(),
                maximum
            );
            let wrong_type = TerminalScalarValue::Integer {
                scalar_type: IntegerType::width_binder(),
                value: IntegerValue::Unsigned(1),
            };
            assert!(matches!(
                calculate(
                    ExactIntegerAdd {
                        left,
                        right,
                        obligation
                    },
                    &maximum,
                    &wrong_type
                ),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
        }
    }

    #[test]
    fn bitwise_operations_preserve_declared_width_and_sign() {
        use TerminalScalarValue::Integer;
        use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let and = OperationKind::IntegerBitwiseAnd { left, right };
        let or = OperationKind::IntegerBitwiseOr { left, right };
        let xor = OperationKind::IntegerBitwiseXor { left, right };
        for width in [13, 256] {
            let signed = IntegerType::new(Signed, width).unwrap();
            let integer = |bits| Integer {
                scalar_type: signed,
                value: IntegerValue::Signed(bits),
            };
            let combine = |kind| bitwise_binary(kind, signed, &integer(-6), &integer(3));
            assert_eq!(combine(&and), Ok(integer(2)));
            assert_eq!(combine(&or), Ok(integer(-5)));
            assert_eq!(combine(&xor), Ok(integer(-7)));
            assert_eq!(bitwise_not(signed, &integer(-6)), Ok(integer(5)));

            let unsigned = IntegerType::new(Unsigned, width).unwrap();
            let zero = Integer {
                scalar_type: unsigned,
                value: IntegerValue::Unsigned(0),
            };
            let maximum =
                TerminalScalarValue::from_integer_big(unsigned, unsigned.maximum_big().unwrap())
                    .unwrap();
            assert_eq!(bitwise_not(unsigned, &maximum), Ok(zero.clone()));
            assert_eq!(
                bitwise_binary(&xor, unsigned, &maximum, &maximum),
                Ok(zero.clone())
            );
            assert_eq!(
                bitwise_binary(&and, unsigned, &zero, &maximum),
                Ok(zero.clone())
            );
            assert_eq!(bitwise_not(unsigned, &zero).unwrap(), maximum);
            assert_eq!(
                bitwise_binary(&or, unsigned, &maximum, &zero).unwrap(),
                maximum
            );
            assert!(matches!(
                bitwise_binary(&and, unsigned, &zero, &integer(3)),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
        }
        let host = TerminalScalarValue::HostAddress {
            scalar_type: IntegerType::address(64).unwrap(),
            address: 0x7000,
        };
        let word = IntegerType::width_binder();
        assert_eq!(
            bitwise_not(word, &host),
            Err(TerminalInterpretError::HostAddressMixed)
        );
        assert_eq!(
            bitwise_binary(&xor, word, &host, &host),
            Err(TerminalInterpretError::HostAddressMixed)
        );
        let unbounded = IntegerType::unbounded(Signed);
        let one = Integer {
            scalar_type: unbounded,
            value: IntegerValue::Signed(1),
        };
        assert!(matches!(
            bitwise_not(unbounded, &one),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            bitwise_binary(&or, unbounded, &one, &one),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }

    #[test]
    fn integer_shifts_preserve_count_width_and_provenance() {
        use TerminalScalarValue::{HostAddress, Integer};
        use bignum::BigInt;
        use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

        let value = ValueId::new(1).unwrap();
        let count = ValueId::new(2).unwrap();
        let obligation = ObligationId::new(7).unwrap();
        let wrap_left = operation(OperationKind::WrappingIntegerShiftLeft { value, count });
        let wrap_right = operation(OperationKind::WrappingIntegerShiftRight { value, count });
        let exact_left = operation(OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        });
        let exact_right = operation(OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        });
        let word = IntegerType::new(Unsigned, 13).unwrap();
        let unsigned = |bits| Integer {
            scalar_type: word,
            value: IntegerValue::Unsigned(bits),
        };
        let negative = Integer {
            scalar_type: IntegerType::new(Signed, 8).unwrap(),
            value: IntegerValue::Signed(-1),
        };
        let host = HostAddress {
            scalar_type: IntegerType::address(64).unwrap(),
            address: 0x7000,
        };
        let one = unsigned(1);
        for shift in [&wrap_left, &wrap_right, &exact_left, &exact_right] {
            for (input, amount) in [(&host, &one), (&one, &host)] {
                assert_eq!(
                    shift_integer_value(shift, word, input, amount),
                    Err(TerminalInterpretError::HostAddressMixed)
                );
            }
            for invalid in [
                IntegerType::unbounded(Unsigned),
                IntegerType::address(64).unwrap(),
            ] {
                let invalid_count = Integer {
                    scalar_type: invalid,
                    value: IntegerValue::Unsigned(1),
                };
                assert!(matches!(
                    shift_integer_value(shift, word, &one, &invalid_count),
                    Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
                ));
            }
        }
        assert_eq!(
            shift_integer_value(&wrap_left, word, &one, &negative),
            Ok(unsigned(4096))
        );
        assert_eq!(
            shift_integer_value(&wrap_right, word, &unsigned(4096), &negative),
            Ok(unsigned(1))
        );
        assert_eq!(
            shift_integer_value(&exact_left, word, &one, &one),
            Ok(unsigned(2))
        );
        assert_eq!(
            shift_integer_value(&exact_right, word, &unsigned(4096), &one),
            Ok(unsigned(2048))
        );
        let violated = TerminalInterpretError::ScalarObligationViolated { obligation };
        assert_eq!(
            shift_integer_value(&exact_left, word, &unsigned(4096), &one),
            Err(violated.clone())
        );
        assert_eq!(
            shift_integer_value(&exact_right, word, &one, &negative),
            Err(violated.clone())
        );

        let wide = IntegerType::new(Signed, 256).unwrap();
        let power = |exponent| {
            TerminalScalarValue::from_integer_big(wide, BigInt::from_u64(1).shl_bits(exponent))
                .unwrap()
        };
        // 2^200 reduces to 9 modulo 13. Narrowing first would yield zero.
        assert_eq!(
            shift_integer_value(&wrap_left, word, &one, &power(200)),
            Ok(unsigned(512))
        );
        assert_eq!(
            shift_integer_value(&exact_right, word, &one, &power(200)),
            Err(violated)
        );
        assert_eq!(
            shift_integer_value(&exact_right, wide, &power(200), &one),
            Ok(power(199))
        );
    }

    #[test]
    fn integer_casts_preserve_value_and_host_provenance() {
        use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

        let operand = ValueId::new(1).unwrap();
        let obligation = ObligationId::new(7).unwrap();
        let exact = operation(OperationKind::IntegerExactCast {
            operand,
            obligation,
        });
        let widen = operation(OperationKind::IntegerWiden { operand });
        let unsigned = IntegerType::new(Unsigned, 128).unwrap();
        let signed = IntegerType::new(Signed, 256).unwrap();
        let host = TerminalScalarValue::HostAddress {
            scalar_type: IntegerType::address(64).unwrap(),
            address: 0x7000,
        };
        let compact = |bits| TerminalScalarValue::Integer {
            scalar_type: unsigned,
            value: IntegerValue::Unsigned(bits),
        };
        let wide =
            TerminalScalarValue::from_integer_big(signed, bignum::BigInt::from_u128(u128::MAX))
                .unwrap();
        for cast_operation in [&exact, &widen] {
            assert_eq!(
                cast_integer_value(cast_operation, signed, &host),
                Err(TerminalInterpretError::HostAddressMixed)
            );
            assert!(matches!(
                cast_integer_value(
                    cast_operation,
                    signed,
                    &TerminalScalarValue::BooleanBits(
                        false,
                        semantic_vocabulary::BooleanWidth::BYTE
                    )
                ),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
            assert_eq!(
                cast_integer_value(cast_operation, signed, &compact(17)),
                Ok(TerminalScalarValue::Integer {
                    scalar_type: signed,
                    value: IntegerValue::Signed(17),
                })
            );
            assert_eq!(
                cast_integer_value(cast_operation, signed, &compact(u128::MAX)),
                Ok(wide.clone())
            );
            let unbounded = IntegerType::unbounded(Signed);
            let result = cast_integer_value(cast_operation, unbounded, &wide).unwrap();
            assert_eq!(
                result.integer_big(),
                Some((unbounded, bignum::BigInt::from_u128(u128::MAX)))
            );
        }
        assert_eq!(
            cast_integer_value(&exact, unsigned, &wide),
            Ok(compact(u128::MAX))
        );
        assert_eq!(
            cast_integer_value(&exact, IntegerType::new(Signed, 128).unwrap(), &wide),
            Err(TerminalInterpretError::ScalarObligationViolated { obligation })
        );
        assert!(matches!(
            cast_integer_value(&widen, unsigned, &wide),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }

    #[test]
    fn bit_operations_enforce_word_widths() {
        use semantic_vocabulary::IntegerSign::Unsigned;
        use semantic_vocabulary::ScalarBitOperation::{
            CountOnes, LeadingZeros, SwapBytes, TrailingZeros,
        };

        let word = IntegerType::new(Unsigned, 32).unwrap();
        let double_word = IntegerType::new(Unsigned, 64).unwrap();
        let integer = |scalar_type, bits| TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(bits),
        };
        let oversized = integer(word, 1 << 32);
        for operation in [TrailingZeros, LeadingZeros, SwapBytes, CountOnes] {
            assert!(matches!(
                integer_bit_operation(operation, word, &oversized),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
        }
        assert_eq!(
            integer_bit_operation(TrailingZeros, word, &integer(word, 0)),
            Ok(integer(word, 32))
        );
        let high_bit = integer(double_word, 1 << 63);
        assert_eq!(
            integer_bit_operation(LeadingZeros, double_word, &high_bit),
            Ok(integer(double_word, 0))
        );
        assert_eq!(
            integer_bit_operation(SwapBytes, double_word, &high_bit),
            Ok(integer(double_word, 0x80))
        );
        assert_eq!(
            integer_bit_operation(CountOnes, word, &integer(word, 0x0f0f_55aa)),
            Ok(integer(word, 16))
        );
        assert_eq!(
            integer_bit_operation(
                CountOnes,
                double_word,
                &integer(double_word, u128::from(u64::MAX))
            ),
            Ok(integer(double_word, 64))
        );
        assert!(integer_bit_operation(SwapBytes, word, &high_bit).is_err());
        let wide = TerminalScalarValue::WideInteger {
            scalar_type: double_word,
            value: std::sync::Arc::new(bignum::BigInt::from_u64(1).shl_bits(64)),
        };
        assert!(integer_bit_operation(LeadingZeros, double_word, &wide).is_err());
        let host = TerminalScalarValue::HostAddress {
            scalar_type: IntegerType::address(64).unwrap(),
            address: 0x7000,
        };
        assert_eq!(
            integer_bit_operation(SwapBytes, double_word, &host),
            Err(TerminalInterpretError::HostAddressMixed)
        );
    }

    #[test]
    fn integer_comparisons_agree_with_arbitrary_precision_ordering() {
        use bignum::BigInt;
        use semantic_vocabulary::IntegerSign::{Signed, Unsigned};

        let signed = IntegerType::new(Signed, 256).unwrap();
        let unsigned = IntegerType::new(Unsigned, 256).unwrap();
        let high_bit = BigInt::from_u64(1).shl_bits(127);
        let large = BigInt::from_u64(1).shl_bits(200);
        let cases = [
            (IntegerType::new(Signed, 32).unwrap(), BigInt::from_i64(-1)),
            (IntegerType::new(Signed, 32).unwrap(), BigInt::from_i64(10)),
            (
                IntegerType::new(Unsigned, 64).unwrap(),
                BigInt::from_u64(10),
            ),
            (signed, BigInt::from_i128(i128::MIN)),
            (signed, BigInt::from_i128(i128::MAX)),
            (signed, high_bit.clone()),
            (unsigned, high_bit),
            (unsigned, BigInt::from_u128(u128::MAX)),
            (signed, large.negate()),
            (unsigned, large),
        ];
        let cases = cases.map(|(scalar_type, value)| {
            let scalar = TerminalScalarValue::from_integer_big(scalar_type, value.clone()).unwrap();
            (scalar, value)
        });
        for (left_scalar, left) in &cases {
            for (right_scalar, right) in &cases {
                assert_eq!(
                    compare_integer_values(left_scalar, right_scalar),
                    Ok(left.cmp(right)),
                    "{left_scalar:?} compared with {right_scalar:?}"
                );
            }
        }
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
            compare_integer_values(&interpreter(0), &host(0x7000)),
            Ok(std::cmp::Ordering::Less)
        );
        assert_eq!(
            compare_integer_values(&host(0x7001), &interpreter(0x7001)),
            Err(TerminalInterpretError::HostAddressMixed)
        );
        let wide = TerminalScalarValue::WideInteger {
            scalar_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 256).unwrap(),
            value: std::sync::Arc::new(bignum::BigInt::from_u64(1).shl_bits(200)),
        };
        assert!(matches!(
            compare_integer_values(&interpreter(0), &wide),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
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

    #[test]
    fn integer_scalar_type_rejects_non_scalar_operation_result_without_panicking() {
        let mut unit_op = operation(OperationKind::BooleanConstant { value: true });
        unit_op.result = OperationResult::Unit;
        assert!(matches!(
            super::integer_scalar_type(&unit_op),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        let u64_type = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap();
        let mut int_op = operation(OperationKind::BooleanConstant { value: true });
        int_op.result = OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(4).unwrap(),
            scalar_type: ScalarType::Integer(u64_type),
            qualifications: Default::default(),
            secrecy: Default::default(),
        });
        assert_eq!(super::integer_scalar_type(&int_op), Ok(u64_type));
    }
}
