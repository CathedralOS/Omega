use super::{ScalarTerm, ScalarType, Step};
use crate::proposition::{IntegerType, IntegerValue};

const INLINE_QUERY_DEPTH: u8 = 32;

impl ScalarTerm {
    #[inline]
    pub fn scalar_type(&self) -> ScalarType {
        match self {
            Self::Application { scalar_type, .. }
            | Self::DeclarationApplication { scalar_type, .. } => *scalar_type,
            Self::IeeeFloatLiteral(value) => ScalarType::IeeeFloat(value.format()),
            Self::IeeeFloatField { format, .. } => ScalarType::IeeeFloat(*format),
            Self::Value { scalar_type, .. } | Self::StructuralRead { scalar_type, .. } => {
                *scalar_type
            }
            Self::IntegerField { scalar_type, .. } | Self::ViewExtent { scalar_type, .. } => {
                ScalarType::Integer(*scalar_type)
            }
            Self::Boolean(_)
            | Self::BooleanField { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. } => ScalarType::Boolean,
            Self::Integer { scalar_type, .. }
            | Self::WideInteger { scalar_type, .. }
            | Self::IntegerBitwiseNot { scalar_type, .. }
            | Self::IntegerBitwiseAnd { scalar_type, .. }
            | Self::IntegerBitwiseOr { scalar_type, .. }
            | Self::IntegerBitwiseXor { scalar_type, .. }
            | Self::ExactIntegerAdd { scalar_type, .. }
            | Self::ExactIntegerSubtract { scalar_type, .. }
            | Self::ExactIntegerMultiply { scalar_type, .. }
            | Self::ExactIntegerDivide { scalar_type, .. }
            | Self::ExactIntegerRemainder { scalar_type, .. }
            | Self::WrappingIntegerDivide { scalar_type, .. }
            | Self::WrappingIntegerRemainder { scalar_type, .. }
            | Self::SaturatingIntegerDivide { scalar_type, .. }
            | Self::SaturatingIntegerRemainder { scalar_type, .. }
            | Self::WrappingIntegerAdd { scalar_type, .. }
            | Self::SaturatingIntegerAdd { scalar_type, .. }
            | Self::WrappingIntegerSubtract { scalar_type, .. }
            | Self::SaturatingIntegerSubtract { scalar_type, .. }
            | Self::WrappingIntegerMultiply { scalar_type, .. }
            | Self::SaturatingIntegerMultiply { scalar_type, .. } => {
                ScalarType::Integer(*scalar_type)
            }
            Self::IntegerWiden { target_type, .. } | Self::IntegerExactCast { target_type, .. } => {
                ScalarType::Integer(*target_type)
            }
            Self::IeeeFloatBits { format, .. } => ScalarType::Integer(format.bits_type()),
            Self::WrappingIntegerShiftLeft { value_type, .. }
            | Self::WrappingIntegerShiftRight { value_type, .. }
            | Self::ExactIntegerShiftLeft { value_type, .. }
            | Self::ExactIntegerShiftRight { value_type, .. } => ScalarType::Integer(*value_type),
        }
    }

    pub fn integer_value(&self) -> Option<(IntegerType, IntegerValue)> {
        if let Self::Integer { scalar_type, value } = self {
            return Some((*scalar_type, *value));
        }
        let (scalar_type, value) = self.integer_big()?;
        Some((scalar_type, scalar_type.compact_literal(&value)?))
    }

    #[inline]
    pub fn integer_big(&self) -> Option<(IntegerType, bignum::BigInt)> {
        self.integer_big_bounded(INLINE_QUERY_DEPTH)
    }

    // A retained projection can acquire a literal operand through structural
    // substitution. Its operand is a float, so neither integer traversal
    // should visit it as an integer subexpression.
    fn integer_leaf(&self) -> Option<(IntegerType, bignum::BigInt)> {
        match self {
            Self::Integer { scalar_type, value } => {
                Some((*scalar_type, IntegerType::big_from_compact(*value)))
            }
            Self::WideInteger { scalar_type, value } => Some((*scalar_type, (**value).clone())),
            Self::IeeeFloatBits { format, operand } => match operand.as_ref() {
                Self::IeeeFloatLiteral(value) if value.format() == *format => Some((
                    format.bits_type(),
                    bignum::BigInt::from_u128(value.raw_bits()),
                )),
                _ => None,
            },
            _ => None,
        }
    }

    fn integer_big_bounded(&self, depth: u8) -> Option<(IntegerType, bignum::BigInt)> {
        if depth == 0 {
            return self.integer_big_iterative();
        }
        let next = depth - 1;
        match self {
            Self::IntegerBitwiseNot {
                scalar_type,
                operand,
            } => {
                let (operand_type, operand) = operand.integer_big_bounded(next)?;
                if operand_type != *scalar_type {
                    return None;
                }
                Some((*scalar_type, scalar_type.bitwise_not_big(&operand)?))
            }
            Self::IntegerWiden {
                source_type,
                target_type,
                operand,
            } => {
                let (operand_type, operand) = operand.integer_big_bounded(next)?;
                if operand_type != *source_type || !source_type.can_widen_to(*target_type) {
                    return None;
                }
                Some((
                    *target_type,
                    source_type.widen_big_to(*target_type, &operand)?,
                ))
            }
            Self::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => {
                let (operand_type, operand) = operand.integer_big_bounded(next)?;
                if operand_type != *source_type || !source_type.can_exact_cast_to(*target_type) {
                    return None;
                }
                Some((
                    *target_type,
                    source_type.exact_cast_big_to(*target_type, &operand)?,
                ))
            }
            Self::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_big_bounded(next)?;
                let (right_type, right) = right.integer_big_bounded(next)?;
                Some((
                    *scalar_type,
                    scalar_type.exact_add_big(left_type, &left, right_type, &right)?,
                ))
            }
            Self::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_big_bounded(next)?;
                let (right_type, right) = right.integer_big_bounded(next)?;
                Some((
                    *scalar_type,
                    scalar_type.exact_sub_big(left_type, &left, right_type, &right)?,
                ))
            }
            Self::WrappingIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            }
            | Self::WrappingIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            }
            | Self::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            }
            | Self::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => {
                let (actual_value_type, value) = value.integer_big_bounded(next)?;
                if actual_value_type != *value_type {
                    return None;
                }
                let (actual_count_type, count) = count.integer_big_bounded(next)?;
                if actual_count_type != *count_type {
                    return None;
                }
                let result = match self {
                    Self::WrappingIntegerShiftLeft { .. } => {
                        value_type.wrapping_shift_left_big(&value, *count_type, &count)?
                    }
                    Self::WrappingIntegerShiftRight { .. } => {
                        value_type.wrapping_shift_right_big(&value, *count_type, &count)?
                    }
                    Self::ExactIntegerShiftLeft { .. } => {
                        value_type.exact_shift_left_big(&value, *count_type, &count)?
                    }
                    Self::ExactIntegerShiftRight { .. } => {
                        value_type.exact_shift_right_big(&value, *count_type, &count)?
                    }
                    _ => unreachable!(),
                };
                Some((*value_type, result))
            }
            Self::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            }
            | Self::IntegerBitwiseOr {
                scalar_type,
                left,
                right,
            }
            | Self::IntegerBitwiseXor {
                scalar_type,
                left,
                right,
            }
            | Self::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | Self::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | Self::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | Self::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | Self::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | Self::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | Self::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | Self::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | Self::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | Self::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | Self::WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | Self::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | Self::SaturatingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_big_bounded(next)?;
                if left_type != *scalar_type {
                    return None;
                }
                let (right_type, right) = right.integer_big_bounded(next)?;
                if right_type != *scalar_type {
                    return None;
                }
                let value = match self {
                    Self::IntegerBitwiseAnd { .. } => scalar_type.bitwise_and_big(&left, &right)?,
                    Self::IntegerBitwiseOr { .. } => scalar_type.bitwise_or_big(&left, &right)?,
                    Self::IntegerBitwiseXor { .. } => scalar_type.bitwise_xor_big(&left, &right)?,
                    Self::WrappingIntegerAdd { .. } => {
                        scalar_type.wrapping_add_big(&left, &right)?
                    }
                    Self::SaturatingIntegerAdd { .. } => {
                        scalar_type.saturating_add_big(&left, &right)?
                    }
                    Self::WrappingIntegerSubtract { .. } => {
                        scalar_type.wrapping_sub_big(&left, &right)?
                    }
                    Self::SaturatingIntegerSubtract { .. } => {
                        scalar_type.saturating_sub_big(&left, &right)?
                    }
                    Self::WrappingIntegerMultiply { .. } => {
                        scalar_type.wrapping_mul_big(&left, &right)?
                    }
                    Self::SaturatingIntegerMultiply { .. } => {
                        scalar_type.saturating_mul_big(&left, &right)?
                    }
                    Self::ExactIntegerMultiply { .. } => {
                        scalar_type.exact_mul_big(&left, &right)?
                    }
                    Self::ExactIntegerDivide { .. } => scalar_type.exact_div_big(&left, &right)?,
                    Self::ExactIntegerRemainder { .. } => {
                        scalar_type.exact_rem_big(&left, &right)?
                    }
                    Self::WrappingIntegerDivide { .. } => {
                        scalar_type.wrapping_div_big(&left, &right)?
                    }
                    Self::WrappingIntegerRemainder { .. } => {
                        scalar_type.wrapping_rem_big(&left, &right)?
                    }
                    Self::SaturatingIntegerDivide { .. } => {
                        scalar_type.saturating_div_big(&left, &right)?
                    }
                    Self::SaturatingIntegerRemainder { .. } => {
                        scalar_type.saturating_rem_big(&left, &right)?
                    }
                    _ => unreachable!(),
                };
                Some((*scalar_type, value))
            }
            _ => self.integer_leaf(),
        }
    }

    #[cold]
    fn integer_big_iterative(&self) -> Option<(IntegerType, bignum::BigInt)> {
        let mut pending = Vec::new();
        let mut values = Vec::new();
        let mut next = Some(Step::Visit(self));
        while let Some(step) = next.take().or_else(|| pending.pop()) {
            match step {
                Step::Visit(term) => match term {
                    Self::IntegerBitwiseNot { operand, .. }
                    | Self::IntegerWiden { operand, .. }
                    | Self::IntegerExactCast { operand, .. } => {
                        pending.push(Step::Finalize(term));
                        next = Some(Step::Visit(operand));
                    }
                    Self::WrappingIntegerShiftLeft { value, count, .. }
                    | Self::WrappingIntegerShiftRight { value, count, .. }
                    | Self::ExactIntegerShiftLeft { value, count, .. }
                    | Self::ExactIntegerShiftRight { value, count, .. } => {
                        pending.push(Step::Finalize(term));
                        pending.push(Step::Visit(count));
                        next = Some(Step::Visit(value));
                    }
                    Self::IntegerBitwiseAnd { left, right, .. }
                    | Self::IntegerBitwiseOr { left, right, .. }
                    | Self::IntegerBitwiseXor { left, right, .. }
                    | Self::ExactIntegerAdd { left, right, .. }
                    | Self::ExactIntegerSubtract { left, right, .. }
                    | Self::ExactIntegerMultiply { left, right, .. }
                    | Self::ExactIntegerDivide { left, right, .. }
                    | Self::ExactIntegerRemainder { left, right, .. }
                    | Self::WrappingIntegerDivide { left, right, .. }
                    | Self::WrappingIntegerRemainder { left, right, .. }
                    | Self::SaturatingIntegerDivide { left, right, .. }
                    | Self::SaturatingIntegerRemainder { left, right, .. }
                    | Self::WrappingIntegerAdd { left, right, .. }
                    | Self::SaturatingIntegerAdd { left, right, .. }
                    | Self::WrappingIntegerSubtract { left, right, .. }
                    | Self::SaturatingIntegerSubtract { left, right, .. }
                    | Self::WrappingIntegerMultiply { left, right, .. }
                    | Self::SaturatingIntegerMultiply { left, right, .. } => {
                        pending.push(Step::Finalize(term));
                        pending.push(Step::Visit(right));
                        next = Some(Step::Visit(left));
                    }
                    _ => next = Some(Step::Finalize(term)),
                },
                Step::Finalize(term) => {
                    let value = term.integer_big_after_operands(&mut values);
                    if pending.is_empty() {
                        debug_assert!(values.is_empty());
                        return value;
                    }
                    values.push(value);
                }
            }
        }
        unreachable!("the root's step returns its value")
    }

    fn integer_big_after_operands(
        &self,
        operands: &mut Vec<Option<(IntegerType, bignum::BigInt)>>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        match self {
            Self::IntegerBitwiseNot { scalar_type, .. } => {
                let (operand_type, operand) = Self::pop_integer_operand(operands)?;
                if operand_type != *scalar_type {
                    return None;
                }
                Some((*scalar_type, scalar_type.bitwise_not_big(&operand)?))
            }
            Self::IntegerWiden {
                source_type,
                target_type,
                ..
            } => {
                let (operand_type, operand) = Self::pop_integer_operand(operands)?;
                if operand_type != *source_type || !source_type.can_widen_to(*target_type) {
                    return None;
                }
                Some((
                    *target_type,
                    source_type.widen_big_to(*target_type, &operand)?,
                ))
            }
            Self::IntegerExactCast {
                source_type,
                target_type,
                ..
            } => {
                let (operand_type, operand) = Self::pop_integer_operand(operands)?;
                if operand_type != *source_type || !source_type.can_exact_cast_to(*target_type) {
                    return None;
                }
                Some((
                    *target_type,
                    source_type.exact_cast_big_to(*target_type, &operand)?,
                ))
            }
            Self::WrappingIntegerAdd { scalar_type, .. }
            | Self::SaturatingIntegerAdd { scalar_type, .. }
            | Self::WrappingIntegerSubtract { scalar_type, .. }
            | Self::SaturatingIntegerSubtract { scalar_type, .. }
            | Self::WrappingIntegerMultiply { scalar_type, .. }
            | Self::SaturatingIntegerMultiply { scalar_type, .. } => {
                let (left, right) = Self::pop_typed_integer_operands(operands, *scalar_type)?;
                let value = match self {
                    Self::WrappingIntegerAdd { .. } => {
                        scalar_type.wrapping_add_big(&left, &right)?
                    }
                    Self::SaturatingIntegerAdd { .. } => {
                        scalar_type.saturating_add_big(&left, &right)?
                    }
                    Self::WrappingIntegerSubtract { .. } => {
                        scalar_type.wrapping_sub_big(&left, &right)?
                    }
                    Self::SaturatingIntegerSubtract { .. } => {
                        scalar_type.saturating_sub_big(&left, &right)?
                    }
                    Self::WrappingIntegerMultiply { .. } => {
                        scalar_type.wrapping_mul_big(&left, &right)?
                    }
                    Self::SaturatingIntegerMultiply { .. } => {
                        scalar_type.saturating_mul_big(&left, &right)?
                    }
                    _ => unreachable!(),
                };
                Some((*scalar_type, value))
            }
            Self::IntegerBitwiseAnd { scalar_type, .. }
            | Self::IntegerBitwiseOr { scalar_type, .. }
            | Self::IntegerBitwiseXor { scalar_type, .. } => {
                let (left, right) = Self::pop_typed_integer_operands(operands, *scalar_type)?;
                let value = match self {
                    Self::IntegerBitwiseAnd { .. } => scalar_type.bitwise_and_big(&left, &right)?,
                    Self::IntegerBitwiseOr { .. } => scalar_type.bitwise_or_big(&left, &right)?,
                    Self::IntegerBitwiseXor { .. } => scalar_type.bitwise_xor_big(&left, &right)?,
                    _ => unreachable!(),
                };
                Some((*scalar_type, value))
            }
            Self::WrappingIntegerShiftLeft {
                value_type,
                count_type,
                ..
            }
            | Self::WrappingIntegerShiftRight {
                value_type,
                count_type,
                ..
            }
            | Self::ExactIntegerShiftLeft {
                value_type,
                count_type,
                ..
            }
            | Self::ExactIntegerShiftRight {
                value_type,
                count_type,
                ..
            } => {
                let count_slot = operands.pop().flatten();
                let value_slot = operands.pop().flatten();
                let (actual_count_type, count) = count_slot?;
                let (actual_value_type, value) = value_slot?;
                if actual_value_type != *value_type || actual_count_type != *count_type {
                    return None;
                }
                let result = match self {
                    Self::WrappingIntegerShiftLeft { .. } => {
                        value_type.wrapping_shift_left_big(&value, *count_type, &count)?
                    }
                    Self::WrappingIntegerShiftRight { .. } => {
                        value_type.wrapping_shift_right_big(&value, *count_type, &count)?
                    }
                    Self::ExactIntegerShiftLeft { .. } => {
                        value_type.exact_shift_left_big(&value, *count_type, &count)?
                    }
                    Self::ExactIntegerShiftRight { .. } => {
                        value_type.exact_shift_right_big(&value, *count_type, &count)?
                    }
                    _ => unreachable!(),
                };
                Some((*value_type, result))
            }
            Self::ExactIntegerAdd { scalar_type, .. }
            | Self::ExactIntegerSubtract { scalar_type, .. } => {
                let right = operands.pop().flatten();
                let left = operands.pop().flatten();
                let (left_type, left) = left?;
                let (right_type, right) = right?;
                let value = if matches!(self, Self::ExactIntegerAdd { .. }) {
                    scalar_type.exact_add_big(left_type, &left, right_type, &right)?
                } else {
                    scalar_type.exact_sub_big(left_type, &left, right_type, &right)?
                };
                Some((*scalar_type, value))
            }
            Self::ExactIntegerMultiply { scalar_type, .. }
            | Self::ExactIntegerDivide { scalar_type, .. }
            | Self::ExactIntegerRemainder { scalar_type, .. }
            | Self::WrappingIntegerDivide { scalar_type, .. }
            | Self::WrappingIntegerRemainder { scalar_type, .. }
            | Self::SaturatingIntegerDivide { scalar_type, .. }
            | Self::SaturatingIntegerRemainder { scalar_type, .. } => {
                let (left, right) = Self::pop_typed_integer_operands(operands, *scalar_type)?;
                let value = match self {
                    Self::ExactIntegerMultiply { .. } => {
                        scalar_type.exact_mul_big(&left, &right)?
                    }
                    Self::ExactIntegerDivide { .. } => scalar_type.exact_div_big(&left, &right)?,
                    Self::ExactIntegerRemainder { .. } => {
                        scalar_type.exact_rem_big(&left, &right)?
                    }
                    Self::WrappingIntegerDivide { .. } => {
                        scalar_type.wrapping_div_big(&left, &right)?
                    }
                    Self::WrappingIntegerRemainder { .. } => {
                        scalar_type.wrapping_rem_big(&left, &right)?
                    }
                    Self::SaturatingIntegerDivide { .. } => {
                        scalar_type.saturating_div_big(&left, &right)?
                    }
                    Self::SaturatingIntegerRemainder { .. } => {
                        scalar_type.saturating_rem_big(&left, &right)?
                    }
                    _ => unreachable!(),
                };
                Some((*scalar_type, value))
            }
            _ => self.integer_leaf(),
        }
    }

    fn pop_integer_operand(
        operands: &mut Vec<Option<(IntegerType, bignum::BigInt)>>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        operands.pop().flatten()
    }

    fn pop_typed_integer_operands(
        operands: &mut Vec<Option<(IntegerType, bignum::BigInt)>>,
        scalar_type: IntegerType,
    ) -> Option<(bignum::BigInt, bignum::BigInt)> {
        let right = operands.pop().flatten();
        let left = operands.pop().flatten();
        let (right_type, right) = right?;
        let (left_type, left) = left?;
        if left_type != scalar_type || right_type != scalar_type {
            return None;
        }
        Some((left, right))
    }

    #[inline]
    pub fn boolean_value(&self) -> Option<bool> {
        self.boolean_value_bounded(INLINE_QUERY_DEPTH)
    }

    fn boolean_value_bounded(&self, depth: u8) -> Option<bool> {
        if depth == 0 {
            return self.boolean_value_iterative();
        }
        let next = depth - 1;
        match self {
            Self::Boolean(value) => Some(*value),
            Self::BooleanNot { operand } => Some(!operand.boolean_value_bounded(next)?),
            Self::BooleanEqual { left, right } => {
                let left = left.boolean_value_bounded(next)?;
                let right = right.boolean_value_bounded(next)?;
                Some(left == right)
            }
            Self::IntegerEqual {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                if left_type != *scalar_type {
                    return None;
                }
                let (right_type, right) = right.integer_value()?;
                Some(left_type.compare_with(left, right_type, right)?.is_eq())
            }
            Self::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                if left_type != *scalar_type {
                    return None;
                }
                let (right_type, right) = right.integer_value()?;
                Some(left_type.compare_with(left, right_type, right)?.is_lt())
            }
            Self::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                if left_type != *scalar_type {
                    return None;
                }
                let (right_type, right) = right.integer_value()?;
                Some(!left_type.compare_with(left, right_type, right)?.is_gt())
            }
            _ => None,
        }
    }

    #[cold]
    fn boolean_value_iterative(&self) -> Option<bool> {
        let mut pending = Vec::new();
        let mut values = Vec::new();
        let mut next = Some(Step::Visit(self));
        while let Some(step) = next.take().or_else(|| pending.pop()) {
            match step {
                Step::Visit(term) => match term {
                    Self::BooleanNot { operand } => {
                        pending.push(Step::Finalize(term));
                        next = Some(Step::Visit(operand));
                    }
                    Self::BooleanEqual { left, right } => {
                        pending.push(Step::Finalize(term));
                        pending.push(Step::Visit(right));
                        next = Some(Step::Visit(left));
                    }
                    _ => next = Some(Step::Finalize(term)),
                },
                Step::Finalize(term) => {
                    let value = term.boolean_value_after_operands(&mut values);
                    if pending.is_empty() {
                        debug_assert!(values.is_empty());
                        return value;
                    }
                    values.push(value);
                }
            }
        }
        unreachable!("the root's step returns its value")
    }

    fn boolean_value_after_operands(&self, operands: &mut Vec<Option<bool>>) -> Option<bool> {
        match self {
            Self::Boolean(value) => Some(*value),
            Self::BooleanNot { .. } => Some(!operands.pop().flatten()?),
            Self::BooleanEqual { .. } => {
                let right = operands.pop().flatten();
                let left = operands.pop().flatten();
                Some(left? == right?)
            }
            Self::IntegerEqual {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                let (right_type, right) = right.integer_value()?;
                (left_type == *scalar_type).then_some(())?;
                Some(left_type.compare_with(left, right_type, right)?.is_eq())
            }
            Self::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                let (right_type, right) = right.integer_value()?;
                if left_type != *scalar_type {
                    return None;
                }
                Some(left_type.compare_with(left, right_type, right)?.is_lt())
            }
            Self::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => {
                let (left_type, left) = left.integer_value()?;
                let (right_type, right) = right.integer_value()?;
                if left_type != *scalar_type {
                    return None;
                }
                Some(!left_type.compare_with(left, right_type, right)?.is_gt())
            }
            _ => None,
        }
    }
}
