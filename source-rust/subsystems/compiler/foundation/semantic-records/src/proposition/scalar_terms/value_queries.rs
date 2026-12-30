// Type queries (`scalar_type`) and closed-term constant evaluation
// (`integer_value`, `integer_big`, `boolean_value`) for `ScalarTerm`.

use super::{ScalarTerm, ScalarType, Step};
use crate::proposition::{IntegerType, IntegerValue};

// Caps stack recursion before spilling to the cold iterative evaluators so
// shallow constant folding allocates no `Vec`s while deep chains stay stack-safe.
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
            Self::BooleanField { width, .. } => ScalarType::BooleanBits(*width),
            Self::Boolean(_)
            | Self::ByteSequencePredicate { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. } => ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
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
        if let Self::Integer { scalar_type, value } = self {
            Some((*scalar_type, IntegerType::big_from_compact(*value)))
        } else if let Self::WideInteger { scalar_type, value } = self {
            Some((*scalar_type, (**value).clone()))
        } else if let Self::IeeeFloatBits { format, operand } = self
            && let Self::IeeeFloatLiteral(value) = operand.as_ref()
            && value.format() == *format
        {
            Some((
                format.bits_type(),
                bignum::BigInt::from_u128(value.raw_bits()),
            ))
        } else {
            None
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
            } => Self::eval_shift_bounded(
                *value_type,
                *count_type,
                value,
                count,
                next,
                IntegerType::wrapping_shift_left_big,
            ),
            Self::WrappingIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => Self::eval_shift_bounded(
                *value_type,
                *count_type,
                value,
                count,
                next,
                IntegerType::wrapping_shift_right_big,
            ),
            Self::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => Self::eval_shift_bounded(
                *value_type,
                *count_type,
                value,
                count,
                next,
                IntegerType::exact_shift_left_big,
            ),
            Self::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => Self::eval_shift_bounded(
                *value_type,
                *count_type,
                value,
                count,
                next,
                IntegerType::exact_shift_right_big,
            ),
            Self::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::bitwise_and_big,
            ),
            Self::IntegerBitwiseOr {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::bitwise_or_big,
            ),
            Self::IntegerBitwiseXor {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::bitwise_xor_big,
            ),
            Self::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::wrapping_add_big,
            ),
            Self::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::saturating_add_big,
            ),
            Self::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::wrapping_sub_big,
            ),
            Self::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::saturating_sub_big,
            ),
            Self::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::wrapping_mul_big,
            ),
            Self::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::saturating_mul_big,
            ),
            Self::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::exact_mul_big,
            ),
            Self::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::exact_div_big,
            ),
            Self::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::exact_rem_big,
            ),
            Self::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::wrapping_div_big,
            ),
            Self::WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::wrapping_rem_big,
            ),
            Self::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::saturating_div_big,
            ),
            Self::SaturatingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => Self::eval_binary_bounded(
                *scalar_type,
                left,
                right,
                next,
                IntegerType::saturating_rem_big,
            ),
            Self::DeclarationApplication { .. }
            | Self::StructuralRead { .. }
            | Self::IeeeFloatBits { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | crate::scalar_term_leaf_pattern!() => self.integer_leaf(),
        }
    }

    fn eval_shift_bounded(
        value_type: IntegerType,
        count_type: IntegerType,
        value: &Self,
        count: &Self,
        depth: u8,
        evaluate: fn(
            IntegerType,
            &bignum::BigInt,
            IntegerType,
            &bignum::BigInt,
        ) -> Option<bignum::BigInt>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        let (actual_value_type, value) = value.integer_big_bounded(depth)?;
        if actual_value_type != value_type {
            return None;
        }
        let (actual_count_type, count) = count.integer_big_bounded(depth)?;
        if actual_count_type != count_type {
            return None;
        }
        Some((
            value_type,
            evaluate(value_type, &value, count_type, &count)?,
        ))
    }

    fn eval_binary_bounded(
        scalar_type: IntegerType,
        left: &Self,
        right: &Self,
        depth: u8,
        evaluate: fn(IntegerType, &bignum::BigInt, &bignum::BigInt) -> Option<bignum::BigInt>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        let (left_type, left) = left.integer_big_bounded(depth)?;
        if left_type != scalar_type {
            return None;
        }
        let (right_type, right) = right.integer_big_bounded(depth)?;
        if right_type != scalar_type {
            return None;
        }
        Some((scalar_type, evaluate(scalar_type, &left, &right)?))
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
                    Self::DeclarationApplication { .. }
                    | Self::StructuralRead { .. }
                    | Self::IeeeFloatBits { .. }
                    | Self::BooleanNot { .. }
                    | Self::BooleanEqual { .. }
                    | Self::IntegerEqual { .. }
                    | Self::IntegerLessThan { .. }
                    | Self::IntegerLessOrEqual { .. }
                    | crate::scalar_term_leaf_pattern!() => next = Some(Step::Finalize(term)),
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
            Self::WrappingIntegerAdd { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::wrapping_add_big)
            }
            Self::SaturatingIntegerAdd { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::saturating_add_big)
            }
            Self::WrappingIntegerSubtract { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::wrapping_sub_big)
            }
            Self::SaturatingIntegerSubtract { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::saturating_sub_big)
            }
            Self::WrappingIntegerMultiply { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::wrapping_mul_big)
            }
            Self::SaturatingIntegerMultiply { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::saturating_mul_big)
            }
            Self::IntegerBitwiseAnd { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::bitwise_and_big)
            }
            Self::IntegerBitwiseOr { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::bitwise_or_big)
            }
            Self::IntegerBitwiseXor { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::bitwise_xor_big)
            }
            Self::WrappingIntegerShiftLeft {
                value_type,
                count_type,
                ..
            } => Self::pop_eval_shift(
                operands,
                *value_type,
                *count_type,
                IntegerType::wrapping_shift_left_big,
            ),
            Self::WrappingIntegerShiftRight {
                value_type,
                count_type,
                ..
            } => Self::pop_eval_shift(
                operands,
                *value_type,
                *count_type,
                IntegerType::wrapping_shift_right_big,
            ),
            Self::ExactIntegerShiftLeft {
                value_type,
                count_type,
                ..
            } => Self::pop_eval_shift(
                operands,
                *value_type,
                *count_type,
                IntegerType::exact_shift_left_big,
            ),
            Self::ExactIntegerShiftRight {
                value_type,
                count_type,
                ..
            } => Self::pop_eval_shift(
                operands,
                *value_type,
                *count_type,
                IntegerType::exact_shift_right_big,
            ),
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
            Self::ExactIntegerMultiply { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::exact_mul_big)
            }
            Self::ExactIntegerDivide { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::exact_div_big)
            }
            Self::ExactIntegerRemainder { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::exact_rem_big)
            }
            Self::WrappingIntegerDivide { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::wrapping_div_big)
            }
            Self::WrappingIntegerRemainder { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::wrapping_rem_big)
            }
            Self::SaturatingIntegerDivide { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::saturating_div_big)
            }
            Self::SaturatingIntegerRemainder { scalar_type, .. } => {
                Self::pop_eval_binary(operands, *scalar_type, IntegerType::saturating_rem_big)
            }
            Self::DeclarationApplication { .. }
            | Self::StructuralRead { .. }
            | Self::IeeeFloatBits { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | crate::scalar_term_leaf_pattern!() => self.integer_leaf(),
        }
    }

    fn pop_eval_binary(
        operands: &mut Vec<Option<(IntegerType, bignum::BigInt)>>,
        scalar_type: IntegerType,
        evaluate: fn(IntegerType, &bignum::BigInt, &bignum::BigInt) -> Option<bignum::BigInt>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        let (left, right) = Self::pop_typed_integer_operands(operands, scalar_type)?;
        Some((scalar_type, evaluate(scalar_type, &left, &right)?))
    }

    fn pop_eval_shift(
        operands: &mut Vec<Option<(IntegerType, bignum::BigInt)>>,
        value_type: IntegerType,
        count_type: IntegerType,
        evaluate: fn(
            IntegerType,
            &bignum::BigInt,
            IntegerType,
            &bignum::BigInt,
        ) -> Option<bignum::BigInt>,
    ) -> Option<(IntegerType, bignum::BigInt)> {
        let count_slot = operands.pop().flatten();
        let value_slot = operands.pop().flatten();
        let (actual_count_type, count) = count_slot?;
        let (actual_value_type, value) = value_slot?;
        if actual_value_type != value_type || actual_count_type != count_type {
            return None;
        }
        Some((
            value_type,
            evaluate(value_type, &value, count_type, &count)?,
        ))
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

    fn integer_comparison_value(&self) -> Option<bool> {
        if let Self::IntegerEqual {
            scalar_type,
            left,
            right,
        } = self
        {
            Some(left.compare_integer(*scalar_type, right)?.is_eq())
        } else if let Self::IntegerLessThan {
            scalar_type,
            left,
            right,
        } = self
        {
            Some(left.compare_integer(*scalar_type, right)?.is_lt())
        } else if let Self::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } = self
        {
            Some(!left.compare_integer(*scalar_type, right)?.is_gt())
        } else {
            None
        }
    }

    // Compact literals compare directly. Other expressions keep their
    // mathematical values even when the host cannot store them in IntegerValue.
    fn compare_integer(&self, carrier: IntegerType, right: &Self) -> Option<std::cmp::Ordering> {
        match (self, right) {
            (
                Self::Integer { scalar_type, value },
                Self::Integer {
                    scalar_type: right_type,
                    value: other,
                },
            ) => {
                (*scalar_type == carrier).then_some(())?;
                carrier.compare_with(*value, *right_type, *other)
            }
            _ => {
                let (left_type, left) = self.comparison_operand()?;
                (left_type == carrier).then_some(())?;
                let (right_type, right) = right.comparison_operand()?;
                left_type.compare_big_with(&left, right_type, &right)
            }
        }
    }

    // Borrow `WideInteger` directly to avoid cloning multi-limb `BigInt`s on
    // comparisons, and reject unadmitted compact literals up front before
    // falling back to full evaluation.
    fn comparison_operand(&self) -> Option<(IntegerType, std::borrow::Cow<'_, bignum::BigInt>)> {
        use std::borrow::Cow;
        if let Self::WideInteger { scalar_type, value } = self {
            Some((*scalar_type, Cow::Borrowed(value)))
        } else if let Self::Integer { scalar_type, value } = self
            && !scalar_type.admits(*value)
        {
            None
        } else {
            self.integer_big()
                .map(|(carrier, value)| (carrier, Cow::Owned(value)))
        }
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
        if let Self::Boolean(value) = self {
            Some(*value)
        } else if let Self::BooleanNot { operand } = self {
            Some(!operand.boolean_value_bounded(next)?)
        } else if let Self::BooleanEqual { left, right } = self {
            let left = left.boolean_value_bounded(next)?;
            let right = right.boolean_value_bounded(next)?;
            Some(left == right)
        } else {
            self.integer_comparison_value()
        }
    }

    #[cold]
    fn boolean_value_iterative(&self) -> Option<bool> {
        let mut pending = Vec::new();
        let mut values = Vec::new();
        let mut next = Some(Step::Visit(self));
        while let Some(step) = next.take().or_else(|| pending.pop()) {
            match step {
                Step::Visit(term) => {
                    if let Self::BooleanNot { operand } = term {
                        pending.push(Step::Finalize(term));
                        next = Some(Step::Visit(operand));
                    } else if let Self::BooleanEqual { left, right } = term {
                        pending.push(Step::Finalize(term));
                        pending.push(Step::Visit(right));
                        next = Some(Step::Visit(left));
                    } else {
                        next = Some(Step::Finalize(term));
                    }
                }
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
        if let Self::Boolean(value) = self {
            Some(*value)
        } else if matches!(self, Self::BooleanNot { .. }) {
            Some(!operands.pop().flatten()?)
        } else if matches!(self, Self::BooleanEqual { .. }) {
            let right = operands.pop().flatten();
            let left = operands.pop().flatten();
            Some(left? == right?)
        } else {
            self.integer_comparison_value()
        }
    }
}
