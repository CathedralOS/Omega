/*
We define `ScalarType`, `ScalarTerm`, IEEE-754 float and byte-sequence
structural fields, canonical structural paths, and the validation (`validation`)
and value-reference query (`value_queries`) passes over scalar terms.
*/

use crate::proposition::{
    IntegerMathTerm, IntegerType, IntegerValue, Proposition, PropositionError,
};
use crate::{ByteSequencePredicate, PlaceId, StructuralCaseId, StructuralFieldId, ValueId};

mod validation {
    use super::{
        ScalarTerm, ScalarType, Step, validate_exact_integer_operands,
        validate_integer_comparison_operands, validate_integer_operands,
        validate_integer_shift_operands, validate_word_operands,
    };
    use crate::proposition::{IntegerType, PropositionError};

    impl ScalarTerm {
        pub fn validate(&self) -> Result<(), PropositionError> {
            // A term without operands is finalized as soon as it is visited,
            // so a value or literal validates without allocating a stack.
            let mut pending = Vec::new();
            let mut operands = Vec::new();
            let mut next = Some(Step::Visit(self));
            while let Some(step) = next.take().or_else(|| pending.pop()) {
                match step {
                    Step::Visit(term) => {
                        term.append_operands(&mut operands);
                        if operands.is_empty() {
                            term.validate_after_operands()?;
                            continue;
                        }
                        pending.push(Step::Finalize(term));
                        pending.extend(operands.drain(..).rev().map(Step::Visit));
                    }
                    Step::Finalize(term) => term.validate_after_operands()?,
                }
            }
            Ok(())
        }

        /// Checks this node alone, given operands that already passed this check.
        pub fn validate_after_operands(&self) -> Result<(), PropositionError> {
            if matches!(self.scalar_type(), ScalarType::Callable(_)) {
                return Err(PropositionError::OpaqueCallableInProof);
            }
            match self {
                Self::StructuralRead { path, .. } => {
                    if path.is_empty() {
                        return Err(PropositionError::EmptyStructuralReadPath);
                    }
                    if path.iter().enumerate().any(|(position, projection)| {
                        if matches!(projection, super::ScalarReadProjection::Alignment) {
                            return position + 1 != path.len()
                                || self.scalar_type().as_integer()
                                    != IntegerType::new(crate::IntegerSign::Unsigned, 64).ok();
                        }
                        matches!(
                            projection,
                            super::ScalarReadProjection::Static(
                                super::CanonicalStructuralPathSegment::Referent
                            )
                        )
                    }) {
                        return Err(PropositionError::NonCanonicalScalarReadProjection);
                    }
                    for operand in self.operands() {
                        if operand
                            .scalar_type()
                            .as_integer()
                            .is_none_or(|integer| integer.is_address())
                        {
                            return Err(PropositionError::StructuralReadIndexType(
                                operand.scalar_type(),
                            ));
                        }
                    }
                    Ok(())
                }
                Self::Application { .. }
                | Self::DeclarationApplication { .. }
                | Self::Value { .. }
                | Self::BooleanField { .. }
                | Self::IntegerField { .. }
                | Self::ViewExtent { .. }
                | Self::ByteSequencePredicate { .. }
                | Self::IeeeFloatField { .. }
                | Self::Boolean(_)
                | Self::IeeeFloatLiteral(_) => Ok(()),
                Self::BooleanNot { operand } => {
                    if operand.scalar_type() != ScalarType::Boolean {
                        return Err(PropositionError::BooleanNotTypeMismatch(
                            operand.scalar_type(),
                        ));
                    }
                    Ok(())
                }
                Self::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                } => {
                    let expected = ScalarType::Integer(*source_type);
                    if operand.scalar_type() != expected
                        || !source_type.can_exact_cast_to(*target_type)
                    {
                        return Err(PropositionError::IntegerExactCastTypeMismatch {
                            source: expected,
                            target: ScalarType::Integer(*target_type),
                            operand: operand.scalar_type(),
                        });
                    }
                    Ok(())
                }
                Self::BooleanEqual { left, right } => {
                    if left.scalar_type() != ScalarType::Boolean
                        || right.scalar_type() != ScalarType::Boolean
                    {
                        return Err(PropositionError::BooleanEqualTypeMismatch {
                            left: left.scalar_type(),
                            right: right.scalar_type(),
                        });
                    }
                    Ok(())
                }
                Self::IntegerEqual {
                    scalar_type,
                    left,
                    right,
                }
                | Self::IntegerLessThan {
                    scalar_type,
                    left,
                    right,
                }
                | Self::IntegerLessOrEqual {
                    scalar_type,
                    left,
                    right,
                } => validate_integer_comparison_operands(*scalar_type, left, right),
                Self::IntegerBitwiseNot {
                    scalar_type,
                    operand,
                } => {
                    let expected = ScalarType::Integer(*scalar_type);
                    if scalar_type.width().is_none() {
                        return Err(PropositionError::WordOperationRequiresWidth);
                    }
                    if operand.scalar_type() != expected {
                        return Err(PropositionError::IntegerBitwiseNotTypeMismatch {
                            expected,
                            operand: operand.scalar_type(),
                        });
                    }
                    Ok(())
                }
                Self::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                } => {
                    let expected = ScalarType::Integer(*source_type);
                    if operand.scalar_type() != expected || !source_type.can_widen_to(*target_type)
                    {
                        return Err(PropositionError::IntegerWidenTypeMismatch {
                            source: expected,
                            target: ScalarType::Integer(*target_type),
                            operand: operand.scalar_type(),
                        });
                    }
                    Ok(())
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
                } => validate_word_operands(*scalar_type, left, right),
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
                } => validate_integer_shift_operands(*value_type, *count_type, value, count),
                Self::WideInteger { scalar_type, value } => {
                    if !scalar_type.admits_big(value)
                        || scalar_type.compact_literal(value).is_some()
                    {
                        return Err(PropositionError::InvalidWideIntegerLiteral);
                    }
                    Ok(())
                }
                Self::Integer { scalar_type, value } => {
                    if scalar_type.admits(*value) {
                        Ok(())
                    } else {
                        Err(PropositionError::IntegerLiteralOutsideType {
                            scalar_type: *scalar_type,
                            value: *value,
                        })
                    }
                }
                Self::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } => validate_exact_integer_operands(
                    *scalar_type,
                    left,
                    right,
                    IntegerType::admits_exact_subtract_operands,
                ),
                Self::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } => validate_exact_integer_operands(
                    *scalar_type,
                    left,
                    right,
                    IntegerType::admits_exact_add_operands,
                ),
                Self::ExactIntegerMultiply {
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
                } => validate_integer_operands(*scalar_type, left, right),
                Self::WrappingIntegerDivide {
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
                } => validate_word_operands(*scalar_type, left, right),
            }
        }
    }

    #[cfg(test)]
    mod scalar_read_projection_tests {
        use super::*;
        use crate::{CanonicalStructuralPathSegment, PlaceId, ScalarReadProjection};

        #[test]
        fn predicate_reference_step_becomes_one_explicit_scalar_read_step() {
            let projection = ScalarReadProjection::from(CanonicalStructuralPathSegment::Referent);
            assert_eq!(projection, ScalarReadProjection::Referent);
            ScalarTerm::structural_read(
                PlaceId::new(1).unwrap(),
                vec![projection],
                ScalarType::Boolean,
            )
            .unwrap();
        }

        #[test]
        fn scalar_read_rejects_the_duplicate_static_reference_spelling() {
            let term = ScalarTerm::StructuralRead {
                root: PlaceId::new(1).unwrap(),
                path: vec![ScalarReadProjection::Static(
                    CanonicalStructuralPathSegment::Referent,
                )],
                scalar_type: ScalarType::Boolean,
            };
            assert_eq!(
                term.validate(),
                Err(PropositionError::NonCanonicalScalarReadProjection)
            );
        }
    }
}
mod value_queries {
    use super::{ScalarTerm, ScalarType, Step};
    use crate::proposition::{IntegerType, IntegerValue};

    impl ScalarTerm {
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
                Self::IntegerWiden { target_type, .. }
                | Self::IntegerExactCast { target_type, .. } => ScalarType::Integer(*target_type),
                Self::WrappingIntegerShiftLeft { value_type, .. }
                | Self::WrappingIntegerShiftRight { value_type, .. }
                | Self::ExactIntegerShiftLeft { value_type, .. }
                | Self::ExactIntegerShiftRight { value_type, .. } => {
                    ScalarType::Integer(*value_type)
                }
            }
        }

        pub fn integer_value(&self) -> Option<(IntegerType, IntegerValue)> {
            if let Self::Integer { scalar_type, value } = self {
                return Some((*scalar_type, *value));
            }
            let (scalar_type, value) = self.integer_big()?;
            Some((scalar_type, scalar_type.compact_literal(&value)?))
        }

        pub fn integer_big(&self) -> Option<(IntegerType, bignum::BigInt)> {
            // A leaf is finalized straight from `next`, and the root's result
            // is returned without a push, so a literal or value allocates
            // nothing. The root's step is the last one left on the stack.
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
                            pending.push(Step::Visit(operand));
                        }
                        Self::WrappingIntegerShiftLeft { value, count, .. }
                        | Self::WrappingIntegerShiftRight { value, count, .. }
                        | Self::ExactIntegerShiftLeft { value, count, .. }
                        | Self::ExactIntegerShiftRight { value, count, .. } => {
                            pending.push(Step::Finalize(term));
                            pending.push(Step::Visit(count));
                            pending.push(Step::Visit(value));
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
                            pending.push(Step::Visit(left));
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
                Self::Integer { scalar_type, value } => {
                    Some((*scalar_type, IntegerType::big_from_compact(*value)))
                }
                Self::WideInteger { scalar_type, value } => Some((*scalar_type, (**value).clone())),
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
                    if operand_type != *source_type || !source_type.can_exact_cast_to(*target_type)
                    {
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
                        Self::IntegerBitwiseAnd { .. } => {
                            scalar_type.bitwise_and_big(&left, &right)?
                        }
                        Self::IntegerBitwiseOr { .. } => {
                            scalar_type.bitwise_or_big(&left, &right)?
                        }
                        Self::IntegerBitwiseXor { .. } => {
                            scalar_type.bitwise_xor_big(&left, &right)?
                        }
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
                        Self::ExactIntegerDivide { .. } => {
                            scalar_type.exact_div_big(&left, &right)?
                        }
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
                _ => None,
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

        pub fn boolean_value(&self) -> Option<bool> {
            // As in `integer_value`: leaves and the root allocate nothing.
            let mut pending = Vec::new();
            let mut values = Vec::new();
            let mut next = Some(Step::Visit(self));
            while let Some(step) = next.take().or_else(|| pending.pop()) {
                match step {
                    Step::Visit(term) => match term {
                        Self::BooleanNot { operand } => {
                            pending.push(Step::Finalize(term));
                            pending.push(Step::Visit(operand));
                        }
                        Self::BooleanEqual { left, right } => {
                            pending.push(Step::Finalize(term));
                            pending.push(Step::Visit(right));
                            pending.push(Step::Visit(left));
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ScalarType {
    Boolean,
    Integer(IntegerType),
    IeeeFloat(IeeeFloatFormat),
    Callable(crate::CallableContractId),
}

impl ScalarType {
    /// The scalar representation of a retained numeric operand or result.
    pub fn from_numeric_type(value: numerics::intrinsics::NumericType) -> Option<Self> {
        use numerics::intrinsics::NumericType;
        match value {
            NumericType::Integer(carrier) => IntegerType::from_fixed(carrier).map(Self::Integer),
            NumericType::F32 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary32)),
            NumericType::F64 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary64)),
        }
    }

    pub fn as_integer(&self) -> Option<IntegerType> {
        let ScalarType::Integer(integer) = self else {
            return None;
        };
        Some(*integer)
    }

    pub fn as_ieee_float(&self) -> Option<IeeeFloatFormat> {
        let ScalarType::IeeeFloat(format) = self else {
            return None;
        };
        Some(*format)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CanonicalStructuralPathSegment<F = StructuralFieldId, C = StructuralCaseId> {
    Field(F),
    FixedIndex(u64),
    Case(C),
    Referent,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatFormat {
    Binary32,
    Binary64,
}

#[cfg(test)]
mod numeric_carrier_tests {
    use super::ScalarType;
    use numerics::{integer_carrier::FixedInteger, intrinsics::NumericType};

    #[test]
    fn unbounded_integers_have_only_their_numeric_endpoints_and_no_word_operations() {
        use crate::{IntegerSign, IntegerType, PropositionError, ScalarTerm};
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let integer = IntegerType::unbounded(sign);
            assert_eq!(
                integer.minimum_value(),
                (sign == IntegerSign::Unsigned).then(|| integer.zero())
            );
            assert_eq!(integer.maximum_value(), None);
            let zero = ScalarTerm::integer(integer, integer.zero()).unwrap();
            for word in [
                ScalarTerm::integer_bitwise_not(integer, zero.clone()),
                ScalarTerm::wrapping_integer_add(integer, zero.clone(), zero.clone()),
                ScalarTerm::exact_integer_shift_left(integer, integer, zero.clone(), zero.clone()),
            ] {
                assert_eq!(word, Err(PropositionError::WordOperationRequiresWidth));
            }
        }
    }

    #[test]
    fn numeric_signatures_convert_only_representable_scalar_widths() {
        assert!(
            ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(13)))
                .is_some()
        );
        assert!(
            ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(257)))
                .is_some()
        );
        assert!(
            ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(u64::from(
                crate::MAXIMUM_FIXED_INTEGER_WIDTH
            ))))
            .is_some()
        );
        assert!(
            ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(
                u64::from(crate::MAXIMUM_FIXED_INTEGER_WIDTH) + 1
            )))
            .is_none()
        );
    }
}

impl From<numerics::intrinsics::FloatFormat> for IeeeFloatFormat {
    fn from(format: numerics::intrinsics::FloatFormat) -> Self {
        match format {
            numerics::intrinsics::FloatFormat::F32 => Self::Binary32,
            numerics::intrinsics::FloatFormat::F64 => Self::Binary64,
        }
    }
}

impl IeeeFloatFormat {
    /// Every binary32 meaning embeds exactly in binary64: precision and both
    /// exponent ranges fit, and signed zeros, infinities and NaN are preserved.
    /// This is a relation between meanings, not raw representation identity.
    pub const fn can_exactly_widen_to(self, target: Self) -> bool {
        matches!((self, target), (Self::Binary32, Self::Binary64))
    }

    pub const fn byte_size(self) -> u16 {
        match self {
            Self::Binary32 => 4,
            Self::Binary64 => 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatValue {
    Binary32(u32),
    Binary64(u64),
}

impl IeeeFloatValue {
    pub const fn format(self) -> IeeeFloatFormat {
        match self {
            Self::Binary32(_) => IeeeFloatFormat::Binary32,
            Self::Binary64(_) => IeeeFloatFormat::Binary64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IeeeFloatComparisonKind {
    Equal,
    NotEqual,
    LessThan,
    LessOrEqual,
    NotLessThan,
    NotLessOrEqual,
}

impl IeeeFloatComparisonKind {
    pub const fn negated(self) -> Self {
        match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::LessThan => Self::NotLessThan,
            Self::LessOrEqual => Self::NotLessOrEqual,
            Self::NotLessThan => Self::LessThan,
            Self::NotLessOrEqual => Self::LessOrEqual,
        }
    }

    pub const fn is_symmetric(self) -> bool {
        matches!(self, Self::Equal | Self::NotEqual)
    }
}

macro_rules! canonical_field_accessors {
    () => {
        pub const fn root(&self) -> PlaceId {
            self.root
        }

        pub fn path(&self) -> &[CanonicalStructuralPathSegment] {
            &self.path
        }

        pub fn rebase(&self, root: PlaceId, prefix: &[CanonicalStructuralPathSegment]) -> Self {
            let mut path = Vec::with_capacity(prefix.len() + self.path.len());
            path.extend_from_slice(prefix);
            path.extend_from_slice(&self.path);
            Self { root, path }
        }
    };
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct IeeeFloatStructuralField {
    pub(crate) root: PlaceId,
    pub(crate) path: Vec<CanonicalStructuralPathSegment>,
}

impl IeeeFloatStructuralField {
    pub fn new(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    ) -> Result<Self, PropositionError> {
        if path.is_empty() {
            return Err(PropositionError::EmptyIeeeFloatStructuralFieldPath);
        }
        Ok(Self { root, path })
    }

    canonical_field_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct StructuralCaseSubject {
    pub(crate) root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
}

impl StructuralCaseSubject {
    pub fn new(root: PlaceId, path: Vec<CanonicalStructuralPathSegment>) -> Self {
        Self { root, path }
    }

    canonical_field_accessors!();
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ScalarReadProjection {
    Referent,
    Extent,
    /// Terminal observation of the alignment guarantee of the selected storage.
    Alignment,
    Static(CanonicalStructuralPathSegment),
    Index(Box<ScalarTerm>),
}

impl From<CanonicalStructuralPathSegment> for ScalarReadProjection {
    fn from(segment: CanonicalStructuralPathSegment) -> Self {
        match segment {
            CanonicalStructuralPathSegment::Referent => Self::Referent,
            segment => Self::Static(segment),
        }
    }
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ScalarTerm {
    /// An erased application, interpreted by the mathematical checker.
    DeclarationApplication {
        declaration: crate::ClauseDeclaration,
        arguments: Vec<ScalarTerm>,
        scalar_type: ScalarType,
    },
    Application {
        application: crate::ScalarApplicationId,
        scalar_type: ScalarType,
    },
    StructuralRead {
        root: PlaceId,
        path: Vec<ScalarReadProjection>,
        scalar_type: ScalarType,
    },
    IeeeFloatLiteral(IeeeFloatValue),
    Value {
        id: ValueId,
        scalar_type: ScalarType,
    },
    BooleanField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    },
    IntegerField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    },
    IeeeFloatField {
        version: crate::ContentPlaceVersion,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        format: IeeeFloatFormat,
    },
    ViewExtent {
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    },
    Boolean(bool),
    BooleanNot {
        operand: Box<ScalarTerm>,
    },
    BooleanEqual {
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerEqual {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerLessThan {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerLessOrEqual {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseAnd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseNot {
        scalar_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerWiden {
        source_type: IntegerType,
        target_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerExactCast {
        source_type: IntegerType,
        target_type: IntegerType,
        operand: Box<ScalarTerm>,
    },
    IntegerBitwiseOr {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    IntegerBitwiseXor {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerShiftLeft {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    WrappingIntegerShiftRight {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerShiftLeft {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerShiftRight {
        value_type: IntegerType,
        count_type: IntegerType,
        value: Box<ScalarTerm>,
        count: Box<ScalarTerm>,
    },
    ExactIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ExactIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerDivide {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerRemainder {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    Integer {
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    WrappingIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerAdd {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerSubtract {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    WrappingIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    SaturatingIntegerMultiply {
        scalar_type: IntegerType,
        left: Box<ScalarTerm>,
        right: Box<ScalarTerm>,
    },
    ByteSequencePredicate {
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    },
    /// An integer literal whose exact value is outside the compact literal
    /// field. The carrier still records the original computational type.
    WideInteger {
        scalar_type: IntegerType,
        value: Box<bignum::BigInt>,
    },
}

#[macro_export]
macro_rules! scalar_term_unary_operand {
    ($operand:ident) => {
        $crate::ScalarTerm::BooleanNot { operand: $operand }
            | $crate::ScalarTerm::IntegerBitwiseNot {
                operand: $operand,
                ..
            }
            | $crate::ScalarTerm::IntegerWiden {
                operand: $operand,
                ..
            }
            | $crate::ScalarTerm::IntegerExactCast {
                operand: $operand,
                ..
            }
    };
}

#[macro_export]
macro_rules! scalar_term_binary_operands {
    ($left:ident, $right:ident) => {
        $crate::ScalarTerm::BooleanEqual {
            left: $left,
            right: $right,
        } | $crate::ScalarTerm::IntegerEqual {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerLessThan {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerLessOrEqual {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseAnd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseOr {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::IntegerBitwiseXor {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerShiftLeft {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerShiftRight {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerShiftLeft {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerShiftRight {
            value: $left,
            count: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerMultiply {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::ExactIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerDivide {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerRemainder {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerAdd {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerSubtract {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::WrappingIntegerMultiply {
            left: $left,
            right: $right,
            ..
        } | $crate::ScalarTerm::SaturatingIntegerMultiply {
            left: $left,
            right: $right,
            ..
        }
    };
}

/// Match either exact representation of a computational integer literal.
#[macro_export]
macro_rules! scalar_integer_literal {
    () => {
        $crate::ScalarTerm::Integer { .. } | $crate::ScalarTerm::WideInteger { .. }
    };
}

macro_rules! integer_binary_term {
    ($name:ident => $variant:ident) => {
        integer_binary_term!(@valid $name => $variant, validate_word_operands);
    };
    (@valid $name:ident => $variant:ident, $validate:ident) => {
        pub fn $name(
            scalar_type: IntegerType,
            left: ScalarTerm,
            right: ScalarTerm,
        ) -> Result<Self, PropositionError> {
            $validate(scalar_type, &left, &right)?;
            Ok(Self::$variant {
                scalar_type,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
    };
}

macro_rules! integer_shift_term {
    ($name:ident => $variant:ident) => {
        pub fn $name(
            value_type: IntegerType,
            count_type: IntegerType,
            value: ScalarTerm,
            count: ScalarTerm,
        ) -> Result<Self, PropositionError> {
            validate_integer_shift_operands(value_type, count_type, &value, &count)?;
            Ok(Self::$variant {
                value_type,
                count_type,
                value: Box::new(value),
                count: Box::new(count),
            })
        }
    };
}

macro_rules! append_scalar_operands {
    ($term:expr, $operands:ident, $iter:ident, $borrow:ident) => {
        match $term {
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                $operands.extend(arguments.$iter());
            }
            ScalarTerm::StructuralRead { path, .. } => {
                $operands.extend(path.$iter().filter_map(|segment| match segment {
                    ScalarReadProjection::Index(index) => Some(index.$borrow()),
                    ScalarReadProjection::Static(_)
                    | ScalarReadProjection::Referent
                    | ScalarReadProjection::Extent
                    | ScalarReadProjection::Alignment => None,
                }))
            }
            scalar_term_unary_operand!(operand) => $operands.push(operand.$borrow()),
            scalar_term_binary_operands!(left, right) => {
                $operands.extend([left.$borrow(), right.$borrow()])
            }
            _ => {}
        }
    };
}

impl ScalarTerm {
    pub fn structural_read(
        root: PlaceId,
        path: Vec<ScalarReadProjection>,
        scalar_type: ScalarType,
    ) -> Result<Self, PropositionError> {
        let term = Self::StructuralRead {
            root,
            path,
            scalar_type,
        };
        term.validate()?;
        Ok(term)
    }

    pub fn value(id: ValueId, scalar_type: ScalarType) -> Self {
        Self::Value { id, scalar_type }
    }

    /// A contract may read a field at entry or at its current observation
    /// point. Keep that distinction when checking, substituting or encoding
    /// the same field operation.
    pub fn field_version(&self) -> Option<crate::ContentPlaceVersion> {
        match self {
            Self::BooleanField { version, .. }
            | Self::IntegerField { version, .. }
            | Self::IeeeFloatField { version, .. } => Some(*version),
            _ => None,
        }
    }

    pub fn boolean_field(root: PlaceId, field: StructuralFieldId) -> Self {
        Self::boolean_field_path(root, vec![CanonicalStructuralPathSegment::Field(field)])
    }

    pub fn boolean_field_path(root: PlaceId, path: Vec<CanonicalStructuralPathSegment>) -> Self {
        Self::BooleanField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
        }
    }

    pub fn integer_field_path(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    ) -> Self {
        Self::IntegerField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        }
    }

    pub fn ieee_float_field_path(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        format: IeeeFloatFormat,
    ) -> Self {
        Self::IeeeFloatField {
            version: crate::ContentPlaceVersion::Current,
            root,
            path,
            format,
        }
    }

    pub fn view_extent(
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar_type: IntegerType,
    ) -> Self {
        Self::ViewExtent {
            root,
            path,
            scalar_type,
        }
    }

    pub fn byte_sequence_predicate(
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
    ) -> Self {
        Self::ByteSequencePredicate {
            predicate,
            root,
            path,
        }
    }

    pub const fn boolean(value: bool) -> Self {
        Self::Boolean(value)
    }

    pub fn boolean_not(operand: ScalarTerm) -> Result<Self, PropositionError> {
        if operand.scalar_type() != ScalarType::Boolean {
            return Err(PropositionError::BooleanNotTypeMismatch(
                operand.scalar_type(),
            ));
        }
        Ok(Self::BooleanNot {
            operand: Box::new(operand),
        })
    }

    pub fn boolean_equal(left: ScalarTerm, right: ScalarTerm) -> Result<Self, PropositionError> {
        if left.scalar_type() != ScalarType::Boolean || right.scalar_type() != ScalarType::Boolean {
            return Err(PropositionError::BooleanEqualTypeMismatch {
                left: left.scalar_type(),
                right: right.scalar_type(),
            });
        }
        Ok(Self::BooleanEqual {
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    integer_binary_term!(@valid integer_equal => IntegerEqual, validate_integer_comparison_operands);

    integer_binary_term!(@valid integer_less_than => IntegerLessThan, validate_integer_comparison_operands);

    integer_binary_term!(@valid integer_less_or_equal => IntegerLessOrEqual, validate_integer_comparison_operands);

    pub fn mathematical_comparison(&self, positive: bool) -> Option<Proposition> {
        let (kind, left_type, left, right) = match self {
            Self::IntegerEqual {
                scalar_type,
                left,
                right,
            } => (0, *scalar_type, left, right),
            Self::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => (1, *scalar_type, left, right),
            Self::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => (2, *scalar_type, left, right),
            _ => return None,
        };
        if left.scalar_type() == right.scalar_type()
            || !integer_comparison_operands_match(left_type, left, right)
        {
            return None;
        }
        let mathematical = |term: &Self| {
            if let Self::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } = term
            {
                return Some(IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                });
            }
            term.integer_value()
                .map(|(_, value)| IntegerMathTerm::literal(value))
        };
        let mut left = mathematical(left)?;
        let mut right = mathematical(right)?;
        Some(match (kind, positive) {
            (0, true) => {
                if left > right {
                    std::mem::swap(&mut left, &mut right);
                }
                Proposition::IntegerMathEqual(left, right)
            }
            (0, false) => Proposition::Disjunction(vec![
                Proposition::IntegerMathLessThan(left.clone(), right.clone()),
                Proposition::IntegerMathLessThan(right, left),
            ]),
            (1, true) => Proposition::IntegerMathLessThan(left, right),
            (1, false) => Proposition::IntegerMathLessOrEqual(right, left),
            (_, true) => Proposition::IntegerMathLessOrEqual(left, right),
            (_, false) => Proposition::IntegerMathLessThan(right, left),
        })
    }

    integer_binary_term!(integer_bitwise_and => IntegerBitwiseAnd);

    pub fn integer_bitwise_not(
        scalar_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let expected = ScalarType::Integer(scalar_type);
        if scalar_type.width().is_none() {
            return Err(PropositionError::WordOperationRequiresWidth);
        }
        if operand.scalar_type() != expected {
            return Err(PropositionError::IntegerBitwiseNotTypeMismatch {
                expected,
                operand: operand.scalar_type(),
            });
        }
        Ok(Self::IntegerBitwiseNot {
            scalar_type,
            operand: Box::new(operand),
        })
    }

    pub fn integer_widen(
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let actual = operand.scalar_type();
        let expected = ScalarType::Integer(source_type);
        if actual != expected || !source_type.can_widen_to(target_type) {
            return Err(PropositionError::IntegerWidenTypeMismatch {
                source: expected,
                target: ScalarType::Integer(target_type),
                operand: actual,
            });
        }
        Ok(Self::IntegerWiden {
            source_type,
            target_type,
            operand: Box::new(operand),
        })
    }

    pub fn integer_exact_cast(
        source_type: IntegerType,
        target_type: IntegerType,
        operand: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        let actual = operand.scalar_type();
        let expected = ScalarType::Integer(source_type);
        if actual != expected || !source_type.can_exact_cast_to(target_type) {
            return Err(PropositionError::IntegerExactCastTypeMismatch {
                source: expected,
                target: ScalarType::Integer(target_type),
                operand: actual,
            });
        }
        Ok(Self::IntegerExactCast {
            source_type,
            target_type,
            operand: Box::new(operand),
        })
    }

    integer_binary_term!(integer_bitwise_or => IntegerBitwiseOr);

    integer_binary_term!(integer_bitwise_xor => IntegerBitwiseXor);

    integer_shift_term!(wrapping_integer_shift_left => WrappingIntegerShiftLeft);

    integer_shift_term!(wrapping_integer_shift_right => WrappingIntegerShiftRight);

    integer_shift_term!(exact_integer_shift_right => ExactIntegerShiftRight);

    integer_shift_term!(exact_integer_shift_left => ExactIntegerShiftLeft);

    pub fn exact_integer_add(
        scalar_type: IntegerType,
        left: ScalarTerm,
        right: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        validate_exact_integer_operands(
            scalar_type,
            &left,
            &right,
            IntegerType::admits_exact_add_operands,
        )?;
        Ok(Self::ExactIntegerAdd {
            scalar_type,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    pub fn exact_integer_subtract(
        scalar_type: IntegerType,
        left: ScalarTerm,
        right: ScalarTerm,
    ) -> Result<Self, PropositionError> {
        validate_exact_integer_operands(
            scalar_type,
            &left,
            &right,
            IntegerType::admits_exact_subtract_operands,
        )?;
        Ok(Self::ExactIntegerSubtract {
            scalar_type,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    integer_binary_term!(@valid exact_integer_multiply => ExactIntegerMultiply, validate_integer_operands);

    integer_binary_term!(@valid exact_integer_divide => ExactIntegerDivide, validate_integer_operands);

    integer_binary_term!(@valid exact_integer_remainder => ExactIntegerRemainder, validate_integer_operands);

    pub fn integer_remainder_operands(&self) -> Option<(IntegerType, &Self, &Self)> {
        match self {
            ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::SaturatingIntegerRemainder {
                scalar_type,
                left,
                right,
            } => Some((*scalar_type, left, right)),
            _ => None,
        }
    }

    integer_binary_term!(wrapping_integer_divide => WrappingIntegerDivide);

    integer_binary_term!(wrapping_integer_remainder => WrappingIntegerRemainder);

    integer_binary_term!(saturating_integer_divide => SaturatingIntegerDivide);

    integer_binary_term!(saturating_integer_remainder => SaturatingIntegerRemainder);

    /// Preserve the operand's original computational type at every magnitude.
    pub fn integer_literal(
        scalar_type: IntegerType,
        value: bignum::BigInt,
    ) -> Result<Self, PropositionError> {
        if let Some(value) = scalar_type.compact_literal(&value) {
            return Ok(Self::Integer { scalar_type, value });
        }
        let term = Self::WideInteger {
            scalar_type,
            value: Box::new(value),
        };
        term.validate_after_operands()?;
        Ok(term)
    }

    pub fn integer(
        scalar_type: IntegerType,
        value: IntegerValue,
    ) -> Result<Self, PropositionError> {
        if !scalar_type.admits(value) {
            return Err(PropositionError::IntegerLiteralOutsideType { scalar_type, value });
        }
        Ok(Self::Integer { scalar_type, value })
    }

    integer_binary_term!(wrapping_integer_add => WrappingIntegerAdd);

    integer_binary_term!(saturating_integer_add => SaturatingIntegerAdd);

    integer_binary_term!(wrapping_integer_subtract => WrappingIntegerSubtract);

    integer_binary_term!(saturating_integer_subtract => SaturatingIntegerSubtract);

    integer_binary_term!(wrapping_integer_multiply => WrappingIntegerMultiply);

    integer_binary_term!(saturating_integer_multiply => SaturatingIntegerMultiply);

    pub fn append_operands<'a>(&'a self, operands: &mut Vec<&'a Self>) {
        append_scalar_operands!(self, operands, iter, as_ref);
    }

    /// Pushes the operands so a stack pops them in declaration order. Walks
    /// share one stack this way instead of allocating a `Vec` per operator node.
    pub(crate) fn push_operands_reversed<'a>(&'a self, pending: &mut Vec<&'a Self>) {
        let first = pending.len();
        self.append_operands(pending);
        pending[first..].reverse();
    }

    pub fn operands(&self) -> Vec<&ScalarTerm> {
        let mut operands = Vec::new();
        self.append_operands(&mut operands);
        operands
    }

    pub fn operands_mut(&mut self) -> Vec<&mut ScalarTerm> {
        let mut operands = Vec::new();
        append_scalar_operands!(self, operands, iter_mut, as_mut);
        operands
    }

    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId) -> bool) -> bool {
        // A value or literal root never touches the stack.
        let mut pending = Vec::new();
        let mut next = Some(self);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                Self::Value { id, .. } => {
                    if !visit(*id) {
                        return false;
                    }
                }
                _ => term.append_operands(&mut pending),
            }
        }
        true
    }

    pub fn any_value_id(&self, mut predicate: impl FnMut(ValueId) -> bool) -> bool {
        !self.visit_value_ids(|id| !predicate(id))
    }
}

fn integer_comparison_operands_match(
    left_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> bool {
    let Some(right_type) = right.scalar_type().as_integer() else {
        return false;
    };
    left.scalar_type() == ScalarType::Integer(left_type)
        && (left_type == right_type || (!left_type.is_address() && !right_type.is_address()))
}

fn validate_integer_comparison_operands(
    left_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    if !integer_comparison_operands_match(left_type, left, right) {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(left_type),
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    Ok(())
}

fn validate_exact_integer_operands(
    result: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
    admits: fn(IntegerType, IntegerType, IntegerType) -> bool,
) -> Result<(), PropositionError> {
    if !matches!((left.scalar_type(), right.scalar_type()),
        (ScalarType::Integer(left), ScalarType::Integer(right))
            if admits(result, left, right))
    {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected: ScalarType::Integer(result),
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    Ok(())
}

fn validate_word_operands(
    integer_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    if integer_type.width().is_none() {
        return Err(PropositionError::WordOperationRequiresWidth);
    }
    validate_integer_operands(integer_type, left, right)
}

fn validate_integer_operands(
    integer_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    let expected = ScalarType::Integer(integer_type);
    if left.scalar_type() != expected || right.scalar_type() != expected {
        return Err(PropositionError::IntegerOperandTypeMismatch {
            expected,
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    Ok(())
}

fn validate_integer_shift_operands(
    value_type: IntegerType,
    count_type: IntegerType,
    value: &ScalarTerm,
    count: &ScalarTerm,
) -> Result<(), PropositionError> {
    let expected_value = ScalarType::Integer(value_type);
    let expected_count = ScalarType::Integer(count_type);
    if value_type.width().is_none() || count_type.width().is_none() {
        return Err(PropositionError::WordOperationRequiresWidth);
    }
    if value.scalar_type() != expected_value || count.scalar_type() != expected_count {
        return Err(PropositionError::IntegerShiftOperandTypeMismatch {
            expected_value,
            actual_value: value.scalar_type(),
            expected_count,
            actual_count: count.scalar_type(),
        });
    }
    Ok(())
}

enum Step<'a> {
    Visit(&'a ScalarTerm),
    Finalize(&'a ScalarTerm),
}

#[macro_export]
macro_rules! scalar_term_predicate_quint_pattern {
    ($($fields:tt)*) => {
        $crate::ScalarTerm::BooleanField { $($fields)* }
            | $crate::ScalarTerm::ByteSequencePredicate { $($fields)* }
            | $crate::ScalarTerm::IeeeFloatField { $($fields)* }
            | $crate::ScalarTerm::IntegerField { $($fields)* }
            | $crate::ScalarTerm::ViewExtent { $($fields)* }
    };
}
