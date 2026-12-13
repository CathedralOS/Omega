use super::{
    ScalarTerm, ScalarType, Step, validate_exact_integer_operands,
    validate_integer_comparison_operands, validate_integer_operands,
    validate_integer_shift_operands, validate_word_operands,
};
use crate::proposition::{IntegerType, PropositionError};

const INLINE_VALIDATE_DEPTH: u8 = 32;

impl ScalarTerm {
    #[inline]
    pub fn validate(&self) -> Result<(), PropositionError> {
        match self {
            Self::Value { scalar_type, .. } | Self::Application { scalar_type, .. } => {
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    Err(PropositionError::OpaqueCallableInProof)
                } else {
                    Ok(())
                }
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
            Self::Boolean(_)
            | Self::IeeeFloatLiteral(_)
            | Self::BooleanField { .. }
            | Self::IntegerField { .. }
            | Self::IeeeFloatField { .. }
            | Self::ViewExtent { .. }
            | Self::ByteSequencePredicate { .. } => Ok(()),
            _ => self.validate_bounded(INLINE_VALIDATE_DEPTH),
        }
    }

    fn validate_bounded(&self, depth: u8) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_iterative();
        }
        match self {
            Self::Value { scalar_type, .. } | Self::Application { scalar_type, .. } => {
                return if matches!(scalar_type, ScalarType::Callable(_)) {
                    Err(PropositionError::OpaqueCallableInProof)
                } else {
                    Ok(())
                };
            }
            Self::Integer { scalar_type, value } => {
                return if scalar_type.admits(*value) {
                    Ok(())
                } else {
                    Err(PropositionError::IntegerLiteralOutsideType {
                        scalar_type: *scalar_type,
                        value: *value,
                    })
                };
            }
            Self::Boolean(_)
            | Self::IeeeFloatLiteral(_)
            | Self::BooleanField { .. }
            | Self::IntegerField { .. }
            | Self::IeeeFloatField { .. }
            | Self::ViewExtent { .. }
            | Self::ByteSequencePredicate { .. } => return Ok(()),
            Self::WideInteger { scalar_type, value } => {
                return if !scalar_type.admits_big(value)
                    || scalar_type.compact_literal(value).is_some()
                {
                    Err(PropositionError::InvalidWideIntegerLiteral)
                } else {
                    Ok(())
                };
            }
            Self::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    argument.validate_bounded(depth - 1)?;
                }
            }
            Self::StructuralRead { path, .. } => {
                for segment in path {
                    if let super::ScalarReadProjection::Index(index) = segment {
                        index.validate_bounded(depth - 1)?;
                    }
                }
            }
            crate::scalar_term_unary_operand!(operand) => {
                operand.validate_bounded(depth - 1)?;
            }
            crate::scalar_term_binary_operands!(left, right) => {
                left.validate_bounded(depth - 1)?;
                right.validate_bounded(depth - 1)?;
            }
        }
        self.validate_after_operands()
    }

    #[cold]
    fn validate_iterative(&self) -> Result<(), PropositionError> {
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
                for projection in path {
                    if let super::ScalarReadProjection::Index(operand) = projection
                        && operand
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
                if operand.scalar_type() != expected || !source_type.can_exact_cast_to(*target_type)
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
            Self::IeeeFloatBits { format, operand } => {
                if operand.scalar_type() != ScalarType::IeeeFloat(*format) {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: ScalarType::IeeeFloat(*format),
                        right: operand.scalar_type(),
                    });
                }
                Ok(())
            }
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
                if operand.scalar_type() != expected || !source_type.can_widen_to(*target_type) {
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
                if !scalar_type.admits_big(value) || scalar_type.compact_literal(value).is_some() {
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
mod scalar_read_projection_tests;
