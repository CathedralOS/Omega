// Single-pass structural and context validation for `ScalarTerm`.
//
// `validate_and_type` and `validate_with_context` share one bottom-up pass that
// returns `ScalarType` as it validates each node, avoiding a separate typing
// walk. We parameterize the pass over a `Copy` `ValidationContext` trait
// implemented for both `()` (context-free) and `&PropositionContext` so
// monomorphization eliminates per-node context checks when no context is given.
//
// Ordinary expressions validate on the call stack up to `INLINE_VALIDATE_DEPTH`
// (32 frames), with `validate_leaf_or_bounded` fast-pathing common leaf
// variants before entering the full match. Once `depth` reaches zero, we spill
// to the cold iterative post-order pass (`validate_iterative` plus
// `ctx.validate_deep_context`) so arbitrarily deep chains never overflow the
// thread stack and shallow trees allocate no work `Vec`s.

// Scope boundary: this module checks term shape, literal ranges, canonical
// projection spelling, operand carrier rules, and that opaque `Callable` values
// never enter proofs. It does not fold constants (see `value_queries.rs`) or
// prove runtime arithmetic overflow/bounds.

// Provenance: canonical `ScalarReadProjection` tests live in
// `scalar_read_projection_tests.rs`; deep-tree and operand-rule tests live in
// `proposition/tests.rs`.

use super::{
    ScalarTerm, ScalarType, Step, validate_exact_integer_operand_types,
    validate_exact_integer_operands, validate_integer_comparison_operand_types,
    validate_integer_comparison_operands, validate_integer_operand_types,
    validate_integer_operands, validate_integer_shift_operand_types,
    validate_integer_shift_operands, validate_word_operand_types, validate_word_operands,
};
use crate::proposition::{IntegerType, PropositionContext, PropositionError};
use crate::{ContentPlaceVersion, PlaceId, ValueId};

// Bounds stack recursion before spilling to the heap-backed iterative pass.
const INLINE_VALIDATE_DEPTH: u8 = 32;

trait ValidationContext: Copy {
    fn check_value(self, id: ValueId, scalar_type: ScalarType) -> Result<(), PropositionError>;
    fn check_place(self, root: PlaceId) -> Result<(), PropositionError>;
    fn check_field_place(
        self,
        root: PlaceId,
        version: Option<ContentPlaceVersion>,
    ) -> Result<(), PropositionError>;
    fn validate_deep_context(self, term: &ScalarTerm) -> Result<(), PropositionError>;
}

impl ValidationContext for () {
    #[inline(always)]
    fn check_value(self, _id: ValueId, _scalar_type: ScalarType) -> Result<(), PropositionError> {
        Ok(())
    }

    #[inline(always)]
    fn check_place(self, _root: PlaceId) -> Result<(), PropositionError> {
        Ok(())
    }

    #[inline(always)]
    fn check_field_place(
        self,
        _root: PlaceId,
        _version: Option<ContentPlaceVersion>,
    ) -> Result<(), PropositionError> {
        Ok(())
    }

    #[inline(always)]
    fn validate_deep_context(self, _term: &ScalarTerm) -> Result<(), PropositionError> {
        Ok(())
    }
}

impl ValidationContext for &PropositionContext {
    #[inline(always)]
    fn check_value(self, id: ValueId, scalar_type: ScalarType) -> Result<(), PropositionError> {
        self.check_value_type(id, scalar_type)
    }

    #[inline(always)]
    fn check_place(self, root: PlaceId) -> Result<(), PropositionError> {
        self.check_place_exists(root)
    }

    #[inline(always)]
    fn check_field_place(
        self,
        root: PlaceId,
        version: Option<ContentPlaceVersion>,
    ) -> Result<(), PropositionError> {
        self.check_field_place(root, version)
    }

    #[cold]
    fn validate_deep_context(self, term: &ScalarTerm) -> Result<(), PropositionError> {
        self.validate_term_iterative(term)
    }
}

impl ScalarTerm {
    #[inline]
    pub fn validate(&self) -> Result<(), PropositionError> {
        self.validate_and_type().map(|_| ())
    }

    /// Validate structural well-formedness and return `self.scalar_type()`
    /// bottom-up in a single pass.
    #[inline]
    pub(crate) fn validate_and_type(&self) -> Result<ScalarType, PropositionError> {
        self.validate_leaf_or_bounded((), INLINE_VALIDATE_DEPTH)
    }

    /// Validate both structural well-formedness and `context` bindings in a
    /// single pass, returning `self.scalar_type()` bottom-up.
    #[inline]
    pub(crate) fn validate_with_context(
        &self,
        context: &PropositionContext,
    ) -> Result<ScalarType, PropositionError> {
        self.validate_leaf_or_bounded(context, INLINE_VALIDATE_DEPTH)
    }

    #[inline]
    fn validate_leaf_or_bounded<C: ValidationContext>(
        &self,
        context: C,
        depth: u8,
    ) -> Result<ScalarType, PropositionError> {
        match self {
            Self::Value { id, scalar_type } => {
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return Err(PropositionError::OpaqueCallableInProof);
                }
                context.check_value(*id, *scalar_type)?;
                Ok(*scalar_type)
            }
            Self::Application { scalar_type, .. } => {
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    Err(PropositionError::OpaqueCallableInProof)
                } else {
                    Ok(*scalar_type)
                }
            }
            Self::Integer { scalar_type, value } => {
                if scalar_type.admits(*value) {
                    Ok(ScalarType::Integer(*scalar_type))
                } else {
                    Err(PropositionError::IntegerLiteralOutsideType {
                        scalar_type: *scalar_type,
                        value: *value,
                    })
                }
            }
            Self::Boolean(_) => Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE)),
            Self::IeeeFloatLiteral(value) => Ok(ScalarType::IeeeFloat(value.format())),
            Self::DeclarationApplication { .. }
            | Self::StructuralRead { .. }
            | Self::WideInteger { .. }
            | crate::scalar_term_predicate_quint_pattern!(..)
            | crate::scalar_term_unary_operand!()
            | crate::scalar_term_binary_operands!() => self.validate_bounded_in(context, depth),
        }
    }

    fn validate_bounded_in<C: ValidationContext>(
        &self,
        context: C,
        depth: u8,
    ) -> Result<ScalarType, PropositionError> {
        if depth == 0 {
            self.validate_iterative()?;
            context.validate_deep_context(self)?;
            return Ok(self.scalar_type());
        }
        let next = depth - 1;
        match self {
            Self::Value { id, scalar_type } => {
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return Err(PropositionError::OpaqueCallableInProof);
                }
                context.check_value(*id, *scalar_type)?;
                Ok(*scalar_type)
            }
            Self::Application { scalar_type, .. } => {
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    Err(PropositionError::OpaqueCallableInProof)
                } else {
                    Ok(*scalar_type)
                }
            }
            Self::Integer { scalar_type, value } => {
                if scalar_type.admits(*value) {
                    Ok(ScalarType::Integer(*scalar_type))
                } else {
                    Err(PropositionError::IntegerLiteralOutsideType {
                        scalar_type: *scalar_type,
                        value: *value,
                    })
                }
            }
            Self::Boolean(_) => Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE)),
            Self::IeeeFloatLiteral(value) => Ok(ScalarType::IeeeFloat(value.format())),
            Self::BooleanField {
                root,
                version,
                width,
                ..
            } => {
                context.check_field_place(*root, Some(*version))?;
                Ok(ScalarType::BooleanBits(*width))
            }
            Self::IntegerField {
                root,
                version,
                scalar_type,
                ..
            } => {
                context.check_field_place(*root, Some(*version))?;
                Ok(ScalarType::Integer(*scalar_type))
            }
            Self::IeeeFloatField {
                root,
                version,
                format,
                ..
            } => {
                context.check_field_place(*root, Some(*version))?;
                Ok(ScalarType::IeeeFloat(*format))
            }
            Self::ViewExtent {
                root, scalar_type, ..
            } => {
                context.check_field_place(*root, None)?;
                Ok(ScalarType::Integer(*scalar_type))
            }
            Self::ByteSequencePredicate { root, .. } => {
                context.check_field_place(*root, None)?;
                Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE))
            }
            Self::WideInteger { scalar_type, value } => {
                if !scalar_type.admits_big(value) || scalar_type.compact_literal(value).is_some() {
                    Err(PropositionError::InvalidWideIntegerLiteral)
                } else {
                    Ok(ScalarType::Integer(*scalar_type))
                }
            }
            Self::DeclarationApplication {
                scalar_type,
                arguments,
                ..
            } => {
                for argument in arguments {
                    argument.validate_leaf_or_bounded(context, next)?;
                }
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return Err(PropositionError::OpaqueCallableInProof);
                }
                Ok(*scalar_type)
            }
            Self::StructuralRead {
                root,
                path,
                scalar_type,
            } => {
                context.check_place(*root)?;
                // We validate every index subterm first and defer reporting an
                // invalid index type until after the structural/canonicality
                // checks below, matching the error precedence of
                // `validate_after_operands`.
                let mut invalid_index_type = None;
                for segment in path {
                    if let super::ScalarReadProjection::Index(index) = segment {
                        let index_ty = index.validate_leaf_or_bounded(context, next)?;
                        if invalid_index_type.is_none()
                            && index_ty
                                .as_integer()
                                .is_none_or(|integer| integer.is_address())
                        {
                            invalid_index_type = Some(index_ty);
                        }
                    }
                }
                if matches!(scalar_type, ScalarType::Callable(_)) {
                    return Err(PropositionError::OpaqueCallableInProof);
                }
                if path.is_empty() {
                    return Err(PropositionError::EmptyStructuralReadPath);
                }
                // :StructuralReadCanonicality
                // `Alignment` is only valid as the final segment of a `u64`
                // read, and `Referent` must use the dedicated variant rather
                // than `Static(Referent)`. Keep in sync with
                // `validate_after_operands`.
                if path.iter().enumerate().any(|(position, projection)| {
                    if matches!(projection, super::ScalarReadProjection::Alignment) {
                        return position + 1 != path.len()
                            || scalar_type.as_integer()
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
                if let Some(index_ty) = invalid_index_type {
                    return Err(PropositionError::StructuralReadIndexType(index_ty));
                }
                Ok(*scalar_type)
            }
            Self::BooleanNot { operand } => {
                let operand_type = operand.validate_leaf_or_bounded(context, next)?;
                if !matches!(operand_type, ScalarType::BooleanBits(_)) {
                    return Err(PropositionError::BooleanNotTypeMismatch(operand_type));
                }
                Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE))
            }
            Self::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } => {
                let operand_type = operand.validate_leaf_or_bounded(context, next)?;
                let expected = ScalarType::Integer(*source_type);
                if operand_type != expected || !source_type.can_exact_cast_to(*target_type) {
                    return Err(PropositionError::IntegerExactCastTypeMismatch {
                        source: expected,
                        target: ScalarType::Integer(*target_type),
                        operand: operand_type,
                    });
                }
                Ok(ScalarType::Integer(*target_type))
            }
            Self::BooleanEqual { left, right } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                if !matches!(left_type, ScalarType::BooleanBits(_))
                    || !matches!(right_type, ScalarType::BooleanBits(_))
                {
                    return Err(PropositionError::BooleanEqualTypeMismatch {
                        left: left_type,
                        right: right_type,
                    });
                }
                Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE))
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
            } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                validate_integer_comparison_operand_types(*scalar_type, left_type, right_type)?;
                Ok(ScalarType::BooleanBits(crate::BooleanWidth::BYTE))
            }
            Self::IeeeFloatBits { format, operand } => {
                let operand_type = operand.validate_leaf_or_bounded(context, next)?;
                let expected = ScalarType::IeeeFloat(*format);
                if operand_type != expected {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: expected,
                        right: operand_type,
                    });
                }
                Ok(ScalarType::Integer(format.bits_type()))
            }
            Self::IntegerBitwiseNot {
                scalar_type,
                operand,
            } => {
                let operand_type = operand.validate_leaf_or_bounded(context, next)?;
                let expected = ScalarType::Integer(*scalar_type);
                if scalar_type.width().is_none() {
                    return Err(PropositionError::WordOperationRequiresWidth);
                }
                if operand_type != expected {
                    return Err(PropositionError::IntegerBitwiseNotTypeMismatch {
                        expected,
                        operand: operand_type,
                    });
                }
                Ok(expected)
            }
            Self::IntegerWiden {
                source_type,
                target_type,
                operand,
            } => {
                let operand_type = operand.validate_leaf_or_bounded(context, next)?;
                let expected = ScalarType::Integer(*source_type);
                if operand_type != expected || !source_type.can_widen_to(*target_type) {
                    return Err(PropositionError::IntegerWidenTypeMismatch {
                        source: expected,
                        target: ScalarType::Integer(*target_type),
                        operand: operand_type,
                    });
                }
                Ok(ScalarType::Integer(*target_type))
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
            } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                validate_word_operand_types(*scalar_type, left_type, right_type)?;
                Ok(ScalarType::Integer(*scalar_type))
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
                let value_ty = value.validate_leaf_or_bounded(context, next)?;
                let count_ty = count.validate_leaf_or_bounded(context, next)?;
                validate_integer_shift_operand_types(*value_type, *count_type, value_ty, count_ty)?;
                Ok(ScalarType::Integer(*value_type))
            }
            Self::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                validate_exact_integer_operand_types(
                    *scalar_type,
                    left_type,
                    right_type,
                    IntegerType::admits_exact_subtract_operands,
                )?;
                Ok(ScalarType::Integer(*scalar_type))
            }
            Self::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                validate_exact_integer_operand_types(
                    *scalar_type,
                    left_type,
                    right_type,
                    IntegerType::admits_exact_add_operands,
                )?;
                Ok(ScalarType::Integer(*scalar_type))
            }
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
            } => {
                let left_type = left.validate_leaf_or_bounded(context, next)?;
                let right_type = right.validate_leaf_or_bounded(context, next)?;
                validate_integer_operand_types(*scalar_type, left_type, right_type)?;
                Ok(ScalarType::Integer(*scalar_type))
            }
        }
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
                // :StructuralReadCanonicality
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
                if !matches!(operand.scalar_type(), ScalarType::BooleanBits(_)) {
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
                if !matches!(left.scalar_type(), ScalarType::BooleanBits(_))
                    || !matches!(right.scalar_type(), ScalarType::BooleanBits(_))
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
