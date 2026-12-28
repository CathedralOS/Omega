// Extracts bitfield views, integer order/equality constraints, negated-goal hints, and unit-disjunction implications from prover facts.

use super::*;

#[derive(Clone, Copy)]
pub(super) enum MathRelationHint {
    Equal,
    NotEqual,
    LessThan,
    LessOrEqual,
}

impl Prover<'_> {
    pub(in crate::proofs::prove) fn definition_rhs(&self, id: ValueId) -> Option<&ScalarTerm> {
        let equation_index = (*self.definitions.get(id)?)?;
        let fact_index = *self.equations.get(equation_index)?;
        let (left, right) = self.facts[fact_index].proposition().as_equal()?;
        match (left, right) {
            (ScalarTerm::Value { id: lhs, .. }, rhs) if *lhs == id => Some(rhs),
            (lhs, ScalarTerm::Value { id: rhs, .. }) if *rhs == id => Some(lhs),
            _ => None,
        }
    }

    pub(super) fn resolve_const_scalar(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<ScalarTerm> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Boolean(_) | semantic_vocabulary::scalar_integer_literal!() => {
                Some(term.clone())
            }
            ScalarTerm::Value { id, .. } => {
                if let Some(Some(lit)) = forced.get(*id) {
                    return Some(lit.clone());
                }
                let right_operand = self.definition_rhs(*id)?;
                self.resolve_const_scalar(right_operand, forced, depth - 1)
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    pub(super) fn resolve_const_u128(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<(IntegerType, u128)> {
        let literal = self.resolve_const_scalar(term, forced, depth)?;
        let (integer, value) = literal.integer_value()?;
        let width = u32::from(integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        let all = width_mask_u128(width);
        let raw = match value {
            semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => unsigned_value & all,
            semantic_vocabulary::IntegerValue::Signed(signed_value) => (signed_value as u128) & all,
        };
        Some((integer, raw))
    }

    /// Recognize bitfield extractions like `v`, `v & mask`, `v >> shift`, and
    /// `(v >> shift) & mask` through SSA definitions. Returns
    /// `(base_value, integer_type, shift, post_shift_mask)`.
    pub(super) fn extract_bitfield_view(
        &self,
        term: &ScalarTerm,
        forced: &ValueRows<Option<ScalarTerm>>,
        depth: u8,
    ) -> Option<(ValueId, IntegerType, u32, u128)> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(integer),
            } => {
                let width = u32::from(integer.bits()?);
                if width == 0 || width > 128 {
                    return None;
                }
                if let Some(rhs) = self.definition_rhs(*id)
                    && let Some(inner) = self.extract_bitfield_view(rhs, forced, depth - 1)
                    && inner.1 == *integer
                {
                    return Some(inner);
                }
                Some((*id, *integer, 0, width_mask_u128(width)))
            }
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type,
                left,
                right,
            } => {
                let width = u32::from(scalar_type.bits()?);
                if width == 0 || width > 128 {
                    return None;
                }
                if let Some((ty, mask)) = self.resolve_const_u128(right, forced, depth - 1)
                    && ty == *scalar_type
                    && let Some((id, base_ty, shift, base_mask)) =
                        self.extract_bitfield_view(left, forced, depth - 1)
                    && base_ty == *scalar_type
                {
                    return Some((id, base_ty, shift, base_mask & mask));
                }
                if let Some((ty, mask)) = self.resolve_const_u128(left, forced, depth - 1)
                    && ty == *scalar_type
                    && let Some((id, base_ty, shift, base_mask)) =
                        self.extract_bitfield_view(right, forced, depth - 1)
                    && base_ty == *scalar_type
                {
                    return Some((id, base_ty, shift, base_mask & mask));
                }
                None
            }
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                value,
                count,
                ..
            } => {
                let width = u32::from(value_type.bits()?);
                if width == 0 || width > 128 || is_signed_integer(*value_type) {
                    return None;
                }
                let (_, shift_raw) = self.resolve_const_u128(count, forced, depth - 1)?;
                let shift = u32::try_from(shift_raw).ok()?;
                if shift >= width {
                    return None;
                }
                let (id, base_ty, base_shift, base_mask) =
                    self.extract_bitfield_view(value, forced, depth - 1)?;
                if base_ty != *value_type {
                    return None;
                }
                let total_shift = base_shift.checked_add(shift)?;
                if total_shift >= width {
                    return None;
                }
                Some((id, base_ty, total_shift, base_mask >> shift))
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    pub(super) fn collect_term_truth(
        &self,
        term: &ScalarTerm,
        polarity: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        if depth == 0 {
            return true;
        }
        match term {
            ScalarTerm::Boolean(value) => *value == polarity,
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            } => {
                if let Some(rhs) = self.definition_rhs(*id) {
                    return self.collect_term_truth(rhs, polarity, hints, depth - 1);
                }
                hints.force_value(*id, ScalarTerm::Boolean(polarity))
            }
            ScalarTerm::BooleanNot { operand } => {
                self.collect_term_truth(operand, !polarity, hints, depth - 1)
            }
            ScalarTerm::BooleanEqual { left, right } => {
                if let Some(ScalarTerm::Boolean(lit)) =
                    self.resolve_const_scalar(right, &hints.forced, depth - 1)
                {
                    return self.collect_term_truth(left, polarity == lit, hints, depth - 1);
                }
                if let Some(ScalarTerm::Boolean(lit)) =
                    self.resolve_const_scalar(left, &hints.forced, depth - 1)
                {
                    return self.collect_term_truth(right, polarity == lit, hints, depth - 1);
                }
                if let (
                    ScalarTerm::Value { id: left_id, .. },
                    ScalarTerm::Value { id: right_id, .. },
                ) = (left.as_ref(), right.as_ref())
                {
                    let left_alias = self.unwrap_value_alias(*left_id);
                    let right_alias = self.unwrap_value_alias(*right_id);
                    if left_alias != right_alias {
                        if polarity {
                            if !hints.add_equal_boolean_pair(left_alias, right_alias) {
                                return false;
                            }
                        } else if !hints.add_distinct_boolean_pair(left_alias, right_alias) {
                            return false;
                        }
                    }
                }
                true
            }
            ScalarTerm::IntegerEqual {
                scalar_type,
                left,
                right,
            } => self.collect_integer_equality_hint(
                *scalar_type,
                left,
                right,
                polarity,
                hints,
                depth - 1,
            ),
            ScalarTerm::IntegerLessThan {
                scalar_type,
                left,
                right,
            } => {
                if polarity {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    )
                } else {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        right,
                        left,
                        false,
                        hints,
                        depth - 1,
                    )
                }
            }
            ScalarTerm::IntegerLessOrEqual {
                scalar_type,
                left,
                right,
            } => {
                if polarity {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        left,
                        right,
                        false,
                        hints,
                        depth - 1,
                    )
                } else {
                    self.collect_integer_order_hint(
                        *scalar_type,
                        right,
                        left,
                        true,
                        hints,
                        depth - 1,
                    )
                }
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => true,
        }
    }

    pub(super) fn unwrap_value_alias(&self, mut id: ValueId) -> ValueId {
        for _ in 0..8 {
            if let Some(ScalarTerm::Value { id: next, .. }) = self.definition_rhs(id) {
                id = *next;
            } else {
                break;
            }
        }
        id
    }

    pub(super) fn extract_variable_bitand(
        &self,
        term: &ScalarTerm,
        depth: u8,
    ) -> Option<(ValueId, ValueId)> {
        if depth == 0 {
            return None;
        }
        match term {
            ScalarTerm::Value { id, .. } => {
                let right_operand = self.definition_rhs(*id)?;
                self.extract_variable_bitand(right_operand, depth - 1)
            }
            ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
                let ScalarTerm::Value { id: left_id, .. } = left.as_ref() else {
                    return None;
                };
                let ScalarTerm::Value { id: right_id, .. } = right.as_ref() else {
                    return None;
                };
                Some((
                    self.unwrap_value_alias(*left_id),
                    self.unwrap_value_alias(*right_id),
                ))
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    pub(super) fn has_computed_definition(&self, id: ValueId) -> bool {
        self.definition_rhs(id)
            .is_some_and(|rhs| !matches!(rhs, ScalarTerm::Value { .. }))
    }

    pub(super) fn is_assignable_structural_read_target(&self, id: ValueId) -> bool {
        !self.definition_rhs(id).is_some_and(|rhs| {
            !matches!(
                rhs,
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
            )
        })
    }

    pub(super) fn collect_integer_equality_hint(
        &self,
        integer: IntegerType,
        left: &ScalarTerm,
        right: &ScalarTerm,
        equal: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        let Some(width) = integer.bits().map(u32::from) else {
            return true;
        };
        if width == 0 || width > 128 {
            return true;
        }
        let all = width_mask_u128(width);
        for (expression, other) in [(left, right), (right, left)] {
            let Some((ty, raw)) = self.resolve_const_u128(other, &hints.forced, depth) else {
                continue;
            };
            if ty != integer {
                continue;
            }
            if let ScalarTerm::Value { id, .. } = expression {
                let target = self.unwrap_value_alias(*id);
                if self.is_assignable_structural_read_target(target) {
                    if equal {
                        if let Some(lit) = scalar_from_raw(integer, raw) {
                            return hints.force_value(target, lit);
                        }
                    } else {
                        hints.require_not_equal(target, integer, raw);
                    }
                    return true;
                }
            }
            if let Some((base_id, base_ty, shift, mask)) =
                self.extract_bitfield_view(expression, &hints.forced, depth)
                && base_ty == integer
            {
                let shifted_mask = (mask << shift) & all;
                if equal {
                    if (raw & !mask) != 0 {
                        return false;
                    }
                    let shifted_val = ((raw & mask) << shift) & shifted_mask;
                    return hints.require_bits(base_id, integer, shifted_mask, shifted_val);
                } else if raw == 0 && shifted_mask != 0 {
                    return hints.require_nonzero(base_id, integer, shifted_mask);
                } else if shift == 0 && mask == all {
                    hints.require_not_equal(base_id, integer, raw);
                }
                return true;
            }
            if raw == 0
                && let Some((a_id, b_id)) = self.extract_variable_bitand(expression, depth)
            {
                if !equal {
                    let ok_a = hints.require_nonzero(a_id, integer, 1);
                    let ok_b = a_id == b_id || hints.require_nonzero(b_id, integer, 1);
                    return ok_a && ok_b;
                } else if !self.has_computed_definition(a_id)
                    && hints.require_bits(a_id, integer, 1, 0)
                {
                    return true;
                } else if a_id != b_id && !self.has_computed_definition(b_id) {
                    return hints.require_bits(b_id, integer, 1, 0);
                }
                return true;
            }
        }
        if let (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) =
            (left, right)
        {
            let left_alias = self.unwrap_value_alias(*left_id);
            let right_alias = self.unwrap_value_alias(*right_id);
            if left_alias != right_alias {
                if equal {
                    if !hints.add_equal_integer_pair(left_alias, right_alias, integer) {
                        return false;
                    }
                } else if !hints.add_distinct_integer_pair(left_alias, right_alias, integer) {
                    return false;
                }
            }
        }
        true
    }
    pub(super) fn unwrap_order_value_term(
        &self,
        term: &ScalarTerm,
        integer: IntegerType,
    ) -> Option<(ValueId, IntegerType)> {
        match term {
            ScalarTerm::Value { id, .. } => {
                let target = self.unwrap_value_alias(*id);
                if !self.is_assignable_structural_read_target(target) {
                    return None;
                }
                Some((target, integer))
            }
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if *target_type == integer => {
                if let ScalarTerm::Value { id, .. } = operand.as_ref() {
                    let target = self.unwrap_value_alias(*id);
                    if self.is_assignable_structural_read_target(target) {
                        return Some((target, *source_type));
                    }
                }
                None
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    pub(super) fn collect_integer_order_hint(
        &self,
        integer: IntegerType,
        left: &ScalarTerm,
        right: &ScalarTerm,
        strict: bool,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        let Some(width) = integer.bits().map(u32::from) else {
            return true;
        };
        if width == 0 || width > 128 {
            return true;
        }
        let all = width_mask_u128(width);
        // `left < right` or `left <= right` with constant `right` -> upper bound on `left`.
        if let Some((ty, raw)) = self.resolve_const_u128(right, &hints.forced, depth)
            && ty == integer
        {
            if let Some((target, target_ty)) = self.unwrap_order_value_term(left, integer) {
                if let Some(narrowed) = narrow_bound_raw(integer, target_ty, raw, true, strict) {
                    return hints.tighten_upper(target, target_ty, narrowed.0, narrowed.1);
                }
                return true;
            }
            if !is_signed_integer(integer)
                && let ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left: add_left,
                    right: add_right,
                } = left
                && *scalar_type == integer
            {
                let mut ok = true;
                if let Some((a_id, a_ty)) = self.unwrap_order_value_term(add_left, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, a_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(a_id, a_ty, bound, bound_strict);
                }
                if let Some((b_id, b_ty)) = self.unwrap_order_value_term(add_right, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, b_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(b_id, b_ty, bound, bound_strict);
                }
                return ok;
            }
        }
        // `left < right` or `left <= right` with constant `left` -> lower bound on `right`.
        if let Some((ty, raw)) = self.resolve_const_u128(left, &hints.forced, depth)
            && ty == integer
        {
            if let Some((target, target_ty)) = self.unwrap_order_value_term(right, integer) {
                if let Some(narrowed) = narrow_bound_raw(integer, target_ty, raw, false, strict) {
                    return hints.tighten_lower(target, target_ty, narrowed.0, narrowed.1);
                }
                return true;
            }
            if !is_signed_integer(integer) {
                let expanded_right = match right {
                    ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(right),
                    other @ ScalarTerm::DeclarationApplication { .. }
                    | other @ ScalarTerm::Application { .. }
                    | other @ ScalarTerm::StructuralRead { .. }
                    | other @ ScalarTerm::IeeeFloatLiteral(_)
                    | other @ ScalarTerm::BooleanField { .. }
                    | other @ ScalarTerm::IntegerField { .. }
                    | other @ ScalarTerm::IeeeFloatField { .. }
                    | other @ ScalarTerm::ViewExtent { .. }
                    | other @ ScalarTerm::Boolean(_)
                    | other @ ScalarTerm::BooleanNot { .. }
                    | other @ ScalarTerm::BooleanEqual { .. }
                    | other @ ScalarTerm::IntegerEqual { .. }
                    | other @ ScalarTerm::IntegerLessThan { .. }
                    | other @ ScalarTerm::IntegerLessOrEqual { .. }
                    | other @ ScalarTerm::IntegerBitwiseAnd { .. }
                    | other @ ScalarTerm::IntegerBitwiseNot { .. }
                    | other @ ScalarTerm::IntegerWiden { .. }
                    | other @ ScalarTerm::IntegerExactCast { .. }
                    | other @ ScalarTerm::IntegerBitwiseOr { .. }
                    | other @ ScalarTerm::IntegerBitwiseXor { .. }
                    | other @ ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | other @ ScalarTerm::WrappingIntegerShiftRight { .. }
                    | other @ ScalarTerm::ExactIntegerShiftLeft { .. }
                    | other @ ScalarTerm::ExactIntegerShiftRight { .. }
                    | other @ ScalarTerm::ExactIntegerAdd { .. }
                    | other @ ScalarTerm::ExactIntegerSubtract { .. }
                    | other @ ScalarTerm::ExactIntegerMultiply { .. }
                    | other @ ScalarTerm::ExactIntegerDivide { .. }
                    | other @ ScalarTerm::ExactIntegerRemainder { .. }
                    | other @ ScalarTerm::WrappingIntegerDivide { .. }
                    | other @ ScalarTerm::WrappingIntegerRemainder { .. }
                    | other @ ScalarTerm::SaturatingIntegerDivide { .. }
                    | other @ ScalarTerm::SaturatingIntegerRemainder { .. }
                    | other @ ScalarTerm::Integer { .. }
                    | other @ ScalarTerm::WrappingIntegerAdd { .. }
                    | other @ ScalarTerm::SaturatingIntegerAdd { .. }
                    | other @ ScalarTerm::WrappingIntegerSubtract { .. }
                    | other @ ScalarTerm::SaturatingIntegerSubtract { .. }
                    | other @ ScalarTerm::WrappingIntegerMultiply { .. }
                    | other @ ScalarTerm::SaturatingIntegerMultiply { .. }
                    | other @ ScalarTerm::ByteSequencePredicate { .. }
                    | other @ ScalarTerm::WideInteger { .. }
                    | other @ ScalarTerm::IeeeFloatBits { .. } => other,
                };
                if let ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left: sub_left,
                    right: sub_right,
                } = expanded_right
                    && *scalar_type == integer
                {
                    if let Some((ty, c2)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                        && ty == integer
                    {
                        let Some(room) = c2.checked_sub(raw) else {
                            return false;
                        };
                        if strict && room == 0 {
                            return false;
                        }
                        if let Some((r_id, r_ty)) = self.unwrap_order_value_term(sub_right, integer)
                            && let Some((bound, bound_strict)) =
                                narrow_bound_raw(integer, r_ty, room, true, strict)
                        {
                            return hints.tighten_upper(r_id, r_ty, bound, bound_strict);
                        }
                        return true;
                    }
                    // Unsigned `raw <(=) sub_left - sub_right` implies `sub_right + raw + strict <= sub_left`.
                    if let (Some((l_id, l_ty)), Some((r_id, r_ty))) = (
                        self.unwrap_order_value_term(sub_left, integer),
                        self.unwrap_order_value_term(sub_right, integer),
                    ) && l_ty == integer
                        && r_ty == integer
                    {
                        let Some(gap) = raw.checked_add(u128::from(strict)) else {
                            return false;
                        };
                        if l_id == r_id {
                            return gap == 0;
                        }
                        hints.add_var_order_gap(r_id, l_id, integer, gap);
                        return true;
                    }
                }
            }
            if raw == 0
                && strict
                && !is_signed_integer(integer)
                && let Some((base_id, base_ty, shift, mask)) =
                    self.extract_bitfield_view(right, &hints.forced, depth)
                && base_ty == integer
            {
                let shifted_mask = (mask << shift) & all;
                if shifted_mask != 0 {
                    return hints.require_nonzero(base_id, integer, shifted_mask);
                }
            }
            return true;
        }
        // Unsigned `left <= C - rhs` implies `left <= C` (or `<`) and `rhs <= C` (or `<`).
        if !is_signed_integer(integer) {
            let expanded_right = match right {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(right),
                other @ ScalarTerm::DeclarationApplication { .. }
                | other @ ScalarTerm::Application { .. }
                | other @ ScalarTerm::StructuralRead { .. }
                | other @ ScalarTerm::IeeeFloatLiteral(_)
                | other @ ScalarTerm::BooleanField { .. }
                | other @ ScalarTerm::IntegerField { .. }
                | other @ ScalarTerm::IeeeFloatField { .. }
                | other @ ScalarTerm::ViewExtent { .. }
                | other @ ScalarTerm::Boolean(_)
                | other @ ScalarTerm::BooleanNot { .. }
                | other @ ScalarTerm::BooleanEqual { .. }
                | other @ ScalarTerm::IntegerEqual { .. }
                | other @ ScalarTerm::IntegerLessThan { .. }
                | other @ ScalarTerm::IntegerLessOrEqual { .. }
                | other @ ScalarTerm::IntegerBitwiseAnd { .. }
                | other @ ScalarTerm::IntegerBitwiseNot { .. }
                | other @ ScalarTerm::IntegerWiden { .. }
                | other @ ScalarTerm::IntegerExactCast { .. }
                | other @ ScalarTerm::IntegerBitwiseOr { .. }
                | other @ ScalarTerm::IntegerBitwiseXor { .. }
                | other @ ScalarTerm::WrappingIntegerShiftLeft { .. }
                | other @ ScalarTerm::WrappingIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerShiftLeft { .. }
                | other @ ScalarTerm::ExactIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerAdd { .. }
                | other @ ScalarTerm::ExactIntegerSubtract { .. }
                | other @ ScalarTerm::ExactIntegerMultiply { .. }
                | other @ ScalarTerm::ExactIntegerDivide { .. }
                | other @ ScalarTerm::ExactIntegerRemainder { .. }
                | other @ ScalarTerm::WrappingIntegerDivide { .. }
                | other @ ScalarTerm::WrappingIntegerRemainder { .. }
                | other @ ScalarTerm::SaturatingIntegerDivide { .. }
                | other @ ScalarTerm::SaturatingIntegerRemainder { .. }
                | other @ ScalarTerm::Integer { .. }
                | other @ ScalarTerm::WrappingIntegerAdd { .. }
                | other @ ScalarTerm::SaturatingIntegerAdd { .. }
                | other @ ScalarTerm::WrappingIntegerSubtract { .. }
                | other @ ScalarTerm::SaturatingIntegerSubtract { .. }
                | other @ ScalarTerm::WrappingIntegerMultiply { .. }
                | other @ ScalarTerm::SaturatingIntegerMultiply { .. }
                | other @ ScalarTerm::ByteSequencePredicate { .. }
                | other @ ScalarTerm::WideInteger { .. }
                | other @ ScalarTerm::IeeeFloatBits { .. } => other,
            };
            if let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left: sub_left,
                right: sub_right,
            } = expanded_right
                && *scalar_type == integer
                && let Some((ty, raw)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                && ty == integer
            {
                let mut ok = true;
                if let Some((l_id, l_ty)) = self.unwrap_order_value_term(left, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, l_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(l_id, l_ty, bound, bound_strict);
                }
                if let Some((r_id, r_ty)) = self.unwrap_order_value_term(sub_right, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, r_ty, raw, true, strict)
                {
                    ok &= hints.tighten_upper(r_id, r_ty, bound, bound_strict);
                }
                return ok;
            }
        }
        // Unsigned `(MAX - sub) < right` requires `sub >= 1` and `right >= 1`.
        if strict && !is_signed_integer(integer) {
            let expanded_left = match left {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(left),
                other @ ScalarTerm::DeclarationApplication { .. }
                | other @ ScalarTerm::Application { .. }
                | other @ ScalarTerm::StructuralRead { .. }
                | other @ ScalarTerm::IeeeFloatLiteral(_)
                | other @ ScalarTerm::BooleanField { .. }
                | other @ ScalarTerm::IntegerField { .. }
                | other @ ScalarTerm::IeeeFloatField { .. }
                | other @ ScalarTerm::ViewExtent { .. }
                | other @ ScalarTerm::Boolean(_)
                | other @ ScalarTerm::BooleanNot { .. }
                | other @ ScalarTerm::BooleanEqual { .. }
                | other @ ScalarTerm::IntegerEqual { .. }
                | other @ ScalarTerm::IntegerLessThan { .. }
                | other @ ScalarTerm::IntegerLessOrEqual { .. }
                | other @ ScalarTerm::IntegerBitwiseAnd { .. }
                | other @ ScalarTerm::IntegerBitwiseNot { .. }
                | other @ ScalarTerm::IntegerWiden { .. }
                | other @ ScalarTerm::IntegerExactCast { .. }
                | other @ ScalarTerm::IntegerBitwiseOr { .. }
                | other @ ScalarTerm::IntegerBitwiseXor { .. }
                | other @ ScalarTerm::WrappingIntegerShiftLeft { .. }
                | other @ ScalarTerm::WrappingIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerShiftLeft { .. }
                | other @ ScalarTerm::ExactIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerAdd { .. }
                | other @ ScalarTerm::ExactIntegerSubtract { .. }
                | other @ ScalarTerm::ExactIntegerMultiply { .. }
                | other @ ScalarTerm::ExactIntegerDivide { .. }
                | other @ ScalarTerm::ExactIntegerRemainder { .. }
                | other @ ScalarTerm::WrappingIntegerDivide { .. }
                | other @ ScalarTerm::WrappingIntegerRemainder { .. }
                | other @ ScalarTerm::SaturatingIntegerDivide { .. }
                | other @ ScalarTerm::SaturatingIntegerRemainder { .. }
                | other @ ScalarTerm::Integer { .. }
                | other @ ScalarTerm::WrappingIntegerAdd { .. }
                | other @ ScalarTerm::SaturatingIntegerAdd { .. }
                | other @ ScalarTerm::WrappingIntegerSubtract { .. }
                | other @ ScalarTerm::SaturatingIntegerSubtract { .. }
                | other @ ScalarTerm::WrappingIntegerMultiply { .. }
                | other @ ScalarTerm::SaturatingIntegerMultiply { .. }
                | other @ ScalarTerm::ByteSequencePredicate { .. }
                | other @ ScalarTerm::WideInteger { .. }
                | other @ ScalarTerm::IeeeFloatBits { .. } => other,
            };
            if let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left: sub_left,
                right: sub_right,
            } = expanded_left
                && *scalar_type == integer
                && let Some((ty, c_raw)) = self.resolve_const_u128(sub_left, &hints.forced, depth)
                && ty == integer
                && c_raw == all
            {
                let mut ok = true;
                if let Some((s_id, s_ty)) = self.unwrap_order_value_term(sub_right, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, s_ty, 0, false, true)
                {
                    ok &= hints.tighten_lower(s_id, s_ty, bound, bound_strict);
                }
                if let Some((r_id, r_ty)) = self.unwrap_order_value_term(right, integer)
                    && let Some((bound, bound_strict)) =
                        narrow_bound_raw(integer, r_ty, 0, false, true)
                {
                    ok &= hints.tighten_lower(r_id, r_ty, bound, bound_strict);
                }
                return ok;
            }
        }
        // Unsigned `base_l - sub_l <(=) base_r - sub_r` (through 1-step SSA definitions)
        // steers `sub_r + strict <= sub_l` and, when bases differ and are assignable, `base_l <= base_r`.
        if !is_signed_integer(integer) {
            let expanded_left = if let ScalarTerm::Value { id, .. } = left {
                let alias = self.unwrap_value_alias(*id);
                self.definition_rhs(alias)
                    .or_else(|| self.definition_rhs(*id))
                    .unwrap_or(left)
            } else {
                left
            };
            let expanded_right = if let ScalarTerm::Value { id, .. } = right {
                let alias = self.unwrap_value_alias(*id);
                self.definition_rhs(alias)
                    .or_else(|| self.definition_rhs(*id))
                    .unwrap_or(right)
            } else {
                right
            };
            if let (
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: left_type,
                    left: base_left,
                    right: sub_left,
                },
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: right_type,
                    left: base_right,
                    right: sub_right,
                },
            ) = (expanded_left, expanded_right)
                && *left_type == integer
                && *right_type == integer
                && let (
                    ScalarTerm::Value {
                        id: base_left_raw, ..
                    },
                    ScalarTerm::Value {
                        id: base_right_raw, ..
                    },
                ) = (base_left.as_ref(), base_right.as_ref())
            {
                let base_left_id = self.unwrap_value_alias(*base_left_raw);
                let base_right_id = self.unwrap_value_alias(*base_right_raw);
                let bases_match = base_left_id == base_right_id
                    || hints.equal_pairs.iter().any(|&(first, second)| {
                        (first == base_left_id && second == base_right_id)
                            || (first == base_right_id && second == base_left_id)
                    })
                    || matches!(
                        (
                            self.definition_rhs(base_left_id),
                            self.definition_rhs(base_right_id)
                        ),
                        (Some(left_def), Some(right_def)) if left_def == right_def
                    )
                    || hints.equal_pairs.iter().any(|&(first, second)| {
                        let middle = if first == base_left_id {
                            Some(second)
                        } else if second == base_left_id {
                            Some(first)
                        } else {
                            None
                        };
                        middle.is_some_and(|mid| {
                            mid == base_right_id
                                || hints.equal_pairs.iter().any(|&(pair_left, pair_right)| {
                                    (pair_left == mid && pair_right == base_right_id)
                                        || (pair_left == base_right_id && pair_right == mid)
                                })
                        })
                    });
                if let (Some((sub_left_id, sub_left_ty)), Some((sub_right_id, sub_right_ty))) = (
                    self.unwrap_order_value_term(sub_left, integer),
                    self.unwrap_order_value_term(sub_right, integer),
                ) && sub_left_ty == integer
                    && sub_right_ty == integer
                {
                    if sub_left_id == sub_right_id && bases_match {
                        return !strict;
                    }
                    if sub_left_id != sub_right_id {
                        hints.add_var_order_gap(
                            sub_right_id,
                            sub_left_id,
                            integer,
                            u128::from(strict),
                        );
                    }
                    if !bases_match
                        && base_left_id != base_right_id
                        && self.is_assignable_structural_read_target(base_left_id)
                        && self.is_assignable_structural_read_target(base_right_id)
                    {
                        hints.add_var_order_gap(base_left_id, base_right_id, integer, 0);
                    }
                    if self.is_assignable_structural_read_target(base_left_id) {
                        hints.add_var_order_gap(sub_left_id, base_left_id, integer, 0);
                    }
                    if self.is_assignable_structural_read_target(base_right_id) {
                        hints.add_var_order_gap(sub_right_id, base_right_id, integer, 0);
                    }
                    return true;
                }
            }
        }
        // Unsigned `a + c <(=) b` (including through a single SSA definition on `left`).
        if !is_signed_integer(integer)
            && let Some((b_id, b_ty)) = self.unwrap_order_value_term(right, integer)
            && b_ty == integer
        {
            let expanded_left = match left {
                ScalarTerm::Value { id, .. } => self.definition_rhs(*id).unwrap_or(left),
                other @ ScalarTerm::DeclarationApplication { .. }
                | other @ ScalarTerm::Application { .. }
                | other @ ScalarTerm::StructuralRead { .. }
                | other @ ScalarTerm::IeeeFloatLiteral(_)
                | other @ ScalarTerm::BooleanField { .. }
                | other @ ScalarTerm::IntegerField { .. }
                | other @ ScalarTerm::IeeeFloatField { .. }
                | other @ ScalarTerm::ViewExtent { .. }
                | other @ ScalarTerm::Boolean(_)
                | other @ ScalarTerm::BooleanNot { .. }
                | other @ ScalarTerm::BooleanEqual { .. }
                | other @ ScalarTerm::IntegerEqual { .. }
                | other @ ScalarTerm::IntegerLessThan { .. }
                | other @ ScalarTerm::IntegerLessOrEqual { .. }
                | other @ ScalarTerm::IntegerBitwiseAnd { .. }
                | other @ ScalarTerm::IntegerBitwiseNot { .. }
                | other @ ScalarTerm::IntegerWiden { .. }
                | other @ ScalarTerm::IntegerExactCast { .. }
                | other @ ScalarTerm::IntegerBitwiseOr { .. }
                | other @ ScalarTerm::IntegerBitwiseXor { .. }
                | other @ ScalarTerm::WrappingIntegerShiftLeft { .. }
                | other @ ScalarTerm::WrappingIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerShiftLeft { .. }
                | other @ ScalarTerm::ExactIntegerShiftRight { .. }
                | other @ ScalarTerm::ExactIntegerAdd { .. }
                | other @ ScalarTerm::ExactIntegerSubtract { .. }
                | other @ ScalarTerm::ExactIntegerMultiply { .. }
                | other @ ScalarTerm::ExactIntegerDivide { .. }
                | other @ ScalarTerm::ExactIntegerRemainder { .. }
                | other @ ScalarTerm::WrappingIntegerDivide { .. }
                | other @ ScalarTerm::WrappingIntegerRemainder { .. }
                | other @ ScalarTerm::SaturatingIntegerDivide { .. }
                | other @ ScalarTerm::SaturatingIntegerRemainder { .. }
                | other @ ScalarTerm::Integer { .. }
                | other @ ScalarTerm::WrappingIntegerAdd { .. }
                | other @ ScalarTerm::SaturatingIntegerAdd { .. }
                | other @ ScalarTerm::WrappingIntegerSubtract { .. }
                | other @ ScalarTerm::SaturatingIntegerSubtract { .. }
                | other @ ScalarTerm::WrappingIntegerMultiply { .. }
                | other @ ScalarTerm::SaturatingIntegerMultiply { .. }
                | other @ ScalarTerm::ByteSequencePredicate { .. }
                | other @ ScalarTerm::WideInteger { .. }
                | other @ ScalarTerm::IeeeFloatBits { .. } => other,
            };
            if let ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left: add_left,
                right: add_right,
            } = expanded_left
                && *scalar_type == integer
            {
                let pair = if let Some((ty, c_raw)) =
                    self.resolve_const_u128(add_right, &hints.forced, depth)
                    && ty == integer
                    && let Some((a_id, a_ty)) = self.unwrap_order_value_term(add_left, integer)
                    && a_ty == integer
                {
                    Some((a_id, c_raw))
                } else if let Some((ty, c_raw)) =
                    self.resolve_const_u128(add_left, &hints.forced, depth)
                    && ty == integer
                    && let Some((a_id, a_ty)) = self.unwrap_order_value_term(add_right, integer)
                    && a_ty == integer
                {
                    Some((a_id, c_raw))
                } else {
                    None
                };
                if let Some((a_id, c_raw)) = pair {
                    let Some(gap) = c_raw.checked_add(u128::from(strict)) else {
                        return false;
                    };
                    if a_id == b_id {
                        return gap == 0;
                    }
                    hints.add_var_order_gap(a_id, b_id, integer, gap);
                    return true;
                }
            }
        }
        // Two-variable ordering `a < b` or `a <= b`.
        if let (Some((a_id, a_ty)), Some((b_id, b_ty))) = (
            self.unwrap_order_value_term(left, integer),
            self.unwrap_order_value_term(right, integer),
        ) && a_ty == integer
            && b_ty == integer
        {
            if a_id == b_id {
                return !strict;
            }
            if strict && hints.equal(a_id, b_id) {
                return false;
            }
            hints.add_var_order(a_id, b_id, integer, strict);
        }
        true
    }

    pub(super) fn collect_proposition_hints(
        &self,
        prop: &Proposition,
        hints: &mut GuidedHints,
        expand_nested_disj: bool,
        depth: u8,
    ) -> bool {
        if depth == 0 {
            return true;
        }
        match prop {
            Proposition::Falsehood => false,
            Proposition::Truth => true,
            Proposition::Conjunction(parts) => parts.iter().all(|part| {
                self.collect_proposition_hints(part, hints, expand_nested_disj, depth - 1)
            }),
            Proposition::Disjunction(parts) => {
                if let [Proposition::LessThan(a1, b1), Proposition::LessThan(a2, b2)] =
                    parts.as_slice()
                    && a1 == b2
                    && b1 == a2
                    && let Some(integer) = a1.scalar_type().as_integer()
                {
                    if !is_signed_integer(integer) {
                        if let Some((ty, raw)) =
                            self.resolve_const_u128(a1, &hints.forced, depth - 1)
                            && ty == integer
                            && raw == 0
                        {
                            return self.collect_integer_order_hint(
                                integer,
                                a1,
                                b1,
                                true,
                                hints,
                                depth - 1,
                            );
                        }
                        if let Some((ty, raw)) =
                            self.resolve_const_u128(b1, &hints.forced, depth - 1)
                            && ty == integer
                            && raw == 0
                        {
                            return self.collect_integer_order_hint(
                                integer,
                                b1,
                                a1,
                                true,
                                hints,
                                depth - 1,
                            );
                        }
                    }
                    return self.collect_integer_equality_hint(
                        integer,
                        a1,
                        b1,
                        false,
                        hints,
                        depth - 1,
                    );
                }
                if !expand_nested_disj {
                    return true;
                }
                for part in parts {
                    let mut branch_hints = hints.clone();
                    if self.collect_proposition_hints(part, &mut branch_hints, true, depth - 1) {
                        *hints = branch_hints;
                        return true;
                    }
                }
                false
            }
            Proposition::Equal(left, right) => {
                if let ScalarTerm::Integer { scalar_type, .. }
                | ScalarTerm::Value {
                    scalar_type: ScalarType::Integer(scalar_type),
                    ..
                } = left
                {
                    let integer = *scalar_type;
                    if let (
                        ScalarTerm::Value { id: result_id, .. },
                        ScalarTerm::ExactIntegerMultiply {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerMultiply {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                        ScalarTerm::Value { id: result_id, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (operand_left.as_ref(), operand_right.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Multiply,
                            result: *result_id,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    } else if let (
                        ScalarTerm::Value { id: result_id, .. },
                        ScalarTerm::ExactIntegerAdd {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerAdd {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                        ScalarTerm::Value { id: result_id, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (operand_left.as_ref(), operand_right.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Add,
                            result: *result_id,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    } else if let (
                        ScalarTerm::Value { id: result_id, .. },
                        ScalarTerm::ExactIntegerSubtract {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                    )
                    | (
                        ScalarTerm::ExactIntegerSubtract {
                            left: operand_left,
                            right: operand_right,
                            ..
                        },
                        ScalarTerm::Value { id: result_id, .. },
                    ) = (left, right)
                        && let (
                            ScalarTerm::Value { id: a_id, .. },
                            ScalarTerm::Value { id: b_id, .. },
                        ) = (operand_left.as_ref(), operand_right.as_ref())
                    {
                        hints.join_arith.push(JoinArithmeticHint {
                            kind: JoinArithmeticKind::Subtract,
                            result: *result_id,
                            left: *a_id,
                            right: *b_id,
                            integer,
                        });
                    }
                    return self.collect_integer_equality_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                if left.scalar_type()
                    == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                {
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(right, &hints.forced, depth - 1)
                    {
                        return self.collect_term_truth(left, lit, hints, depth - 1);
                    }
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(left, &hints.forced, depth - 1)
                    {
                        return self.collect_term_truth(right, lit, hints, depth - 1);
                    }
                    if let (
                        ScalarTerm::Value { id: left_id, .. },
                        ScalarTerm::Value { id: right_id, .. },
                    ) = (left, right)
                    {
                        let left_alias = self.unwrap_value_alias(*left_id);
                        let right_alias = self.unwrap_value_alias(*right_id);
                        if left_alias != right_alias {
                            return hints.add_equal_boolean_pair(left_alias, right_alias);
                        }
                    }
                }
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_equality_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::LessThan(left, right) => {
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_order_hint(
                        integer,
                        left,
                        right,
                        true,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::LessOrEqual(left, right) => {
                if let Some(integer) = left.scalar_type().as_integer() {
                    return self.collect_integer_order_hint(
                        integer,
                        left,
                        right,
                        false,
                        hints,
                        depth - 1,
                    );
                }
                true
            }
            Proposition::Implication {
                premise,
                conclusion,
            } if **conclusion == Proposition::Falsehood => match premise.as_ref() {
                Proposition::Equal(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_equality_hint(
                            integer,
                            left,
                            right,
                            false,
                            hints,
                            depth - 1,
                        );
                    }
                    if left.scalar_type()
                        == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    {
                        if let Some(ScalarTerm::Boolean(lit)) =
                            self.resolve_const_scalar(right, &hints.forced, depth - 1)
                        {
                            return self.collect_term_truth(left, !lit, hints, depth - 1);
                        }
                        if let Some(ScalarTerm::Boolean(lit)) =
                            self.resolve_const_scalar(left, &hints.forced, depth - 1)
                        {
                            return self.collect_term_truth(right, !lit, hints, depth - 1);
                        }
                    }
                    true
                }
                Proposition::LessThan(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_order_hint(
                            integer,
                            right,
                            left,
                            false,
                            hints,
                            depth - 1,
                        );
                    }
                    true
                }
                Proposition::LessOrEqual(left, right) => {
                    if let Some(integer) = left.scalar_type().as_integer() {
                        return self.collect_integer_order_hint(
                            integer,
                            right,
                            left,
                            true,
                            hints,
                            depth - 1,
                        );
                    }
                    true
                }
                Proposition::IntegerMathEqual(left, right) => self
                    .collect_integer_math_relation_hint(
                        left,
                        right,
                        MathRelationHint::NotEqual,
                        hints,
                        depth - 1,
                    ),
                Proposition::IntegerMathLessThan(left, right) => self
                    .collect_integer_math_relation_hint(
                        right,
                        left,
                        MathRelationHint::LessOrEqual,
                        hints,
                        depth - 1,
                    ),
                Proposition::IntegerMathLessOrEqual(left, right) => self
                    .collect_integer_math_relation_hint(
                        right,
                        left,
                        MathRelationHint::LessThan,
                        hints,
                        depth - 1,
                    ),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => true,
            },
            Proposition::IntegerMathEqual(left, right) => self.collect_integer_math_relation_hint(
                left,
                right,
                MathRelationHint::Equal,
                hints,
                depth - 1,
            ),
            Proposition::IntegerMathLessThan(left, right) => self
                .collect_integer_math_relation_hint(
                    left,
                    right,
                    MathRelationHint::LessThan,
                    hints,
                    depth - 1,
                ),
            Proposition::IntegerMathLessOrEqual(left, right) => self
                .collect_integer_math_relation_hint(
                    left,
                    right,
                    MathRelationHint::LessOrEqual,
                    hints,
                    depth - 1,
                ),
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => true,
        }
    }

    pub(super) fn collect_integer_math_relation_hint(
        &self,
        left: &semantic_vocabulary::IntegerMathTerm,
        right: &semantic_vocabulary::IntegerMathTerm,
        relation: MathRelationHint,
        hints: &mut GuidedHints,
        depth: u8,
    ) -> bool {
        use semantic_vocabulary::IntegerMathTerm;
        if depth == 0 {
            return true;
        }
        let math_lit_raw =
            |integer: IntegerType, lit: semantic_vocabulary::IntegerMathLiteral| -> Option<u128> {
                let width = u32::from(integer.bits()?);
                if width == 0 || width > 128 {
                    return None;
                }
                let mask = width_mask_u128(width);
                if is_signed_integer(integer) {
                    let signed = if lit.negative() {
                        if lit.magnitude() == (1u128 << 127) && width == 128 {
                            i128::MIN
                        } else {
                            -i128::try_from(lit.magnitude()).ok()?
                        }
                    } else {
                        i128::try_from(lit.magnitude()).ok()?
                    };
                    ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Signed(signed))
                        .ok()?;
                    Some((signed as u128) & mask)
                } else {
                    if lit.negative() {
                        return None;
                    }
                    let unsigned = lit.magnitude();
                    ScalarTerm::integer(
                        integer,
                        semantic_vocabulary::IntegerValue::Unsigned(unsigned),
                    )
                    .ok()?;
                    Some(unsigned & mask)
                }
            };
        let as_scalar_integer = |term: &IntegerMathTerm,
                                 expected: IntegerType|
         -> Option<ScalarTerm> {
            match term {
                IntegerMathTerm::MathValue { source_type, value } if *source_type == expected => {
                    Some(ScalarTerm::value(*value, ScalarType::Integer(*source_type)))
                }
                IntegerMathTerm::IntegerLiteral(lit) => {
                    let raw = math_lit_raw(expected, *lit)?;
                    scalar_from_raw(expected, raw)
                }
                IntegerMathTerm::Embed(scalar)
                    if scalar.scalar_type().as_integer() == Some(expected) =>
                {
                    Some(scalar.as_ref().clone())
                }
                IntegerMathTerm::MathValue { .. }
                | IntegerMathTerm::Embed(_)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..)
                | IntegerMathTerm::ShiftLeft { .. } => None,
            }
        };
        let inferred_type = match (left, right) {
            (IntegerMathTerm::MathValue { source_type, .. }, _)
            | (_, IntegerMathTerm::MathValue { source_type, .. }) => Some(*source_type),
            (IntegerMathTerm::Embed(scalar), _) | (_, IntegerMathTerm::Embed(scalar)) => {
                scalar.scalar_type().as_integer()
            }
            (
                IntegerMathTerm::IntegerLiteral(_)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..)
                | IntegerMathTerm::ShiftLeft { .. },
                IntegerMathTerm::IntegerLiteral(_)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..)
                | IntegerMathTerm::ShiftLeft { .. },
            ) => None,
        };
        if let Some(integer) = inferred_type
            && let (Some(left_scalar), Some(right_scalar)) = (
                as_scalar_integer(left, integer),
                as_scalar_integer(right, integer),
            )
        {
            return match relation {
                MathRelationHint::Equal => self.collect_integer_equality_hint(
                    integer,
                    &left_scalar,
                    &right_scalar,
                    true,
                    hints,
                    depth - 1,
                ),
                MathRelationHint::NotEqual => self.collect_integer_equality_hint(
                    integer,
                    &left_scalar,
                    &right_scalar,
                    false,
                    hints,
                    depth - 1,
                ),
                MathRelationHint::LessThan => self.collect_integer_order_hint(
                    integer,
                    &left_scalar,
                    &right_scalar,
                    true,
                    hints,
                    depth - 1,
                ),
                MathRelationHint::LessOrEqual => self.collect_integer_order_hint(
                    integer,
                    &left_scalar,
                    &right_scalar,
                    false,
                    hints,
                    depth - 1,
                ),
            };
        }
        // Handle out-of-range literals against a single `MathValue` cleanly.
        if let (
            IntegerMathTerm::MathValue { source_type, value },
            IntegerMathTerm::IntegerLiteral(lit),
        ) = (left, right)
            && !is_signed_integer(*source_type)
            && lit.negative()
        {
            let _ = value;
            return matches!(relation, MathRelationHint::NotEqual);
        }
        if let (
            IntegerMathTerm::IntegerLiteral(lit),
            IntegerMathTerm::MathValue { source_type, value },
        ) = (left, right)
            && !is_signed_integer(*source_type)
            && lit.negative()
        {
            let _ = value;
            return !matches!(relation, MathRelationHint::Equal);
        }
        true
    }

    pub(super) fn collect_negated_goal_hints(
        &self,
        goal: &Proposition,
        hints: &mut GuidedHints,
    ) -> bool {
        match goal {
            Proposition::Falsehood => true,
            Proposition::Truth => false,
            Proposition::LessOrEqual(left, right) => self.collect_proposition_hints(
                &Proposition::LessThan(right.clone(), left.clone()),
                hints,
                false,
                8,
            ),
            Proposition::LessThan(left, right) => self.collect_proposition_hints(
                &Proposition::LessOrEqual(right.clone(), left.clone()),
                hints,
                false,
                8,
            ),
            Proposition::Equal(left, right) => match left.scalar_type() {
                ScalarType::BooleanBits(_) => {
                    if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(right, &hints.forced, 8)
                    {
                        self.collect_term_truth(left, !lit, hints, 8)
                    } else if let Some(ScalarTerm::Boolean(lit)) =
                        self.resolve_const_scalar(left, &hints.forced, 8)
                    {
                        self.collect_term_truth(right, !lit, hints, 8)
                    } else {
                        if let (
                            ScalarTerm::Value { id: left_id, .. },
                            ScalarTerm::Value { id: right_id, .. },
                        ) = (left, right)
                        {
                            let left_alias = self.unwrap_value_alias(*left_id);
                            let right_alias = self.unwrap_value_alias(*right_id);
                            if left_alias != right_alias
                                && !hints.add_distinct_boolean_pair(left_alias, right_alias)
                            {
                                return false;
                            }
                        } else if let (
                            ScalarTerm::Value { id: value_id, .. },
                            ScalarTerm::BooleanNot { operand },
                        )
                        | (
                            ScalarTerm::BooleanNot { operand },
                            ScalarTerm::Value { id: value_id, .. },
                        ) = (left, right)
                            && let ScalarTerm::Value { id: operand_id, .. } = operand.as_ref()
                        {
                            let value_alias = self.unwrap_value_alias(*value_id);
                            let operand_alias = self.unwrap_value_alias(*operand_id);
                            if value_alias != operand_alias {
                                return hints.add_equal_boolean_pair(value_alias, operand_alias);
                            }
                        }
                        true
                    }
                }
                ScalarType::Integer(integer) => {
                    self.collect_integer_equality_hint(integer, left, right, false, hints, 8)
                }
                ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => true,
            },
            Proposition::Disjunction(parts) => {
                for part in parts {
                    if !matches!(part, Proposition::Conjunction(_))
                        && !self.collect_negated_goal_hints(part, hints)
                    {
                        return false;
                    }
                }
                for part in parts {
                    if matches!(part, Proposition::Conjunction(_))
                        && !self.collect_negated_goal_hints(part, hints)
                    {
                        return false;
                    }
                }
                true
            }
            Proposition::Conjunction(conjuncts) => {
                // Unit-negation: if every conjunct except one is already known
                // true under `hints.forced`, falsifying the conjunction requires
                // falsifying that remaining conjunct.
                let mut open_conjunct: Option<&Proposition> = None;
                for conjunct in conjuncts {
                    match super::eval::eval_prop_fast(
                        conjunct,
                        &|id| hints.forced.get(id)?.clone(),
                        &[],
                        None,
                        false,
                    ) {
                        Some(false) => return true,
                        Some(true) => continue,
                        None => {
                            if open_conjunct.is_some() {
                                return true;
                            }
                            open_conjunct = Some(conjunct);
                        }
                    }
                }
                match open_conjunct {
                    Some(remaining) => self.collect_negated_goal_hints(remaining, hints),
                    None => false,
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                self.collect_proposition_hints(premise, hints, false, 8)
                    && self.collect_negated_goal_hints(conclusion, hints)
            }
            Proposition::IntegerMathEqual(left, right) => self.collect_integer_math_relation_hint(
                left,
                right,
                MathRelationHint::NotEqual,
                hints,
                8,
            ),
            Proposition::IntegerMathLessThan(left, right) => self
                .collect_integer_math_relation_hint(
                    right,
                    left,
                    MathRelationHint::LessOrEqual,
                    hints,
                    8,
                ),
            Proposition::IntegerMathLessOrEqual(left, right) => self
                .collect_integer_math_relation_hint(
                    right,
                    left,
                    MathRelationHint::LessThan,
                    hints,
                    8,
                ),
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => true,
        }
    }

    pub(super) fn propagate_unit_disjunction_hints(&self, hints: &mut GuidedHints) {
        let mut resolved: Vec<usize> = Vec::new();
        for _ in 0..4 {
            let mut changed = false;
            let mut disj_id = 0usize;
            for assumption in self.assumptions.iter().chain(self.axioms) {
                for_each_conjunctive_disjunction(assumption, 6, &mut |_, arms| {
                    let current_id = disj_id;
                    disj_id += 1;
                    if arms.len() < 2
                        || arms.len() > 12
                        || resolved.contains(&current_id)
                        || distinct_positive_boolean_choice(arms).is_some()
                    {
                        return;
                    }
                    let mut live_indices: [usize; 5] = [0; 5];
                    let mut live_count = 0usize;
                    for (arm_index, arm) in arms.iter().enumerate() {
                        if eval_prop_fast(
                            arm,
                            &|id| hints.forced.get(id)?.clone(),
                            &[],
                            None,
                            false,
                        ) == Some(false)
                            || !arm_compatible_with_intervals(arm, &hints.intervals, 4)
                        {
                            continue;
                        }
                        if live_count < live_indices.len() {
                            live_indices[live_count] = arm_index;
                        }
                        live_count += 1;
                        if live_count > 4 {
                            return;
                        }
                    }
                    if live_count == 0 || (live_count > 1 && hints.var_orders.is_empty()) {
                        return;
                    }
                    let mut surviving: Option<GuidedHints> = None;
                    for &arm_index in &live_indices[..live_count] {
                        let mut candidate = hints.clone();
                        if !self.collect_proposition_hints(
                            &arms[arm_index],
                            &mut candidate,
                            false,
                            12,
                        ) {
                            continue;
                        }
                        if surviving.is_some() {
                            return;
                        }
                        surviving = Some(candidate);
                    }
                    if let Some(unit_hints) = surviving {
                        *hints = unit_hints;
                        resolved.push(current_id);
                        changed = true;
                    }
                });
            }
            if !changed {
                break;
            }
        }
    }
}
