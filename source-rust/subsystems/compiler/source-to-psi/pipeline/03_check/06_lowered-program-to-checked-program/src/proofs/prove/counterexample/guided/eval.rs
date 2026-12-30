// Allocation-free scalar and proposition evaluation over concrete models with zero-clone lookup adapters.

use super::*;

fn eval_integer_math_i128<V: ScalarLookup>(
    term: &semantic_vocabulary::IntegerMathTerm,
    values: &V,
    depth: u8,
) -> Option<i128> {
    use semantic_vocabulary::{IntegerMathTerm, IntegerValue};
    if depth == 0 {
        return None;
    }
    match term {
        IntegerMathTerm::IntegerLiteral(lit) => {
            if lit.negative() {
                if lit.magnitude() == (1u128 << 127) {
                    Some(i128::MIN)
                } else {
                    Some(-i128::try_from(lit.magnitude()).ok()?)
                }
            } else {
                i128::try_from(lit.magnitude()).ok()
            }
        }
        IntegerMathTerm::MathValue { source_type, value } => {
            match values.get_atomic(*value, ScalarType::Integer(*source_type))? {
                AtomicScalar::Int(_, IntegerValue::Unsigned(unsigned)) => {
                    i128::try_from(unsigned).ok()
                }
                AtomicScalar::Int(_, IntegerValue::Signed(signed)) => Some(signed),
                AtomicScalar::Bool(_) => None,
            }
        }
        IntegerMathTerm::Embed(scalar) => match eval_atomic_fast(scalar, values, depth - 1)? {
            AtomicScalar::Int(_, IntegerValue::Unsigned(unsigned)) => i128::try_from(unsigned).ok(),
            AtomicScalar::Int(_, IntegerValue::Signed(signed)) => Some(signed),
            AtomicScalar::Bool(_) => None,
        },
        IntegerMathTerm::Add(left, right) => eval_integer_math_i128(left, values, depth - 1)?
            .checked_add(eval_integer_math_i128(right, values, depth - 1)?),
        IntegerMathTerm::Subtract(left, right) => eval_integer_math_i128(left, values, depth - 1)?
            .checked_sub(eval_integer_math_i128(right, values, depth - 1)?),
        IntegerMathTerm::Multiply(left, right) => eval_integer_math_i128(left, values, depth - 1)?
            .checked_mul(eval_integer_math_i128(right, values, depth - 1)?),
        IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..)
        | IntegerMathTerm::ShiftLeft { .. } => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum AtomicScalar {
    Bool(bool),
    Int(IntegerType, semantic_vocabulary::IntegerValue),
}

#[inline]
fn atomic_from_term(term: &ScalarTerm) -> Option<AtomicScalar> {
    match term {
        ScalarTerm::Boolean(flag) => Some(AtomicScalar::Bool(*flag)),
        ScalarTerm::Integer { scalar_type, value } if scalar_type.bits().is_some() => {
            Some(AtomicScalar::Int(*scalar_type, *value))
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

#[inline]
pub(in super::super) fn scalar_types_compatible(actual: ScalarType, expected: ScalarType) -> bool {
    actual == expected
        || (matches!(actual, ScalarType::BooleanBits(_))
            && matches!(expected, ScalarType::BooleanBits(_)))
}

pub(in super::super) trait ScalarLookup {
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm>;

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        let literal = self.get_owned(id)?;
        if !scalar_types_compatible(literal.scalar_type(), expected) {
            return None;
        }
        atomic_from_term(&literal)
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        self.get_owned(id).is_some()
    }

    #[inline]
    fn structural_case_holds(
        &self,
        _subject: &semantic_vocabulary::StructuralCaseSubject,
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Option<bool> {
        None
    }

    #[inline]
    fn inert_opaque_holds(&self) -> bool {
        false
    }
}

impl<F> ScalarLookup for F
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        self(id)
    }
}

/// Zero-clone scalar lookup backed by `ValueRows<Option<ScalarTerm>>` with an
/// optional fallback for unassigned values inside the namespace.
pub(in super::super) struct RowsFallbackLookup<'a, F> {
    pub(in super::super) rows: &'a ValueRows<Option<ScalarTerm>>,
    pub(in super::super) fallback: F,
    pub(in super::super) known_cases: Option<
        &'a [(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )],
    >,
    pub(in super::super) allow_inert_opaque: bool,
}

impl<F> ScalarLookup for RowsFallbackLookup<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        match self.rows.get(id)? {
            Some(term) => Some(term.clone()),
            None => (self.fallback)(id),
        }
    }

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        match self.rows.get(id)? {
            Some(term) => scalar_types_compatible(term.scalar_type(), expected)
                .then(|| atomic_from_term(term))
                .flatten(),
            None => {
                let term = (self.fallback)(id)?;
                scalar_types_compatible(term.scalar_type(), expected)
                    .then(|| atomic_from_term(&term))
                    .flatten()
            }
        }
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        match self.rows.get(id) {
            Some(Some(_)) => true,
            Some(None) => (self.fallback)(id).is_some(),
            None => false,
        }
    }

    #[inline]
    fn structural_case_holds(
        &self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
        case: semantic_vocabulary::StructuralCaseId,
    ) -> Option<bool> {
        self.known_cases?
            .iter()
            .find(|(known_subject, _)| known_subject == subject)
            .map(|(_, known_case)| *known_case == case)
    }

    #[inline]
    fn inert_opaque_holds(&self) -> bool {
        self.allow_inert_opaque
    }
}

/// Zero-clone lookup matching `rows.get(id).and_then(Option::as_ref).cloned().or_else(fallback)`.
pub(super) struct RowsAnyFallbackLookup<'a, F> {
    pub(super) rows: &'a ValueRows<Option<ScalarTerm>>,
    pub(super) fallback: F,
    pub(super) known_cases: Option<
        &'a [(
            semantic_vocabulary::StructuralCaseSubject,
            semantic_vocabulary::StructuralCaseId,
        )],
    >,
}

impl<F> ScalarLookup for RowsAnyFallbackLookup<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    #[inline]
    fn get_owned(&self, id: ValueId) -> Option<ScalarTerm> {
        if let Some(Some(term)) = self.rows.get(id) {
            return Some(term.clone());
        }
        (self.fallback)(id)
    }

    #[inline]
    fn get_atomic(&self, id: ValueId, expected: ScalarType) -> Option<AtomicScalar> {
        if let Some(Some(term)) = self.rows.get(id) {
            return scalar_types_compatible(term.scalar_type(), expected)
                .then(|| atomic_from_term(term))
                .flatten();
        }
        let term = (self.fallback)(id)?;
        scalar_types_compatible(term.scalar_type(), expected)
            .then(|| atomic_from_term(&term))
            .flatten()
    }

    #[inline]
    fn is_assigned(&self, id: ValueId) -> bool {
        self.rows.get(id).and_then(Option::as_ref).is_some() || (self.fallback)(id).is_some()
    }

    #[inline]
    fn structural_case_holds(
        &self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
        case: semantic_vocabulary::StructuralCaseId,
    ) -> Option<bool> {
        self.known_cases?
            .iter()
            .find(|(known_subject, _)| known_subject == subject)
            .map(|(_, known_case)| *known_case == case)
    }
}

#[inline]
fn eval_atomic_scalar<V: ScalarLookup>(term: &ScalarTerm, values: &V) -> Option<AtomicScalar> {
    match term {
        ScalarTerm::Boolean(flag) => Some(AtomicScalar::Bool(*flag)),
        ScalarTerm::Integer { scalar_type, value } if scalar_type.bits().is_some() => {
            Some(AtomicScalar::Int(*scalar_type, *value))
        }
        ScalarTerm::Value { id, scalar_type } => values.get_atomic(*id, *scalar_type),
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

fn eval_atomic_fast<V: ScalarLookup>(
    term: &ScalarTerm,
    values: &V,
    depth: u8,
) -> Option<AtomicScalar> {
    if let Some(atom) = eval_atomic_scalar(term, values) {
        return Some(atom);
    }
    if depth == 0 {
        return None;
    }
    match term {
        ScalarTerm::BooleanNot { operand } => {
            let AtomicScalar::Bool(flag) = eval_atomic_fast(operand, values, depth - 1)? else {
                return None;
            };
            Some(AtomicScalar::Bool(!flag))
        }
        ScalarTerm::BooleanEqual { left, right } => {
            let (AtomicScalar::Bool(left_bool), AtomicScalar::Bool(right_bool)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            Some(AtomicScalar::Bool(left_bool == right_bool))
        }
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let ord = scalar_type.compare(vl, vr)?;
            let result = match term {
                ScalarTerm::IntegerEqual { .. } => ord == Ordering::Equal,
                ScalarTerm::IntegerLessThan { .. } => ord == Ordering::Less,
                ScalarTerm::IntegerLessOrEqual { .. } => ord != Ordering::Greater,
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
                | ScalarTerm::IeeeFloatBits { .. } => unreachable!(),
            };
            Some(AtomicScalar::Bool(result))
        }
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let sum = match (vl, vr) {
                (IntegerValue::Unsigned(left_value), IntegerValue::Unsigned(right_value)) => {
                    IntegerValue::Unsigned(left_value.checked_add(right_value)?)
                }
                (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                    IntegerValue::Signed(left_value.checked_add(right_value)?)
                }
                _ => return None,
            };
            scalar_type
                .admits(sum)
                .then_some(AtomicScalar::Int(*scalar_type, sum))
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let diff = match (vl, vr) {
                (IntegerValue::Unsigned(left_value), IntegerValue::Unsigned(right_value)) => {
                    IntegerValue::Unsigned(left_value.checked_sub(right_value)?)
                }
                (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                    IntegerValue::Signed(left_value.checked_sub(right_value)?)
                }
                _ => return None,
            };
            scalar_type
                .admits(diff)
                .then_some(AtomicScalar::Int(*scalar_type, diff))
        }
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let result = match (term, vl, vr) {
                (
                    ScalarTerm::IntegerBitwiseAnd { .. },
                    IntegerValue::Unsigned(left_value),
                    IntegerValue::Unsigned(right_value),
                ) => IntegerValue::Unsigned(left_value & right_value),
                (
                    ScalarTerm::IntegerBitwiseAnd { .. },
                    IntegerValue::Signed(left_value),
                    IntegerValue::Signed(right_value),
                ) => IntegerValue::Signed(left_value & right_value),
                (
                    ScalarTerm::IntegerBitwiseOr { .. },
                    IntegerValue::Unsigned(left_value),
                    IntegerValue::Unsigned(right_value),
                ) => IntegerValue::Unsigned(left_value | right_value),
                (
                    ScalarTerm::IntegerBitwiseOr { .. },
                    IntegerValue::Signed(left_value),
                    IntegerValue::Signed(right_value),
                ) => IntegerValue::Signed(left_value | right_value),
                (
                    ScalarTerm::IntegerBitwiseXor { .. },
                    IntegerValue::Unsigned(left_value),
                    IntegerValue::Unsigned(right_value),
                ) => IntegerValue::Unsigned(left_value ^ right_value),
                (
                    ScalarTerm::IntegerBitwiseXor { .. },
                    IntegerValue::Signed(left_value),
                    IntegerValue::Signed(right_value),
                ) => IntegerValue::Signed(left_value ^ right_value),
                _ => return None,
            };
            scalar_type
                .admits(result)
                .then_some(AtomicScalar::Int(*scalar_type, result))
        }
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => {
            let width = u32::from(scalar_type.bits()?);
            if width == 0 || width > 128 {
                return None;
            }
            let AtomicScalar::Int(op_ty, op_val) = eval_atomic_fast(operand, values, depth - 1)?
            else {
                return None;
            };
            if op_ty != *scalar_type {
                return None;
            }
            let result = match op_val {
                IntegerValue::Unsigned(value) => {
                    IntegerValue::Unsigned((!value) & width_mask_u128(width))
                }
                IntegerValue::Signed(value) => IntegerValue::Signed(!value),
            };
            scalar_type
                .admits(result)
                .then_some(AtomicScalar::Int(*scalar_type, result))
        }
        ScalarTerm::IntegerWiden {
            target_type,
            operand,
            ..
        }
        | ScalarTerm::IntegerExactCast {
            target_type,
            operand,
            ..
        } => {
            target_type.bits()?;
            let AtomicScalar::Int(_, op_val) = eval_atomic_fast(operand, values, depth - 1)? else {
                return None;
            };
            let converted = match (is_signed_integer(*target_type), op_val) {
                (false, IntegerValue::Unsigned(unsigned)) => IntegerValue::Unsigned(unsigned),
                (false, IntegerValue::Signed(signed)) => {
                    IntegerValue::Unsigned(u128::try_from(signed).ok()?)
                }
                (true, IntegerValue::Signed(signed)) => IntegerValue::Signed(signed),
                (true, IntegerValue::Unsigned(unsigned)) => {
                    IntegerValue::Signed(i128::try_from(unsigned).ok()?)
                }
            };
            target_type
                .admits(converted)
                .then_some(AtomicScalar::Int(*target_type, converted))
        }
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => {
            let width = u32::from(value_type.bits()?);
            if width == 0 || width > 128 || is_signed_integer(*value_type) {
                return None;
            }
            let (AtomicScalar::Int(vt, vv), AtomicScalar::Int(ct, cv)) = (
                eval_atomic_fast(value, values, depth - 1)?,
                eval_atomic_fast(count, values, depth - 1)?,
            ) else {
                return None;
            };
            if vt != *value_type || ct != *count_type {
                return None;
            }
            let shift = match cv {
                IntegerValue::Unsigned(count) => u32::try_from(count).ok()?,
                IntegerValue::Signed(count) => u32::try_from(count).ok()?,
            };
            if shift >= width {
                return None;
            }
            let IntegerValue::Unsigned(raw) = vv else {
                return None;
            };
            let result = IntegerValue::Unsigned(raw >> shift);
            value_type
                .admits(result)
                .then_some(AtomicScalar::Int(*value_type, result))
        }
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => {
            let width = u32::from(value_type.bits()?);
            if width == 0 || width > 128 || is_signed_integer(*value_type) {
                return None;
            }
            let (AtomicScalar::Int(vt, vv), AtomicScalar::Int(ct, cv)) = (
                eval_atomic_fast(value, values, depth - 1)?,
                eval_atomic_fast(count, values, depth - 1)?,
            ) else {
                return None;
            };
            if vt != *value_type || ct != *count_type {
                return None;
            }
            let shift = match cv {
                IntegerValue::Unsigned(count) => u32::try_from(count).ok()?,
                IntegerValue::Signed(count) => u32::try_from(count).ok()?,
            };
            if shift >= width {
                return None;
            }
            let IntegerValue::Unsigned(raw) = vv else {
                return None;
            };
            let shifted = raw.checked_shl(shift)?;
            // Exact shift left must not lose high bits.
            if (shifted >> shift) != raw {
                return None;
            }
            let result = IntegerValue::Unsigned(shifted);
            value_type
                .admits(result)
                .then_some(AtomicScalar::Int(*value_type, result))
        }
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => {
            scalar_type.bits()?;
            let (AtomicScalar::Int(tl, vl), AtomicScalar::Int(tr, vr)) = (
                eval_atomic_fast(left, values, depth - 1)?,
                eval_atomic_fast(right, values, depth - 1)?,
            ) else {
                return None;
            };
            if tl != *scalar_type || tr != *scalar_type {
                return None;
            }
            let prod = match (vl, vr) {
                (IntegerValue::Unsigned(left_value), IntegerValue::Unsigned(right_value)) => {
                    IntegerValue::Unsigned(left_value.checked_mul(right_value)?)
                }
                (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                    IntegerValue::Signed(left_value.checked_mul(right_value)?)
                }
                _ => return None,
            };
            scalar_type
                .admits(prod)
                .then_some(AtomicScalar::Int(*scalar_type, prod))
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
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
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

pub(in super::super) fn eval_scalar_fast<V: ScalarLookup>(
    term: &ScalarTerm,
    values: &V,
) -> Option<ScalarTerm> {
    if let Some(atom) = eval_atomic_fast(term, values, 8) {
        return match atom {
            AtomicScalar::Bool(flag) => Some(ScalarTerm::Boolean(flag)),
            AtomicScalar::Int(ty, int_value) => ScalarTerm::integer(ty, int_value).ok(),
        };
    }
    // Avoid cloning and validating `term` in `known_scalar_literal_with` when
    // any referenced value is not assigned yet.
    let mut all_assigned = true;
    term.visit_value_ids(|id| {
        if !values.is_assigned(id) {
            all_assigned = false;
            return false;
        }
        true
    });
    if !all_assigned {
        return None;
    }
    known_scalar_literal_with(term, |id| values.get_owned(id))
}

pub(in super::super) fn eval_scalar_prop_fast<V: ScalarLookup>(
    prop: &Proposition,
    values: &V,
) -> Option<bool> {
    eval_prop_fast(prop, values, &[], None, false)
}

pub(super) fn eval_prop_fast<V: ScalarLookup>(
    prop: &Proposition,
    values: &V,
    reads: &[(StructuralReadKey, ScalarTerm)],
    default_read_upper: Option<bool>,
    has_structural_reads: bool,
) -> Option<bool> {
    match prop {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::Conjunction(parts) => {
            let mut all_true = true;
            for part in parts {
                match eval_prop_fast(
                    part,
                    values,
                    reads,
                    default_read_upper,
                    has_structural_reads,
                ) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            all_true.then_some(true)
        }
        Proposition::Disjunction(parts) => {
            let mut all_false = true;
            for part in parts {
                match eval_prop_fast(
                    part,
                    values,
                    reads,
                    default_read_upper,
                    has_structural_reads,
                ) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_false = false,
                }
            }
            all_false.then_some(false)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let premise_value = eval_prop_fast(
                premise,
                values,
                reads,
                default_read_upper,
                has_structural_reads,
            );
            if premise_value == Some(false) {
                return Some(true);
            }
            let conclusion_value = eval_prop_fast(
                conclusion,
                values,
                reads,
                default_read_upper,
                has_structural_reads,
            );
            if conclusion_value == Some(true) {
                return Some(true);
            }
            if premise_value == Some(true) && conclusion_value == Some(false) {
                return Some(false);
            }
            None
        }
        Proposition::Equal(left, right) => {
            if let Some(left_atom) = eval_atomic_fast(left, values, 8)
                && let Some(right_atom) = eval_atomic_fast(right, values, 8)
            {
                return match (left_atom, right_atom) {
                    (AtomicScalar::Bool(left_bool), AtomicScalar::Bool(right_bool)) => {
                        Some(left_bool == right_bool)
                    }
                    (AtomicScalar::Int(ta, va), AtomicScalar::Int(tb, vb)) if ta == tb => {
                        Some(ta.compare(va, vb)? == Ordering::Equal)
                    }
                    _ => None,
                };
            }
            if has_structural_reads {
                // Fast zero-allocation path for direct `Value == StructuralRead`
                // and `StructuralRead == Value` array-load leaves.
                let lookup_owned = |id: ValueId| values.get_owned(id);
                for (val_side, read_side) in [(left, right), (right, left)] {
                    if let (
                        ScalarTerm::Value { id, .. },
                        ScalarTerm::StructuralRead {
                            version: semantic_vocabulary::ContentPlaceVersion::Current,
                            root,
                            path,
                            scalar_type,
                        },
                    ) = (val_side, read_side)
                    {
                        let resolved_path = resolve_read_path(path, &lookup_owned)?;
                        let value = values.get_owned(*id)?;
                        let read_val = find_read_value(reads, *root, &resolved_path, *scalar_type)
                            .or_else(|| {
                                default_read_upper
                                    .and_then(|upper| scalar_type_extremal(*scalar_type, upper))
                            })?;
                        return Some(value == read_val);
                    }
                }
                if term_has_structural_read(left) || term_has_structural_read(right) {
                    let mut bindings = ReadAwareBindings {
                        values: &lookup_owned,
                        reads,
                        default_read_upper,
                    };
                    let closed = terminal_semantics::substitution::clauses::substitute_clause(
                        prop,
                        &mut bindings,
                    )
                    .ok()?;
                    return known_predicate_with_literals(&closed, |_| None);
                }
            }
            known_predicate_with_literals(prop, |id| values.get_owned(id))
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            if let Some(AtomicScalar::Int(ta, va)) = eval_atomic_fast(left, values, 8)
                && let Some(AtomicScalar::Int(tb, vb)) = eval_atomic_fast(right, values, 8)
                && ta == tb
            {
                let ord = ta.compare(va, vb)?;
                return Some(if matches!(prop, Proposition::LessThan(..)) {
                    ord == Ordering::Less
                } else {
                    ord != Ordering::Greater
                });
            }
            if has_structural_reads
                && (term_has_structural_read(left) || term_has_structural_read(right))
            {
                let lookup_owned = |id: ValueId| values.get_owned(id);
                let mut bindings = ReadAwareBindings {
                    values: &lookup_owned,
                    reads,
                    default_read_upper,
                };
                let closed = terminal_semantics::substitution::clauses::substitute_clause(
                    prop,
                    &mut bindings,
                )
                .ok()?;
                return known_predicate_with_literals(&closed, |_| None);
            }
            known_predicate_with_literals(prop, |id| values.get_owned(id))
        }
        Proposition::IntegerMathEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right)
        | Proposition::IntegerMathLessOrEqual(left, right) => {
            if let (Some(left_value), Some(right_value)) = (
                eval_integer_math_i128(left, values, 8),
                eval_integer_math_i128(right, values, 8),
            ) {
                return Some(match prop {
                    Proposition::IntegerMathEqual(..) => left_value == right_value,
                    Proposition::IntegerMathLessThan(..) => left_value < right_value,
                    Proposition::IntegerMathLessOrEqual(..) => left_value <= right_value,
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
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
                    | Proposition::ModelSpecificWritten { .. } => unreachable!(),
                });
            }
            let lookup_owned = |id: ValueId| values.get_owned(id);
            if !has_structural_reads || !proposition_has_structural_read(prop) {
                return known_predicate_with_literals(prop, lookup_owned);
            }
            let mut bindings = ReadAwareBindings {
                values: &lookup_owned,
                reads,
                default_read_upper,
            };
            let closed =
                terminal_semantics::substitution::clauses::substitute_clause(prop, &mut bindings)
                    .ok()?;
            known_predicate_with_literals(&closed, |_| None)
        }
        Proposition::StructuralCaseMembership { subject, case } => {
            values.structural_case_holds(subject, *case)
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::ContentConservation(_)
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {
            if values.inert_opaque_holds() {
                return Some(true);
            }
            let lookup_owned = |id: ValueId| values.get_owned(id);
            if !has_structural_reads || !proposition_has_structural_read(prop) {
                return known_predicate_with_literals(prop, lookup_owned);
            }
            let mut bindings = ReadAwareBindings {
                values: &lookup_owned,
                reads,
                default_read_upper,
            };
            let closed =
                terminal_semantics::substitution::clauses::substitute_clause(prop, &mut bindings)
                    .ok()?;
            known_predicate_with_literals(&closed, |_| None)
        }
        Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::Universal { .. } => {
            let lookup_owned = |id: ValueId| values.get_owned(id);
            if !has_structural_reads || !proposition_has_structural_read(prop) {
                return known_predicate_with_literals(prop, lookup_owned);
            }
            let mut bindings = ReadAwareBindings {
                values: &lookup_owned,
                reads,
                default_read_upper,
            };
            let closed =
                terminal_semantics::substitution::clauses::substitute_clause(prop, &mut bindings)
                    .ok()?;
            known_predicate_with_literals(&closed, |_| None)
        }
    }
}
