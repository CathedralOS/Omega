// Forward and backward known-bit propagation for refuting fixed-width comparisons.
//
// Only fixed-width integers up to 128 bits are tracked. If premises themselves
// imply conflicting known bits on any value, the path is contradictory and
// refutation declines so unreachable branches are never misclassified.

use super::*;
use crate::known;
use semantic_vocabulary::{IntegerCarrier, IntegerSign};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct KnownBits {
    /// Bit positions whose value is proved (`1` = known, `0` = unknown).
    mask: u128,
    /// Proved bit values at known positions (`value & !mask == 0`).
    value: u128,
    /// Carrier bit width (`1..=128`).
    width: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BitConflict {
    Equality { index: u32, required: Option<bool> },
    UnsignedOrder { minimum: u128, maximum: u128 },
}

impl std::fmt::Display for BitConflict {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Self::Equality {
                index,
                required: Some(required),
            } => write!(
                formatter,
                "bit {index} is {} where the equality requires {}",
                u8::from(!required),
                u8::from(required)
            ),
            Self::Equality {
                index,
                required: None,
            } => write!(
                formatter,
                "the two sides of the required equality differ at bit {index}"
            ),
            Self::UnsignedOrder { minimum, maximum } => write!(
                formatter,
                "the scalar predicate is false: known bits force the left operand to be at least {minimum} and the right operand to be at most {maximum}"
            ),
        }
    }
}

fn all_bits(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

fn fixed_width(integer: IntegerType) -> Option<u32> {
    if integer.carrier() != IntegerCarrier::Fixed {
        return None;
    }
    let bits = integer.bits()?;
    (1..=128).contains(&bits).then_some(u32::from(bits))
}

impl KnownBits {
    fn unknown(width: u32) -> Self {
        Self {
            mask: 0,
            value: 0,
            width,
        }
    }

    fn constant(width: u32, raw: u128) -> Self {
        let all = all_bits(width);
        Self {
            mask: all,
            value: raw & all,
            width,
        }
    }

    fn known_zeros(self) -> u128 {
        self.mask & !self.value
    }

    fn known_ones(self) -> u128 {
        self.mask & self.value
    }

    fn differing_bits(self, other: Self) -> u128 {
        self.mask & other.mask & (self.value ^ other.value)
    }

    fn merge(&mut self, incoming: Self) -> Result<bool, ()> {
        let all = all_bits(self.width);
        let mask = incoming.mask & all;
        let value = incoming.value & mask;
        if self.differing_bits(incoming) & all != 0 {
            return Err(());
        }
        let new_mask = self.mask | mask;
        let new_value = self.value | value;
        let changed = new_mask != self.mask || new_value != self.value;
        self.mask = new_mask;
        self.value = new_value;
        Ok(changed)
    }

    fn bit_and(self, other: Self) -> Self {
        let all = all_bits(self.width);
        let zeros = (self.known_zeros() | other.known_zeros()) & all;
        let ones = (self.known_ones() & other.known_ones()) & all;
        Self {
            mask: zeros | ones,
            value: ones,
            width: self.width,
        }
    }

    fn bit_or(self, other: Self) -> Self {
        let all = all_bits(self.width);
        let ones = (self.known_ones() | other.known_ones()) & all;
        let zeros = (self.known_zeros() & other.known_zeros()) & all;
        Self {
            mask: zeros | ones,
            value: ones,
            width: self.width,
        }
    }

    fn bit_xor(self, other: Self) -> Self {
        let all = all_bits(self.width);
        let mask = self.mask & other.mask & all;
        Self {
            mask,
            value: (self.value ^ other.value) & mask,
            width: self.width,
        }
    }

    fn bit_not(self) -> Self {
        let all = all_bits(self.width);
        let mask = self.mask & all;
        Self {
            mask,
            value: (!self.value) & mask,
            width: self.width,
        }
    }

    fn shl(self, shift: u32) -> Self {
        if shift >= self.width {
            return Self::constant(self.width, 0);
        }
        let all = all_bits(self.width);
        let low_zeros = all_bits(shift);
        Self {
            mask: ((self.mask << shift) | low_zeros) & all,
            value: (self.value << shift) & all,
            width: self.width,
        }
    }

    fn shr(self, shift: u32, signed: bool) -> Self {
        let all = all_bits(self.width);
        if shift >= self.width {
            return if !signed {
                Self::constant(self.width, 0)
            } else {
                let sign_bit = 1u128 << (self.width - 1);
                if self.mask & sign_bit != 0 {
                    let fill = if self.value & sign_bit != 0 { all } else { 0 };
                    Self::constant(self.width, fill)
                } else {
                    Self::unknown(self.width)
                }
            };
        }
        let high_mask = all & !all_bits(self.width - shift);
        if !signed {
            Self {
                mask: ((self.mask >> shift) | high_mask) & all,
                value: (self.value >> shift) & all,
                width: self.width,
            }
        } else {
            let sign_bit = 1u128 << (self.width - 1);
            if self.mask & sign_bit != 0 {
                let fill = if self.value & sign_bit != 0 {
                    high_mask
                } else {
                    0
                };
                Self {
                    mask: ((self.mask >> shift) | high_mask) & all,
                    value: ((self.value >> shift) | fill) & all,
                    width: self.width,
                }
            } else {
                Self {
                    mask: (self.mask >> shift) & all,
                    value: (self.value >> shift) & all,
                    width: self.width,
                }
            }
        }
    }
}

fn literal_bits(integer: IntegerType, value: IntegerValue) -> Option<KnownBits> {
    let width = fixed_width(integer)?;
    let raw = match value {
        IntegerValue::Unsigned(unsigned_value) => unsigned_value,
        IntegerValue::Signed(signed_value) => signed_value as u128,
    };
    Some(KnownBits::constant(width, raw))
}

/// Known-bit table indexed by atomic integer subject (`Value` or `IntegerField`)
/// plus fully known `Boolean` values so constant-folded flag expressions
/// (`add`, `sub`, comparisons, casts) feed into bitwise propagation.
#[derive(Clone)]
struct KnownBitTable<'a> {
    values: ValueRows<Option<KnownBits>>,
    bools: ValueRows<Option<bool>>,
    fields: Vec<(ScalarTerm, KnownBits)>,
    changed_values: Vec<ValueId>,
    field_changed: bool,
    types: known::ProofValues<'a>,
}

impl<'a> KnownBitTable<'a> {
    fn new(
        values: ValueRows<Option<KnownBits>>,
        bools: ValueRows<Option<bool>>,
        types: known::ProofValues<'a>,
    ) -> Self {
        Self {
            values,
            bools,
            fields: Vec::new(),
            changed_values: Vec::new(),
            field_changed: false,
            types,
        }
    }

    fn get_value(&self, id: ValueId) -> Option<KnownBits> {
        self.values.get(id).and_then(|slot| *slot)
    }

    fn get_field(&self, term: &ScalarTerm) -> Option<KnownBits> {
        self.fields
            .iter()
            .find(|(key, _)| key == term)
            .map(|(_, bits)| *bits)
    }

    fn full_constant(&self, id: ValueId) -> Option<ScalarTerm> {
        self.literal(id, None)
    }

    // Filling unknown bits proposes a candidate only for replaying a match arm.
    fn literal(&self, id: ValueId, fill: Option<bool>) -> Option<ScalarTerm> {
        match self.types.scalar_type(id)? {
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => self
                .bools
                .get(id)
                .and_then(|slot| *slot)
                .map(ScalarTerm::Boolean),
            ScalarType::Integer(integer) => {
                let bits = self.get_value(id)?;
                let all = all_bits(bits.width);
                let raw = if bits.mask == all {
                    bits.value
                } else if fill? {
                    bits.value | (all ^ bits.mask)
                } else {
                    bits.value
                };
                let value = match integer.sign() {
                    IntegerSign::Unsigned => IntegerValue::Unsigned(raw),
                    IntegerSign::Signed => {
                        let shift = 128 - bits.width;
                        IntegerValue::Signed((raw << shift) as i128 >> shift)
                    }
                };
                ScalarTerm::integer(integer, value).ok()
            }
            ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
        }
    }

    fn merge_bool(&mut self, id: ValueId, value: bool) -> Result<bool, ()> {
        let Some(slot) = self.bools.get_mut(id) else {
            return Ok(false);
        };
        match *slot {
            Some(existing) if existing != value => Err(()),
            Some(_) => Ok(false),
            None => {
                *slot = Some(value);
                self.changed_values.push(id);
                Ok(true)
            }
        }
    }

    fn merge_value(&mut self, id: ValueId, width: u32, target: KnownBits) -> Result<bool, ()> {
        let Some(slot) = self.values.get_mut(id) else {
            return Ok(false);
        };
        let bits = slot.get_or_insert_with(|| KnownBits::unknown(width));
        let changed = bits.merge(target)?;
        if changed {
            self.changed_values.push(id);
        }
        Ok(changed)
    }

    fn merge_field(
        &mut self,
        term: &ScalarTerm,
        width: u32,
        target: KnownBits,
    ) -> Result<bool, ()> {
        if let Some((_, bits)) = self.fields.iter_mut().find(|(key, _)| key == term) {
            let changed = bits.merge(target)?;
            if changed {
                self.field_changed = true;
            }
            return Ok(changed);
        }
        let mut bits = KnownBits::unknown(width);
        let changed = bits.merge(target)?;
        self.fields.push((term.clone(), bits));
        if changed {
            self.field_changed = true;
        }
        Ok(changed)
    }
}

fn known_shift_count(term: &ScalarTerm, table: &KnownBitTable<'_>) -> Option<u32> {
    let bits = eval_term_bits(term, table)?;
    let all = all_bits(bits.width);
    if bits.mask & all != all {
        return None;
    }
    u32::try_from(bits.value).ok()
}

fn eval_term_bits(term: &ScalarTerm, table: &KnownBitTable<'_>) -> Option<KnownBits> {
    if let Some((integer, value)) = term.integer_value() {
        return literal_bits(integer, value);
    }
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } => {
            let width = fixed_width(*integer)?;
            Some(
                table
                    .get_value(*id)
                    .unwrap_or_else(|| KnownBits::unknown(width)),
            )
        }
        ScalarTerm::IntegerField { scalar_type, .. } => {
            let width = fixed_width(*scalar_type)?;
            Some(
                table
                    .get_field(term)
                    .unwrap_or_else(|| KnownBits::unknown(width)),
            )
        }
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => {
            let width = fixed_width(*scalar_type)?;
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(left_bits.bit_and(right_bits))
        }
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => {
            let width = fixed_width(*scalar_type)?;
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(left_bits.bit_or(right_bits))
        }
        ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => {
            let width = fixed_width(*scalar_type)?;
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(left_bits.bit_xor(right_bits))
        }
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => {
            let width = fixed_width(*scalar_type)?;
            let inner = eval_term_bits(operand, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(inner.bit_not())
        }
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            value,
            count,
            ..
        }
        | ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            value,
            count,
            ..
        } => {
            let width = fixed_width(*value_type)?;
            let shift = known_shift_count(count, table)?;
            if shift >= width {
                return None;
            }
            let inner = eval_term_bits(value, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(inner.shl(shift))
        }
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            value,
            count,
            ..
        }
        | ScalarTerm::ExactIntegerShiftRight {
            value_type,
            value,
            count,
            ..
        } => {
            let width = fixed_width(*value_type)?;
            let shift = known_shift_count(count, table)?;
            if shift >= width {
                return None;
            }
            let inner = eval_term_bits(value, table).unwrap_or_else(|| KnownBits::unknown(width));
            Some(inner.shr(shift, value_type.sign() == IntegerSign::Signed))
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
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
        | ScalarTerm::IeeeFloatBits { .. } => {
            let folded = known_scalar_literal_with(term, |id| table.full_constant(id))?;
            let (integer, value) = folded.integer_value()?;
            literal_bits(integer, value)
        }
    }
}

fn constrain_term_bits(
    term: &ScalarTerm,
    target: KnownBits,
    table: &mut KnownBitTable<'_>,
) -> Result<bool, ()> {
    if target.mask == 0 {
        return Ok(false);
    }
    if let Some((integer, value)) = term.integer_value() {
        if let Some(lit) = literal_bits(integer, value)
            && lit.differing_bits(target) != 0
        {
            return Err(());
        }
        return Ok(false);
    }
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } => {
            let Some(width) = fixed_width(*integer) else {
                return Ok(false);
            };
            table.merge_value(*id, width, target)
        }
        ScalarTerm::IntegerField { scalar_type, .. } => {
            let Some(width) = fixed_width(*scalar_type) else {
                return Ok(false);
            };
            table.merge_field(term, width, target)
        }
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => {
            let Some(width) = fixed_width(*scalar_type) else {
                return Ok(false);
            };
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            // Where `target` is 1, both operands must be 1.
            // Where one operand is known 1 and `target` is 0, the other must be 0.
            let target_ones = target.known_ones();
            let target_zeros = target.known_zeros();
            let left_target = KnownBits {
                mask: target_ones | (target_zeros & right_bits.known_ones()),
                value: target_ones,
                width,
            };
            let right_target = KnownBits {
                mask: target_ones | (target_zeros & left_bits.known_ones()),
                value: target_ones,
                width,
            };
            let mut changed = false;
            changed |= constrain_term_bits(left, left_target, table)?;
            changed |= constrain_term_bits(right, right_target, table)?;
            Ok(changed)
        }
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => {
            let Some(width) = fixed_width(*scalar_type) else {
                return Ok(false);
            };
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            // Where `target` is 0, both operands must be 0.
            // Where one operand is known 0 and `target` is 1, the other must be 1.
            let target_ones = target.known_ones();
            let target_zeros = target.known_zeros();
            let left_ones = target_ones & right_bits.known_zeros();
            let right_ones = target_ones & left_bits.known_zeros();
            let left_target = KnownBits {
                mask: target_zeros | left_ones,
                value: left_ones,
                width,
            };
            let right_target = KnownBits {
                mask: target_zeros | right_ones,
                value: right_ones,
                width,
            };
            let mut changed = false;
            changed |= constrain_term_bits(left, left_target, table)?;
            changed |= constrain_term_bits(right, right_target, table)?;
            Ok(changed)
        }
        ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => {
            let Some(width) = fixed_width(*scalar_type) else {
                return Ok(false);
            };
            let left_bits =
                eval_term_bits(left, table).unwrap_or_else(|| KnownBits::unknown(width));
            let right_bits =
                eval_term_bits(right, table).unwrap_or_else(|| KnownBits::unknown(width));
            let left_target = target.bit_xor(right_bits);
            let right_target = target.bit_xor(left_bits);
            let mut changed = false;
            changed |= constrain_term_bits(left, left_target, table)?;
            changed |= constrain_term_bits(right, right_target, table)?;
            Ok(changed)
        }
        ScalarTerm::IntegerBitwiseNot { operand, .. } => {
            constrain_term_bits(operand, target.bit_not(), table)
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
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
        | ScalarTerm::IeeeFloatBits { .. } => Ok(false),
    }
}

fn conflicting_bit(goal: &Proposition, table: &KnownBitTable<'_>) -> Option<BitConflict> {
    match goal {
        Proposition::Equal(left, right) => {
            let left_operand = eval_term_bits(left, table)?;
            let right_operand = eval_term_bits(right, table)?;
            let differing = left_operand.differing_bits(right_operand);
            if differing == 0 || left_operand.width != right_operand.width {
                return None;
            }
            let index = differing.trailing_zeros();
            let literal = match (left.integer_value(), right.integer_value()) {
                (Some(_), None) => Some(left_operand),
                (None, Some(_)) => Some(right_operand),
                _ => None,
            };
            Some(BitConflict::Equality {
                index,
                required: literal.map(|bits| bits.value & (1u128 << index) != 0),
            })
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            let ScalarType::Integer(integer) = left.scalar_type() else {
                return None;
            };
            if integer.sign() != IntegerSign::Unsigned || left.scalar_type() != right.scalar_type()
            {
                return None;
            }
            let minimum = eval_term_bits(left, table)?.known_ones();
            let upper = eval_term_bits(right, table)?;
            let maximum = all_bits(upper.width) & !upper.known_zeros();
            (minimum > maximum || (minimum == maximum && matches!(goal, Proposition::LessThan(..))))
                .then_some(BitConflict::UnsignedOrder { minimum, maximum })
        }
        Proposition::Conjunction(parts) => {
            parts.iter().find_map(|part| conflicting_bit(part, table))
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn term_has_integer_field(term: &ScalarTerm) -> bool {
    match term {
        ScalarTerm::IntegerField { .. } => true,
        ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. }
        | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
            term_has_integer_field(left) || term_has_integer_field(right)
        }
        ScalarTerm::IntegerBitwiseNot { operand, .. } => term_has_integer_field(operand),
        ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
        | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
        | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
        | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
            term_has_integer_field(value) || term_has_integer_field(count)
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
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
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

fn propagate_equalities(
    equalities: &[(&ScalarTerm, &ScalarTerm)],
    table: &mut KnownBitTable<'_>,
) -> Result<(), ()> {
    if equalities.is_empty() {
        return Ok(());
    }
    let eq_count = equalities.len();
    let mut value_slots = table.values.like(None::<usize>);
    let mut value_slot_count = 0usize;
    let mut watch_edges: Vec<(usize, usize)> = Vec::new();
    let mut field_watchers: Vec<usize> = Vec::new();
    for (eq_index, &(left, right)) in equalities.iter().enumerate() {
        for term in [left, right] {
            term.visit_value_ids(|value_id| {
                if let Some(slot_entry) = value_slots.get_mut(value_id) {
                    let slot = match *slot_entry {
                        Some(existing) => existing,
                        None => {
                            let assigned = value_slot_count;
                            value_slot_count += 1;
                            *slot_entry = Some(assigned);
                            assigned
                        }
                    };
                    watch_edges.push((slot, eq_index));
                }
                true
            });
        }
        if term_has_integer_field(left) || term_has_integer_field(right) {
            field_watchers.push(eq_index);
        }
    }
    watch_edges.sort_unstable();
    watch_edges.dedup();
    let mut watch_offsets = vec![0usize; value_slot_count + 1];
    for &(slot, _) in &watch_edges {
        watch_offsets[slot + 1] += 1;
    }
    for slot in 0..value_slot_count {
        watch_offsets[slot + 1] += watch_offsets[slot];
    }
    let watch_equalities: Vec<usize> = watch_edges
        .into_iter()
        .map(|(_, eq_index)| eq_index)
        .collect();

    let mut in_worklist = vec![true; eq_count];
    let mut eval_counts = vec![0u8; eq_count];
    let mut worklist: std::collections::VecDeque<usize> = (0..eq_count).collect();
    while let Some(eq_index) = worklist.pop_front() {
        in_worklist[eq_index] = false;
        if eval_counts[eq_index] >= 32 {
            continue;
        }
        eval_counts[eq_index] += 1;
        table.changed_values.clear();
        table.field_changed = false;

        let (left, right) = equalities[eq_index];
        let lb = eval_term_bits(left, table);
        let rb = eval_term_bits(right, table);
        if let Some(rb) = rb {
            constrain_term_bits(left, rb, table)?;
        }
        if let Some(lb) = lb {
            constrain_term_bits(right, lb, table)?;
        }
        for (subject, expression) in [(left, right), (right, left)] {
            if let ScalarTerm::Value {
                id,
                scalar_type: ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
            } = subject
                && let Some(ScalarTerm::Boolean(bool_value)) =
                    known_scalar_literal_with(expression, |value_id| table.full_constant(value_id))
            {
                table.merge_bool(*id, bool_value)?;
            }
        }

        for &changed_id in &table.changed_values {
            if let Some(Some(slot)) = value_slots.get(changed_id) {
                let start = watch_offsets[*slot];
                let end = watch_offsets[*slot + 1];
                for &watcher_eq in &watch_equalities[start..end] {
                    if !in_worklist[watcher_eq] && eval_counts[watcher_eq] < 32 {
                        in_worklist[watcher_eq] = true;
                        worklist.push_back(watcher_eq);
                    }
                }
            }
        }
        if table.field_changed {
            for &watcher_eq in &field_watchers {
                if !in_worklist[watcher_eq] && eval_counts[watcher_eq] < 32 {
                    in_worklist[watcher_eq] = true;
                    worklist.push_back(watcher_eq);
                }
            }
        }
    }
    table.changed_values.clear();
    table.field_changed = false;
    Ok(())
}

fn goal_has_scalar_comparison(goal: &Proposition) -> bool {
    match goal {
        Proposition::Equal(..) | Proposition::LessThan(..) | Proposition::LessOrEqual(..) => true,
        Proposition::Conjunction(parts) => parts.iter().any(goal_has_scalar_comparison),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

impl Prover<'_> {
    /// Refute an equality or unsigned ordering from forced bits on its operands.
    pub(crate) fn known_bit_conflict(&self, goal: &Proposition) -> Option<BitConflict> {
        if !goal_has_scalar_comparison(goal) {
            return None;
        }
        let mut equalities = Vec::new();
        let mut disjunctions = Vec::new();
        let mut pending: Vec<&Proposition> =
            self.facts.iter().map(|fact| fact.proposition()).collect();
        while let Some(prop) = pending.pop() {
            match prop {
                Proposition::Conjunction(parts) => pending.extend(parts.iter()),
                Proposition::Equal(left, right) => equalities.push((left, right)),
                Proposition::Disjunction(arms) => disjunctions.push((prop, arms.as_slice())),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        let mut table = KnownBitTable::new(
            self.definitions.like(None),
            self.definitions.like(None),
            self.values,
        );
        propagate_equalities(&equalities, &mut table).ok()?;
        if let Some(conflict) = conflicting_bit(goal, &table) {
            return Some(conflict);
        }
        if disjunctions.is_empty() {
            return None;
        }
        // Check match-join disjunctions guarded by an otherwise unconstrained
        // Boolean scalar input: if one arm is reachable for that input and its
        // equalities refute `goal` under known bits, the joined value violates
        // `goal` on that arm.
        let mut arm_only_equalities = Vec::new();
        let mut arm_equalities = Vec::new();
        let mut stack = Vec::new();
        for (disj_prop, arms) in disjunctions {
            for arm in arms {
                arm_only_equalities.clear();
                let mut arm_guard: Option<ValueId> = None;
                let mut supported_arm = true;
                stack.clear();
                stack.push(arm);
                while let Some(part) = stack.pop() {
                    match part {
                        Proposition::Conjunction(parts) => stack.extend(parts.iter()),
                        Proposition::Equal(left, right) => {
                            if let Some((id, _)) = boolean_input_equality(left, right, self.values)
                            {
                                if arm_guard.is_some_and(|prev| prev != id) {
                                    supported_arm = false;
                                    break;
                                }
                                arm_guard = Some(id);
                            }
                            arm_only_equalities.push((left, right));
                        }
                        Proposition::Truth => {}
                        Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
                        | Proposition::LessThan(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IeeeFloatComparison { .. }
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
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
                        | Proposition::ModelSpecificWritten { .. } => {
                            supported_arm = false;
                            break;
                        }
                    }
                }
                if !supported_arm {
                    continue;
                }
                let Some(guard_id) = arm_guard else {
                    continue;
                };
                // The Boolean guard must not be constrained by any other
                // assumption outside this disjunction.
                let guard_constrained_elsewhere = self.assumptions.iter().any(|assumption| {
                    !std::ptr::eq(assumption, disj_prop)
                        && assumption.any_value_id(|value_id| value_id == guard_id)
                });
                if guard_constrained_elsewhere {
                    continue;
                }
                arm_equalities.clear();
                arm_equalities.extend_from_slice(&equalities);
                arm_equalities.extend_from_slice(&arm_only_equalities);
                let mut arm_table = table.clone();
                if propagate_equalities(&arm_equalities, &mut arm_table).is_ok()
                    && let Some(conflict) = conflicting_bit(goal, &arm_table)
                    && self.has_bitwise_arm_witness(arm, goal, &arm_table)
                {
                    return Some(conflict);
                }
            }
        }
        None
    }

    fn has_bitwise_arm_witness(
        &self,
        arm: &Proposition,
        goal: &Proposition,
        table: &KnownBitTable<'_>,
    ) -> bool {
        // A range or another branch can rule out this arm even when all of
        // its bit equalities agree. Replay the proposed bits against the
        // original premises and axioms before attributing a failure to it.
        [false, true].into_iter().any(|upper| {
            let forced: Vec<_> = table
                .values
                .members()
                .filter_map(|(id, _)| Some((id, table.literal(id, Some(upper))?)))
                .collect();
            self.observe_scalar_assignment(upper, &[], &forced, |assigned| {
                let lookup = |id| super::guided::ScalarLookup::get_owned(assigned, id);
                (known_predicate_with_literals(arm, lookup) == Some(true)
                    && known_predicate_with_literals(goal, lookup) == Some(false))
                .then_some(())
            })
            .is_some()
        })
    }
}

fn boolean_input_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    values: known::ProofValues<'_>,
) -> Option<(ValueId, bool)> {
    for (subject, literal) in [(left, right), (right, left)] {
        if let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
        } = subject
            && let ScalarTerm::Boolean(bool_value) = literal
            && values.is_scalar_input(*id)
        {
            return Some((*id, *bool_value));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::IdTable;
    use semantic_vocabulary::{IntegerType, PropositionContext, ScalarType};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    #[test]
    fn known_bits_refutes_flipped_masked_bit_and_preserves_consistent_or_contradictory_paths() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar = ScalarType::Integer(u64_ty);
        let mut values = IdTable::default();
        let snapshot = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        });
        let local = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 1 },
            rigid: None,
        });
        let v = |id| ScalarTerm::value(id, scalar);
        let lit = |n| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(n)).unwrap();
        let bit_and = |l, r| ScalarTerm::IntegerBitwiseAnd {
            scalar_type: u64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let bit_xor = |l, r| ScalarTerm::IntegerBitwiseXor {
            scalar_type: u64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let mut activity = ProofSearchActivity::default();

        // A forced bit gives a lower bound, not an exact value.
        let update = ScalarTerm::IntegerBitwiseOr {
            scalar_type: u64_ty,
            left: Box::new(v(snapshot)),
            right: Box::new(lit(128)),
        };
        let equations = [Proposition::Equal(v(local), update)];
        let prover = Prover::new(&context, &[], &equations, &values, &mut activity);
        assert!(
            prover
                .known_bit_conflict(&Proposition::LessOrEqual(v(local), lit(100)))
                .is_some()
        );
        assert!(
            prover
                .known_bit_conflict(&Proposition::LessThan(v(local), lit(128)))
                .is_some()
        );
        assert!(
            prover
                .known_bit_conflict(&Proposition::LessOrEqual(v(local), lit(128)))
                .is_none()
        );

        // `(snapshot & 2261) == 85` and `local == snapshot ^ 1` refutes `(local & 2261) == 85`,
        // does not refute `(local & 2261) == 84`, and does not refute flipping an unmasked bit (2).
        let assumptions = [Proposition::Equal(bit_and(v(snapshot), lit(2261)), lit(85))];
        let axioms = [Proposition::Equal(v(local), bit_xor(v(snapshot), lit(1)))];
        let prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        assert!(
            prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(local), lit(2261)), lit(85),))
                .is_some()
        );
        assert!(
            prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(local), lit(2261)), lit(84),))
                .is_none()
        );
        assert!(
            prover
                .known_bit_conflict(&Proposition::Equal(
                    bit_and(bit_xor(v(snapshot), lit(2)), lit(2261)),
                    lit(85),
                ))
                .is_none()
        );

        // Direct compound expression `((snapshot ^ 64) & 64) == 64` under `(snapshot & 64) == 64`.
        let flag_assumptions = [Proposition::Equal(bit_and(v(snapshot), lit(64)), lit(64))];
        let flag_prover = Prover::new(&context, &flag_assumptions, &[], &values, &mut activity);
        assert!(
            flag_prover
                .known_bit_conflict(&Proposition::Equal(
                    bit_and(bit_xor(v(snapshot), lit(64)), lit(64)),
                    lit(64),
                ))
                .is_some()
        );
        assert!(
            flag_prover
                .known_bit_conflict(&Proposition::Equal(
                    bit_and(bit_xor(v(snapshot), lit(64)), lit(64)),
                    lit(0),
                ))
                .is_none()
        );

        // Contradictory premises decline refutation so unreachable paths are never misclassified.
        let contradictory = [
            Proposition::Equal(bit_and(v(snapshot), lit(1)), lit(1)),
            Proposition::Equal(bit_and(v(snapshot), lit(1)), lit(0)),
        ];
        let contra_prover = Prover::new(&context, &contradictory, &[], &values, &mut activity);
        assert!(
            contra_prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(snapshot), lit(1)), lit(1),))
                .is_none()
        );

        // Constant-folded arithmetic feeding into `(env & !2261) | flags` fixes
        // the masked bits of the resulting snapshot and refutes a conflicting mask target.
        let env = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 2 },
            rigid: None,
        });
        let flags = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 3 },
            rigid: None,
        });
        let image = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 4 },
            rigid: None,
        });
        let bit_or = |l, r| ScalarTerm::IntegerBitwiseOr {
            scalar_type: u64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let wrap_add = |l, r| ScalarTerm::WrappingIntegerAdd {
            scalar_type: u64_ty,
            left: Box::new(l),
            right: Box::new(r),
        };
        let env_context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let flag_axioms = [
            Proposition::Equal(v(flags), wrap_add(lit(80), lit(5))),
            Proposition::Equal(
                v(image),
                bit_or(bit_and(v(env), lit(u128::from(!2261u64))), v(flags)),
            ),
        ];
        let env_prover = Prover::new(&env_context, &[], &flag_axioms, &values, &mut activity);
        assert!(
            env_prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(image), lit(2261)), lit(149)))
                .is_some()
        );
        assert!(
            env_prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(image), lit(2261)), lit(85)))
                .is_none()
        );

        // Guarded match-join disjunction: when `branch` is an unconstrained
        // Boolean input and the `false` arm flips bit 6, `(joined & 64) == 64`
        // is refuted; constraining `branch == true` excludes that arm.
        let branch = values.push(ValueRow {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            origin: ValueOrigin::MachineParameter { position: 5 },
            rigid: None,
        });
        let joined = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 6 },
            rigid: None,
        });
        let join_context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let b_var = ScalarTerm::value(
            branch,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let join_disj = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(b_var.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(v(joined), v(snapshot)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(b_var.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(v(joined), bit_xor(v(snapshot), lit(64))),
            ]),
        ]);
        let join_assumptions = [
            Proposition::Equal(bit_and(v(snapshot), lit(64)), lit(64)),
            join_disj.clone(),
        ];
        let join_prover = Prover::new(
            &join_context,
            &join_assumptions,
            &[],
            &values,
            &mut activity,
        );
        assert!(
            join_prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(joined), lit(64)), lit(64)))
                .is_some()
        );
        // joined < 64 excludes the arm that sets bit 6, even with a free guard.
        let bounded_join = [
            Proposition::Equal(bit_and(v(snapshot), lit(64)), lit(0)),
            Proposition::LessThan(v(joined), lit(64)),
            join_disj.clone(),
        ];
        let bounded = Prover::new(&join_context, &bounded_join, &[], &values, &mut activity);
        assert!(
            bounded
                .known_bit_conflict(&Proposition::Equal(bit_and(v(joined), lit(64)), lit(0),))
                .is_none()
        );
        let guarded_assumptions = [
            Proposition::Equal(bit_and(v(snapshot), lit(64)), lit(64)),
            Proposition::Equal(b_var, ScalarTerm::Boolean(true)),
            join_disj,
        ];
        let guarded_prover = Prover::new(
            &join_context,
            &guarded_assumptions,
            &[],
            &values,
            &mut activity,
        );
        assert!(
            guarded_prover
                .known_bit_conflict(&Proposition::Equal(bit_and(v(joined), lit(64)), lit(64)))
                .is_none()
        );
    }
}
