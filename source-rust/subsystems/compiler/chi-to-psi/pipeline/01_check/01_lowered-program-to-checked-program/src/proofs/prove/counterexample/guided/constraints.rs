// Bitfield constraints, tight integer ranges, join arithmetic inversion, and variable-order relaxation for guided hints.

use super::*;
use arena::InlineProbeTable;

// Keep the first observation's orientation for assignment order. Both
// directions share a probe bucket, and callers compare the full identities.
fn pair_hash(first: ValueId, second: ValueId) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one((first.min(second), first.max(second)))
}

fn same_pair(first: ValueId, second: ValueId, left: ValueId, right: ValueId) -> bool {
    (first == left && second == right) || (first == right && second == left)
}

#[inline]
pub(super) fn is_signed_integer(integer: IntegerType) -> bool {
    integer.sign() == semantic_vocabulary::IntegerSign::Signed
}

#[inline]
pub(super) fn width_mask_u128(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

pub(super) fn scalar_from_raw(integer: IntegerType, raw: u128) -> Option<ScalarTerm> {
    let width = u32::from(integer.bits()?);
    if width == 0 || width > 128 {
        return None;
    }
    let all = width_mask_u128(width);
    let masked = raw & all;
    if is_signed_integer(integer) {
        let sign_bit = 1u128 << (width - 1);
        let extended = if (masked & sign_bit) != 0 && width < 128 {
            (masked | !all) as i128
        } else {
            masked as i128
        };
        ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Signed(extended)).ok()
    } else {
        ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(masked)).ok()
    }
}

#[derive(Clone)]
pub(super) struct BitfieldConstraint {
    pub(super) integer: IntegerType,
    pub(super) mask: u128,               // Bit positions fixed to `value`.
    pub(super) value: u128,              // Required bit values under `mask` (`value & !mask == 0`).
    pub(super) nonzero_masks: Vec<u128>, // Masks where at least one bit must be 1.
    pub(super) not_equal: Vec<u128>,     // Disallowed raw bit patterns.
}

impl BitfieldConstraint {
    pub(super) fn new(integer: IntegerType) -> Self {
        Self {
            integer,
            mask: 0,
            value: 0,
            nonzero_masks: Vec::new(),
            not_equal: Vec::new(),
        }
    }

    pub(super) fn require_bits(&mut self, mask: u128, value: u128) -> bool {
        if (self.mask & mask & (self.value ^ value)) != 0 {
            return false;
        }
        self.mask |= mask;
        self.value |= value & mask;
        true
    }

    pub(super) fn require_nonzero(&mut self, mask: u128) -> bool {
        if mask == 0 {
            return false;
        }
        if (self.mask & mask) == mask && (self.value & mask) == 0 {
            return false;
        }
        if !self.nonzero_masks.contains(&mask) {
            self.nonzero_masks.push(mask);
        }
        true
    }

    pub(super) fn require_not_equal(&mut self, raw: u128) {
        if !self.not_equal.contains(&raw) {
            self.not_equal.push(raw);
        }
    }

    pub(super) fn matches_scalar(&self, term: &ScalarTerm) -> bool {
        let Some(raw) = literal_raw_u128(term, self.integer) else {
            return false;
        };
        if (raw & self.mask) != self.value {
            return false;
        }
        if self.not_equal.contains(&raw) {
            return false;
        }
        self.nonzero_masks.iter().all(|&nz| (raw & nz) != 0)
    }

    pub(super) fn synthesize(&self, fill_ones: bool) -> Option<ScalarTerm> {
        let width = u32::from(self.integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        let all = width_mask_u128(width);
        let mut word = if fill_ones {
            (self.value | (!self.mask & all)) & all
        } else {
            self.value & all
        };
        for &nz in &self.nonzero_masks {
            if (word & nz) == 0 {
                let free = nz & !self.mask & all;
                if free == 0 {
                    return None;
                }
                word |= free.isolate_lowest_one();
            }
        }
        if self.not_equal.contains(&word) {
            let mut free = !self.mask & all;
            let mut resolved = false;
            while free != 0 {
                let bit = free.isolate_lowest_one();
                free &= !bit;
                let trial = word ^ bit;
                if !self.not_equal.contains(&trial)
                    && self.nonzero_masks.iter().all(|&nz| (trial & nz) != 0)
                {
                    word = trial;
                    resolved = true;
                    break;
                }
            }
            if !resolved {
                return None;
            }
        }
        scalar_from_raw(self.integer, word)
    }
}

#[derive(Clone)]
pub(super) enum TightRange {
    Unsigned(IntegerType, u128, u128),
    Signed(IntegerType, i128, i128),
}

// Base assignments keep using the collected hints after an individual
// comparison fails. A rejected bound must leave both endpoints intact.
impl TightRange {
    pub(super) fn lo_raw(&self) -> u128 {
        match *self {
            Self::Unsigned(_, low, _) => low,
            Self::Signed(integer, low, _) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (low as u128) & width_mask_u128(width)
            }
        }
    }

    pub(super) fn hi_raw(&self) -> u128 {
        match *self {
            Self::Unsigned(_, _, high) => high,
            Self::Signed(integer, _, high) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (high as u128) & width_mask_u128(width)
            }
        }
    }

    pub(super) fn is_point(&self) -> bool {
        match self {
            TightRange::Unsigned(_, low, high) => low == high,
            TightRange::Signed(_, low, high) => low == high,
        }
    }

    pub(super) fn contains_integer(&self, value: semantic_vocabulary::IntegerValue) -> bool {
        match (self, value) {
            (
                TightRange::Unsigned(_, low, high),
                semantic_vocabulary::IntegerValue::Unsigned(integer_value),
            ) => integer_value >= *low && integer_value <= *high,
            (
                TightRange::Signed(_, low, high),
                semantic_vocabulary::IntegerValue::Signed(integer_value),
            ) => integer_value >= *low && integer_value <= *high,
            (TightRange::Unsigned(..), semantic_vocabulary::IntegerValue::Signed(_))
            | (TightRange::Signed(..), semantic_vocabulary::IntegerValue::Unsigned(_)) => true,
        }
    }

    pub(super) fn carrier(integer: IntegerType) -> Option<Self> {
        let width = u32::from(integer.bits()?);
        if width == 0 || width > 128 {
            return None;
        }
        if is_signed_integer(integer) {
            let min = if width == 128 {
                i128::MIN
            } else {
                -(1i128 << (width - 1))
            };
            let max = if width == 128 {
                i128::MAX
            } else {
                (1i128 << (width - 1)) - 1
            };
            Some(Self::Signed(integer, min, max))
        } else {
            Some(Self::Unsigned(integer, 0, width_mask_u128(width)))
        }
    }

    pub(super) fn tighten_upper(&mut self, raw: u128, strict: bool) -> bool {
        self.tighten_upper_gap(raw, u128::from(strict))
    }

    pub(super) fn tighten_upper_gap(&mut self, raw: u128, gap: u128) -> bool {
        match self {
            Self::Unsigned(_, low, high) => {
                let Some(bound) = raw.checked_sub(gap) else {
                    return false;
                };
                if bound < *low {
                    return false;
                }
                *high = (*high).min(bound);
                true
            }
            Self::Signed(integer, low, high) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let signed = sign_extend(raw, width);
                let Ok(step) = i128::try_from(gap) else {
                    return false;
                };
                let Some(bound) = signed.checked_sub(step) else {
                    return false;
                };
                if bound < *low {
                    return false;
                }
                *high = (*high).min(bound);
                true
            }
        }
    }

    pub(super) fn tighten_lower(&mut self, raw: u128, strict: bool) -> bool {
        self.tighten_lower_gap(raw, u128::from(strict))
    }

    pub(super) fn tighten_lower_gap(&mut self, raw: u128, gap: u128) -> bool {
        match self {
            Self::Unsigned(integer, low, high) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let max = width_mask_u128(width);
                let Some(bound) = raw.checked_add(gap) else {
                    return false;
                };
                if bound > max || bound > *high {
                    return false;
                }
                *low = (*low).max(bound);
                true
            }
            Self::Signed(integer, low, high) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let signed = sign_extend(raw, width);
                let Ok(step) = i128::try_from(gap) else {
                    return false;
                };
                let Some(bound) = signed.checked_add(step) else {
                    return false;
                };
                if bound > *high {
                    return false;
                }
                *low = (*low).max(bound);
                true
            }
        }
    }

    pub(super) fn pick(&self, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, low, high) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Unsigned(if upper { high } else { low }),
            )
            .ok(),
            Self::Signed(integer, low, high) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Signed(if upper { high } else { low }),
            )
            .ok(),
        }
    }

    pub(super) fn pick_staggered(&self, offset: u128, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, low, high) => {
                let value = if upper {
                    high.saturating_sub(offset).max(low)
                } else {
                    low.saturating_add(offset).min(high)
                };
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(value))
                    .ok()
            }
            Self::Signed(integer, low, high) => {
                let step = i128::try_from(offset).unwrap_or(i128::MAX);
                let value = if !upper && low < 0 && high > 0 {
                    step.min(high)
                } else if upper {
                    high.saturating_sub(step).max(low)
                } else {
                    low.saturating_add(step).min(high)
                };
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Signed(value)).ok()
            }
        }
    }
}

pub(super) fn sign_extend(raw: u128, width: u32) -> i128 {
    let all = width_mask_u128(width);
    let masked = raw & all;
    if width < 128 && (masked & (1u128 << (width - 1))) != 0 {
        (masked | !all) as i128
    } else {
        masked as i128
    }
}

#[derive(Clone, Copy)]
pub(super) enum JoinArithmeticKind {
    Multiply,
    Add,
    Subtract,
}

#[derive(Clone, Copy)]
pub(super) struct JoinArithmeticHint {
    pub(super) kind: JoinArithmeticKind,
    pub(super) result: ValueId,
    pub(super) left: ValueId,
    pub(super) right: ValueId,
    pub(super) integer: IntegerType,
}

pub(super) fn solve_join_arithmetic(
    kind: JoinArithmeticKind,
    target: &TightRange,
    left: &TightRange,
    right: &TightRange,
    upper: bool,
) -> Option<(ScalarTerm, ScalarTerm)> {
    let (
        TightRange::Unsigned(integer, t_lo, t_hi),
        TightRange::Unsigned(_, a_lo, a_hi),
        TightRange::Unsigned(_, b_lo, b_hi),
    ) = (target, left, right)
    else {
        return None;
    };
    let desired = if upper { *t_hi } else { *t_lo };
    let pair = match kind {
        JoinArithmeticKind::Multiply => {
            let mut found = None;
            let try_b = |right_value: u128| -> Option<(u128, u128)> {
                if right_value < *b_lo || right_value > *b_hi {
                    return None;
                }
                if right_value == 0 {
                    return (*t_lo == 0).then_some((*a_lo, 0));
                }
                let left_value = t_lo.div_ceil(right_value).max(*a_lo);
                if left_value <= *a_hi
                    && let Some(prod) = left_value.checked_mul(right_value)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((left_value, right_value));
                }
                None
            };
            let try_a = |left_value: u128| -> Option<(u128, u128)> {
                if left_value < *a_lo || left_value > *a_hi {
                    return None;
                }
                if left_value == 0 {
                    return (*t_lo == 0).then_some((0, *b_lo));
                }
                let right_value = t_lo.div_ceil(left_value).max(*b_lo);
                if right_value <= *b_hi
                    && let Some(prod) = left_value.checked_mul(right_value)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((left_value, right_value));
                }
                None
            };
            for right_value in [*b_hi, *b_lo, 64, 32, 16, 8, 4, 2, 1] {
                if let Some(pair_candidate) = try_b(right_value) {
                    found = Some(pair_candidate);
                    break;
                }
            }
            if found.is_none() {
                for left_value in [*a_hi, *a_lo, 64, 32, 16, 8, 4, 2, 1] {
                    if let Some(pair_candidate) = try_a(left_value) {
                        found = Some(pair_candidate);
                        break;
                    }
                }
            }
            found
        }
        JoinArithmeticKind::Add => {
            let left_value = desired.saturating_sub(*b_lo).clamp(*a_lo, *a_hi);
            let right_value = desired.saturating_sub(left_value).clamp(*b_lo, *b_hi);
            left_value
                .checked_add(right_value)
                .filter(|&sum| sum >= *t_lo && sum <= *t_hi)
                .map(|_| (left_value, right_value))
        }
        JoinArithmeticKind::Subtract => {
            let right_value = *b_lo;
            let left_value = desired
                .checked_add(right_value)
                .filter(|&candidate| candidate >= *a_lo && candidate <= *a_hi)?;
            Some((left_value, right_value))
        }
    }?;
    Some((
        ScalarTerm::integer(
            *integer,
            semantic_vocabulary::IntegerValue::Unsigned(pair.0),
        )
        .ok()?,
        ScalarTerm::integer(
            *integer,
            semantic_vocabulary::IntegerValue::Unsigned(pair.1),
        )
        .ok()?,
    ))
}

#[derive(Clone)]
pub(super) struct GuidedHints {
    pub(super) forced: ValueRows<Option<ScalarTerm>>,
    pub(super) bitfields: ValueRows<Option<BitfieldConstraint>>,
    pub(super) intervals: ValueRows<Option<TightRange>>,
    pub(super) join_outputs: ValueRows<bool>, // Values defined inside disjunction arms; left unset during arm selection.
    pub(super) join_arith: Vec<JoinArithmeticHint>,
    pub(super) equal_pairs: InlineProbeTable<(ValueId, ValueId)>,
    pub(super) distinct_pairs: InlineProbeTable<(ValueId, ValueId, IntegerType)>,
    pub(super) distinct_booleans: InlineProbeTable<(ValueId, ValueId)>,
    pub(super) var_orders: InlineProbeTable<(ValueId, ValueId, IntegerType, u128)>, // `(left, right, ty, min_gap)` encoding `left + min_gap <= right`.
}

impl GuidedHints {
    pub(super) fn new(template: &ValueRows<Option<usize>>) -> Self {
        Self {
            forced: template.sparse_like(None),
            bitfields: template.sparse_like(None),
            intervals: template.sparse_like(None),
            join_outputs: template.sparse_like(false),
            join_arith: Vec::new(),
            equal_pairs: InlineProbeTable::new(),
            distinct_pairs: InlineProbeTable::new(),
            distinct_booleans: InlineProbeTable::new(),
            var_orders: InlineProbeTable::new(),
        }
    }

    pub(super) fn equal(&self, first: ValueId, second: ValueId) -> bool {
        self.equal_pairs
            .contains(pair_hash(first, second), |&(left, right)| {
                same_pair(first, second, left, right)
            })
    }

    pub(super) fn add_distinct_boolean_pair(&mut self, first: ValueId, second: ValueId) -> bool {
        if first == second || self.equal(first, second) {
            return false;
        }
        self.distinct_booleans.insert_unique(
            pair_hash(first, second),
            |&(left, right)| same_pair(first, second, left, right),
            (first, second),
        );
        true
    }

    pub(super) fn add_distinct_integer_pair(
        &mut self,
        first: ValueId,
        second: ValueId,
        integer: IntegerType,
    ) -> bool {
        if first == second || self.equal(first, second) {
            return false;
        }
        self.distinct_pairs.insert_unique(
            pair_hash(first, second),
            |&(left, right, existing)| existing == integer && same_pair(first, second, left, right),
            (first, second, integer),
        );
        true
    }

    fn distinct(&self, first: ValueId, second: ValueId) -> bool {
        self.distinct_pairs
            .contains(pair_hash(first, second), |&(left, right, _)| {
                same_pair(first, second, left, right)
            })
    }

    pub(super) fn ordered(&self, first: ValueId, second: ValueId, strict: bool) -> bool {
        self.var_orders
            .contains(pair_hash(first, second), |&(left, right, _, gap)| {
                (!strict || gap > 0) && same_pair(first, second, left, right)
            })
    }

    pub(super) fn add_equal_integer_pair(
        &mut self,
        first: ValueId,
        second: ValueId,
        integer: IntegerType,
    ) -> bool {
        if self.distinct(first, second)
            || self.ordered(first, second, true)
            || !self.record_equality(first, second)
        {
            return false;
        }
        self.add_var_order(first, second, integer, false);
        self.add_var_order(second, first, integer, false);
        true
    }

    pub(super) fn add_equal_boolean_pair(&mut self, first: ValueId, second: ValueId) -> bool {
        !self
            .distinct_booleans
            .contains(pair_hash(first, second), |&(left, right)| {
                same_pair(first, second, left, right)
            })
            && self.record_equality(first, second)
    }

    fn record_equality(&mut self, first: ValueId, second: ValueId) -> bool {
        match (self.forced.get(first), self.forced.get(second)) {
            (Some(Some(left)), Some(Some(right))) => {
                if left != right {
                    return false;
                }
            }
            (Some(Some(value)), Some(None)) => {
                if !self.force_value(second, value.clone()) {
                    return false;
                }
            }
            (Some(None), Some(Some(value))) => {
                if !self.force_value(first, value.clone()) {
                    return false;
                }
            }
            (Some(None), Some(None)) => {}
            (None, _) | (_, None) => return false,
        }
        self.equal_pairs.insert_unique(
            pair_hash(first, second),
            |&(left, right)| same_pair(first, second, left, right),
            (first, second),
        );
        true
    }
    pub(super) fn add_var_order(
        &mut self,
        left: ValueId,
        right: ValueId,
        integer: IntegerType,
        strict: bool,
    ) {
        self.add_var_order_gap(left, right, integer, u128::from(strict));
    }

    pub(super) fn add_var_order_gap(
        &mut self,
        left: ValueId,
        right: ValueId,
        integer: IntegerType,
        min_gap: u128,
    ) {
        let hash = pair_hash(left, right);
        if let Some(existing) =
            self.var_orders
                .get_mut(hash, |&(order_left, order_right, existing_type, _)| {
                    order_left == left && order_right == right && existing_type == integer
                })
        {
            existing.3 = existing.3.max(min_gap);
        } else {
            self.var_orders
                .push_unchecked(hash, (left, right, integer, min_gap));
        }
    }
    pub(super) fn is_join_output(&self, id: ValueId) -> bool {
        self.join_outputs.get(id).copied().unwrap_or(false)
    }

    pub(super) fn force_value(&mut self, id: ValueId, literal: ScalarTerm) -> bool {
        let Some(existing_slot) = self.forced.get(id) else {
            return false;
        };
        if let Some(existing) = existing_slot {
            return *existing == literal;
        }
        if let Some((integer, integer_value)) = literal.integer_value() {
            if let Some(Some(range)) = self.intervals.get(id)
                && !range.contains_integer(integer_value)
            {
                return false;
            }
            if let Some(Some(bits)) = self.bitfields.get(id)
                && !bits.matches_scalar(&literal)
            {
                return false;
            }
            if let Some(raw) = literal_raw_u128(&literal, integer) {
                let _ = self.tighten_lower(id, integer, raw, false);
                let _ = self.tighten_upper(id, integer, raw, false);
            }
        }
        if let Some(slot) = self.forced.get_mut(id) {
            *slot = Some(literal);
        }
        true
    }

    pub(super) fn require_bits(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        mask: u128,
        value: u128,
    ) -> bool {
        let Some(slot) = self.bitfields.get_mut(id) else {
            return true;
        };
        let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
        if entry.integer != integer {
            return true;
        }
        entry.require_bits(mask, value)
    }

    pub(super) fn require_nonzero(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        mask: u128,
    ) -> bool {
        let Some(slot) = self.bitfields.get_mut(id) else {
            return true;
        };
        let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
        if entry.integer != integer {
            return true;
        }
        entry.require_nonzero(mask)
    }

    pub(super) fn require_not_equal(&mut self, id: ValueId, integer: IntegerType, raw: u128) {
        if let Some(slot) = self.bitfields.get_mut(id) {
            let entry = slot.get_or_insert_with(|| BitfieldConstraint::new(integer));
            if entry.integer == integer {
                entry.require_not_equal(raw);
            }
        }
    }

    pub(super) fn tighten_upper(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        raw: u128,
        strict: bool,
    ) -> bool {
        let Some(slot) = self.intervals.get_mut(id) else {
            return true;
        };
        let Some(carrier) = TightRange::carrier(integer) else {
            return true;
        };
        let entry = slot.get_or_insert(carrier);
        if !entry.tighten_upper(raw, strict) {
            return false;
        }
        if let Some(Some(forced)) = self.forced.get(id)
            && let Some((_, integer_value)) = forced.integer_value()
            && !entry.contains_integer(integer_value)
        {
            return false;
        }
        true
    }

    pub(super) fn tighten_lower(
        &mut self,
        id: ValueId,
        integer: IntegerType,
        raw: u128,
        strict: bool,
    ) -> bool {
        let Some(slot) = self.intervals.get_mut(id) else {
            return true;
        };
        let Some(carrier) = TightRange::carrier(integer) else {
            return true;
        };
        let entry = slot.get_or_insert(carrier);
        if !entry.tighten_lower(raw, strict) {
            return false;
        }
        if let Some(Some(forced)) = self.forced.get(id)
            && let Some((_, integer_value)) = forced.integer_value()
            && !entry.contains_integer(integer_value)
        {
            return false;
        }
        true
    }
}

pub(super) fn narrow_bound_raw(
    wide: IntegerType,
    narrow: IntegerType,
    raw: u128,
    is_upper: bool,
    strict: bool,
) -> Option<(u128, bool)> {
    if wide == narrow {
        return Some((raw, strict));
    }
    if is_signed_integer(wide) || is_signed_integer(narrow) {
        return None;
    }
    let narrow_width = u32::from(narrow.bits()?);
    if narrow_width == 0 || narrow_width > 128 {
        return None;
    }
    let narrow_max = width_mask_u128(narrow_width);
    if is_upper {
        if raw > narrow_max {
            Some((narrow_max, false))
        } else {
            Some((raw, strict))
        }
    } else if raw > narrow_max {
        None
    } else {
        Some((raw, strict))
    }
}

pub(super) fn literal_raw_u128(term: &ScalarTerm, expected: IntegerType) -> Option<u128> {
    let (value_type, value) = term.integer_value()?;
    if value_type != expected {
        return None;
    }
    let width = u32::from(value_type.bits()?);
    if width == 0 || width > 128 {
        return None;
    }
    let all = width_mask_u128(width);
    Some(match value {
        semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => unsigned_value & all,
        semantic_vocabulary::IntegerValue::Signed(signed_value) => (signed_value as u128) & all,
    })
}

pub(super) fn relax_var_orders(
    intervals: &mut ValueRows<Option<TightRange>>,
    values: &ValueRows<Option<ScalarTerm>>,
    is_defined: &ValueRows<bool>,
    hints: &GuidedHints,
) {
    // A relaxation round considers every edge. This is a candidate generator.
    // Validation still checks every original proposition against the candidate.
    let passes = hints.var_orders.len().clamp(6, 32);
    for _ in 0..passes {
        let mut changed = false;
        for &(left, right, integer, min_gap) in hints.var_orders.iter() {
            let gap = if min_gap == 0 && hints.distinct(left, right) {
                1
            } else {
                min_gap
            };
            let Some(carrier) = TightRange::carrier(integer) else {
                continue;
            };
            let left_lo = values
                .get(left)
                .and_then(Option::as_ref)
                .and_then(|lit| literal_raw_u128(lit, integer))
                .or_else(|| {
                    intervals
                        .get(left)
                        .and_then(Option::as_ref)
                        .map(TightRange::lo_raw)
                })
                .unwrap_or_else(|| carrier.lo_raw());
            let right_hi = values
                .get(right)
                .and_then(Option::as_ref)
                .and_then(|lit| literal_raw_u128(lit, integer))
                .or_else(|| {
                    intervals
                        .get(right)
                        .and_then(Option::as_ref)
                        .map(TightRange::hi_raw)
                })
                .unwrap_or_else(|| carrier.hi_raw());
            // Forward: `left + gap <= right` raises `right`'s lower bound.
            if is_defined.get(right) != Some(&true)
                && values.get(right).and_then(Option::as_ref).is_none()
                && let Some(slot) = intervals.get_mut(right)
            {
                let before = slot.as_ref().map(TightRange::lo_raw);
                let mut next = slot.clone().unwrap_or_else(|| carrier.clone());
                if next.tighten_lower_gap(left_lo, gap) && before != Some(next.lo_raw()) {
                    *slot = Some(next);
                    changed = true;
                }
            }
            // Backward: `left + gap <= right` lowers `left`'s upper bound.
            if is_defined.get(left) != Some(&true)
                && values.get(left).and_then(Option::as_ref).is_none()
                && let Some(slot) = intervals.get_mut(left)
            {
                let before = slot.as_ref().map(TightRange::hi_raw);
                let mut next = slot.clone().unwrap_or_else(|| carrier.clone());
                if next.tighten_upper_gap(right_hi, gap) && before != Some(next.hi_raw()) {
                    *slot = Some(next);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn collect_arm_equality_targets(
    prop: &Proposition,
    any_eq_targets: &mut Vec<ValueId>,
    non_value_eq_targets: &mut Vec<ValueId>,
    depth: u8,
) {
    if depth == 0 {
        return;
    }
    match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_arm_equality_targets(part, any_eq_targets, non_value_eq_targets, depth - 1);
            }
        }
        Proposition::Equal(left, right) => {
            let left_val = if let ScalarTerm::Value { id, .. } = left {
                Some(*id)
            } else {
                None
            };
            let right_val = if let ScalarTerm::Value { id, .. } = right {
                Some(*id)
            } else {
                None
            };
            match (left_val, right_val) {
                (Some(left_id), Some(right_id)) => {
                    any_eq_targets.push(left_id);
                    any_eq_targets.push(right_id);
                }
                (Some(left_id), None) => {
                    any_eq_targets.push(left_id);
                    non_value_eq_targets.push(left_id);
                }
                (None, Some(right_id)) => {
                    any_eq_targets.push(right_id);
                    non_value_eq_targets.push(right_id);
                }
                (None, None) => {}
            }
        }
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
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

pub(super) fn mark_disjunction_join_outputs(
    prover: &Prover<'_>,
    arms: &[Proposition],
    outputs: &mut ValueRows<bool>,
    depth: u8,
) {
    if arms.len() < 2 {
        let mut any_targets = Vec::new();
        let mut non_value_targets = Vec::new();
        for arm in arms {
            collect_arm_equality_targets(arm, &mut any_targets, &mut non_value_targets, depth);
        }
        for id in any_targets {
            if !prover.has_computed_definition(id)
                && let Some(slot) = outputs.get_mut(id)
            {
                *slot = true;
            }
        }
        return;
    }
    // In a multi-arm join disjunction (`param == arg` in one arm, `param == expr`
    // in another), an incoming argument `arg` appears in `Equal(Value, Value)`
    // only on its passthrough arm. Marking `arg` as a join output suppresses its
    // input assignment/extremal fallback and prevents downstream arms from
    // evaluating expressions mentioning `arg`. Mark a value as a join output only
    // when it is equated in >= 2 arms OR equated to a non-Value term (and has no
    // SSA computed definition).
    let mut all_arm_targets: Vec<ValueId> = Vec::new();
    let mut arm_targets: Vec<ValueId> = Vec::new();
    let mut non_value_targets: Vec<ValueId> = Vec::new();
    for arm in arms {
        arm_targets.clear();
        collect_arm_equality_targets(arm, &mut arm_targets, &mut non_value_targets, depth);
        arm_targets.sort_unstable();
        arm_targets.dedup();
        all_arm_targets.extend_from_slice(&arm_targets);
    }
    for id in non_value_targets {
        if !prover.has_computed_definition(id)
            && let Some(slot) = outputs.get_mut(id)
        {
            *slot = true;
        }
    }
    all_arm_targets.sort_unstable();
    let mut cursor = 0usize;
    while cursor < all_arm_targets.len() {
        let id = all_arm_targets[cursor];
        let mut end = cursor + 1;
        while end < all_arm_targets.len() && all_arm_targets[end] == id {
            end += 1;
        }
        if end - cursor >= 2
            && !prover.has_computed_definition(id)
            && let Some(slot) = outputs.get_mut(id)
        {
            *slot = true;
        }
        cursor = end;
    }
}
