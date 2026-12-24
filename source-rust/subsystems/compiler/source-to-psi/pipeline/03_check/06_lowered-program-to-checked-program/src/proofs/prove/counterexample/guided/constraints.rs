// Bitfield constraints, tight integer ranges, join arithmetic inversion, and variable-order relaxation for guided hints.

use super::*;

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
    pub(super) nonzero_masks: Vec<u128>, // Masks where at least one bit must be 1 (capped at 8).
    pub(super) not_equal: Vec<u128>,     // Disallowed raw bit patterns (capped at 8).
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
        if self.nonzero_masks.len() < 8 && !self.nonzero_masks.contains(&mask) {
            self.nonzero_masks.push(mask);
        }
        true
    }

    pub(super) fn require_not_equal(&mut self, raw: u128) {
        if self.not_equal.len() < 8 && !self.not_equal.contains(&raw) {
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
            Self::Unsigned(_, lo, _) => lo,
            Self::Signed(integer, lo, _) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (lo as u128) & width_mask_u128(width)
            }
        }
    }

    pub(super) fn hi_raw(&self) -> u128 {
        match *self {
            Self::Unsigned(_, _, hi) => hi,
            Self::Signed(integer, _, hi) => {
                let width = u32::from(integer.bits().unwrap_or(128));
                (hi as u128) & width_mask_u128(width)
            }
        }
    }

    pub(super) fn is_point(&self) -> bool {
        match self {
            TightRange::Unsigned(_, lo, hi) => lo == hi,
            TightRange::Signed(_, lo, hi) => lo == hi,
        }
    }

    pub(super) fn contains_integer(&self, value: semantic_vocabulary::IntegerValue) -> bool {
        match (self, value) {
            (TightRange::Unsigned(_, lo, hi), semantic_vocabulary::IntegerValue::Unsigned(v)) => {
                v >= *lo && v <= *hi
            }
            (TightRange::Signed(_, lo, hi), semantic_vocabulary::IntegerValue::Signed(v)) => {
                v >= *lo && v <= *hi
            }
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
            Self::Unsigned(_, lo, hi) => {
                let Some(bound) = raw.checked_sub(gap) else {
                    return false;
                };
                if bound < *lo {
                    return false;
                }
                *hi = (*hi).min(bound);
                true
            }
            Self::Signed(integer, lo, hi) => {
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
                if bound < *lo {
                    return false;
                }
                *hi = (*hi).min(bound);
                true
            }
        }
    }

    pub(super) fn tighten_lower(&mut self, raw: u128, strict: bool) -> bool {
        self.tighten_lower_gap(raw, u128::from(strict))
    }

    pub(super) fn tighten_lower_gap(&mut self, raw: u128, gap: u128) -> bool {
        match self {
            Self::Unsigned(integer, lo, hi) => {
                let Some(width) = integer.bits().map(u32::from) else {
                    return false;
                };
                let max = width_mask_u128(width);
                let Some(bound) = raw.checked_add(gap) else {
                    return false;
                };
                if bound > max || bound > *hi {
                    return false;
                }
                *lo = (*lo).max(bound);
                true
            }
            Self::Signed(integer, lo, hi) => {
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
                if bound > *hi {
                    return false;
                }
                *lo = (*lo).max(bound);
                true
            }
        }
    }

    pub(super) fn pick(&self, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, lo, hi) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Unsigned(if upper { hi } else { lo }),
            )
            .ok(),
            Self::Signed(integer, lo, hi) => ScalarTerm::integer(
                integer,
                semantic_vocabulary::IntegerValue::Signed(if upper { hi } else { lo }),
            )
            .ok(),
        }
    }

    pub(super) fn pick_staggered(&self, offset: u128, upper: bool) -> Option<ScalarTerm> {
        match *self {
            Self::Unsigned(integer, lo, hi) => {
                let value = if upper {
                    hi.saturating_sub(offset).max(lo)
                } else {
                    lo.saturating_add(offset).min(hi)
                };
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(value))
                    .ok()
            }
            Self::Signed(integer, lo, hi) => {
                let step = i128::try_from(offset).unwrap_or(i128::MAX);
                let value = if !upper && lo < 0 && hi > 0 {
                    step.min(hi)
                } else if upper {
                    hi.saturating_sub(step).max(lo)
                } else {
                    lo.saturating_add(step).min(hi)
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
            let try_b = |b: u128| -> Option<(u128, u128)> {
                if b < *b_lo || b > *b_hi {
                    return None;
                }
                if b == 0 {
                    return (*t_lo == 0).then_some((*a_lo, 0));
                }
                let a = t_lo.div_ceil(b).max(*a_lo);
                if a <= *a_hi
                    && let Some(prod) = a.checked_mul(b)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((a, b));
                }
                None
            };
            let try_a = |a: u128| -> Option<(u128, u128)> {
                if a < *a_lo || a > *a_hi {
                    return None;
                }
                if a == 0 {
                    return (*t_lo == 0).then_some((0, *b_lo));
                }
                let b = t_lo.div_ceil(a).max(*b_lo);
                if b <= *b_hi
                    && let Some(prod) = a.checked_mul(b)
                    && prod >= *t_lo
                    && prod <= *t_hi
                {
                    return Some((a, b));
                }
                None
            };
            for b in [*b_hi, *b_lo, 64, 32, 16, 8, 4, 2, 1] {
                if let Some(p) = try_b(b) {
                    found = Some(p);
                    break;
                }
            }
            if found.is_none() {
                for a in [*a_hi, *a_lo, 64, 32, 16, 8, 4, 2, 1] {
                    if let Some(p) = try_a(a) {
                        found = Some(p);
                        break;
                    }
                }
            }
            found
        }
        JoinArithmeticKind::Add => {
            let a = desired.saturating_sub(*b_lo).clamp(*a_lo, *a_hi);
            let b = desired.saturating_sub(a).clamp(*b_lo, *b_hi);
            a.checked_add(b)
                .filter(|&s| s >= *t_lo && s <= *t_hi)
                .map(|_| (a, b))
        }
        JoinArithmeticKind::Subtract => {
            let b = *b_lo;
            let a = desired
                .checked_add(b)
                .filter(|&a| a >= *a_lo && a <= *a_hi)?;
            Some((a, b))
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
    pub(super) equal_pairs: Vec<(ValueId, ValueId)>,
    pub(super) distinct_pairs: Vec<(ValueId, ValueId, IntegerType)>,
    pub(super) distinct_booleans: Vec<(ValueId, ValueId)>,
    pub(super) var_orders: Vec<(ValueId, ValueId, IntegerType, u128)>, // `(left, right, ty, min_gap)` encoding `left + min_gap <= right`.
}

impl GuidedHints {
    pub(super) fn new(template: &ValueRows<Option<usize>>) -> Self {
        Self {
            forced: template.like(None),
            bitfields: template.like(None),
            intervals: template.like(None),
            join_outputs: template.like(false),
            join_arith: Vec::new(),
            equal_pairs: Vec::new(),
            distinct_pairs: Vec::new(),
            distinct_booleans: Vec::new(),
            var_orders: Vec::new(),
        }
    }

    pub(super) fn add_equal_integer_pair(
        &mut self,
        a: ValueId,
        b: ValueId,
        integer: IntegerType,
    ) -> bool {
        if self
            .distinct_pairs
            .iter()
            .any(|&(x, y, _)| (x == a && y == b) || (x == b && y == a))
            || self
                .var_orders
                .iter()
                .any(|&(l, r, _, gap)| gap > 0 && ((l == a && r == b) || (l == b && r == a)))
        {
            return false;
        }
        let a_forced = self.forced.get(a).and_then(Option::as_ref).cloned();
        let b_forced = self.forced.get(b).and_then(Option::as_ref).cloned();
        match (a_forced, b_forced) {
            (Some(av), Some(bv)) => {
                if av != bv {
                    return false;
                }
            }
            (Some(av), None) => {
                if !self.force_value(b, av) {
                    return false;
                }
            }
            (None, Some(bv)) => {
                if !self.force_value(a, bv) {
                    return false;
                }
            }
            (None, None) => {}
        }
        if self.equal_pairs.len() < 64
            && !self
                .equal_pairs
                .iter()
                .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            self.equal_pairs.push((a, b));
        }
        self.add_var_order(a, b, integer, false);
        self.add_var_order(b, a, integer, false);
        true
    }

    pub(super) fn add_equal_boolean_pair(&mut self, a: ValueId, b: ValueId) -> bool {
        if self
            .distinct_booleans
            .iter()
            .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            return false;
        }
        let a_forced = self.forced.get(a).and_then(Option::as_ref).cloned();
        let b_forced = self.forced.get(b).and_then(Option::as_ref).cloned();
        match (a_forced, b_forced) {
            (Some(av), Some(bv)) => {
                if av != bv {
                    return false;
                }
            }
            (Some(av), None) => {
                if !self.force_value(b, av) {
                    return false;
                }
            }
            (None, Some(bv)) => {
                if !self.force_value(a, bv) {
                    return false;
                }
            }
            (None, None) => {}
        }
        if self.equal_pairs.len() < 64
            && !self
                .equal_pairs
                .iter()
                .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
        {
            self.equal_pairs.push((a, b));
        }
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
        if let Some(existing) = self
            .var_orders
            .iter_mut()
            .find(|(l, r, ty, _)| *l == left && *r == right && *ty == integer)
        {
            existing.3 = existing.3.max(min_gap);
            return;
        }
        if self.var_orders.len() >= 256 {
            return;
        }
        self.var_orders.push((left, right, integer, min_gap));
    }

    pub(super) fn is_join_output(&self, id: ValueId) -> bool {
        self.join_outputs.get(id).copied().unwrap_or(false)
    }

    pub(super) fn force_value(&mut self, id: ValueId, literal: ScalarTerm) -> bool {
        let Some(existing_slot) = self.forced.get(id) else {
            return true;
        };
        if let Some(existing) = existing_slot {
            return *existing == literal;
        }
        if let Some((integer, val)) = literal.integer_value() {
            if let Some(Some(range)) = self.intervals.get(id)
                && !range.contains_integer(val)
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
            && let Some((_, val)) = forced.integer_value()
            && !entry.contains_integer(val)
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
            && let Some((_, val)) = forced.integer_value()
            && !entry.contains_integer(val)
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
    let (ty, value) = term.integer_value()?;
    if ty != expected {
        return None;
    }
    let width = u32::from(ty.bits()?);
    if width == 0 || width > 128 {
        return None;
    }
    let all = width_mask_u128(width);
    Some(match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => v & all,
        semantic_vocabulary::IntegerValue::Signed(v) => (v as u128) & all,
    })
}

pub(super) fn relax_var_orders(
    intervals: &mut ValueRows<Option<TightRange>>,
    values: &ValueRows<Option<ScalarTerm>>,
    is_defined: &ValueRows<bool>,
    var_orders: &[(ValueId, ValueId, IntegerType, u128)],
    distinct_pairs: &[(ValueId, ValueId, IntegerType)],
) {
    let passes = var_orders.len().clamp(6, 32);
    for _ in 0..passes {
        let mut changed = false;
        for &(left, right, integer, min_gap) in var_orders {
            let gap = if min_gap == 0
                && distinct_pairs
                    .iter()
                    .any(|&(a, b, _)| (a == left && b == right) || (a == right && b == left))
            {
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
                (Some(a), Some(b)) => {
                    any_eq_targets.push(a);
                    any_eq_targets.push(b);
                }
                (Some(a), None) => {
                    any_eq_targets.push(a);
                    non_value_eq_targets.push(a);
                }
                (None, Some(b)) => {
                    any_eq_targets.push(b);
                    non_value_eq_targets.push(b);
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
