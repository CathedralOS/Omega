/*
  Additive zero-copy `ValueRange` side-table over frozen, Stage-03-checked
  `TerminalMachine` contracts.

  Stage 03 (`06_lowered-program-to-checked-program`) proves integer intervals
  from `requires` / `ensures` clauses and narrow scalar types, then publishes a
  certified `TerminalModule`. Rather than discarding those facts before native
  instruction selection and optimization, `00_admit` extracts closed integer
  intervals `[min, max]` for immutable SSA `ValueId`s into `ProvedValueRanges`
  and shares that `Arc`-backed table zero-copy through `AbstractOperationPlan`,
  `TargetOperationPlan`, `LegalizedOperationPlan`, and `SelectedProgramContracts`.

  Soundness (Invariant-Window Rule):
  - Only facts proved for immutable SSA `ValueId`s at their definition site are
    recorded (entry parameters from proved `MachineContract::requires` and
    `source_checked_requires`; scalar return values from proved
    `MachineContract::ensures`).
  - Mutable storage places and struct type invariants are never attached here,
    so no range can leak across an invariant restoration window or store.
  - Branch-local facts are not recorded here; every entry dominates the entire
    definition-to-use lifetime of its SSA `ValueId`.
*/

use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerValue, MachineId, Proposition,
    ScalarTerm, ScalarType, ValueId,
};
use std::sync::Arc;
use terminal_psi::{TerminalMachine, TerminalMachineResult};

/// Closed integer interval `[min, max]` proved for one immutable SSA value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueRange {
    pub min: i128,
    pub max: i128,
}

impl ValueRange {
    /// Constructs `[min, max]`, returning `None` when the interval is empty.
    pub const fn new(min: i128, max: i128) -> Option<Self> {
        if min <= max {
            Some(Self { min, max })
        } else {
            None
        }
    }

    /// Returns the full representable range of a `Boolean` or `<= 64`-bit integer type.
    pub const fn from_scalar_type(scalar_type: ScalarType) -> Option<Self> {
        match scalar_type {
            ScalarType::Boolean => Some(Self { min: 0, max: 1 }),
            ScalarType::Integer(integer) => {
                let Some(bits) = integer.bits() else {
                    return None;
                };
                if bits == 0 || bits > 64 {
                    return None;
                }
                match integer.sign() {
                    IntegerSign::Unsigned => {
                        let max = if bits == 64 {
                            u64::MAX as i128
                        } else {
                            (1i128 << bits) - 1
                        };
                        Some(Self { min: 0, max })
                    }
                    IntegerSign::Signed => {
                        let half = 1i128 << (bits - 1);
                        Some(Self {
                            min: -half,
                            max: half - 1,
                        })
                    }
                }
            }
            ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
        }
    }

    /// Intersects two closed intervals, returning `None` when disjoint.
    pub const fn intersect(self, other: Self) -> Option<Self> {
        let min = if self.min > other.min {
            self.min
        } else {
            other.min
        };
        let max = if self.max < other.max {
            self.max
        } else {
            other.max
        };
        Self::new(min, max)
    }

    /// Minimum unsigned bit width `k` in `0..=64` such that `0 <= min <= max < 2^k`
    /// (with `k = 0` for `[0, 0]`). Returns `None` if `min < 0` or `max > u64::MAX`.
    pub const fn unsigned_bit_width(self) -> Option<u8> {
        if self.min < 0 || self.max > u64::MAX as i128 {
            return None;
        }
        let max_u64 = self.max as u64;
        Some((64 - max_u64.leading_zeros()) as u8)
    }

    /// Returns the singleton interval `[v, v]` for a constant representable in `i128`.
    pub const fn from_constant(value: IntegerValue) -> Option<Self> {
        match value {
            IntegerValue::Signed(v) => Some(Self { min: v, max: v }),
            IntegerValue::Unsigned(v) if v <= i128::MAX as u128 => {
                let v = v as i128;
                Some(Self { min: v, max: v })
            }
            IntegerValue::Unsigned(_) => None,
        }
    }

    /// True when every value in the proved interval is non-negative (`min >= 0`).
    pub const fn is_non_negative(self) -> bool {
        self.min >= 0
    }

    /// Statically decides `self == other` when the two intervals are either
    /// identical singletons (`Some(true)`) or disjoint (`Some(false)`).
    pub const fn compare_equal(self, other: Self) -> Option<bool> {
        if self.min == self.max && other.min == other.max && self.min == other.min {
            Some(true)
        } else if self.max < other.min || other.max < self.min {
            Some(false)
        } else {
            None
        }
    }

    /// Statically decides `self < other` when every element of `self` is strictly
    /// less than every element of `other` (`Some(true)`), or every element of `self`
    /// is at least every element of `other` (`Some(false)`).
    pub const fn compare_less_than(self, other: Self) -> Option<bool> {
        if self.max < other.min {
            Some(true)
        } else if self.min >= other.max {
            Some(false)
        } else {
            None
        }
    }

    /// Statically decides `self <= other` when every element of `self` is at most
    /// every element of `other` (`Some(true)`), or every element of `self` is strictly
    /// greater than every element of `other` (`Some(false)`).
    pub const fn compare_less_or_equal(self, other: Self) -> Option<bool> {
        if self.max <= other.min {
            Some(true)
        } else if self.min > other.max {
            Some(false)
        } else {
            None
        }
    }

    /// Minimum two's-complement signed bit width `sb` in `1..=64` such that every
    /// `v` in `[min, max]` fits in `i{sb}`. Returns `None` if outside `i64`.
    pub const fn signed_bit_width(self) -> Option<u8> {
        if self.min < i64::MIN as i128 || self.max > i64::MAX as i128 {
            return None;
        }
        let lo = signed_bits_of_i64(self.min as i64);
        let hi = signed_bits_of_i64(self.max as i64);
        Some(if lo > hi { lo } else { hi })
    }
}

const fn signed_bits_of_i64(v: i64) -> u8 {
    if v == 0 {
        1
    } else if v > 0 {
        let bits = (64 - v.leading_zeros()) as u8 + 1;
        if bits > 64 { 64 } else { bits }
    } else {
        let bits = (64 - (!v).leading_zeros()) as u8 + 1;
        if bits > 64 { 64 } else { bits }
    }
}

/// Proved SSA value ranges for one `TerminalMachine`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MachineValueRanges {
    /// Sorted by `ValueId` for O(log n) lookup.
    pub parameters: Vec<(ValueId, ValueRange)>,
    /// Proved range of the machine's scalar return value, if any.
    pub return_range: Option<ValueRange>,
}

impl MachineValueRanges {
    pub fn parameter(&self, value: ValueId) -> Option<ValueRange> {
        self.parameters
            .binary_search_by_key(&value, |(id, _)| *id)
            .ok()
            .map(|idx| self.parameters[idx].1)
    }

    pub fn is_empty(&self) -> bool {
        self.parameters.is_empty() && self.return_range.is_none()
    }
}

/// Additive zero-copy side-table of Stage-03-proved integer intervals, keyed by
/// `MachineId`. Shared via `Arc` across native lowering and optimization stages.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvedValueRanges(Arc<[(MachineId, MachineValueRanges)]>);

impl Default for ProvedValueRanges {
    fn default() -> Self {
        Self::empty()
    }
}

impl ProvedValueRanges {
    pub fn empty() -> Self {
        Self(Arc::from([]))
    }

    pub fn from_entries(mut entries: Vec<(MachineId, MachineValueRanges)>) -> Self {
        entries.retain(|(_, ranges)| !ranges.is_empty());
        if entries.len() > 1 {
            entries.sort_unstable_by_key(|(machine, _)| *machine);
        }
        Self(Arc::from(entries))
    }

    pub fn from_machines<'a>(machines: impl IntoIterator<Item = &'a TerminalMachine>) -> Self {
        let entries = machines
            .into_iter()
            .filter_map(|machine| {
                let ranges = extract_machine_value_ranges(machine);
                (!ranges.is_empty()).then_some((machine.id, ranges))
            })
            .collect();
        Self::from_entries(entries)
    }

    pub fn machine(&self, id: MachineId) -> Option<&MachineValueRanges> {
        self.0
            .binary_search_by_key(&id, |(machine, _)| *machine)
            .ok()
            .map(|idx| &self.0[idx].1)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// Extracts Stage-03-proved SSA `ValueRange` facts for one `TerminalMachine`.
///
/// Only immutable SSA entry parameters (from `requires` / `source_checked_requires`)
/// and the scalar return value (from `ensures`) are populated. Mutable places and
/// branch-local guards are never included.
pub fn extract_machine_value_ranges(machine: &TerminalMachine) -> MachineValueRanges {
    let parameters = if machine.parameters.is_empty() {
        Vec::new()
    } else {
        let mut param_bounds: Vec<(ValueId, Option<ValueRange>)> =
            Vec::with_capacity(machine.parameters.len());
        for param in &machine.parameters {
            if let Some(base) = ValueRange::from_scalar_type(param.scalar_type) {
                param_bounds.push((param.id, Some(base)));
            }
        }
        if param_bounds.is_empty() {
            Vec::new()
        } else {
            if param_bounds.len() > 1 {
                param_bounds.sort_unstable_by_key(|(id, _)| *id);
            }
            for prop in machine
                .contract
                .requires
                .iter()
                .chain(&machine.contract.source_checked_requires)
            {
                apply_proposition(prop, &mut param_bounds);
            }
            param_bounds
                .into_iter()
                .filter_map(|(id, range)| range.map(|r| (id, r)))
                .collect()
        }
    };

    let return_range = match &machine.result {
        TerminalMachineResult::Scalar(result) => {
            if let Some(base) = ValueRange::from_scalar_type(result.scalar_type) {
                if machine.contract.ensures.is_empty() {
                    Some(base)
                } else {
                    let mut ret_bounds = [(result.id, Some(base))];
                    for clause in &machine.contract.ensures {
                        apply_proposition(&clause.proposition, &mut ret_bounds);
                    }
                    ret_bounds[0].1
                }
            } else {
                None
            }
        }
        TerminalMachineResult::Unit | TerminalMachineResult::Structural(_) => None,
    };

    MachineValueRanges {
        parameters,
        return_range,
    }
}

fn tighten(bounds: &mut [(ValueId, Option<ValueRange>)], id: ValueId, bound: ValueRange) {
    if let Ok(idx) = bounds.binary_search_by_key(&id, |(k, _)| *k) {
        bounds[idx].1 = bounds[idx].1.and_then(|current| current.intersect(bound));
    }
}

fn integer_value_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Signed(v) => Some(v),
        IntegerValue::Unsigned(v) => i128::try_from(v).ok(),
    }
}

fn math_literal_to_i128(lit: IntegerMathLiteral) -> Option<i128> {
    if lit.negative() {
        if lit.magnitude() == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else {
            i128::try_from(lit.magnitude()).ok().map(|v| -v)
        }
    } else {
        i128::try_from(lit.magnitude()).ok()
    }
}

fn scalar_term_value(term: &ScalarTerm) -> Option<ValueId> {
    match term {
        ScalarTerm::Value { id, .. } => Some(*id),
        ScalarTerm::IntegerWiden { operand, .. } => scalar_term_value(operand),
        _ => None,
    }
}

fn scalar_term_const(term: &ScalarTerm) -> Option<i128> {
    match term {
        ScalarTerm::Integer { value, .. } => integer_value_to_i128(*value),
        ScalarTerm::Boolean(b) => Some(i128::from(*b)),
        ScalarTerm::IntegerWiden { operand, .. } => scalar_term_const(operand),
        _ => None,
    }
}

fn math_term_value(term: &IntegerMathTerm) -> Option<ValueId> {
    match term {
        IntegerMathTerm::MathValue { value, .. } => Some(*value),
        IntegerMathTerm::Embed(inner) => scalar_term_value(inner),
        _ => None,
    }
}

fn math_term_const(term: &IntegerMathTerm) -> Option<i128> {
    match term {
        IntegerMathTerm::IntegerLiteral(lit) => math_literal_to_i128(*lit),
        IntegerMathTerm::Embed(inner) => scalar_term_const(inner),
        _ => None,
    }
}

fn apply_lt(
    left_val: Option<ValueId>,
    left_const: Option<i128>,
    right_val: Option<ValueId>,
    right_const: Option<i128>,
    bounds: &mut [(ValueId, Option<ValueRange>)],
) {
    if let (Some(id), Some(c)) = (left_val, right_const)
        && let Some(hi) = c.checked_sub(1)
    {
        tighten(
            bounds,
            id,
            ValueRange {
                min: i128::MIN,
                max: hi,
            },
        );
    } else if let (Some(c), Some(id)) = (left_const, right_val)
        && let Some(lo) = c.checked_add(1)
    {
        tighten(
            bounds,
            id,
            ValueRange {
                min: lo,
                max: i128::MAX,
            },
        );
    }
}

fn apply_le(
    left_val: Option<ValueId>,
    left_const: Option<i128>,
    right_val: Option<ValueId>,
    right_const: Option<i128>,
    bounds: &mut [(ValueId, Option<ValueRange>)],
) {
    if let (Some(id), Some(c)) = (left_val, right_const) {
        tighten(
            bounds,
            id,
            ValueRange {
                min: i128::MIN,
                max: c,
            },
        );
    } else if let (Some(c), Some(id)) = (left_const, right_val) {
        tighten(
            bounds,
            id,
            ValueRange {
                min: c,
                max: i128::MAX,
            },
        );
    }
}

fn apply_eq(
    left_val: Option<ValueId>,
    left_const: Option<i128>,
    right_val: Option<ValueId>,
    right_const: Option<i128>,
    bounds: &mut [(ValueId, Option<ValueRange>)],
) {
    if let (Some(id), Some(c)) = (left_val, right_const) {
        tighten(bounds, id, ValueRange { min: c, max: c });
    } else if let (Some(c), Some(id)) = (left_const, right_val) {
        tighten(bounds, id, ValueRange { min: c, max: c });
    }
}

fn apply_bool_scalar_term(
    term: &ScalarTerm,
    expected: bool,
    bounds: &mut [(ValueId, Option<ValueRange>)],
) {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only direct integer comparison terms tighten scalar bounds; other terms are skipped.
    match term {
        ScalarTerm::BooleanNot { operand } => {
            apply_bool_scalar_term(operand, !expected, bounds);
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => {
            if expected {
                apply_lt(
                    scalar_term_value(left),
                    scalar_term_const(left),
                    scalar_term_value(right),
                    scalar_term_const(right),
                    bounds,
                );
            } else {
                // !(left < right) <=> right <= left
                apply_le(
                    scalar_term_value(right),
                    scalar_term_const(right),
                    scalar_term_value(left),
                    scalar_term_const(left),
                    bounds,
                );
            }
        }
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
            if expected {
                apply_le(
                    scalar_term_value(left),
                    scalar_term_const(left),
                    scalar_term_value(right),
                    scalar_term_const(right),
                    bounds,
                );
            } else {
                // !(left <= right) <=> right < left
                apply_lt(
                    scalar_term_value(right),
                    scalar_term_const(right),
                    scalar_term_value(left),
                    scalar_term_const(left),
                    bounds,
                );
            }
        }
        ScalarTerm::IntegerEqual { left, right, .. } if expected => {
            apply_eq(
                scalar_term_value(left),
                scalar_term_const(left),
                scalar_term_value(right),
                scalar_term_const(right),
                bounds,
            );
        }
        _ => {}
    }
}

fn apply_proposition(prop: &Proposition, bounds: &mut [(ValueId, Option<ValueRange>)]) {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only conjunction and direct scalar/math comparisons tighten value intervals.
    match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                apply_proposition(part, bounds);
            }
        }
        Proposition::Equal(left, right) => {
            match (left, right) {
                (ScalarTerm::Boolean(expected), other) | (other, ScalarTerm::Boolean(expected)) => {
                    apply_bool_scalar_term(other, *expected, bounds);
                }
                _ => {}
            }
            apply_eq(
                scalar_term_value(left),
                scalar_term_const(left),
                scalar_term_value(right),
                scalar_term_const(right),
                bounds,
            );
        }
        Proposition::LessThan(left, right) => {
            apply_lt(
                scalar_term_value(left),
                scalar_term_const(left),
                scalar_term_value(right),
                scalar_term_const(right),
                bounds,
            );
        }
        Proposition::LessOrEqual(left, right) => {
            apply_le(
                scalar_term_value(left),
                scalar_term_const(left),
                scalar_term_value(right),
                scalar_term_const(right),
                bounds,
            );
        }
        Proposition::IntegerMathEqual(left, right) => {
            apply_eq(
                math_term_value(left),
                math_term_const(left),
                math_term_value(right),
                math_term_const(right),
                bounds,
            );
        }
        Proposition::IntegerMathLessThan(left, right) => {
            apply_lt(
                math_term_value(left),
                math_term_const(left),
                math_term_value(right),
                math_term_const(right),
                bounds,
            );
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            apply_le(
                math_term_value(left),
                math_term_const(left),
                math_term_value(right),
                math_term_const(right),
                bounds,
            );
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerType, Proposition, ScalarTerm, ScalarType, ValueId};

    fn u64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn i64_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Signed, 64).unwrap()
    }

    #[test]
    fn value_range_bit_widths() {
        let r0 = ValueRange::new(0, 0).unwrap();
        assert_eq!(r0.unsigned_bit_width(), Some(0));
        assert_eq!(r0.signed_bit_width(), Some(1));

        let r15 = ValueRange::new(0, 15).unwrap();
        assert_eq!(r15.unsigned_bit_width(), Some(4));
        assert_eq!(r15.signed_bit_width(), Some(5));

        let r255 = ValueRange::new(0, 255).unwrap();
        assert_eq!(r255.unsigned_bit_width(), Some(8));
        assert_eq!(r255.signed_bit_width(), Some(9));

        let signed8 = ValueRange::new(-128, 127).unwrap();
        assert_eq!(signed8.unsigned_bit_width(), None);
        assert_eq!(signed8.signed_bit_width(), Some(8));

        let neg1 = ValueRange::new(-1, 0).unwrap();
        assert_eq!(neg1.unsigned_bit_width(), None);
        assert_eq!(neg1.signed_bit_width(), Some(1));
    }

    #[test]
    fn proposition_tightens_u64_and_i64_intervals() {
        let v0 = ValueId::new(1).unwrap();
        let v1 = ValueId::new(2).unwrap();
        let mut bounds = vec![
            (
                v0,
                ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())),
            ),
            (
                v1,
                ValueRange::from_scalar_type(ScalarType::Integer(i64_ty())),
            ),
        ];
        bounds.sort_by_key(|(id, _)| *id);

        // v0 < 16 && 0 <= v1 && v1 <= 255
        let prop = Proposition::Conjunction(vec![
            Proposition::LessThan(
                ScalarTerm::Value {
                    id: v0,
                    scalar_type: ScalarType::Integer(u64_ty()),
                },
                ScalarTerm::Integer {
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(16),
                },
            ),
            Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: i64_ty(),
                    value: IntegerValue::Signed(0),
                },
                ScalarTerm::Value {
                    id: v1,
                    scalar_type: ScalarType::Integer(i64_ty()),
                },
            ),
            Proposition::LessOrEqual(
                ScalarTerm::Value {
                    id: v1,
                    scalar_type: ScalarType::Integer(i64_ty()),
                },
                ScalarTerm::Integer {
                    scalar_type: i64_ty(),
                    value: IntegerValue::Signed(255),
                },
            ),
        ]);
        apply_proposition(&prop, &mut bounds);

        assert_eq!(bounds[0].1, ValueRange::new(0, 15));
        assert_eq!(bounds[0].1.unwrap().unsigned_bit_width(), Some(4));
        assert_eq!(bounds[1].1, ValueRange::new(0, 255));
        assert_eq!(bounds[1].1.unwrap().unsigned_bit_width(), Some(8));
    }

    #[test]
    fn contradictory_requires_drops_interval_safely() {
        let v0 = ValueId::new(1).unwrap();
        let mut bounds = vec![(
            v0,
            ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())),
        )];
        let prop = Proposition::Conjunction(vec![
            Proposition::LessThan(
                ScalarTerm::Value {
                    id: v0,
                    scalar_type: ScalarType::Integer(u64_ty()),
                },
                ScalarTerm::Integer {
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(5),
                },
            ),
            Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(10),
                },
                ScalarTerm::Value {
                    id: v0,
                    scalar_type: ScalarType::Integer(u64_ty()),
                },
            ),
        ]);
        apply_proposition(&prop, &mut bounds);
        assert_eq!(bounds[0].1, None);
    }

    #[test]
    fn value_range_comparison_and_non_negative_helpers() {
        let zero = ValueRange::from_constant(IntegerValue::Signed(0)).unwrap();
        let byte = ValueRange::new(0, 255).unwrap();
        let signed = ValueRange::new(-10, 255).unwrap();
        let high = ValueRange::new(256, 512).unwrap();

        assert!(byte.is_non_negative());
        assert!(zero.is_non_negative());
        assert!(!signed.is_non_negative());

        assert_eq!(byte.compare_less_than(zero), Some(false));
        assert_eq!(zero.compare_less_or_equal(byte), Some(true));
        assert_eq!(signed.compare_less_than(zero), None);
        assert_eq!(zero.compare_less_or_equal(signed), None);

        let c255 = ValueRange::from_constant(IntegerValue::Signed(255)).unwrap();
        assert_eq!(c255.compare_less_than(byte), Some(false));
        assert_eq!(byte.compare_less_or_equal(c255), Some(true));
        assert_eq!(byte.compare_less_than(high), Some(true));
        assert_eq!(byte.compare_equal(high), Some(false));
        assert_eq!(zero.compare_equal(zero), Some(true));
        assert_eq!(byte.compare_equal(c255), None);
    }
}
