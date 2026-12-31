// Closed integer interval arithmetic, 3-bit value-order algebra, and `Arc`-backed `ProvedValueRanges` side-tables extracted from checked `TerminalMachine` contracts.

use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerValue, MachineId, Proposition,
    ScalarTerm, ScalarType, ValueId,
};
use std::sync::Arc;
use terminal_psi::{TerminalMachine, TerminalMachineResult};

/// Closed integer interval `[min, max]` proved for one immutable SSA value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueRange {
    pub min: i128, // Must satisfy `min <= max`; `ValueRange::new` rejects empty intervals.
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
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
                Some(Self { min: 0, max: 1 })
            }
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

    /// Convex hull (sound join) of two closed intervals for CFG merges.
    pub const fn union(self, other: Self) -> Self {
        Self {
            min: if self.min < other.min {
                self.min
            } else {
                other.min
            },
            max: if self.max > other.max {
                self.max
            } else {
                other.max
            },
        }
    }

    /// Widening operator for loop-header fixpoint convergence within `carrier`.
    /// Any bound that grew strictly beyond `previous` is widened to the
    /// corresponding `carrier` endpoint, guaranteeing termination in at most
    /// two steps per value while preserving stable bounds (e.g., `min = 0`).
    /// Falls back to `carrier` if `previous` lies outside `carrier` such that
    /// widening would invert `min <= max`.
    pub const fn widen(previous: Self, next: Self, carrier: Self) -> Self {
        let min = if next.min < previous.min {
            carrier.min
        } else {
            previous.min
        };
        let max = if next.max > previous.max {
            carrier.max
        } else {
            previous.max
        };
        match Self::new(min, max) {
            Some(widened) => widened,
            None => carrier,
        }
    }

    /// Exact (Stage-03 overflow-checked) integer addition within `carrier`.
    pub const fn add_exact(self, other: Self, carrier: Self) -> Option<Self> {
        let (Some(low), Some(high)) = (
            self.min.checked_add(other.min),
            self.max.checked_add(other.max),
        ) else {
            return Some(carrier);
        };
        match Self::new(low, high) {
            Some(sum) => sum.intersect(carrier),
            None => None,
        }
    }

    /// Wrapping integer addition within `carrier`: returns the tight sum when
    /// no wrap is possible, otherwise widens soundly to `carrier`.
    pub const fn add_wrapping(self, other: Self, carrier: Self) -> Self {
        if let (Some(low), Some(high)) = (
            self.min.checked_add(other.min),
            self.max.checked_add(other.max),
        ) && low >= carrier.min
            && high <= carrier.max
        {
            Self {
                min: low,
                max: high,
            }
        } else {
            carrier
        }
    }

    /// Exact (Stage-03 overflow-checked) integer subtraction within `carrier`.
    pub const fn sub_exact(self, other: Self, carrier: Self) -> Option<Self> {
        let (Some(low), Some(high)) = (
            self.min.checked_sub(other.max),
            self.max.checked_sub(other.min),
        ) else {
            return Some(carrier);
        };
        match Self::new(low, high) {
            Some(diff) => diff.intersect(carrier),
            None => None,
        }
    }

    /// Wrapping integer subtraction within `carrier`.
    pub const fn sub_wrapping(self, other: Self, carrier: Self) -> Self {
        if let (Some(low), Some(high)) = (
            self.min.checked_sub(other.max),
            self.max.checked_sub(other.min),
        ) && low >= carrier.min
            && high <= carrier.max
        {
            Self {
                min: low,
                max: high,
            }
        } else {
            carrier
        }
    }

    /// Exact (Stage-03 overflow-checked) integer multiplication within `carrier`.
    pub const fn mul_exact(self, other: Self, carrier: Self) -> Option<Self> {
        let (Some(lower_left), Some(lower_right), Some(upper_left), Some(upper_right)) = (
            self.min.checked_mul(other.min),
            self.min.checked_mul(other.max),
            self.max.checked_mul(other.min),
            self.max.checked_mul(other.max),
        ) else {
            return Some(carrier);
        };
        let low = min4(lower_left, lower_right, upper_left, upper_right);
        let high = max4(lower_left, lower_right, upper_left, upper_right);
        match Self::new(low, high) {
            Some(prod) => prod.intersect(carrier),
            None => None,
        }
    }

    /// Wrapping integer multiplication within `carrier`.
    pub const fn mul_wrapping(self, other: Self, carrier: Self) -> Self {
        if let (Some(lower_left), Some(lower_right), Some(upper_left), Some(upper_right)) = (
            self.min.checked_mul(other.min),
            self.min.checked_mul(other.max),
            self.max.checked_mul(other.min),
            self.max.checked_mul(other.max),
        ) {
            let low = min4(lower_left, lower_right, upper_left, upper_right);
            let high = max4(lower_left, lower_right, upper_left, upper_right);
            if low >= carrier.min && high <= carrier.max {
                return Self {
                    min: low,
                    max: high,
                };
            }
        }
        carrier
    }

    /// Truncating integer division by a provably positive divisor (`other.min > 0`).
    pub const fn div_by_positive(self, other: Self, carrier: Self) -> Option<Self> {
        if other.min <= 0 {
            return None;
        }
        let lower_left = self.min / other.min;
        let lower_right = self.min / other.max;
        let upper_left = self.max / other.min;
        let upper_right = self.max / other.max;
        let low = min4(lower_left, lower_right, upper_left, upper_right);
        let high = max4(lower_left, lower_right, upper_left, upper_right);
        match Self::new(low, high) {
            Some(quot) => quot.intersect(carrier),
            None => None,
        }
    }

    /// Truncating integer remainder by a provably positive divisor (`other.min > 0`).
    pub const fn rem_by_positive(self, other: Self, carrier: Self) -> Option<Self> {
        if other.min <= 0 {
            return None;
        }
        self.remainder_with_limit(other.max - 1, carrier)
    }

    const fn remainder_with_limit(self, max_mag: i128, carrier: Self) -> Option<Self> {
        let (low, high) = if self.min >= 0 {
            (0, min2(self.max, max_mag))
        } else if self.max <= 0 {
            (max2(self.min, -max_mag), 0)
        } else {
            (max2(self.min, -max_mag), min2(self.max, max_mag))
        };
        match Self::new(low, high) {
            Some(remainder) => remainder.intersect(carrier),
            None => None,
        }
    }

    /// Does every word in this unsigned interval have zeroes under the mask?
    /// For the lowest selected bit k, the interval must stay in one block
    /// of size 2^k. All selected bits are then constant throughout it.
    pub const fn masked_bits_are_zero(self, mask: i128) -> bool {
        if self.min < 0 || self.max < self.min || self.max > u64::MAX as i128 {
            return false;
        }
        if mask < 0 || mask > u64::MAX as i128 {
            return false;
        }
        // The zero mask gives 64, a valid shift for the i128 endpoints.
        let shift = (mask as u64).trailing_zeros();
        self.max & mask == 0 && (self.min >> shift) == (self.max >> shift)
    }

    /// Bitwise AND transfer function within `carrier`.
    /// A non-negative operand can only bound the result when it already fits
    /// within `[0, carrier.max]`; otherwise an out-of-carrier value (such as
    /// `128` for `i8` or `u64::MAX` for `i64`) has its sign bit set and must
    /// not be truncated to `[0, carrier.max]`.
    pub const fn bitwise_and(self, other: Self, carrier: Self) -> Self {
        if carrier.min > 0 || carrier.max < 0 {
            return carrier;
        }
        let self_in_nonneg = self.min >= 0 && self.max <= carrier.max;
        let other_in_nonneg = other.min >= 0 && other.max <= carrier.max;
        let bound = if self_in_nonneg && other_in_nonneg {
            let zero = (other.min == other.max && self.masked_bits_are_zero(other.max))
                || (self.min == self.max && other.masked_bits_are_zero(self.max));
            Some(Self {
                min: 0,
                max: if zero { 0 } else { min2(self.max, other.max) },
            })
        } else if other_in_nonneg {
            Some(Self {
                min: 0,
                max: other.max,
            })
        } else if self_in_nonneg {
            Some(Self {
                min: 0,
                max: self.max,
            })
        } else {
            None
        };
        match bound {
            Some(range) => range,
            None => carrier,
        }
    }

    /// Bitwise OR transfer function for non-negative in-carrier intervals within `carrier`.
    pub const fn bitwise_or(self, other: Self, carrier: Self) -> Self {
        if self.min >= 0
            && other.min >= 0
            && self.max <= carrier.max
            && other.max <= carrier.max
            && self.max <= u64::MAX as i128
            && other.max <= u64::MAX as i128
        {
            let low = max2(self.min, other.min);
            let high = next_pow2_minus_1_nonneg(self.max | other.max);
            if low >= carrier.min && high <= carrier.max && low <= high {
                return Self {
                    min: low,
                    max: high,
                };
            }
        }
        carrier
    }

    /// Bitwise XOR transfer function for non-negative in-carrier intervals within `carrier`.
    pub const fn bitwise_xor(self, other: Self, carrier: Self) -> Self {
        if self.min >= 0
            && other.min >= 0
            && self.max <= carrier.max
            && other.max <= carrier.max
            && self.max <= u64::MAX as i128
            && other.max <= u64::MAX as i128
        {
            let high = next_pow2_minus_1_nonneg(self.max | other.max);
            if carrier.min <= 0 && high <= carrier.max {
                return Self { min: 0, max: high };
            }
        }
        carrier
    }

    /// Right-shift transfer function for an in-carrier value and a shift count
    /// strictly within `0..carrier_bits`.
    pub const fn shift_right(self, shift: Self, carrier_bits: u8, signed: bool) -> Option<Self> {
        if carrier_bits == 0 || carrier_bits > 64 {
            return None;
        }
        if shift.min < 0 || shift.max >= carrier_bits as i128 {
            return None;
        }
        let (carrier_min, carrier_max) = if signed {
            let half = 1i128 << (carrier_bits - 1);
            (-half, half - 1)
        } else {
            let max = if carrier_bits == 64 {
                u64::MAX as i128
            } else {
                (1i128 << carrier_bits) - 1
            };
            (0, max)
        };
        if self.min < carrier_min || self.max > carrier_max {
            return None;
        }
        let k_min = shift.min as u32;
        let k_max = shift.max as u32;
        if !signed || self.min >= 0 {
            Self::new(self.min >> k_max, self.max >> k_min)
        } else {
            let low = self.min >> k_min;
            let high = if self.max < 0 {
                self.max >> k_max
            } else {
                self.max >> k_min
            };
            Self::new(low, high)
        }
    }

    /// Left-shift transfer function for a non-negative value and shift count
    /// within `0..carrier_bits`, widening to `carrier` if any bit could overflow.
    pub const fn shift_left_checked(self, shift: Self, carrier: Self, carrier_bits: u8) -> Self {
        if carrier_bits >= 1
            && carrier_bits <= 64
            && self.min >= 0
            && shift.min >= 0
            && shift.max < carrier_bits as i128
            && carrier.max >= 0
        {
            let k_min = shift.min as u32;
            let k_max = shift.max as u32;
            if self.max <= (carrier.max >> k_max) {
                let low = self.min << k_min;
                let high = self.max << k_max;
                if low >= carrier.min && high <= carrier.max {
                    return Self {
                        min: low,
                        max: high,
                    };
                }
            }
        }
        carrier
    }

    /// Saturating addition clamped to `carrier`.
    pub const fn saturating_add(self, other: Self, carrier: Self) -> Self {
        let low = clamp_i128(self.min.saturating_add(other.min), carrier.min, carrier.max);
        let high = clamp_i128(self.max.saturating_add(other.max), carrier.min, carrier.max);
        Self {
            min: low,
            max: high,
        }
    }

    /// Saturating subtraction clamped to `carrier`.
    pub const fn saturating_sub(self, other: Self, carrier: Self) -> Self {
        let low = clamp_i128(self.min.saturating_sub(other.max), carrier.min, carrier.max);
        let high = clamp_i128(self.max.saturating_sub(other.min), carrier.min, carrier.max);
        Self {
            min: low,
            max: high,
        }
    }

    /// Saturation is monotone. Clamp the extrema, even when the entire result
    /// interval lies beyond one end of the carrier. Saturating first to i128
    /// also handles products of two u64 endpoints that exceed i128::MAX.
    const fn clamped_corners(carrier: Self, corners: [i128; 4]) -> Self {
        let [lower_left, lower_right, upper_left, upper_right] = corners;
        let minimum = min4(lower_left, lower_right, upper_left, upper_right);
        let maximum = max4(lower_left, lower_right, upper_left, upper_right);
        Self {
            min: clamp_i128(minimum, carrier.min, carrier.max),
            max: clamp_i128(maximum, carrier.min, carrier.max),
        }
    }

    pub const fn saturating_mul(self, other: Self, carrier: Self) -> Self {
        Self::clamped_corners(
            carrier,
            [
                self.min.saturating_mul(other.min),
                self.min.saturating_mul(other.max),
                self.max.saturating_mul(other.min),
                self.max.saturating_mul(other.max),
            ],
        )
    }

    /// On either side of zero the quotient has its extrema at corners.
    /// A nonzero proof can still leave an interval straddling zero.
    pub const fn saturating_div(self, divisor: Self, carrier: Self) -> Self {
        if divisor.min <= 0 && divisor.max >= 0 {
            return carrier;
        }
        Self::clamped_corners(
            carrier,
            [
                self.min.saturating_div(divisor.min),
                self.min.saturating_div(divisor.max),
                self.max.saturating_div(divisor.min),
                self.max.saturating_div(divisor.max),
            ],
        )
    }

    /// Truncating remainder has the dividend's sign and magnitude strictly
    /// below the divisor's magnitude. MIN %| -1 is zero.
    pub const fn saturating_rem(self, divisor: Self, carrier: Self) -> Self {
        if divisor.min <= 0 && divisor.max >= 0 {
            return carrier;
        }
        let limit = if divisor.max < 0 {
            // Subtract one from the magnitude without negating i128::MIN.
            -(divisor.min + 1)
        } else {
            divisor.max - 1
        };
        match self.remainder_with_limit(limit, carrier) {
            Some(range) => range,
            None => carrier,
        }
    }

    /// Refines `(self, other)` along the `branch_taken` edge of `self == other`.
    pub const fn refine_equal(
        self,
        other: Self,
        branch_taken: bool,
    ) -> (Option<Self>, Option<Self>) {
        if branch_taken {
            let common = self.intersect(other);
            (common, common)
        } else {
            let left = if other.min == other.max {
                exclude_point(self, other.min)
            } else {
                Some(self)
            };
            let right = if self.min == self.max {
                exclude_point(other, self.min)
            } else {
                Some(other)
            };
            (left, right)
        }
    }

    /// Refines `(self, other)` along the `branch_taken` edge of `self < other`.
    pub const fn refine_less_than(
        self,
        other: Self,
        branch_taken: bool,
    ) -> (Option<Self>, Option<Self>) {
        if branch_taken {
            let left = match other.max.checked_sub(1) {
                Some(high) => self.intersect(Self {
                    min: i128::MIN,
                    max: high,
                }),
                None => None,
            };
            let right = match self.min.checked_add(1) {
                Some(low) => other.intersect(Self {
                    min: low,
                    max: i128::MAX,
                }),
                None => None,
            };
            (left, right)
        } else {
            // !(self < other) <=> self >= other
            let left = self.intersect(Self {
                min: other.min,
                max: i128::MAX,
            });
            let right = other.intersect(Self {
                min: i128::MIN,
                max: self.max,
            });
            (left, right)
        }
    }

    /// Refines `(self, other)` along the `branch_taken` edge of `self <= other`.
    pub const fn refine_less_or_equal(
        self,
        other: Self,
        branch_taken: bool,
    ) -> (Option<Self>, Option<Self>) {
        if branch_taken {
            let left = self.intersect(Self {
                min: i128::MIN,
                max: other.max,
            });
            let right = other.intersect(Self {
                min: self.min,
                max: i128::MAX,
            });
            (left, right)
        } else {
            // !(self <= other) <=> self > other
            let left = match other.min.checked_add(1) {
                Some(low) => self.intersect(Self {
                    min: low,
                    max: i128::MAX,
                }),
                None => None,
            };
            let right = match self.max.checked_sub(1) {
                Some(high) => other.intersect(Self {
                    min: i128::MIN,
                    max: high,
                }),
                None => None,
            };
            (left, right)
        }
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
            IntegerValue::Signed(signed_value) => Some(Self {
                min: signed_value,
                max: signed_value,
            }),
            IntegerValue::Unsigned(unsigned_value) if unsigned_value <= i128::MAX as u128 => {
                let signed_value = unsigned_value as i128;
                Some(Self {
                    min: signed_value,
                    max: signed_value,
                })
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
        let low_bits = signed_bits_of_i64(self.min as i64);
        let high_bits = signed_bits_of_i64(self.max as i64);
        Some(if low_bits > high_bits {
            low_bits
        } else {
            high_bits
        })
    }
}

const fn signed_bits_of_i64(value: i64) -> u8 {
    if value == 0 {
        1
    } else if value > 0 {
        let bits = (64 - value.leading_zeros()) as u8 + 1;
        if bits > 64 { 64 } else { bits }
    } else {
        let bits = (64 - (!value).leading_zeros()) as u8 + 1;
        if bits > 64 { 64 } else { bits }
    }
}

const fn min2(left: i128, right: i128) -> i128 {
    if left < right { left } else { right }
}

const fn max2(left: i128, right: i128) -> i128 {
    if left > right { left } else { right }
}

const fn min4(first: i128, second: i128, third: i128, fourth: i128) -> i128 {
    min2(min2(first, second), min2(third, fourth))
}

const fn max4(first: i128, second: i128, third: i128, fourth: i128) -> i128 {
    max2(max2(first, second), max2(third, fourth))
}

const fn clamp_i128(value: i128, low: i128, high: i128) -> i128 {
    if value < low {
        low
    } else if value > high {
        high
    } else {
        value
    }
}

const fn next_pow2_minus_1_nonneg(value: i128) -> i128 {
    if value <= 0 {
        0
    } else if value >= u64::MAX as i128 {
        u64::MAX as i128
    } else {
        let bits = 64 - (value as u64).leading_zeros();
        if bits >= 64 {
            u64::MAX as i128
        } else {
            (1i128 << bits) - 1
        }
    }
}

const fn exclude_point(range: ValueRange, excluded: i128) -> Option<ValueRange> {
    if range.min == excluded && range.max == excluded {
        None
    } else if range.min == excluded {
        match excluded.checked_add(1) {
            Some(low) => ValueRange::new(low, range.max),
            None => None,
        }
    } else if range.max == excluded {
        match excluded.checked_sub(1) {
            Some(high) => ValueRange::new(range.min, high),
            None => None,
        }
    } else {
        Some(range)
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
            .map(|parameter_index| self.parameters[parameter_index].1)
    }

    pub fn is_empty(&self) -> bool {
        self.parameters.is_empty() && self.return_range.is_none()
    }
}

/// Possible mathematical orderings of two fixed integer values. A path
/// restricts this set by intersection. Alternative paths combine by union.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueOrder(u8); // 3-bit mask: bit 0 = `<`, bit 1 = `==`, bit 2 = `>`; `0` means contradictory premises.

impl ValueOrder {
    pub const LESS: Self = Self(1);
    pub const EQUAL: Self = Self(2);
    pub const LESS_OR_EQUAL: Self = Self(3);
    pub const ANY: Self = Self(7);

    pub const fn raw_bits(self) -> u8 {
        self.0
    }

    pub const fn reversed(self) -> Self {
        Self(((self.0 & 1) << 2) | (self.0 & 2) | ((self.0 & 4) >> 2))
    }

    pub const fn negated(self) -> Self {
        Self(self.0 ^ Self::ANY.0)
    }

    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// An empty intersection of premises never licenses a fold.
    pub const fn decides(self, predicate: Self) -> Option<bool> {
        if self.0 == 0 {
            return None;
        }
        match self.intersect(predicate).0 {
            0 => Some(false),
            common if common == self.0 => Some(true),
            _ => None,
        }
    }

    /// Possible order of the endpoints when both relations use the same
    /// middle value. Opposite strict directions impose no restriction.
    const fn followed_by(self, next: Self) -> Self {
        if self.0 == 0 || next.0 == 0 {
            return Self(0);
        }
        if self.0 == Self::EQUAL.0 {
            return next;
        }
        if next.0 == Self::EQUAL.0 {
            return self;
        }
        let directions = self.union(next).0 & !Self::EQUAL.0;
        if directions == Self::LESS.0 || directions == Self::LESS.reversed().0 {
            Self(directions | (self.0 & next.0 & Self::EQUAL.0))
        } else {
            Self::ANY
        }
    }

    fn ordered(self, left: ValueId, right: ValueId) -> ((ValueId, ValueId), Self) {
        if left <= right {
            ((left, right), self)
        } else {
            ((right, left), self.reversed())
        }
    }
}

type ParameterOrder = ((ValueId, ValueId), ValueOrder);

#[derive(Debug, Clone, PartialEq, Eq)]
struct MachineFacts {
    id: MachineId,
    ranges: MachineValueRanges,
    orders: std::sync::Arc<[ParameterOrder]>,
}

impl MachineFacts {
    fn direct_order(&self, left: ValueId, right: ValueId) -> Option<ValueOrder> {
        let (pair, _) = ValueOrder::ANY.ordered(left, right);
        let index = self
            .orders
            .binary_search_by_key(&pair, |(key, _)| *key)
            .ok()?;
        let order = self.orders[index].1;
        Some(if left <= right {
            order
        } else {
            order.reversed()
        })
    }

    fn new(id: MachineId, ranges: MachineValueRanges, mut orders: Vec<ParameterOrder>) -> Self {
        orders.sort_unstable_by_key(|(pair, _)| *pair);
        orders.dedup_by(|later, earlier| {
            if later.0 != earlier.0 {
                return false;
            }
            earlier.1 = earlier.1.intersect(later.1);
            true
        });
        MachineFacts {
            id,
            ranges,
            orders: std::sync::Arc::from(orders),
        }
    }
}

/// A validated strict index bound. The accepted fact identity binds the
/// product and proof fingerprint as well as the machine, site and obligation.
/// The operands must still match after target lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SealedIndexOrder {
    pub machine: MachineId,
    pub operation: semantic_vocabulary::OperationId,
    pub obligation: semantic_vocabulary::ObligationId,
    pub accepted_fact: [u8; 32],
    pub index: ValueId,
    pub length: ValueId,
}

/// Immutable shared ranges and order facts. Site facts never seed entry.
// Soundness (invariant-window rule): only facts proved for immutable SSA
// `ValueId`s at their definition site (`requires` / `source_checked_requires`
// for entry parameters; `ensures` for scalar returns) live in `machines`.
// Mutable storage places, struct invariants, and branch-local facts are never
// stored here so ranges cannot leak across restoration windows or stores.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProvedValueRanges {
    machines: Arc<[MachineFacts]>, // Sorted by `MachineId` for binary search.
    index_orders: Arc<[SealedIndexOrder]>, // Sorted by `Ord` so per-machine slices partition cleanly.
    /// Opt-in additive native fact-transport side-table (`None` allocates 0 heap bytes).
    fact_transport: Option<Arc<crate::fact_transport::NativeFactTransportTable>>,
}

/// Unsorted facts for a contiguous group of machines. The caller owns scheduling.
pub struct MachineRangeChunk(Box<[MachineFacts]>);

impl ProvedValueRanges {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn from_entries(entries: Vec<(MachineId, MachineValueRanges)>) -> Self {
        Self::collect(entries.into_iter().map(|(id, mut ranges)| {
            if ranges.parameters.len() > 1 {
                ranges.parameters.sort_unstable_by_key(|(value, _)| *value);
            }
            MachineFacts {
                id,
                ranges,
                orders: Arc::default(),
            }
        }))
    }

    fn collect(machines: impl Iterator<Item = MachineFacts>) -> Self {
        let mut entries: Vec<_> = machines.filter(|facts| !facts.ranges.is_empty()).collect();
        entries.sort_unstable_by_key(|facts| facts.id);
        Self {
            machines: Arc::from(entries),
            ..Self::default()
        }
    }

    pub fn from_machines<'a>(machines: impl IntoIterator<Item = &'a TerminalMachine>) -> Self {
        Self::from_machine_chunks([Self::machine_chunk(machines)])
    }

    pub fn from_machine_chunks(chunks: impl IntoIterator<Item = MachineRangeChunk>) -> Self {
        Self::collect(chunks.into_iter().flat_map(|chunk| chunk.0))
    }

    pub fn machine_chunk<'a>(
        machines: impl IntoIterator<Item = &'a TerminalMachine>,
    ) -> MachineRangeChunk {
        MachineRangeChunk(
            machines
                .into_iter()
                .map(|machine| {
                    let mut orders = Vec::new();
                    let ranges = extract_machine_facts(machine, &mut orders);
                    MachineFacts::new(machine.id, ranges, orders)
                })
                .filter(|facts| !facts.ranges.is_empty())
                .collect(),
        )
    }

    fn facts(&self, id: MachineId) -> Option<&MachineFacts> {
        self.machines
            .binary_search_by_key(&id, |facts| facts.id)
            .ok()
            .map(|index| &self.machines[index])
    }

    pub fn machine(&self, id: MachineId) -> Option<&MachineValueRanges> {
        self.facts(id).map(|facts| &facts.ranges)
    }

    /// Only the exact SSA parameters in this machine's checked requirements
    /// participate. An ensures clause or a later read never supplies a pair.
    pub fn parameter_order(
        &self,
        id: MachineId,
        left: ValueId,
        right: ValueId,
    ) -> Option<ValueOrder> {
        self.facts(id)?.direct_order(left, right)
    }

    /// Infer a comparison through one shared immutable parameter. Keep
    /// parameter_order exact so transport audits can detect a missing row.
    pub fn comparison_order(
        &self,
        id: MachineId,
        left: ValueId,
        right: ValueId,
    ) -> Option<ValueOrder> {
        let facts = self.facts(id)?;
        if let Some(order) = facts.direct_order(left, right) {
            return Some(order);
        }
        // Bound work per query without building a transitive closure.
        if !(2..=16).contains(&facts.orders.len()) {
            return None;
        }
        facts.ranges.parameter(left)?;
        facts.ranges.parameter(right)?;
        let mut possible = ValueOrder::ANY;
        for &((first, second), order) in facts.orders.iter() {
            let (middle, before) = if first == left {
                (second, order)
            } else if second == left {
                (first, order.reversed())
            } else {
                continue;
            };
            let Some(after) = facts.direct_order(middle, right) else {
                continue;
            };
            facts.ranges.parameter(middle)?;
            possible = possible.intersect(before.followed_by(after));
        }
        (possible != ValueOrder::ANY).then_some(possible)
    }

    /// Replace any prior site facts with this admitted product's evidence.
    pub fn set_sealed_index_orders(&mut self, mut orders: Vec<SealedIndexOrder>) {
        orders.sort_unstable();
        self.index_orders = orders.into();
    }

    pub fn sealed_index_orders(&self, machine: MachineId) -> &[SealedIndexOrder] {
        let start = self
            .index_orders
            .partition_point(|order| order.machine < machine);
        let tail = &self.index_orders[start..];
        &tail[..tail.partition_point(|order| order.machine == machine)]
    }

    pub fn is_empty(&self) -> bool {
        self.machines.is_empty()
            && self.index_orders.is_empty()
            && !matches!(self.fact_transport.as_deref(), Some(table) if !table.is_empty())
    }

    pub fn fact_transport(&self) -> Option<&crate::fact_transport::NativeFactTransportTable> {
        self.fact_transport.as_deref()
    }

    pub fn set_fact_transport(
        &mut self,
        table: Option<Arc<crate::fact_transport::NativeFactTransportTable>>,
    ) {
        self.fact_transport = table;
    }

    pub fn with_fact_transport(
        mut self,
        table: Option<Arc<crate::fact_transport::NativeFactTransportTable>>,
    ) -> Self {
        self.fact_transport = table;
        self
    }

    pub fn entry_range_provenance(
        &self,
        machine: MachineId,
        value: ValueId,
    ) -> &[crate::fact_transport::EntryContractRangeProvenance] {
        self.fact_transport
            .as_deref()
            .map_or(&[], |table| table.entry_range_provenance(machine, value))
    }

    pub fn entry_order_provenance(
        &self,
        machine: MachineId,
        left: ValueId,
        right: ValueId,
    ) -> &[crate::fact_transport::EntryContractOrderProvenance] {
        self.fact_transport.as_deref().map_or(&[], |table| {
            table.entry_order_provenance(machine, left, right)
        })
    }

    pub fn sealed_site_facts(
        &self,
        machine: MachineId,
    ) -> &[crate::fact_transport::SealedSiteFact] {
        self.fact_transport
            .as_deref()
            .map_or(&[], |table| table.sealed_site_facts(machine))
    }

    pub fn carrier_origins(
        &self,
        machine: MachineId,
        carrier: crate::fact_transport::PhysicalCarrier,
    ) -> Option<crate::fact_transport::PhysicalCarrierOrigins<'_>> {
        self.fact_transport
            .as_deref()
            .and_then(|table| table.carrier_origins(machine, carrier))
    }

    pub fn boundary_ledgers(&self) -> &[semantic_vocabulary::fact_transport::FactBoundaryLedger] {
        self.fact_transport
            .as_deref()
            .map_or(&[], |table| table.boundary_ledgers())
    }

    pub fn verify_transport_integrity(
        &self,
    ) -> Result<(), crate::fact_transport::FactTransportIntegrityError> {
        if let Some(duplicate_machine_pair) = self
            .machines
            .windows(2)
            .find(|pair| pair[0].id == pair[1].id)
        {
            return Err(
                crate::fact_transport::FactTransportIntegrityError::DuplicateMachineFacts {
                    machine: duplicate_machine_pair[0].id,
                },
            );
        }
        for machine_facts in self.machines.iter() {
            if let Some(duplicate_parameter_pair) = machine_facts
                .ranges
                .parameters
                .windows(2)
                .find(|pair| pair[0].0 == pair[1].0)
            {
                return Err(
                    crate::fact_transport::FactTransportIntegrityError::DuplicateParameterRange {
                        machine: machine_facts.id,
                        value: duplicate_parameter_pair[0].0,
                    },
                );
            }
            for &(value, range) in &machine_facts.ranges.parameters {
                if range.min > range.max {
                    return Err(
                        crate::fact_transport::FactTransportIntegrityError::InvalidParameterRange {
                            machine: machine_facts.id,
                            value,
                            range,
                        },
                    );
                }
            }
            if let Some(return_range) = machine_facts.ranges.return_range
                && return_range.min > return_range.max
            {
                return Err(
                    crate::fact_transport::FactTransportIntegrityError::InvalidReturnRange {
                        machine: machine_facts.id,
                        range: return_range,
                    },
                );
            }
        }
        for order in self.index_orders.iter() {
            if order.accepted_fact == [0u8; 32] || order.index == order.length {
                return Err(
                    crate::fact_transport::FactTransportIntegrityError::InvalidSealedIndexOrder {
                        machine: order.machine,
                        operation: order.operation,
                        obligation: order.obligation,
                    },
                );
            }
        }
        if let Some(table) = self.fact_transport.as_deref() {
            table.verify_canonical_identities()?;
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn account_transport_boundary(
        &self,
        downstream: &Self,
        boundary: semantic_vocabulary::fact_transport::StageBoundary,
    ) -> semantic_vocabulary::fact_transport::FactBoundaryLedger {
        crate::fact_transport::account_proved_value_ranges_boundary(self, downstream, boundary)
    }

    pub fn verify_transport_boundary(
        &self,
        downstream: &Self,
        boundary: semantic_vocabulary::fact_transport::StageBoundary,
    ) -> Result<
        semantic_vocabulary::fact_transport::FactBoundaryAccountingReport,
        Vec<semantic_vocabulary::fact_transport::FactTransportValidationError>,
    > {
        crate::fact_transport::verify_proved_value_ranges_boundary(self, downstream, boundary)
    }

    pub(crate) fn machine_facts_iter(
        &self,
    ) -> impl Iterator<Item = (MachineId, &MachineValueRanges, &[ParameterOrder])> {
        self.machines
            .iter()
            .map(|facts| (facts.id, &facts.ranges, facts.orders.as_ref()))
    }

    pub(crate) fn all_sealed_index_orders(&self) -> &[SealedIndexOrder] {
        &self.index_orders
    }
}

fn extract_machine_facts(
    machine: &TerminalMachine,
    orders: &mut Vec<ParameterOrder>,
) -> MachineValueRanges {
    let parameters = if machine.parameters.is_empty() {
        Vec::new()
    } else {
        let mut param_bounds: Vec<(ValueId, Option<ValueRange>)> =
            Vec::with_capacity(machine.parameters.len());
        for parameter in &machine.parameters {
            if let Some(base) = ValueRange::from_scalar_type(parameter.scalar_type) {
                param_bounds.push((parameter.id, Some(base)));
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
                apply_proposition(prop, &mut param_bounds, orders);
            }
            param_bounds
                .into_iter()
                .filter_map(|(id, range)| range.map(|resolved_range| (id, resolved_range)))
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
                        apply_proposition(&clause.proposition, &mut ret_bounds, orders);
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
    if let Ok(bound_index) = bounds.binary_search_by_key(&id, |(entry_id, _)| *entry_id) {
        bounds[bound_index].1 = bounds[bound_index]
            .1
            .and_then(|current| current.intersect(bound));
    }
}

fn integer_value_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Signed(signed_value) => Some(signed_value),
        IntegerValue::Unsigned(unsigned_value) => i128::try_from(unsigned_value).ok(),
    }
}

fn math_literal_to_i128(literal: IntegerMathLiteral) -> Option<i128> {
    if literal.negative() {
        if literal.magnitude() == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else {
            i128::try_from(literal.magnitude())
                .ok()
                .map(|magnitude| -magnitude)
        }
    } else {
        i128::try_from(literal.magnitude()).ok()
    }
}

fn scalar_term_value(term: &ScalarTerm) -> Option<ValueId> {
    if let ScalarTerm::Value { id, .. } = term {
        Some(*id)
    } else if let ScalarTerm::IntegerWiden { operand, .. } = term {
        scalar_term_value(operand)
    } else {
        None
    }
}

fn scalar_term_const(term: &ScalarTerm) -> Option<i128> {
    if let ScalarTerm::Integer { value, .. } = term {
        integer_value_to_i128(*value)
    } else if let ScalarTerm::Boolean(boolean_value) = term {
        Some(i128::from(*boolean_value))
    } else if let ScalarTerm::IntegerWiden { operand, .. } = term {
        scalar_term_const(operand)
    } else {
        None
    }
}

fn math_term_value(term: &IntegerMathTerm) -> Option<ValueId> {
    match term {
        IntegerMathTerm::MathValue { value, .. } => Some(*value),
        IntegerMathTerm::Embed(inner) => scalar_term_value(inner),
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::Add(_, _)
        | IntegerMathTerm::Subtract(_, _)
        | IntegerMathTerm::Multiply(_, _)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(_, _)
        | IntegerMathTerm::Remainder(_, _) => None,
    }
}

fn math_term_const(term: &IntegerMathTerm) -> Option<i128> {
    match term {
        IntegerMathTerm::IntegerLiteral(lit) => math_literal_to_i128(*lit),
        IntegerMathTerm::Embed(inner) => scalar_term_const(inner),
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Add(_, _)
        | IntegerMathTerm::Subtract(_, _)
        | IntegerMathTerm::Multiply(_, _)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(_, _)
        | IntegerMathTerm::Remainder(_, _) => None,
    }
}

#[derive(Clone, Copy)]
enum Operand {
    Parameter(ValueId),
    Constant(i128),
}

impl Operand {
    fn scalar(term: &ScalarTerm) -> Option<Self> {
        scalar_term_value(term)
            .map(Self::Parameter)
            .or_else(|| scalar_term_const(term).map(Self::Constant))
    }

    fn math(term: &IntegerMathTerm) -> Option<Self> {
        math_term_value(term)
            .map(Self::Parameter)
            .or_else(|| math_term_const(term).map(Self::Constant))
    }
}

fn apply_comparison(
    left: Option<Operand>,
    right: Option<Operand>,
    order: ValueOrder,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<ParameterOrder>,
) {
    let (id, constant, order) = match (left, right) {
        (Some(Operand::Parameter(left)), Some(Operand::Parameter(right))) => {
            // Both subjects must be live runtime formals of this very contract.
            // Return-bound extraction has only the scalar result in its roster.
            if left != right
                && bounds.binary_search_by_key(&left, |(id, _)| *id).is_ok()
                && bounds.binary_search_by_key(&right, |(id, _)| *id).is_ok()
            {
                orders.push(order.ordered(left, right));
            }
            return;
        }
        (Some(Operand::Parameter(id)), Some(Operand::Constant(constant))) => (id, constant, order),
        (Some(Operand::Constant(constant)), Some(Operand::Parameter(id))) => {
            (id, constant, order.reversed())
        }
        _ => return,
    };
    let bound = if order == ValueOrder::LESS {
        constant
            .checked_sub(1)
            .and_then(|upper| ValueRange::new(i128::MIN, upper))
    } else if order == ValueOrder::LESS_OR_EQUAL {
        ValueRange::new(i128::MIN, constant)
    } else if order == ValueOrder::LESS.reversed() {
        constant
            .checked_add(1)
            .and_then(|lower| ValueRange::new(lower, i128::MAX))
    } else if order == ValueOrder::LESS_OR_EQUAL.reversed() {
        ValueRange::new(constant, i128::MAX)
    } else if order == ValueOrder::EQUAL {
        ValueRange::new(constant, constant)
    } else {
        None
    };
    if let Some(range) = bound {
        tighten(bounds, id, range);
    }
}

fn apply_bool_scalar_term(
    term: &ScalarTerm,
    expected: bool,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<ParameterOrder>,
) {
    // Other predicates cannot supply an integer ordering.
    let (left, right, order) = if let ScalarTerm::BooleanNot { operand } = term {
        return apply_bool_scalar_term(operand, !expected, bounds, orders);
    } else if let ScalarTerm::IntegerLessThan { left, right, .. } = term {
        (left, right, ValueOrder::LESS)
    } else if let ScalarTerm::IntegerLessOrEqual { left, right, .. } = term {
        (left, right, ValueOrder::LESS_OR_EQUAL)
    } else if let ScalarTerm::IntegerEqual { left, right, .. } = term {
        (left, right, ValueOrder::EQUAL)
    } else {
        return;
    };
    apply_comparison(
        Operand::scalar(left),
        Operand::scalar(right),
        if expected { order } else { order.negated() },
        bounds,
        orders,
    );
}

fn apply_proposition(
    prop: &Proposition,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<ParameterOrder>,
) {
    // Consume only unconditional conjunctions and direct comparisons.
    let (left, right, order) = match prop {
        Proposition::Conjunction(parts) => {
            for part in parts {
                apply_proposition(part, bounds, orders);
            }
            return;
        }
        Proposition::Equal(left, right) => {
            match (left, right) {
                (ScalarTerm::Boolean(expected), other) | (other, ScalarTerm::Boolean(expected)) => {
                    apply_bool_scalar_term(other, *expected, bounds, orders);
                }
                (
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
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
                    | ScalarTerm::IeeeFloatBits { .. },
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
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
                    | ScalarTerm::IeeeFloatBits { .. },
                ) => {}
            }
            (
                Operand::scalar(left),
                Operand::scalar(right),
                ValueOrder::EQUAL,
            )
        }
        Proposition::LessThan(left, right) => (
            Operand::scalar(left),
            Operand::scalar(right),
            ValueOrder::LESS,
        ),
        Proposition::LessOrEqual(left, right) => (
            Operand::scalar(left),
            Operand::scalar(right),
            ValueOrder::LESS_OR_EQUAL,
        ),
        Proposition::IntegerMathEqual(left, right) => {
            (Operand::math(left), Operand::math(right), ValueOrder::EQUAL)
        }
        Proposition::IntegerMathLessThan(left, right) => {
            (Operand::math(left), Operand::math(right), ValueOrder::LESS)
        }
        Proposition::IntegerMathLessOrEqual(left, right) => (
            Operand::math(left),
            Operand::math(right),
            ValueOrder::LESS_OR_EQUAL,
        ),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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
        | Proposition::ModelSpecificWritten { .. } => return,
    };
    apply_comparison(left, right, order, bounds, orders);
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
    fn masked_intervals_match_every_byte_and_mask() {
        let byte = ValueRange { min: 0, max: 255 };
        for min in 0..=byte.max {
            let mut seen = 0;
            for max in min..=byte.max {
                seen |= max;
                let input = ValueRange { min, max };
                for mask in 0..=byte.max {
                    let constant = ValueRange {
                        min: mask,
                        max: mask,
                    };
                    let zero = seen & mask == 0;
                    assert_eq!(input.masked_bits_are_zero(mask), zero);
                    assert_eq!(
                        input.masked_bits_are_zero(i128::from(!(mask as u64))),
                        seen & mask == seen
                    );
                    assert_eq!(input.bitwise_and(constant, byte).max == 0, zero);
                    assert_eq!(constant.bitwise_and(input, byte).max == 0, zero);
                }
            }
        }
    }

    #[test]
    fn masked_intervals_respect_boundaries_and_word_width() {
        let clear = |min, max, mask| ValueRange { min, max }.masked_bits_are_zero(mask);
        assert!(clear(512, 767, 256));
        assert!(!clear(512, 768, 256));
        // Both endpoints are clear, but 256 lies between them.
        assert!(!clear(0, 512, 256));
        assert!(clear(0, 511, 2560));
        assert!(!clear(0, 512, 2560));
        let top = 1i128 << 63;
        assert!(clear(0, top - 1, top));
        assert!(!clear(0, top, top));
        assert!(clear(0, u64::MAX as i128, 0));
        assert!(!clear(-1, 0, 1));
        assert!(!clear(1, 0, 0));
        assert!(!clear(0, top * 2, 1));
        assert!(!clear(0, 1, top * 2));
    }

    #[test]
    fn signed_constants_keep_their_sign_in_mask_bounds() {
        let carrier = ValueRange::from_scalar_type(ScalarType::Integer(i64_ty())).unwrap();
        for (value, mask, expected) in [(-2, 3, 2), (2, -3, 0), (2, 3, 2)] {
            let input = ValueRange::from_constant(IntegerValue::Signed(value)).unwrap();
            let operand = ValueRange::from_constant(IntegerValue::Signed(mask)).unwrap();
            assert_eq!(input.unsigned_bit_width(), (value >= 0).then_some(2));
            assert_eq!(operand.unsigned_bit_width(), (mask >= 0).then_some(2));
            let result = input.bitwise_and(operand, carrier);
            assert!(result.min <= expected && expected <= result.max);
        }
    }

    #[test]
    fn saturating_ranges_cover_all_four_bit_intervals() {
        for carrier in [
            ValueRange { min: -8, max: 7 },
            ValueRange { min: 0, max: 15 },
        ] {
            let intervals = || {
                (carrier.min..=carrier.max)
                    .flat_map(|min| (min..=carrier.max).map(move |max| ValueRange { min, max }))
            };
            for left in intervals() {
                for right in intervals() {
                    let product = left.saturating_mul(right, carrier);
                    let quotient = left.saturating_div(right, carrier);
                    let remainder = left.saturating_rem(right, carrier);
                    let crosses_zero = right.min <= 0 && right.max >= 0;
                    if crosses_zero {
                        assert_eq!(quotient, carrier);
                        assert_eq!(remainder, carrier);
                    }
                    let mut products = (carrier.max, carrier.min);
                    let mut quotients = (carrier.max, carrier.min);
                    for dividend in left.min..=left.max {
                        for divisor in right.min..=right.max {
                            let multiplied = (dividend * divisor).clamp(carrier.min, carrier.max);
                            products = (products.0.min(multiplied), products.1.max(multiplied));
                            if divisor != 0 {
                                let divided = (dividend / divisor).clamp(carrier.min, carrier.max);
                                quotients = (quotients.0.min(divided), quotients.1.max(divided));
                                assert!(
                                    (remainder.min..=remainder.max).contains(&(dividend % divisor))
                                );
                            }
                        }
                    }
                    assert_eq!((product.min, product.max), products);
                    if !crosses_zero {
                        assert_eq!((quotient.min, quotient.max), quotients);
                    }
                }
            }
        }
    }

    #[test]
    fn saturating_ranges_keep_word_overflow_at_the_correct_endpoint() {
        let unsigned = ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())).unwrap();
        let signed = ValueRange::from_scalar_type(ScalarType::Integer(i64_ty())).unwrap();
        let point = |value| ValueRange {
            min: value,
            max: value,
        };
        let maximum = point(unsigned.max);
        assert_eq!(maximum.saturating_mul(maximum, unsigned), maximum);
        let minimum = point(signed.min);
        assert_eq!(minimum.saturating_div(point(-1), signed), point(signed.max));
        assert_eq!(minimum.saturating_rem(point(-1), signed), point(0));
        assert_eq!(minimum.saturating_mul(point(2), signed), minimum);
    }

    #[test]
    fn value_range_bit_widths() {
        let value_range_0 = ValueRange::new(0, 0).unwrap();
        assert_eq!(value_range_0.unsigned_bit_width(), Some(0));
        assert_eq!(value_range_0.signed_bit_width(), Some(1));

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
        apply_proposition(&prop, &mut bounds, &mut Vec::new());

        assert_eq!(bounds[0].1, ValueRange::new(0, 15));
        assert_eq!(bounds[0].1.unwrap().unsigned_bit_width(), Some(4));
        assert_eq!(bounds[1].1, ValueRange::new(0, 255));
        assert_eq!(bounds[1].1.unwrap().unsigned_bit_width(), Some(8));
    }

    #[test]
    fn parameter_orders_use_checked_pairs_in_both_directions() {
        let machine = MachineId::new(1).unwrap();
        let index = ValueId::new(2).unwrap();
        let length = ValueId::new(1).unwrap();
        let other = ValueId::new(3).unwrap();
        let scalar_type = ScalarType::Integer(u64_ty());
        let term = |id| ScalarTerm::Value { id, scalar_type };
        let carrier = ValueRange::from_scalar_type(scalar_type).unwrap();
        let mut bounds = [(length, Some(carrier)), (index, Some(carrier))];
        let mut orders = Vec::new();
        // index <= length and !(length == index) yield a strict order.
        let requires = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(term(index), term(length)),
            Proposition::Equal(
                ScalarTerm::Boolean(false),
                ScalarTerm::IntegerEqual {
                    scalar_type: u64_ty(),
                    left: Box::new(term(length)),
                    right: Box::new(term(index)),
                },
            ),
            Proposition::LessThan(term(index), term(other)),
        ]);
        apply_proposition(&requires, &mut bounds, &mut orders);
        assert_eq!(orders.len(), 2);
        assert_eq!(bounds, [(length, Some(carrier)), (index, Some(carrier))]);
        let ranges = MachineValueRanges {
            parameters: vec![(length, carrier), (index, carrier)],
            return_range: None,
        };
        let facts =
            ProvedValueRanges::collect(std::iter::once(MachineFacts::new(machine, ranges, orders)));
        let forward = facts.parameter_order(machine, index, length).unwrap();
        let reverse = facts.parameter_order(machine, length, index).unwrap();
        assert_eq!(forward.decides(ValueOrder::LESS), Some(true));
        assert_eq!(forward.decides(ValueOrder::EQUAL), Some(false));
        assert_eq!(reverse.decides(ValueOrder::LESS_OR_EQUAL), Some(false));
        assert_eq!(facts.parameter_order(machine, index, other), None);
        assert_eq!(
            facts.parameter_order(MachineId::new(2).unwrap(), index, length),
            None
        );
    }

    #[test]
    fn composed_orders_cover_every_three_value_ordering() {
        let order = |left: i32, right: i32| match left.cmp(&right) {
            std::cmp::Ordering::Less => ValueOrder::LESS,
            std::cmp::Ordering::Equal => ValueOrder::EQUAL,
            std::cmp::Ordering::Greater => ValueOrder::LESS.reversed(),
        };
        for first in (0..=7).map(ValueOrder) {
            for second in (0..=7).map(ValueOrder) {
                let mut expected = ValueOrder(0);
                for low in 0..3 {
                    for middle in 0..3 {
                        for high in 0..3 {
                            if first.intersect(order(low, middle)).0 != 0
                                && second.intersect(order(middle, high)).0 != 0
                            {
                                expected = expected.union(order(low, high));
                            }
                        }
                    }
                }
                assert_eq!(first.followed_by(second), expected);
            }
        }
    }

    #[test]
    fn comparisons_use_one_checked_middle_parameter_only() {
        let machine = MachineId::new(1).unwrap();
        let id = |number| ValueId::new(number).unwrap();
        let (low, middle, high) = (id(2), id(1), id(3));
        let carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())).unwrap();
        let facts = |second: ValueOrder, count| {
            let mut orders = vec![
                ValueOrder::LESS_OR_EQUAL.ordered(low, middle),
                second.ordered(middle, high),
            ];
            orders.extend((4..=count).map(|number| ValueOrder::LESS.ordered(middle, id(number))));
            let ranges = MachineValueRanges {
                parameters: (1..=count).map(|number| (id(number), carrier)).collect(),
                return_range: None,
            };
            ProvedValueRanges::collect(std::iter::once(MachineFacts::new(machine, ranges, orders)))
        };
        let strict = facts(ValueOrder::LESS, 3);
        assert_eq!(strict.parameter_order(machine, low, high), None);
        assert_eq!(
            strict.comparison_order(machine, low, high),
            Some(ValueOrder::LESS)
        );
        assert_eq!(
            strict.comparison_order(machine, high, low),
            Some(ValueOrder::LESS.reversed())
        );
        assert_eq!(strict.comparison_order(machine, low, id(4)), None);
        assert_eq!(
            strict.comparison_order(MachineId::new(2).unwrap(), low, high),
            None
        );
        assert_eq!(
            facts(ValueOrder::LESS.reversed(), 3).comparison_order(machine, low, high),
            None
        );
        for order in [ValueOrder::LESS_OR_EQUAL, ValueOrder(0)] {
            assert_eq!(
                facts(order, 3)
                    .comparison_order(machine, low, high)
                    .unwrap()
                    .decides(ValueOrder::LESS),
                None
            );
        }
        let large = facts(ValueOrder::LESS, 18);
        assert_eq!(large.comparison_order(machine, low, high), None);
        assert_eq!(
            large.comparison_order(machine, middle, high),
            Some(ValueOrder::LESS)
        );
    }

    #[test]
    fn ambiguous_and_contradictory_orders_do_not_decide_equality() {
        let possible = ValueOrder::LESS.union(ValueOrder::EQUAL);
        let impossible = ValueOrder::LESS.intersect(ValueOrder::EQUAL);
        assert_eq!(possible.decides(ValueOrder::EQUAL), None);
        assert_eq!(impossible.decides(ValueOrder::EQUAL), None);
        assert_eq!(possible.decides(ValueOrder::LESS_OR_EQUAL), Some(true));
        assert_eq!(possible.negated(), ValueOrder::LESS.reversed());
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
        apply_proposition(&prop, &mut bounds, &mut Vec::new());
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

    #[test]
    fn value_range_transfer_functions_and_sound_joins() {
        let i64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(i64_ty())).unwrap();
        let u64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())).unwrap();

        // Sound convex-hull union at CFG join: [-5, 10] U [0, 20] = [-5, 20] (NEVER [0, 10]!).
        let neg_arm = ValueRange::new(-5, 10).unwrap();
        let pos_arm = ValueRange::new(0, 20).unwrap();
        let joined = neg_arm.union(pos_arm);
        assert_eq!(joined, ValueRange::new(-5, 20).unwrap());
        assert!(!joined.is_non_negative());

        // Widening preserves stable lower bound 0 while widening growing upper bound to carrier.max.
        let r0 = ValueRange::new(0, 0).unwrap();
        let r1 = ValueRange::new(0, 1).unwrap();
        let widened = ValueRange::widen(r0, r1, i64_carrier);
        assert_eq!(widened, ValueRange::new(0, i64::MAX as i128).unwrap());
        assert!(widened.is_non_negative());

        // Bitwise AND with non-negative mask produces non-negative [0, mask] even for signed inputs.
        let mask255 = ValueRange::new(255, 255).unwrap();
        let masked = i64_carrier.bitwise_and(mask255, i64_carrier);
        assert_eq!(masked, ValueRange::new(0, 255).unwrap());
        assert!(masked.is_non_negative());

        // Bitwise AND of two potentially negative intervals stays conservatively at carrier.
        let neg_other = ValueRange::new(-16, 15).unwrap();
        assert_eq!(neg_arm.bitwise_and(neg_other, i64_carrier), i64_carrier);

        // Shift right on [0, 255] >> 3 -> [0, 31], and negative arithmetic shift [-16, -8] >> [1, 2] -> [-8, -2].
        let shift3 = ValueRange::new(3, 3).unwrap();
        assert_eq!(masked.shift_right(shift3, 64, true), ValueRange::new(0, 31));
        let neg_range = ValueRange::new(-16, -8).unwrap();
        assert_eq!(
            neg_range.shift_right(ValueRange::new(1, 2).unwrap(), 64, true),
            ValueRange::new(-8, -2)
        );
        // Unsigned logical right shift must fail closed on negative intervals and invalid carrier widths.
        assert_eq!(
            neg_range.shift_right(ValueRange::new(1, 2).unwrap(), 64, false),
            None
        );
        assert_eq!(masked.shift_right(shift3, 0, false), None);
        assert_eq!(masked.shift_right(shift3, 65, false), None);

        // Wrapping add widens to carrier if wrap is possible, stays tight otherwise.
        let near_max = ValueRange::new(0, i64::MAX as i128).unwrap();
        let one = ValueRange::new(1, 1).unwrap();
        assert_eq!(near_max.add_wrapping(one, i64_carrier), i64_carrier);
        assert_eq!(
            ValueRange::new(0, 63)
                .unwrap()
                .add_wrapping(one, i64_carrier),
            ValueRange::new(1, 64).unwrap()
        );
        // Exact add intersects with carrier (Stage 03 proved no overflow).
        assert_eq!(
            near_max.add_exact(one, i64_carrier),
            ValueRange::new(1, i64::MAX as i128)
        );

        // Checked left shift widens when overflow is possible.
        assert_eq!(
            ValueRange::new(0, 255).unwrap().shift_left_checked(
                ValueRange::new(2, 2).unwrap(),
                u64_carrier,
                64
            ),
            ValueRange::new(0, 1020).unwrap()
        );
        assert_eq!(
            u64_carrier.shift_left_checked(one, u64_carrier, 64),
            u64_carrier
        );

        // Branch-guard refinements.
        let c0 = ValueRange::new(0, 0).unwrap();
        let value_range_255 = ValueRange::new(255, 255).unwrap();
        let (x_ge0, _) = i64_carrier.refine_less_than(c0, false);
        assert_eq!(x_ge0, ValueRange::new(0, i64::MAX as i128));
        let (x_le255, _) = x_ge0.unwrap().refine_less_or_equal(value_range_255, true);
        assert_eq!(x_le255, ValueRange::new(0, 255));
        let (x_gt255, _) = x_ge0.unwrap().refine_less_or_equal(value_range_255, false);
        assert_eq!(x_gt255, ValueRange::new(256, i64::MAX as i128));
    }

    #[test]
    fn bitwise_and_shift_transfers_reject_out_of_carrier_operands() {
        let i8_carrier = ValueRange::new(-128, 127).unwrap();
        let i64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(i64_ty())).unwrap();
        let u64_carrier = ValueRange::from_scalar_type(ScalarType::Integer(u64_ty())).unwrap();
        let high_u8 = ValueRange::new(128, 255).unwrap();
        let zero = ValueRange::new(0, 0).unwrap();
        let neg_one = ValueRange::new(-1, -1).unwrap();
        let shift1 = ValueRange::new(1, 1).unwrap();

        // Out-of-carrier positive operands carry a set sign bit in signed carriers:
        // bitwise AND/OR/XOR must widen to `carrier`, never clamp to `[0, carrier.max]`.
        assert_eq!(high_u8.bitwise_and(high_u8, i8_carrier), i8_carrier);
        assert_eq!(u64_carrier.bitwise_and(neg_one, i64_carrier), i64_carrier);
        assert_eq!(high_u8.bitwise_or(zero, i8_carrier), i8_carrier);
        assert_eq!(u64_carrier.bitwise_or(zero, i64_carrier), i64_carrier);
        assert_eq!(high_u8.bitwise_xor(zero, i8_carrier), i8_carrier);
        assert_eq!(u64_carrier.bitwise_xor(zero, i64_carrier), i64_carrier);
        // An in-carrier zero mask still produces exact `[0, 0]`.
        assert_eq!(high_u8.bitwise_and(zero, i8_carrier), zero);

        // Positive check: in-carrier non-negative operands still produce tight bounds.
        let small = ValueRange::new(4, 10).unwrap();
        let other = ValueRange::new(1, 5).unwrap();
        assert_eq!(
            small.bitwise_or(other, i8_carrier),
            ValueRange::new(4, 15).unwrap()
        );
        assert_eq!(
            small.bitwise_xor(other, i8_carrier),
            ValueRange::new(0, 15).unwrap()
        );

        // `shift_right` must fail closed when `self` lies outside the `carrier_bits` carrier.
        assert_eq!(high_u8.shift_right(shift1, 8, true), None);
        assert_eq!(u64_carrier.shift_right(shift1, 64, true), None);
        assert_eq!(
            ValueRange::new(256, 256)
                .unwrap()
                .shift_right(shift1, 8, false),
            None
        );
        // Valid in-carrier `i8` arithmetic right shift still succeeds.
        assert_eq!(
            ValueRange::new(-128, -2)
                .unwrap()
                .shift_right(shift1, 8, true),
            ValueRange::new(-64, -1)
        );

        // `shift_left_checked` must reject invalid `carrier_bits > 64` without panicking.
        assert_eq!(
            ValueRange::new(0, 1).unwrap().shift_left_checked(
                ValueRange::new(128, 128).unwrap(),
                u64_carrier,
                200,
            ),
            u64_carrier
        );

        // `widen` must preserve `min <= max` even when `previous` lies outside `carrier`.
        let widened = ValueRange::widen(
            ValueRange::new(300, 300).unwrap(),
            ValueRange::new(300, 301).unwrap(),
            ValueRange::new(0, 255).unwrap(),
        );
        assert!(widened.min <= widened.max);
        assert_eq!(widened, ValueRange::new(0, 255).unwrap());
    }
}
