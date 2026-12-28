//! Compact 1-byte packed IEEE-754 floating-point dataflow facts (`FloatFactFlags`)
//! with O(1) bit-level classification, lattice join/meet, branch refinement, and
//! sound arithmetic transfer functions.
// Support module for `numerics`: tracks per-value IEEE-754 classification bits
// across CFG joins and arithmetic/conversion transfers.

#![forbid(unsafe_code)]

/// Proven neither NaN nor ±Inf.
pub const FLT_KNOWN_FINITE: u8 = 1 << 0;
/// Proven neither `+0.0` nor `-0.0` (safe finite divisor when combined with `FLT_KNOWN_FINITE`).
pub const FLT_KNOWN_NONZERO: u8 = 1 << 1;
/// Proven NaN (quiet or signaling).
pub const FLT_KNOWN_NAN: u8 = 1 << 2;
/// Proven `+Inf` or `-Inf`.
pub const FLT_KNOWN_INF: u8 = 1 << 3;
/// Proven `+0.0` or `-0.0`.
pub const FLT_KNOWN_ZERO: u8 = 1 << 4;
/// Proven compile-time constant value.
pub const FLT_KNOWN_CONST: u8 = 1 << 5;

const ALL_KNOWN_MASK: u8 = FLT_KNOWN_FINITE
    | FLT_KNOWN_NONZERO
    | FLT_KNOWN_NAN
    | FLT_KNOWN_INF
    | FLT_KNOWN_ZERO
    | FLT_KNOWN_CONST;

/// 1-byte packed IEEE-754 float fact bitset for zero-overhead per-value
/// dataflow tracking (1 byte per value).
#[repr(transparent)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct FloatFactFlags(u8);

const _: () = assert!(std::mem::size_of::<FloatFactFlags>() == 1);

impl FloatFactFlags {
    pub const EMPTY: Self = Self(0);
    pub const FINITE: Self = Self(FLT_KNOWN_FINITE);
    pub const NONZERO: Self = Self(FLT_KNOWN_NONZERO);
    pub const NAN: Self = Self(FLT_KNOWN_NAN);
    pub const INF: Self = Self(FLT_KNOWN_INF);
    pub const ZERO: Self = Self(FLT_KNOWN_ZERO);
    pub const CONST: Self = Self(FLT_KNOWN_CONST);

    #[inline]
    pub const fn from_raw(bits: u8) -> Self {
        Self(bits & ALL_KNOWN_MASK)
    }

    #[inline]
    pub const fn raw(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, mask: u8) -> bool {
        (self.0 & mask) == mask
    }

    #[inline]
    pub const fn is_known_finite(self) -> bool {
        (self.0 & FLT_KNOWN_FINITE) != 0
    }

    #[inline]
    pub const fn is_known_nonzero(self) -> bool {
        (self.0 & FLT_KNOWN_NONZERO) != 0
    }

    #[inline]
    pub const fn is_known_nan(self) -> bool {
        (self.0 & FLT_KNOWN_NAN) != 0
    }

    #[inline]
    pub const fn is_known_inf(self) -> bool {
        (self.0 & FLT_KNOWN_INF) != 0
    }

    #[inline]
    pub const fn is_known_zero(self) -> bool {
        (self.0 & FLT_KNOWN_ZERO) != 0
    }

    #[inline]
    pub const fn is_known_const(self) -> bool {
        (self.0 & FLT_KNOWN_CONST) != 0
    }

    /// True when the value is proven both finite and nonzero, making division
    /// by this value provably free of `±0.0` division and NaN propagation.
    #[inline]
    pub const fn is_safe_finite_divisor(self) -> bool {
        self.contains(FLT_KNOWN_FINITE | FLT_KNOWN_NONZERO)
    }

    /// True when the bitset encodes mutually exclusive IEEE-754 classes
    /// (indicating unreachable control flow).
    #[inline]
    pub const fn is_contradictory(self) -> bool {
        let non_finite = (self.0 & (FLT_KNOWN_NAN | FLT_KNOWN_INF)) != 0;
        (self.is_known_finite() && non_finite)
            || (self.is_known_nan() && self.is_known_inf())
            || (self.is_known_zero() && self.is_known_nonzero())
            || (self.is_known_zero() && non_finite)
    }

    /// Pure bit-level IEEE-754 binary32 classification (host-independent).
    #[inline]
    pub const fn from_f32_bits(bits: u32) -> Self {
        let exp = (bits >> 23) & 0xFF;
        let frac = bits & 0x007F_FFFF;
        if exp == 0xFF {
            if frac != 0 {
                Self(FLT_KNOWN_NAN | FLT_KNOWN_CONST)
            } else {
                Self(FLT_KNOWN_INF | FLT_KNOWN_NONZERO | FLT_KNOWN_CONST)
            }
        } else if exp == 0 && frac == 0 {
            Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO | FLT_KNOWN_CONST)
        } else {
            Self(FLT_KNOWN_FINITE | FLT_KNOWN_NONZERO | FLT_KNOWN_CONST)
        }
    }

    /// Pure bit-level IEEE-754 binary64 classification (host-independent).
    #[inline]
    pub const fn from_f64_bits(bits: u64) -> Self {
        let exp = (bits >> 52) & 0x7FF;
        let frac = bits & 0x000F_FFFF_FFFF_FFFF;
        if exp == 0x7FF {
            if frac != 0 {
                Self(FLT_KNOWN_NAN | FLT_KNOWN_CONST)
            } else {
                Self(FLT_KNOWN_INF | FLT_KNOWN_NONZERO | FLT_KNOWN_CONST)
            }
        } else if exp == 0 && frac == 0 {
            Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO | FLT_KNOWN_CONST)
        } else {
            Self(FLT_KNOWN_FINITE | FLT_KNOWN_NONZERO | FLT_KNOWN_CONST)
        }
    }

    /// Sound CFG merge (join) of two paths: keeps only facts guaranteed on both
    /// paths and clears `FLT_KNOWN_CONST` since distinct constants may merge.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        Self((self.0 & other.0) & !FLT_KNOWN_CONST)
    }

    /// CFG join when the caller has already verified both paths carry the exact
    /// same constant bit pattern.
    #[inline]
    pub const fn join_same_const(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Path refinement (meet): combines facts proven along the same path.
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Refines facts on the true branch of `is_finite(x)`.
    #[inline]
    pub const fn refine_finite(self) -> Self {
        Self(self.0 | FLT_KNOWN_FINITE)
    }

    /// Refines facts on the true branch of `x != 0.0` (while preserving finiteness).
    #[inline]
    pub const fn refine_nonzero(self) -> Self {
        Self(self.0 | FLT_KNOWN_NONZERO)
    }

    /// Refines facts on the true branch of `is_nan(x)`.
    #[inline]
    pub const fn refine_nan(self) -> Self {
        Self(self.0 | FLT_KNOWN_NAN)
    }

    /// IEEE-754 sign-bit negation preserves every classification and constant flag.
    #[inline]
    pub const fn transfer_neg(self) -> Self {
        self
    }

    /// Sound transfer for quiet IEEE-754 `fadd` / `fsub`.
    ///
    /// Note: `finite + finite` can overflow to `±Inf` in quiet IEEE arithmetic,
    /// so finiteness is not preserved unconditionally without range bounds.
    #[inline]
    pub const fn transfer_add_sub(self, right_operand: Self) -> Self {
        if self.is_known_nan() || right_operand.is_known_nan() {
            return Self(FLT_KNOWN_NAN);
        }
        if self.is_known_zero() && right_operand.is_known_zero() {
            return Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO);
        }
        Self::EMPTY
    }

    /// Sound transfer for quiet IEEE-754 `fmul`.
    #[inline]
    pub const fn transfer_mul(self, right_operand: Self) -> Self {
        if self.is_known_nan() || right_operand.is_known_nan() {
            return Self(FLT_KNOWN_NAN);
        }
        if (self.is_known_zero() && right_operand.is_known_inf())
            || (self.is_known_inf() && right_operand.is_known_zero())
        {
            return Self(FLT_KNOWN_NAN);
        }
        if (self.is_known_zero() && right_operand.is_known_finite())
            || (right_operand.is_known_zero() && self.is_known_finite())
        {
            return Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO);
        }
        Self::EMPTY
    }

    /// Sound transfer for quiet IEEE-754 `fdiv`.
    #[inline]
    pub const fn transfer_div(self, right_operand: Self) -> Self {
        if self.is_known_nan() || right_operand.is_known_nan() {
            return Self(FLT_KNOWN_NAN);
        }
        if (self.is_known_zero() && right_operand.is_known_zero())
            || (self.is_known_inf() && right_operand.is_known_inf())
        {
            return Self(FLT_KNOWN_NAN);
        }
        if self.is_known_zero() && right_operand.is_safe_finite_divisor() {
            return Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO);
        }
        if self.is_known_finite() && right_operand.is_known_inf() {
            return Self(FLT_KNOWN_FINITE | FLT_KNOWN_ZERO);
        }
        Self::EMPTY
    }

    /// Sound transfer for lossless `f32 -> f64` widening conversion.
    #[inline]
    pub const fn transfer_f32_to_f64(self) -> Self {
        self
    }

    /// Sound transfer for narrowing `f64 -> f32` conversion (large finite values
    /// may overflow to `±Inf` and tiny nonzero values may underflow to `±0.0`).
    #[inline]
    pub const fn transfer_f64_to_f32(self) -> Self {
        // Mask out FINITE and NONZERO because narrowing can overflow large finites
        // to ±Inf or underflow tiny nonzeros to ±0.0; NaN, Inf, Zero, and Const survive.
        Self(self.0 & (FLT_KNOWN_NAN | FLT_KNOWN_INF | FLT_KNOWN_ZERO | FLT_KNOWN_CONST))
    }

    /// Sound transfer for `int -> float` when the integer type's full range is
    /// representable as finite in the target float format (e.g. `i64`/`u64 -> f64`).
    #[inline]
    pub const fn transfer_from_finite_int(
        known_zero: bool,
        known_nonzero: bool,
        known_const: bool,
    ) -> Self {
        let mut bits = FLT_KNOWN_FINITE;
        if known_zero {
            bits |= FLT_KNOWN_ZERO;
        }
        if known_nonzero {
            bits |= FLT_KNOWN_NONZERO;
        }
        if known_const {
            bits |= FLT_KNOWN_CONST;
        }
        Self(bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn size_and_bit_classification_match_ieee_754() {
        assert_eq!(std::mem::size_of::<FloatFactFlags>(), 1);

        let pos_zero_32 = FloatFactFlags::from_f32_bits(0x0000_0000);
        let neg_zero_32 = FloatFactFlags::from_f32_bits(0x8000_0000);
        assert!(
            pos_zero_32.is_known_finite()
                && pos_zero_32.is_known_zero()
                && pos_zero_32.is_known_const()
        );
        assert_eq!(pos_zero_32, neg_zero_32);
        assert!(!pos_zero_32.is_safe_finite_divisor());

        let one_32 = FloatFactFlags::from_f32_bits(1.0f32.to_bits());
        assert!(one_32.is_safe_finite_divisor());
        assert!(one_32.is_known_const());

        let subnormal_64 = FloatFactFlags::from_f64_bits(1u64);
        assert!(subnormal_64.is_safe_finite_divisor());

        let pos_inf_64 = FloatFactFlags::from_f64_bits(0x7FF0_0000_0000_0000);
        let neg_inf_64 = FloatFactFlags::from_f64_bits(0xFFF0_0000_0000_0000);
        assert!(
            pos_inf_64.is_known_inf()
                && pos_inf_64.is_known_nonzero()
                && !pos_inf_64.is_known_finite()
        );
        assert_eq!(pos_inf_64, neg_inf_64);

        let qnan_64 = FloatFactFlags::from_f64_bits(0x7FF8_0000_0000_0000);
        assert!(
            qnan_64.is_known_nan() && !qnan_64.is_known_finite() && !qnan_64.is_known_nonzero()
        );
    }

    #[test]
    fn lattice_join_meet_and_contradiction_rules_are_sound() {
        let a = FloatFactFlags::from_f64_bits(2.0f64.to_bits());
        let b = FloatFactFlags::from_f64_bits(3.0f64.to_bits());
        let joined = a.join(b);
        assert!(joined.is_safe_finite_divisor());
        assert!(!joined.is_known_const());

        let same_joined = a.join_same_const(a);
        assert!(same_joined.is_known_const());

        let refined = FloatFactFlags::EMPTY.refine_finite().refine_nonzero();
        assert!(refined.is_safe_finite_divisor());
        assert!(!refined.is_contradictory());

        assert!(
            FloatFactFlags::FINITE
                .meet(FloatFactFlags::NAN)
                .is_contradictory()
        );
        assert!(
            FloatFactFlags::FINITE
                .meet(FloatFactFlags::INF)
                .is_contradictory()
        );
        assert!(
            FloatFactFlags::ZERO
                .meet(FloatFactFlags::NONZERO)
                .is_contradictory()
        );
    }

    #[test]
    fn arithmetic_and_conversion_transfers_are_sound() {
        let zero = FloatFactFlags::from_f64_bits(0.0f64.to_bits());
        let two = FloatFactFlags::from_f64_bits(2.0f64.to_bits());
        let inf = FloatFactFlags::from_f64_bits(f64::INFINITY.to_bits());
        let nan = FloatFactFlags::from_f64_bits(f64::NAN.to_bits());

        assert_eq!(two.transfer_neg(), two);
        assert!(two.transfer_add_sub(two).is_empty());
        assert!(zero.transfer_add_sub(zero).is_known_zero());
        assert!(two.transfer_add_sub(nan).is_known_nan());

        assert!(zero.transfer_mul(two).is_known_zero());
        assert!(zero.transfer_mul(inf).is_known_nan());
        assert!(two.transfer_mul(two).is_empty());

        assert!(zero.transfer_div(zero).is_known_nan());
        assert!(inf.transfer_div(inf).is_known_nan());
        assert!(zero.transfer_div(two).is_known_zero());
        assert!(two.transfer_div(inf).is_known_zero());

        assert_eq!(two.transfer_f32_to_f64(), two);
        let narrowed = two.transfer_f64_to_f32();
        assert!(!narrowed.is_known_finite());
        assert!(!narrowed.is_known_nonzero());
        assert!(narrowed.is_known_const());

        let from_int = FloatFactFlags::transfer_from_finite_int(false, true, true);
        assert!(from_int.is_safe_finite_divisor());
        assert!(from_int.is_known_const());
    }
}
