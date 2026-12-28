#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We implement exact unbounded signed integers (`BigInt`), gcd-reduced rationals
// (`BigRational`), and format-independent exact floats (`ExactFloat`) over
// little-endian `u64` limbs. Proof engines and constant evaluation share this
// substrate so neither integer bounds nor decimal constants lose precision before
// landing in a concrete carrier format.
//
// `BigInt` stores a sign flag (`negative`, always `false` for zero) and a canonical
// little-endian `Magnitude` with no trailing zero limbs. Up to 16 limbs (1024 bits)
// stay inline on the stack; wider values spill transparently to a heap `Vec<u64>`
// and demote back to inline when normalization shrinks them.
//
// `BigRational` stores a coprime `(numerator, denominator)` pair with a strictly
// positive denominator, plus a `negative_zero` bit so IEEE `-0.0` survives exact
// arithmetic even though `BigInt` zero is signless. Addition and subtraction factor
// `g = gcd(d1, d2)` before cross-multiplying (Knuth TAOCP Vol. 2 §4.5.1), and
// multiplication/division cross-cancel before multiplying so intermediate products
// stay smaller than `d1 * d2`.
//
// `ExactFloat` wraps `Finite(BigRational)`, `Infinity`, and `NaN`, keeping decimal
// and IEEE binary32/binary64 inputs exact until `to_f32_with_rounding` or
// `to_f64_with_rounding` performs a single exact rounding step via
// `rounded_scaled_quotient` (avoiding double rounding).

// Scope boundary: this crate is an exact arithmetic substrate for compiler proofs,
// constant evaluation, and literal landing. It intentionally does not provide
// constant-time cryptographic arithmetic, sub-quadratic (Karatsuba/FFT)
// multiplication, or transcendental functions. Fixed-width wrapping, saturating,
// and shift-count checks belong to the calling carrier layer.

// Unsigned limb storage and multi-limb kernels (including Knuth Algorithm D) live
// in `magnitudes.rs`; IEEE binary32-in-binary64 NaN payload transport lives in
// `float_bits.rs`. Unit tests live in `tests.rs`, and the zero-allocation inline
// fast-path test plus ignored throughput harness live in `tests/inline_fast_path.rs`.

pub mod float_bits;
mod magnitudes;
#[cfg(test)]
mod tests;

use magnitudes::{
    INLINE_LIMBS, Magnitude, ScratchLimbs, add_magnitudes, cmp_magnitudes, cmp_shifted_magnitudes,
    div_rem_magnitudes, divide_by_limb_in_place, mul_add_u64_in_place, mul_magnitudes,
    rem_magnitudes, sub_magnitudes,
};
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::cmp::Ordering;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IeeeRounding {
    NearestTiesToEven,
    TowardZero,
    TowardPositive,
    TowardNegative,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct BigInt {
    negative: bool,       // Always false when magnitude is empty (zero is signless).
    magnitude: Magnitude, // Little-endian u64 limbs, no trailing zeros; empty is zero.
}

impl Record for BigInt {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            self.negative.write(output)?;
            output.record(|output| {
                let words = self.magnitude.as_slice();
                output.sequence(words.len())?;
                u64::write_slice(words, output)
            })
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let negative = bool::read(input)?;
            let magnitude = input.record(|input| {
                let length = input.sequence::<u64>()?;
                if length <= INLINE_LIMBS {
                    let mut magnitude = Magnitude::ZERO;
                    for _ in 0..length {
                        magnitude.push(u64::read(input)?);
                    }
                    if magnitude.as_slice().last() == Some(&0) {
                        return Err(input.error("integer magnitude is not canonical"));
                    }
                    Ok(magnitude)
                } else {
                    let words = u64::read_vec(length, input)?;
                    if words.last() == Some(&0) {
                        return Err(input.error("integer magnitude is not canonical"));
                    }
                    Ok(Magnitude::from_canonical_vec(words))
                }
            })?;
            if negative && magnitude.is_empty() {
                return Err(input.error("integer magnitude is not canonical"));
            }
            Ok(Self {
                negative,
                magnitude,
            })
        })
    }
}

impl BigInt {
    #[inline]
    pub fn zero() -> Self {
        Self::default()
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.magnitude.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        !self.negative && self.magnitude.as_slice() == [1]
    }

    #[inline]
    pub fn is_negative(&self) -> bool {
        self.negative
    }

    #[inline]
    pub fn magnitude_words(&self) -> &[u64] {
        self.magnitude.as_slice()
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn is_inline(&self) -> bool {
        self.magnitude.is_inline()
    }

    pub fn from_canonical_words(negative: bool, magnitude: Vec<u64>) -> Result<Self, &'static str> {
        if magnitude.last() == Some(&0) || (negative && magnitude.is_empty()) {
            return Err("integer magnitude is not canonical");
        }
        Ok(Self {
            negative,
            magnitude: Magnitude::from_canonical_vec(magnitude),
        })
    }

    pub fn bit_length(&self) -> usize {
        self.magnitude
            .last()
            .map(|limb| (self.magnitude.len() - 1) * 64 + (64 - limb.leading_zeros() as usize))
            .unwrap_or(0)
    }

    pub fn shl_bits(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        Self {
            negative: self.negative,
            magnitude: shl_magnitude(&self.magnitude, bits),
        }
        .normalized()
    }

    #[inline]
    pub fn from_u64(value: u64) -> Self {
        Self {
            negative: false,
            magnitude: Magnitude::from_u64(value),
        }
    }

    #[inline]
    pub fn from_i64(value: i64) -> Self {
        let negative = value < 0;
        let magnitude = value.unsigned_abs();
        Self {
            negative: negative && magnitude != 0,
            magnitude: Magnitude::from_u64(magnitude),
        }
    }

    #[inline]
    pub fn from_u128(value: u128) -> Self {
        Self {
            negative: false,
            magnitude: Magnitude::from_u128(value),
        }
    }

    #[inline]
    pub fn from_i128(value: i128) -> Self {
        let mut result = Self::from_u128(value.unsigned_abs());
        result.negative = value < 0 && !result.is_zero();
        result
    }

    pub fn to_i64(&self) -> Option<i64> {
        match self.magnitude.len() {
            0 => Some(0),
            1 => {
                let limb = self.magnitude[0];
                if self.negative {
                    (limb <= 1 << 63).then(|| (limb as i64).wrapping_neg())
                } else {
                    i64::try_from(limb).ok()
                }
            }
            _ => None,
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        match (self.negative, self.magnitude.len()) {
            (false, 0) => Some(0),
            (false, 1) => Some(self.magnitude[0]),
            _ => None,
        }
    }

    /// Converts without narrowing; callers use this only at host-sized boundaries.
    pub fn to_u128(&self) -> Option<u128> {
        if self.negative {
            return None;
        }
        self.magnitude_u128()
    }

    fn magnitude_u128(&self) -> Option<u128> {
        if self.magnitude.len() > 2 {
            return None;
        }
        Some(
            u128::from(self.magnitude.first().copied().unwrap_or(0))
                | (u128::from(self.magnitude.get(1).copied().unwrap_or(0)) << 64),
        )
    }

    pub fn to_i128(&self) -> Option<i128> {
        let magnitude = self.magnitude_u128()?;
        if self.negative && magnitude == 1u128 << 127 {
            Some(i128::MIN)
        } else {
            i128::try_from(magnitude)
                .ok()
                .map(|value| if self.negative { -value } else { value })
        }
    }

    /// Arithmetic right shift of the exact signed value, without constructing a
    /// power-of-two divisor. A fixed carrier separately validates the count.
    pub fn shr_bits(&self, bits: usize) -> Self {
        if bits == 0 {
            return self.clone();
        }
        let word_shift = bits / 64;
        let bit_shift = bits % 64;
        if word_shift >= self.magnitude.len() {
            return Self::from_i64(if self.negative { -1 } else { 0 });
        }
        let discarded = self.negative
            && (self.magnitude[..word_shift].iter().any(|word| *word != 0)
                || (bit_shift != 0 && self.magnitude[word_shift] & ((1u64 << bit_shift) - 1) != 0));
        let magnitude = if bit_shift == 0 {
            Magnitude::from_slice(&self.magnitude[word_shift..])
        } else {
            let mut magnitude = Magnitude::with_capacity(self.magnitude.len() - word_shift);
            for position in word_shift..self.magnitude.len() {
                let low = self.magnitude[position] >> bit_shift;
                let high =
                    self.magnitude.get(position + 1).copied().unwrap_or(0) << (64 - bit_shift);
                magnitude.push(low | high);
            }
            magnitude
        };
        let value = Self {
            negative: self.negative,
            magnitude,
        }
        .normalized();
        // Sign-magnitude right shift truncates toward zero, whereas arithmetic two's-complement
        // right shift floors toward -infinity, so negative values with any discarded 1-bit decrement.
        if self.negative && discarded {
            value.sub(&Self::from_u64(1))
        } else {
            value
        }
    }

    /// Computes two's-complement word logic on exact integers. For operands in
    /// one fixed carrier, the result equals that carrier's semantic-bit result;
    /// no endpoint or padding-width allocation is required.
    pub fn bitwise(&self, other: &Self, operation: IntegerBitwiseOperation) -> Self {
        if !self.negative
            && !other.negative
            && self.magnitude.len() <= 1
            && other.magnitude.len() <= 1
        {
            let left_word = self.magnitude.first().copied().unwrap_or(0);
            let right_word = other.magnitude.first().copied().unwrap_or(0);
            return Self::from_u64(match operation {
                IntegerBitwiseOperation::And => left_word & right_word,
                IntegerBitwiseOperation::Or => left_word | right_word,
                IntegerBitwiseOperation::Xor => left_word ^ right_word,
            });
        }
        // One extra top word guarantees an unambiguous sign-extension bit (bit 63) after
        // two's-complement word logic so negative results are detected directly.
        let word_count = self.magnitude.len().max(other.magnitude.len()) + 1;
        let mut left_carry = self.negative;
        let mut right_carry = other.negative;
        let mut magnitude = ScratchLimbs::with_capacity(word_count);
        for word_index in 0..word_count {
            let twos_complement_word = |value: &Self, carry: &mut bool| {
                let magnitude_word = value.magnitude.get(word_index).copied().unwrap_or(0);
                if value.negative {
                    let (complemented_word, overflow) =
                        (!magnitude_word).overflowing_add(u64::from(*carry));
                    *carry = overflow;
                    complemented_word
                } else {
                    magnitude_word
                }
            };
            let left_word = twos_complement_word(self, &mut left_carry);
            let right_word = twos_complement_word(other, &mut right_carry);
            magnitude.push(match operation {
                IntegerBitwiseOperation::And => left_word & right_word,
                IntegerBitwiseOperation::Or => left_word | right_word,
                IntegerBitwiseOperation::Xor => left_word ^ right_word,
            });
        }
        let negative = magnitude.last().is_some_and(|word| word >> 63 != 0);
        if negative {
            let mut carry = true;
            for word in magnitude.iter_mut() {
                let (value, overflow) = (!*word).overflowing_add(u64::from(carry));
                *word = value;
                carry = overflow;
            }
        }
        Self {
            negative,
            magnitude: magnitude.into_magnitude(),
        }
        .normalized()
    }

    pub fn negate(&self) -> Self {
        Self {
            negative: !self.negative && !self.is_zero(),
            magnitude: self.magnitude.clone(),
        }
    }

    pub fn abs(&self) -> Self {
        Self {
            negative: false,
            magnitude: self.magnitude.clone(),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self::add_signed(
            self.negative,
            &self.magnitude,
            other.negative,
            &other.magnitude,
        )
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self::add_signed(
            self.negative,
            &self.magnitude,
            !other.negative && !other.is_zero(),
            &other.magnitude,
        )
    }

    fn add_signed(
        left_negative: bool,
        left_magnitude: &[u64],
        right_negative: bool,
        right_magnitude: &[u64],
    ) -> Self {
        if left_negative == right_negative {
            return Self {
                negative: left_negative,
                magnitude: add_magnitudes(left_magnitude, right_magnitude),
            }
            .normalized();
        }
        match cmp_magnitudes(left_magnitude, right_magnitude) {
            Ordering::Equal => Self::zero(),
            Ordering::Greater => Self {
                negative: left_negative,
                magnitude: sub_magnitudes(left_magnitude, right_magnitude),
            }
            .normalized(),
            Ordering::Less => Self {
                negative: right_negative,
                magnitude: sub_magnitudes(right_magnitude, left_magnitude),
            }
            .normalized(),
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        Self {
            negative: self.negative != other.negative,
            magnitude: mul_magnitudes(&self.magnitude, &other.magnitude),
        }
        .normalized()
    }

    pub fn div_rem(&self, other: &Self) -> Option<(Self, Self)> {
        if other.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some((Self::zero(), Self::zero()));
        }
        if other.magnitude.as_slice() == [1] {
            let quotient = if other.negative {
                self.negate()
            } else {
                self.clone()
            };
            return Some((quotient, Self::zero()));
        }
        if let Some(bits) = other.power_of_two_exponent() {
            return Some(self.div_rem_power_of_two(other, bits));
        }
        let (quotient_magnitude, remainder_magnitude) =
            div_rem_magnitudes(&self.magnitude, &other.magnitude);
        let quotient = Self {
            negative: self.negative != other.negative,
            magnitude: quotient_magnitude,
        }
        .normalized();
        let remainder = Self {
            negative: self.negative,
            magnitude: remainder_magnitude,
        }
        .normalized();
        Some((quotient, remainder))
    }

    fn power_of_two_exponent(&self) -> Option<usize> {
        power_of_two_exponent_limbs(&self.magnitude)
    }

    fn trailing_zero_bits(&self) -> usize {
        self.magnitude
            .iter()
            .enumerate()
            .find_map(|(index, limb)| {
                (*limb != 0).then(|| index * 64 + limb.trailing_zeros() as usize)
            })
            .unwrap_or(0)
    }

    fn div_rem_power_of_two(&self, other: &Self, divisor_exponent: usize) -> (Self, Self) {
        let (quotient, remainder) = div_rem_power_of_two_limbs(&self.magnitude, divisor_exponent);
        (
            Self {
                negative: self.negative != other.negative,
                magnitude: quotient,
            }
            .normalized(),
            Self {
                negative: self.negative,
                magnitude: remainder,
            }
            .normalized(),
        )
    }

    pub fn gcd(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.abs();
        }
        if other.is_zero() {
            return self.abs();
        }
        if self.magnitude.len() == 1 && other.magnitude.len() == 1 {
            return Self::from_u64(gcd_u64(self.magnitude[0], other.magnitude[0]));
        }
        if let (Some(left), Some(right)) = (self.magnitude_u128(), other.magnitude_u128()) {
            return Self::from_u128(gcd_u128(left, right));
        }
        if let Some(bits) = other.power_of_two_exponent() {
            return Self::from_u64(1).shl_bits(bits.min(self.trailing_zero_bits()));
        }
        if let Some(bits) = self.power_of_two_exponent() {
            return Self::from_u64(1).shl_bits(bits.min(other.trailing_zero_bits()));
        }
        // Factor out any shared power-of-two factor before running multi-limb
        // Euclid so dyadic/shifted values collapse quickly to u64/u128 GCD.
        let common_shift = self.trailing_zero_bits().min(other.trailing_zero_bits());
        let (mut dividend, mut divisor) = if common_shift > 0 {
            (
                self.abs().shr_bits(common_shift).magnitude,
                other.abs().shr_bits(common_shift).magnitude,
            )
        } else {
            (self.magnitude.clone(), other.magnitude.clone())
        };
        let finish = |divisor: Self| {
            if common_shift > 0 {
                divisor.shl_bits(common_shift)
            } else {
                divisor
            }
        };
        while !divisor.is_empty() {
            if dividend.len() == 1 && divisor.len() == 1 {
                return finish(Self::from_u64(gcd_u64(dividend[0], divisor[0])));
            }
            if dividend.len() <= 2 && divisor.len() <= 2 {
                let left = u128::from(dividend.first().copied().unwrap_or(0))
                    | (u128::from(dividend.get(1).copied().unwrap_or(0)) << 64);
                let right = u128::from(divisor.first().copied().unwrap_or(0))
                    | (u128::from(divisor.get(1).copied().unwrap_or(0)) << 64);
                return finish(Self::from_u128(gcd_u128(left, right)));
            }
            let remainder = rem_magnitudes(&dividend, &divisor);
            dividend = divisor;
            divisor = remainder;
        }
        finish(Self {
            negative: false,
            magnitude: dividend,
        })
    }

    pub fn from_str_radix(text: &str, base: u32) -> Option<Self> {
        if !(2..=36).contains(&base) {
            return None;
        }
        if base == 10 {
            return Self::from_decimal_str(text);
        }
        let (negative, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        if digits.is_empty() {
            return None;
        }
        if base == 16 {
            return Self::from_power_of_two_radix(negative, digits, 16, 4);
        }
        if base == 2 {
            return Self::from_power_of_two_radix(negative, digits, 2, 1);
        }
        let base_u64 = u64::from(base);
        let maximum_scale = u64::MAX / base_u64;
        let mut magnitude = Magnitude::ZERO;
        let mut chunk_value = 0u64;
        let mut chunk_scale = 1u64;
        for &byte in digits.as_bytes() {
            let digit = ascii_digit_in_radix(byte, base)?;
            if chunk_scale > maximum_scale {
                mul_add_u64_in_place(&mut magnitude, chunk_scale, chunk_value);
                chunk_value = digit;
                chunk_scale = base_u64;
            } else {
                chunk_value = chunk_value * base_u64 + digit;
                chunk_scale *= base_u64;
            }
        }
        if magnitude.is_empty() {
            return Some(if chunk_value == 0 {
                Self::zero()
            } else {
                Self {
                    negative,
                    magnitude: Magnitude::from_u64(chunk_value),
                }
            });
        }
        if chunk_scale != 1 {
            mul_add_u64_in_place(&mut magnitude, chunk_scale, chunk_value);
        }
        Some(
            Self {
                negative,
                magnitude,
            }
            .normalized(),
        )
    }

    fn from_power_of_two_radix(
        negative: bool,
        digits: &str,
        base: u32,
        bits_per_digit: u32,
    ) -> Option<Self> {
        let trimmed = digits.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(Self::zero());
        }
        let digits_per_limb = (64 / bits_per_digit) as usize;
        let trimmed_bytes = trimmed.as_bytes();
        let mut magnitude = Magnitude::with_capacity(trimmed_bytes.len().div_ceil(digits_per_limb));
        for chunk in trimmed_bytes.rchunks(digits_per_limb) {
            let mut limb = 0u64;
            for &byte in chunk {
                let digit = ascii_digit_in_radix(byte, base)?;
                limb = (limb << bits_per_digit) | digit;
            }
            magnitude.push(limb);
        }
        Some(
            Self {
                negative,
                magnitude,
            }
            .normalized(),
        )
    }

    pub fn from_decimal_str(text: &str) -> Option<Self> {
        let (negative, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        if digits.is_empty() {
            return None;
        }
        Self::from_decimal_parts(negative, digits, "")
    }

    fn from_decimal_parts(negative: bool, whole: &str, fraction: &str) -> Option<Self> {
        // Size the numerator by its significant digits. The caller retains
        // the original fractional scale, including any leading zeros.
        let whole = whole.trim_start_matches('0');
        let fraction = if whole.is_empty() {
            fraction.trim_start_matches('0')
        } else {
            fraction
        };
        let total_digits = whole.len() + fraction.len();
        if total_digits <= 19 {
            let mut value = 0u64;
            for &byte in whole.as_bytes().iter().chain(fraction.as_bytes()) {
                if !byte.is_ascii_digit() {
                    return None;
                }
                value = value * 10 + u64::from(byte - b'0');
            }
            return Some(if value == 0 {
                Self::zero()
            } else {
                Self {
                    negative,
                    magnitude: Magnitude::from_u64(value),
                }
            });
        }
        // Up to 309 decimal digits can fit in 1024 bits (16 limbs); keep inline
        // and let `mul_add_u64_in_place` spill to heap only if limb 17 is needed.
        let mut magnitude = if total_digits <= 309 {
            Magnitude::ZERO
        } else {
            Magnitude::with_capacity((total_digits / 19) + 1)
        };
        for digits in [whole, fraction] {
            for chunk in DecimalChunks::new(digits) {
                let (chunk_value, chunk_scale) = chunk?;
                mul_add_u64_in_place(&mut magnitude, chunk_scale, chunk_value);
            }
        }
        Some(
            Self {
                negative,
                magnitude,
            }
            .normalized(),
        )
    }

    fn normalized(mut self) -> Self {
        self.magnitude.normalize();
        if self.magnitude.is_empty() {
            self.negative = false;
        }
        self
    }
}

#[inline]
fn ascii_digit_in_radix(byte: u8, base: u32) -> Option<u64> {
    let digit = match byte {
        b'0'..=b'9' => u32::from(byte - b'0'),
        b'a'..=b'z' => u32::from(byte - b'a') + 10,
        b'A'..=b'Z' => u32::from(byte - b'A') + 10,
        _ => return None,
    };
    (digit < base).then_some(u64::from(digit))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerBitwiseOperation {
    And,
    Or,
    Xor,
}

macro_rules! integer_conversions {
    ($($signed:ty),*; $($unsigned:ty),*) => {
        $(impl From<$signed> for BigInt {
            fn from(value: $signed) -> Self { Self::from_i128(value as i128) }
        })*
        $(impl From<$unsigned> for BigInt {
            fn from(value: $unsigned) -> Self { Self::from_u128(value as u128) }
        })*
    };
}
integer_conversions!(i8, i16, i32, i64, i128, isize; u8, u16, u32, u64, u128, usize);

impl std::str::FromStr for BigInt {
    type Err = &'static str;
    fn from_str(value: &str) -> Result<Self, Self::Err> {
        Self::from_decimal_str(value).ok_or("invalid decimal integer")
    }
}

macro_rules! exact_host_conversion {
    ($host:ty, $conversion:ident) => {
        impl TryFrom<&BigInt> for $host {
            type Error = &'static str;
            fn try_from(value: &BigInt) -> Result<Self, Self::Error> {
                value
                    .$conversion()
                    .and_then(|value| <$host>::try_from(value).ok())
                    .ok_or("integer does not fit the requested host representation")
            }
        }
        impl TryFrom<BigInt> for $host {
            type Error = &'static str;
            fn try_from(value: BigInt) -> Result<Self, Self::Error> {
                Self::try_from(&value)
            }
        }
    };
}
exact_host_conversion!(i128, to_i128);
exact_host_conversion!(u128, to_u128);
exact_host_conversion!(u64, to_u64);
exact_host_conversion!(u32, to_u64);
exact_host_conversion!(usize, to_u64);

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.negative, other.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_magnitudes(&self.magnitude, &other.magnitude),
            (true, true) => cmp_magnitudes(&other.magnitude, &self.magnitude),
        }
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return formatter.write_str("0");
        }
        if self.negative {
            formatter.write_str("-")?;
        }
        if let [limb] = self.magnitude.as_slice() {
            return write!(formatter, "{limb}");
        }
        const DECIMAL_CHUNK_BASE: u64 = 10_000_000_000_000_000_000;
        let mut remaining_magnitude = self.magnitude.clone();
        if self.magnitude.len() <= INLINE_LIMBS {
            // 1024 bits <= 309 decimal digits <= 17 base-10^19 chunks.
            let mut inline_chunks = [0u64; 18];
            let mut chunk_count = 0usize;
            while !remaining_magnitude.is_empty() {
                inline_chunks[chunk_count] =
                    divide_by_limb_in_place(&mut remaining_magnitude, DECIMAL_CHUNK_BASE);
                chunk_count += 1;
            }
            if chunk_count > 0 {
                write!(formatter, "{}", inline_chunks[chunk_count - 1])?;
                for chunk_index in (0..chunk_count - 1).rev() {
                    write!(formatter, "{:019}", inline_chunks[chunk_index])?;
                }
            }
            return Ok(());
        }
        let mut decimal_chunks: Vec<u64> = Vec::with_capacity(self.magnitude.len() + 1);
        while !remaining_magnitude.is_empty() {
            let decimal_chunk =
                divide_by_limb_in_place(&mut remaining_magnitude, DECIMAL_CHUNK_BASE);
            decimal_chunks.push(decimal_chunk);
        }
        let mut decimal_chunks = decimal_chunks.into_iter().rev();
        if let Some(leading_chunk) = decimal_chunks.next() {
            write!(formatter, "{leading_chunk}")?;
        }
        for decimal_chunk in decimal_chunks {
            write!(formatter, "{decimal_chunk:019}")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BigRational {
    numerator: BigInt,   // Always coprime with denominator; zero has denominator == 1.
    denominator: BigInt, // Strictly positive; always 1 when numerator is zero.
    negative_zero: bool, // Only true when numerator is zero; preserves IEEE -0.0 across exact ops.
}

// Parsing a retained spelling must not construct a power of ten just to validate its syntax.
struct DecimalParts<'a> {
    negative: bool,
    whole: &'a str,
    fraction: &'a str,
    fractional_scale: bool, // True when net exponent - fraction.len() is negative (divide by 10^places).
    places: usize,          // Absolute value of the net base-10 scale shift.
}

impl<'a> DecimalParts<'a> {
    fn parse(text: &'a str) -> Option<Self> {
        let (negative, unsigned) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text.strip_prefix('+').unwrap_or(text)),
        };
        let (mantissa, exponent) = match unsigned.split_once(['e', 'E']) {
            Some((mantissa, exponent)) => (mantissa, exponent.parse::<i64>().ok()?),
            None => (unsigned, 0),
        };
        let (whole, fraction) = match mantissa.split_once('.') {
            Some(parts) => parts,
            None => (mantissa, ""),
        };
        if whole.is_empty() && fraction.is_empty()
            || !whole
                .bytes()
                .chain(fraction.bytes())
                .all(|byte| byte.is_ascii_digit())
        {
            return None;
        }
        let scale = exponent.checked_sub(i64::try_from(fraction.len()).ok()?)?;
        Some(Self {
            negative,
            whole,
            fraction,
            fractional_scale: scale < 0,
            places: usize::try_from(scale.unsigned_abs()).ok()?,
        })
    }

    /// Returns the exact base-10 scientific exponent `k` such that
    /// `10^k <= |value| < 10^(k + 1)`, or `None` when the mantissa is zero.
    fn scientific_exponent(&self) -> Option<i128> {
        let significant_whole_digits = self.whole.trim_start_matches('0');
        let significant_digit_count = if !significant_whole_digits.is_empty() {
            significant_whole_digits.len() + self.fraction.len()
        } else {
            let significant_fraction_digits = self.fraction.trim_start_matches('0');
            if significant_fraction_digits.is_empty() {
                return None;
            }
            significant_fraction_digits.len()
        };
        let scale = if self.fractional_scale {
            -(self.places as i128)
        } else {
            self.places as i128
        };
        Some(scale + (significant_digit_count as i128 - 1))
    }
}

impl BigRational {
    pub fn zero() -> Self {
        Self {
            numerator: BigInt::zero(),
            denominator: BigInt::from_u64(1),
            negative_zero: false,
        }
    }

    pub fn from_decimal_str(text: &str) -> Option<Self> {
        let DecimalParts {
            negative,
            mut whole,
            mut fraction,
            fractional_scale,
            mut places,
        } = DecimalParts::parse(text)?;
        if fractional_scale && places > 0 {
            let fraction_trimmed = fraction.trim_end_matches('0');
            let fraction_zeros = fraction.len() - fraction_trimmed.len();
            let cancel_fraction = fraction_zeros.min(places);
            fraction = &fraction[..fraction.len() - cancel_fraction];
            places -= cancel_fraction;
            if fraction.is_empty() && places > 0 {
                let whole_trimmed = whole.trim_end_matches('0');
                let whole_zeros = whole.len() - whole_trimmed.len();
                let cancel_whole = whole_zeros.min(places);
                whole = &whole[..whole.len() - cancel_whole];
                places -= cancel_whole;
            }
        }
        let mut numerator = if whole.is_empty() && fraction.is_empty() {
            BigInt::zero()
        } else {
            BigInt::from_decimal_parts(false, whole, fraction)?
        };
        if numerator.is_zero() {
            return Some(Self::signed_zero(negative));
        }
        // Guard against adversarial or accidental multi-gigabyte 10^places allocations.
        const MAX_DECIMAL_SCALE_PLACES: usize = 100_000;
        if places > MAX_DECIMAL_SCALE_PLACES {
            return None;
        }
        if negative {
            numerator.negative = true;
        }
        if fractional_scale && places != 0 {
            let denominator = pow10(places);
            Self::new(numerator, denominator)
        } else {
            if !fractional_scale && places != 0 {
                numerator = numerator.mul(&pow10(places));
            }
            Some(Self {
                numerator,
                denominator: BigInt::from_u64(1),
                negative_zero: false,
            })
        }
    }

    pub fn from_integer(value: BigInt) -> Self {
        Self::new(value, BigInt::from_u64(1)).expect("one is a nonzero denominator")
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.numerator.is_zero() {
            return if other.numerator.is_zero() {
                Self::zero()
            } else {
                other.clone()
            };
        }
        if other.numerator.is_zero() {
            return self.clone();
        }
        if self.denominator == other.denominator {
            return Self::new(
                self.numerator.add(&other.numerator),
                self.denominator.clone(),
            )
            .expect("rational denominators are nonzero");
        }
        if self.denominator.is_one() {
            let numerator = self.numerator.mul(&other.denominator).add(&other.numerator);
            return if numerator.is_zero() {
                Self::zero()
            } else {
                Self {
                    numerator,
                    denominator: other.denominator.clone(),
                    negative_zero: false,
                }
            };
        }
        if other.denominator.is_one() {
            let numerator = self.numerator.add(&other.numerator.mul(&self.denominator));
            return if numerator.is_zero() {
                Self::zero()
            } else {
                Self {
                    numerator,
                    denominator: self.denominator.clone(),
                    negative_zero: false,
                }
            };
        }
        Self::add_or_sub_different_denominators(
            &self.numerator,
            &self.denominator,
            &other.numerator,
            &other.denominator,
            false,
        )
    }

    pub fn sub(&self, other: &Self) -> Self {
        if other.numerator.is_zero() {
            return if self.numerator.is_zero() {
                Self::zero()
            } else {
                self.clone()
            };
        }
        if self.numerator.is_zero() {
            let mut result = other.negate();
            result.negative_zero = false;
            return result;
        }
        if self.denominator == other.denominator {
            return Self::new(
                self.numerator.sub(&other.numerator),
                self.denominator.clone(),
            )
            .expect("rational denominators are nonzero");
        }
        if self.denominator.is_one() {
            let numerator = self.numerator.mul(&other.denominator).sub(&other.numerator);
            return if numerator.is_zero() {
                Self::zero()
            } else {
                Self {
                    numerator,
                    denominator: other.denominator.clone(),
                    negative_zero: false,
                }
            };
        }
        if other.denominator.is_one() {
            let numerator = self.numerator.sub(&other.numerator.mul(&self.denominator));
            return if numerator.is_zero() {
                Self::zero()
            } else {
                Self {
                    numerator,
                    denominator: self.denominator.clone(),
                    negative_zero: false,
                }
            };
        }
        Self::add_or_sub_different_denominators(
            &self.numerator,
            &self.denominator,
            &other.numerator,
            &other.denominator,
            true,
        )
    }

    /// Knuth TAOCP Vol. 2 §4.5.1 reduced rational addition/subtraction:
    /// factors `g = gcd(d1, d2)` before cross-multiplying so coprime denominators
    /// skip any post-reduction GCD and shared factors reduce against `g` instead of `d1 * d2`.
    fn add_or_sub_different_denominators(
        left_numerator: &BigInt,
        left_denominator: &BigInt,
        right_numerator: &BigInt,
        right_denominator: &BigInt,
        subtract: bool,
    ) -> Self {
        let divisor = left_denominator.gcd(right_denominator);
        if divisor.is_one() {
            let left_term = left_numerator.mul(right_denominator);
            let right_term = right_numerator.mul(left_denominator);
            let numerator = if subtract {
                left_term.sub(&right_term)
            } else {
                left_term.add(&right_term)
            };
            return if numerator.is_zero() {
                Self::zero()
            } else {
                Self {
                    numerator,
                    denominator: left_denominator.mul(right_denominator),
                    negative_zero: false,
                }
            };
        }
        let left_denominator_reduced = left_denominator
            .div_rem(&divisor)
            .expect("gcd is nonzero")
            .0;
        let right_denominator_reduced = right_denominator
            .div_rem(&divisor)
            .expect("gcd is nonzero")
            .0;
        let left_term = left_numerator.mul(&right_denominator_reduced);
        let right_term = right_numerator.mul(&left_denominator_reduced);
        let combined_numerator = if subtract {
            left_term.sub(&right_term)
        } else {
            left_term.add(&right_term)
        };
        if combined_numerator.is_zero() {
            return Self::zero();
        }
        let remaining_common_divisor = combined_numerator.gcd(&divisor);
        if remaining_common_divisor.is_one() {
            Self {
                numerator: combined_numerator,
                denominator: left_denominator_reduced.mul(right_denominator),
                negative_zero: false,
            }
        } else {
            let numerator = combined_numerator
                .div_rem(&remaining_common_divisor)
                .expect("gcd is nonzero")
                .0;
            let right_denominator_final = right_denominator
                .div_rem(&remaining_common_divisor)
                .expect("gcd is nonzero")
                .0;
            Self {
                numerator,
                denominator: left_denominator_reduced.mul(&right_denominator_final),
                negative_zero: false,
            }
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.numerator.is_zero() || other.numerator.is_zero() {
            return Self::signed_zero(self.is_negative() != other.is_negative());
        }
        if self.denominator.is_one() && other.denominator.is_one() {
            return Self {
                numerator: self.numerator.mul(&other.numerator),
                denominator: BigInt::from_u64(1),
                negative_zero: false,
            };
        }
        let left_numerator_divisor = if other.denominator.is_one() {
            BigInt::from_u64(1)
        } else {
            self.numerator.gcd(&other.denominator)
        };
        let right_numerator_divisor = if self.denominator.is_one() {
            BigInt::from_u64(1)
        } else {
            other.numerator.gcd(&self.denominator)
        };
        let owned_left_numerator;
        let owned_right_denominator;
        let (left_numerator, right_denominator) = if left_numerator_divisor.is_one() {
            (&self.numerator, &other.denominator)
        } else {
            owned_left_numerator = self
                .numerator
                .div_rem(&left_numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            owned_right_denominator = other
                .denominator
                .div_rem(&left_numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            (&owned_left_numerator, &owned_right_denominator)
        };
        let owned_right_numerator;
        let owned_left_denominator;
        let (right_numerator, left_denominator) = if right_numerator_divisor.is_one() {
            (&other.numerator, &self.denominator)
        } else {
            owned_right_numerator = other
                .numerator
                .div_rem(&right_numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            owned_left_denominator = self
                .denominator
                .div_rem(&right_numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            (&owned_right_numerator, &owned_left_denominator)
        };
        Self {
            numerator: left_numerator.mul(right_numerator),
            denominator: left_denominator.mul(right_denominator),
            negative_zero: false,
        }
    }

    pub fn cmp_value(&self, other: &Self) -> Ordering {
        if self.denominator == other.denominator {
            return self.numerator.cmp(&other.numerator);
        }
        if self.numerator.is_zero() {
            return BigInt::zero().cmp(&other.numerator);
        }
        if other.numerator.is_zero() {
            return self.numerator.cmp(&BigInt::zero());
        }
        match (self.numerator.is_negative(), other.numerator.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (negative, _) => {
                let magnitude_ordering = if let (
                    [left_numerator],
                    [right_denominator],
                    [right_numerator],
                    [left_denominator],
                ) = (
                    self.numerator.magnitude.as_slice(),
                    other.denominator.magnitude.as_slice(),
                    other.numerator.magnitude.as_slice(),
                    self.denominator.magnitude.as_slice(),
                ) {
                    (u128::from(*left_numerator) * u128::from(*right_denominator))
                        .cmp(&(u128::from(*right_numerator) * u128::from(*left_denominator)))
                } else {
                    let left_bits = self
                        .numerator
                        .bit_length()
                        .saturating_add(other.denominator.bit_length());
                    let right_bits = other
                        .numerator
                        .bit_length()
                        .saturating_add(self.denominator.bit_length());
                    // A product of operands with bit lengths a and b has bit length a + b - 1 or a + b,
                    // so only a gap of >= 2 bits decides the ordering without multiplying.
                    if left_bits.saturating_add(1) < right_bits {
                        Ordering::Less
                    } else if right_bits.saturating_add(1) < left_bits {
                        Ordering::Greater
                    } else {
                        let left_product =
                            mul_magnitudes(&self.numerator.magnitude, &other.denominator.magnitude);
                        let right_product =
                            mul_magnitudes(&other.numerator.magnitude, &self.denominator.magnitude);
                        cmp_magnitudes(&left_product, &right_product)
                    }
                };
                if negative {
                    magnitude_ordering.reverse()
                } else {
                    magnitude_ordering
                }
            }
        }
    }

    pub fn div(&self, other: &Self) -> Option<Self> {
        if other.numerator.is_zero() {
            return None;
        }
        if self.numerator.is_zero() {
            return Some(Self::signed_zero(self.is_negative() != other.is_negative()));
        }
        let result_negative = self.numerator.is_negative() != other.numerator.is_negative();
        let numerator_divisor = self.numerator.gcd(&other.numerator);
        let denominator_divisor = if self.denominator.is_one() || other.denominator.is_one() {
            BigInt::from_u64(1)
        } else {
            self.denominator.gcd(&other.denominator)
        };
        let owned_left_numerator;
        let owned_right_numerator;
        let (left_numerator, right_numerator) = if numerator_divisor.is_one() {
            (&self.numerator, &other.numerator)
        } else {
            owned_left_numerator = self
                .numerator
                .div_rem(&numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            owned_right_numerator = other
                .numerator
                .div_rem(&numerator_divisor)
                .expect("gcd is nonzero")
                .0;
            (&owned_left_numerator, &owned_right_numerator)
        };
        let owned_left_denominator;
        let owned_right_denominator;
        let (left_denominator, right_denominator) = if denominator_divisor.is_one() {
            (&self.denominator, &other.denominator)
        } else {
            owned_left_denominator = self
                .denominator
                .div_rem(&denominator_divisor)
                .expect("gcd is nonzero")
                .0;
            owned_right_denominator = other
                .denominator
                .div_rem(&denominator_divisor)
                .expect("gcd is nonzero")
                .0;
            (&owned_left_denominator, &owned_right_denominator)
        };
        let mut numerator = BigInt {
            negative: result_negative,
            magnitude: mul_magnitudes(&left_numerator.magnitude, &right_denominator.magnitude),
        }
        .normalized();
        if numerator.is_zero() {
            numerator.negative = false;
        }
        let denominator = BigInt {
            negative: false,
            magnitude: mul_magnitudes(&left_denominator.magnitude, &right_numerator.magnitude),
        }
        .normalized();
        Some(Self {
            numerator,
            denominator,
            negative_zero: false,
        })
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    pub fn is_negative(&self) -> bool {
        self.numerator.is_negative() || (self.numerator.is_zero() && self.negative_zero)
    }

    pub fn numerator(&self) -> &BigInt {
        &self.numerator
    }

    pub fn denominator(&self) -> &BigInt {
        &self.denominator
    }

    pub fn to_integer_exact(&self) -> Option<BigInt> {
        self.denominator.is_one().then(|| self.numerator.clone())
    }

    pub fn truncate_to_integer(&self) -> BigInt {
        self.numerator
            .div_rem(&self.denominator)
            .expect("a rational denominator is nonzero")
            .0
    }

    pub fn negate(&self) -> Self {
        let mut result = self.clone();
        if result.numerator.is_zero() {
            result.negative_zero = !result.negative_zero;
        } else {
            result.numerator.negative = !result.numerator.negative;
        }
        result
    }

    pub fn to_f32(&self) -> f32 {
        self.to_f32_with_rounding(IeeeRounding::NearestTiesToEven)
    }

    pub fn to_f64(&self) -> f64 {
        self.to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
    }

    pub fn to_f32_with_rounding(&self, rounding: IeeeRounding) -> f32 {
        f32::from_bits(self.to_ieee_bits(8, 23, rounding) as u32)
    }

    pub fn to_f64_with_rounding(&self, rounding: IeeeRounding) -> f64 {
        f64::from_bits(self.to_ieee_bits(11, 52, rounding))
    }

    pub(crate) fn new(mut numerator: BigInt, mut denominator: BigInt) -> Option<Self> {
        if denominator.is_zero() {
            return None;
        }
        if denominator.is_negative() {
            if !numerator.is_zero() {
                numerator.negative = !numerator.negative;
            }
            denominator.negative = false;
        }
        if numerator.is_zero() {
            return Some(Self::zero());
        }
        if denominator.is_one() {
            return Some(Self {
                numerator,
                denominator,
                negative_zero: false,
            });
        }
        let common_divisor = numerator.gcd(&denominator);
        let (numerator, denominator) = if common_divisor.is_one() {
            (numerator, denominator)
        } else {
            (
                numerator.div_rem(&common_divisor)?.0,
                denominator.div_rem(&common_divisor)?.0,
            )
        };
        Some(Self {
            numerator,
            denominator,
            negative_zero: false,
        })
    }

    pub(crate) fn signed_zero(negative: bool) -> Self {
        let mut result = Self::zero();
        result.negative_zero = negative;
        result
    }

    fn to_ieee_bits(&self, exponent_bits: u32, fraction_bits: u32, rounding: IeeeRounding) -> u64 {
        let sign_shift = exponent_bits + fraction_bits;
        let negative = self.is_negative();
        let sign = u64::from(negative) << sign_shift;
        if self.numerator.is_zero() {
            return sign;
        }

        let numerator_magnitude = &self.numerator.magnitude;
        let denominator_magnitude = &self.denominator.magnitude;
        let bias = (1i128 << (exponent_bits - 1)) - 1;
        let minimum_exponent = 1 - bias;
        let maximum_exponent = bias;
        let precision = fraction_bits + 1;
        // 0.5 * MIN_SUBNORMAL = 2^(minimum_exponent - fraction_bits - 1).
        // Any nonzero value with floor(log2(|self|)) < half_subnormal_exponent is
        // strictly smaller than 0.5 * MIN_SUBNORMAL.
        let half_subnormal_exponent = minimum_exponent - i128::from(fraction_bits) - 1;

        let overflow_bits = || {
            let all_exponent_bits = (1u64 << exponent_bits) - 1;
            if rounding_overflows_to_infinity(negative, rounding) {
                sign | (all_exponent_bits << fraction_bits)
            } else {
                let maximum_finite_exponent = all_exponent_bits - 1;
                let maximum_finite_fraction = (1u64 << fraction_bits) - 1;
                sign | (maximum_finite_exponent << fraction_bits) | maximum_finite_fraction
            }
        };
        let strict_underflow_bits = || {
            let rounds_to_minimum_subnormal = match rounding {
                IeeeRounding::NearestTiesToEven | IeeeRounding::TowardZero => false,
                IeeeRounding::TowardPositive => !negative,
                IeeeRounding::TowardNegative => negative,
            };
            if rounds_to_minimum_subnormal {
                sign | 1
            } else {
                sign
            }
        };

        // Since 2^(b-1) <= x < 2^b, num/den lies in (2^(num_bits - den_bits - 1), 2^(num_bits - den_bits + 1)),
        // so floor(log2(num/den)) is either `rough_exponent` or `rough_exponent - 1`.
        // Short-circuit strict overflow/underflow before shifting or dividing huge integers.
        let rough_exponent =
            self.numerator.bit_length() as i128 - self.denominator.bit_length() as i128;
        if rough_exponent - 1 > maximum_exponent {
            return overflow_bits();
        }
        if rough_exponent < half_subnormal_exponent {
            return strict_underflow_bits();
        }

        let mut exponent = rough_exponent;
        if exponent >= 0 {
            if cmp_shifted_magnitudes(
                numerator_magnitude,
                denominator_magnitude,
                exponent as usize,
            ) == Ordering::Less
            {
                exponent -= 1;
            }
        } else if cmp_shifted_magnitudes(
            denominator_magnitude,
            numerator_magnitude,
            exponent.unsigned_abs() as usize,
        ) == Ordering::Greater
        {
            exponent -= 1;
        }

        if exponent > maximum_exponent {
            return overflow_bits();
        }
        if exponent < half_subnormal_exponent {
            return strict_underflow_bits();
        }

        let (mut significand, subnormal) = if exponent < minimum_exponent {
            (
                rounded_scaled_quotient(
                    numerator_magnitude,
                    denominator_magnitude,
                    (i128::from(fraction_bits) - minimum_exponent) as isize,
                    negative,
                    rounding,
                ),
                true,
            )
        } else {
            (
                rounded_scaled_quotient(
                    numerator_magnitude,
                    denominator_magnitude,
                    (i128::from(precision) - 1 - exponent) as isize,
                    negative,
                    rounding,
                ),
                false,
            )
        };

        if subnormal {
            if significand == 0 {
                return sign;
            }
            let minimum_normal = 1u64 << fraction_bits;
            if significand >= minimum_normal {
                return sign | (1u64 << fraction_bits);
            }
            return sign | significand;
        }

        let carry = 1u64 << precision;
        if significand == carry {
            significand >>= 1;
            exponent += 1;
        }
        if exponent > maximum_exponent {
            return overflow_bits();
        }
        let exponent_field = u64::try_from(exponent + bias).expect("normal exponent is positive");
        let fraction = significand - (1u64 << fraction_bits);
        sign | (exponent_field << fraction_bits) | fraction
    }
}

impl fmt::Display for BigRational {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.numerator.is_zero() {
            return formatter.write_str("0");
        }
        write!(formatter, "{}", self.numerator)?;
        if !self.denominator.is_one() {
            write!(formatter, "/{}", self.denominator)?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExactFloat {
    Finite(BigRational),
    Infinity { negative: bool },
    NaN,
}

impl ExactFloat {
    /// Check the exact decimal grammar without allocating or rounding the value.
    pub fn accepts_decimal_str(text: &str) -> bool {
        Self::special_spelling(text).is_some() || DecimalParts::parse(text).is_some()
    }

    pub fn from_decimal_str(text: &str) -> Option<Self> {
        Self::special_spelling(text)
            .or_else(|| BigRational::from_decimal_str(text).map(Self::Finite))
    }

    /// Parses a decimal string for rounding to a bounded IEEE binary format without
    /// constructing huge `10^exponent` integers when the base-10 order of magnitude
    /// already guarantees strict overflow (`sci_exp >= overflow_sci_exp`) or strict
    /// underflow (`sci_exp <= underflow_sci_exp`).
    ///
    /// For bounded positive `overflow_sci_exp` and negative `underflow_sci_exp`, this
    /// returns compact finite power-of-two sentinels (`±2^(4 * overflow_sci_exp)` and
    /// `±2^(-4 * |underflow_sci_exp|)`) so subsequent rounding preserves IEEE-754
    /// directed rounding semantics (`TowardZero`, `TowardPositive`, `TowardNegative`)
    /// as well as `NearestTiesToEven`.
    pub fn from_decimal_str_for_ieee_rounding(
        text: &str,
        overflow_exponent: i128,
        underflow_exponent: i128,
    ) -> Option<Self> {
        const MAX_SENTINEL_SCI_EXP: i128 = 10_000;

        if let Some(special) = Self::special_spelling(text) {
            return Some(special);
        }
        let parts = DecimalParts::parse(text)?;
        match parts.scientific_exponent() {
            None => Some(Self::Finite(BigRational::signed_zero(parts.negative))),
            Some(scientific_exponent) if scientific_exponent >= overflow_exponent => {
                if (1..=MAX_SENTINEL_SCI_EXP).contains(&overflow_exponent) {
                    let shift = (overflow_exponent as usize) * 4;
                    let mut numerator = BigInt::from_u64(1).shl_bits(shift);
                    numerator.negative = parts.negative;
                    Some(Self::Finite(BigRational {
                        numerator,
                        denominator: BigInt::from_u64(1),
                        negative_zero: false,
                    }))
                } else {
                    Some(Self::Infinity {
                        negative: parts.negative,
                    })
                }
            }
            Some(scientific_exponent) if scientific_exponent <= underflow_exponent => {
                if (-MAX_SENTINEL_SCI_EXP..=-1).contains(&underflow_exponent) {
                    let shift = (underflow_exponent.unsigned_abs() as usize) * 4;
                    let mut numerator = BigInt::from_u64(1);
                    numerator.negative = parts.negative;
                    Some(Self::Finite(BigRational {
                        numerator,
                        denominator: BigInt::from_u64(1).shl_bits(shift),
                        negative_zero: false,
                    }))
                } else {
                    Some(Self::Finite(BigRational::signed_zero(parts.negative)))
                }
            }
            Some(_) => BigRational::from_decimal_str(text).map(Self::Finite),
        }
    }

    fn special_spelling(text: &str) -> Option<Self> {
        match text {
            "NaN" | "+NaN" | "-NaN" | "nan" | "+nan" | "-nan" => Some(Self::NaN),
            "inf" | "+inf" | "infinity" | "+infinity" => Some(Self::Infinity { negative: false }),
            "-inf" | "-infinity" => Some(Self::Infinity { negative: true }),
            _ => None,
        }
    }

    pub fn from_f32(value: f32) -> Self {
        Self::from_ieee_bits(u64::from(value.to_bits()), 8, 23)
    }

    pub fn from_f64(value: f64) -> Self {
        Self::from_ieee_bits(value.to_bits(), 11, 52)
    }

    pub fn add(&self, other: &Self) -> Self {
        self.add_with_rounding(other, IeeeRounding::NearestTiesToEven)
    }

    /// The exact magnitude is independent of rounding. IEEE assigns the sign
    /// of an exact cancellation here, while both input signs are still known.
    pub fn add_with_rounding(&self, other: &Self, rounding: IeeeRounding) -> Self {
        match (self, other) {
            (Self::NaN, _) | (_, Self::NaN) => Self::NaN,
            (Self::Infinity { negative: left }, Self::Infinity { negative: right })
                if left != right =>
            {
                Self::NaN
            }
            (Self::Infinity { negative }, _) | (_, Self::Infinity { negative }) => Self::Infinity {
                negative: *negative,
            },
            (Self::Finite(left), Self::Finite(right)) => {
                let mut result = left.add(right);
                if result.is_zero() {
                    let negative = if left.is_negative() == right.is_negative() {
                        left.is_negative()
                    } else {
                        rounding == IeeeRounding::TowardNegative
                    };
                    result = BigRational::signed_zero(negative);
                }
                Self::Finite(result)
            }
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.sub_with_rounding(other, IeeeRounding::NearestTiesToEven)
    }

    pub fn sub_with_rounding(&self, other: &Self, rounding: IeeeRounding) -> Self {
        self.add_with_rounding(&other.negate(), rounding)
    }

    pub fn mul(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::NaN, _) | (_, Self::NaN) => Self::NaN,
            (Self::Infinity { .. }, Self::Finite(value))
            | (Self::Finite(value), Self::Infinity { .. })
                if value.is_zero() =>
            {
                Self::NaN
            }
            (Self::Infinity { negative: left }, right)
            | (right, Self::Infinity { negative: left }) => Self::Infinity {
                negative: *left != right.is_negative(),
            },
            (Self::Finite(left), Self::Finite(right)) => Self::Finite(left.mul(right)),
        }
    }

    pub fn div(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::NaN, _) | (_, Self::NaN) => Self::NaN,
            (Self::Infinity { .. }, Self::Infinity { .. }) => Self::NaN,
            (Self::Finite(left), Self::Finite(right)) if right.is_zero() => {
                if left.is_zero() {
                    Self::NaN
                } else {
                    Self::Infinity {
                        negative: left.is_negative() != right.is_negative(),
                    }
                }
            }
            (Self::Infinity { negative }, Self::Finite(right)) => Self::Infinity {
                negative: *negative != right.is_negative(),
            },
            (Self::Finite(left), Self::Infinity { negative }) => {
                Self::Finite(BigRational::signed_zero(left.is_negative() != *negative))
            }
            (Self::Finite(left), Self::Finite(right)) => {
                Self::Finite(left.div(right).expect("nonzero divisor"))
            }
        }
    }

    pub fn negate(&self) -> Self {
        match self {
            Self::Finite(value) => Self::Finite(value.negate()),
            Self::Infinity { negative } => Self::Infinity {
                negative: !negative,
            },
            Self::NaN => Self::NaN,
        }
    }

    pub fn is_negative(&self) -> bool {
        match self {
            Self::Finite(value) => value.is_negative(),
            Self::Infinity { negative } => *negative,
            Self::NaN => false,
        }
    }

    pub fn equal_value(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::NaN, _) | (_, Self::NaN) => false,
            (Self::Infinity { negative: left }, Self::Infinity { negative: right }) => {
                left == right
            }
            (Self::Finite(left), Self::Finite(right)) => left.cmp_value(right) == Ordering::Equal,
            _ => false,
        }
    }

    pub fn partial_cmp_value(&self, other: &Self) -> Option<Ordering> {
        match (self, other) {
            (Self::NaN, _) | (_, Self::NaN) => None,
            (Self::Infinity { negative: left }, Self::Infinity { negative: right }) => {
                Some(right.cmp(left))
            }
            (Self::Infinity { negative: true }, _) | (_, Self::Infinity { negative: false }) => {
                Some(Ordering::Less)
            }
            (Self::Infinity { negative: false }, _) | (_, Self::Infinity { negative: true }) => {
                Some(Ordering::Greater)
            }
            (Self::Finite(left), Self::Finite(right)) => Some(left.cmp_value(right)),
        }
    }

    pub fn to_f32(&self) -> f32 {
        self.to_f32_with_rounding(IeeeRounding::NearestTiesToEven)
    }

    pub fn to_f32_with_rounding(&self, rounding: IeeeRounding) -> f32 {
        match self {
            Self::Finite(value) => value.to_f32_with_rounding(rounding),
            Self::Infinity { negative: false } => f32::INFINITY,
            Self::Infinity { negative: true } => f32::NEG_INFINITY,
            Self::NaN => f32::NAN,
        }
    }

    pub fn to_f64(&self) -> f64 {
        self.to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
    }

    pub fn to_f64_with_rounding(&self, rounding: IeeeRounding) -> f64 {
        match self {
            Self::Finite(value) => value.to_f64_with_rounding(rounding),
            Self::Infinity { negative: false } => f64::INFINITY,
            Self::Infinity { negative: true } => f64::NEG_INFINITY,
            Self::NaN => f64::NAN,
        }
    }

    fn from_ieee_bits(bits: u64, exponent_bits: u32, fraction_bits: u32) -> Self {
        let sign_shift = exponent_bits + fraction_bits;
        let negative = ((bits >> sign_shift) & 1) != 0;
        let exponent_mask = (1u64 << exponent_bits) - 1;
        let exponent_field = (bits >> fraction_bits) & exponent_mask;
        let fraction_mask = (1u64 << fraction_bits) - 1;
        let fraction = bits & fraction_mask;

        if exponent_field == exponent_mask {
            return if fraction == 0 {
                Self::Infinity { negative }
            } else {
                Self::NaN
            };
        }
        if exponent_field == 0 && fraction == 0 {
            return Self::Finite(BigRational::signed_zero(negative));
        }

        let bias = (1i32 << (exponent_bits - 1)) - 1;
        let (significand, binary_exponent) = if exponent_field == 0 {
            (fraction, 1 - bias - fraction_bits as i32)
        } else {
            (
                (1u64 << fraction_bits) | fraction,
                exponent_field as i32 - bias - fraction_bits as i32,
            )
        };
        let (numerator, denominator) = if binary_exponent >= 0 {
            let mut numerator = BigInt::from_u64(significand).shl_bits(binary_exponent as usize);
            numerator.negative = negative;
            (numerator, BigInt::from_u64(1))
        } else {
            let shift = binary_exponent.unsigned_abs() as usize;
            let cancel = (significand.trailing_zeros() as usize).min(shift);
            let mut numerator = BigInt::from_u64(significand >> cancel);
            numerator.negative = negative;
            let remaining_shift = shift - cancel;
            let denominator = if remaining_shift == 0 {
                BigInt::from_u64(1)
            } else {
                BigInt::from_u64(1).shl_bits(remaining_shift)
            };
            (numerator, denominator)
        };
        Self::Finite(BigRational {
            numerator,
            denominator,
            negative_zero: false,
        })
    }
}

const POW10_U64: [u64; 20] = [
    1,
    10,
    100,
    1_000,
    10_000,
    100_000,
    1_000_000,
    10_000_000,
    100_000_000,
    1_000_000_000,
    10_000_000_000,
    100_000_000_000,
    1_000_000_000_000,
    10_000_000_000_000,
    100_000_000_000_000,
    1_000_000_000_000_000,
    10_000_000_000_000_000,
    100_000_000_000_000_000,
    1_000_000_000_000_000_000,
    10_000_000_000_000_000_000,
];

pub(crate) fn pow10(exponent: usize) -> BigInt {
    if let Some(&small) = POW10_U64.get(exponent) {
        return BigInt::from_u64(small);
    }
    if exponent <= 38 {
        return BigInt::from_u128(u128::from(POW10_U64[19]) * u128::from(POW10_U64[exponent - 19]));
    }
    let mut blocks = exponent / 19;
    let remainder = exponent % 19;
    let mut result: Option<BigInt> = None;
    let mut base = BigInt::from_u64(POW10_U64[19]);
    while blocks != 0 {
        if blocks & 1 == 1 {
            result = Some(match result {
                Some(accumulator) => accumulator.mul(&base),
                None => base.clone(),
            });
        }
        blocks >>= 1;
        if blocks != 0 {
            base = base.mul(&base);
        }
    }
    let mut result = result.expect("exponent >= 39 implies blocks >= 2");
    if remainder != 0 {
        mul_add_u64_in_place(&mut result.magnitude, POW10_U64[remainder], 0);
    }
    result
}

fn shl_magnitude(limbs: &[u64], bits: usize) -> Magnitude {
    if limbs.is_empty() || bits == 0 {
        return Magnitude::from_slice(limbs);
    }
    let word_shift = bits / 64;
    let bit_shift = bits % 64;
    let base_length = word_shift + limbs.len();
    let mut shifted = if base_length <= INLINE_LIMBS {
        Magnitude::ZERO
    } else {
        Magnitude::with_capacity(base_length + usize::from(bit_shift != 0))
    };
    shifted.resize(word_shift, 0);
    if bit_shift == 0 {
        shifted.extend_from_slice(limbs);
    } else {
        let mut carry = 0u64;
        for &limb in limbs {
            shifted.push((limb << bit_shift) | carry);
            carry = limb >> (64 - bit_shift);
        }
        if carry != 0 {
            shifted.push(carry);
        }
    }
    shifted.normalize();
    shifted
}

fn power_of_two_exponent_limbs(limbs: &[u64]) -> Option<usize> {
    let last = *limbs.last()?;
    (last.is_power_of_two() && limbs[..limbs.len() - 1].iter().all(|limb| *limb == 0))
        .then(|| (limbs.len() - 1) * 64 + last.trailing_zeros() as usize)
}

fn div_rem_power_of_two_limbs(dividend: &[u64], divisor_exponent: usize) -> (Magnitude, Magnitude) {
    let whole_limb_shift = divisor_exponent / 64;
    let intra_limb_shift = divisor_exponent % 64;
    let mut quotient = if whole_limb_shift >= dividend.len() {
        Magnitude::ZERO
    } else if intra_limb_shift == 0 {
        Magnitude::from_slice(&dividend[whole_limb_shift..])
    } else {
        let mut quotient = Magnitude::with_capacity(dividend.len() - whole_limb_shift);
        for dividend_limb_index in whole_limb_shift..dividend.len() {
            let lower_limb_bits = dividend[dividend_limb_index] >> intra_limb_shift;
            let upper_limb_bits = dividend.get(dividend_limb_index + 1).copied().unwrap_or(0)
                << (64 - intra_limb_shift);
            quotient.push(lower_limb_bits | upper_limb_bits);
        }
        quotient
    };
    quotient.normalize();
    let remainder_limb_count = whole_limb_shift.min(dividend.len());
    let has_partial_remainder_limb = intra_limb_shift != 0 && whole_limb_shift < dividend.len();
    let mut remainder =
        Magnitude::with_capacity(remainder_limb_count + usize::from(has_partial_remainder_limb));
    remainder.extend_from_slice(&dividend[..remainder_limb_count]);
    if has_partial_remainder_limb {
        remainder.push(dividend[whole_limb_shift] & ((1u64 << intra_limb_shift) - 1));
    }
    remainder.normalize();
    (quotient, remainder)
}

pub(crate) fn rounded_scaled_quotient(
    numerator: &[u64],
    denominator: &[u64],
    binary_shift: isize,
    negative: bool,
    rounding: IeeeRounding,
) -> u64 {
    // Only a nonzero shift needs new storage; the unshifted side (and both sides at shift == 0) is borrowed.
    let shifted;
    let (scaled_numerator, scaled_denominator) = match binary_shift.cmp(&0) {
        Ordering::Equal => (numerator, denominator),
        Ordering::Greater => {
            shifted = shl_magnitude(numerator, binary_shift as usize);
            (shifted.as_slice(), denominator)
        }
        Ordering::Less => {
            shifted = shl_magnitude(denominator, binary_shift.unsigned_abs());
            (numerator, shifted.as_slice())
        }
    };
    if scaled_denominator == [1] {
        assert!(
            scaled_numerator.len() <= 1,
            "IEEE significand fits in one u64"
        );
        return scaled_numerator.first().copied().unwrap_or(0);
    }
    let (quotient_limbs, remainder_limbs) =
        if let Some(bits) = power_of_two_exponent_limbs(scaled_denominator) {
            div_rem_power_of_two_limbs(scaled_numerator, bits)
        } else {
            div_rem_magnitudes(scaled_numerator, scaled_denominator)
        };
    assert!(
        quotient_limbs.len() <= 1,
        "IEEE significand fits in one u64"
    );
    let mut quotient = quotient_limbs.first().copied().unwrap_or(0);
    let increment = match rounding {
        IeeeRounding::NearestTiesToEven => {
            if remainder_limbs.is_empty() {
                false
            } else {
                // Compare d against 2*r (shifted by 1 bit) to decide ties-to-even without allocating 2*r.
                match cmp_shifted_magnitudes(scaled_denominator, &remainder_limbs, 1) {
                    Ordering::Less => true,
                    Ordering::Equal => quotient & 1 == 1,
                    Ordering::Greater => false,
                }
            }
        }
        IeeeRounding::TowardZero => false,
        IeeeRounding::TowardPositive => !negative && !remainder_limbs.is_empty(),
        IeeeRounding::TowardNegative => negative && !remainder_limbs.is_empty(),
    };
    if increment {
        quotient += 1;
    }
    quotient
}

pub(crate) fn rounding_overflows_to_infinity(negative: bool, rounding: IeeeRounding) -> bool {
    match rounding {
        IeeeRounding::NearestTiesToEven => true,
        IeeeRounding::TowardZero => false,
        IeeeRounding::TowardPositive => !negative,
        IeeeRounding::TowardNegative => negative,
    }
}

fn gcd_u64(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

fn gcd_u128(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        if left <= u128::from(u64::MAX) && right <= u128::from(u64::MAX) {
            return u128::from(gcd_u64(left as u64, right as u64));
        }
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

pub(crate) struct DecimalChunks<'text> {
    digits: &'text str,
}

impl<'text> DecimalChunks<'text> {
    pub(crate) fn new(digits: &'text str) -> Self {
        Self { digits }
    }
}

impl Iterator for DecimalChunks<'_> {
    type Item = Option<(u64, u64)>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.digits.is_empty() {
            return None;
        }
        // 10^19 is the largest power of 10 fitting in u64; taking the ragged leading chunk
        // first aligns every subsequent chunk to 19 digits.
        let chunk_digit_count = self.digits.len() % 19;
        let chunk_digit_count = if chunk_digit_count == 0 {
            19
        } else {
            chunk_digit_count
        };
        let (chunk_digits, remaining_digits) = self.digits.split_at(chunk_digit_count);
        self.digits = remaining_digits;
        let mut chunk_value = 0u64;
        for &byte in chunk_digits.as_bytes() {
            if !byte.is_ascii_digit() {
                return Some(None);
            }
            chunk_value = chunk_value * 10 + u64::from(byte - b'0');
        }
        Some(Some((chunk_value, POW10_U64[chunk_digit_count])))
    }
}
