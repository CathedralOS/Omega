// Stack-first unsigned little-endian limb storage (`Magnitude`, `ScratchLimbs`) and
// multi-limb arithmetic kernels (including Knuth Algorithm D division) backing `bignum.rs`.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::ops::{Deref, DerefMut};

/// Inline limb capacity (16 x 64-bit limbs = 1024 bits), matching Mark 3 M28.
/// Values fitting within 1024 bits stay entirely on the stack with zero heap
/// allocations; larger values transparently spill to a heap `Vec<u64>`.
pub(crate) const INLINE_LIMBS: usize = 16;

const INLINE_DIVISOR_LIMBS: usize = INLINE_LIMBS;
// Extra limb covers Knuth D1 dividend normalization carry and two's-complement sign extension.
const INLINE_SCRATCH_LIMBS: usize = INLINE_LIMBS + 1;

/// Canonical little-endian unsigned magnitude with an inline 16-limb (1024-bit)
/// fast path and transparent heap spill for arbitrarily large integers.
///
/// Invariant: after normalization, `len <= INLINE_LIMBS` is always stored as
/// `Magnitude::Inline` (with unused trailing slots zeroed) and `len > INLINE_LIMBS`
/// is always stored as `Magnitude::Heap`, with no trailing zero limbs.
#[derive(Debug, Clone)]
pub(crate) enum Magnitude {
    Inline {
        limbs: [u64; INLINE_LIMBS], // Unused trailing slots above `len` stay zeroed.
        len: u8,                    // Active limb count, always <= INLINE_LIMBS.
    },
    Heap(Vec<u64>), // After normalize(), always has len > INLINE_LIMBS and no trailing zeros.
}

impl Default for Magnitude {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialEq for Magnitude {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for Magnitude {}

impl Hash for Magnitude {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl Deref for Magnitude {
    type Target = [u64];

    #[inline]
    fn deref(&self) -> &[u64] {
        self.as_slice()
    }
}

impl DerefMut for Magnitude {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u64] {
        self.as_mut_slice()
    }
}

impl Magnitude {
    pub(crate) const ZERO: Self = Self::Inline {
        limbs: [0u64; INLINE_LIMBS],
        len: 0,
    };

    #[inline]
    pub(crate) fn from_u64(value: u64) -> Self {
        let mut limbs = [0u64; INLINE_LIMBS];
        if value == 0 {
            Self::Inline { limbs, len: 0 }
        } else {
            limbs[0] = value;
            Self::Inline { limbs, len: 1 }
        }
    }

    #[inline]
    pub(crate) fn from_u128(value: u128) -> Self {
        let mut limbs = [0u64; INLINE_LIMBS];
        let low = value as u64;
        let high = (value >> 64) as u64;
        let len = if high != 0 {
            limbs[0] = low;
            limbs[1] = high;
            2
        } else if low != 0 {
            limbs[0] = low;
            1
        } else {
            0
        };
        Self::Inline { limbs, len }
    }

    #[inline]
    pub(crate) fn from_slice(slice: &[u64]) -> Self {
        let mut trimmed_len = slice.len();
        while trimmed_len > 0 && slice[trimmed_len - 1] == 0 {
            trimmed_len -= 1;
        }
        if trimmed_len <= INLINE_LIMBS {
            let mut limbs = [0u64; INLINE_LIMBS];
            limbs[..trimmed_len].copy_from_slice(&slice[..trimmed_len]);
            Self::Inline {
                limbs,
                len: trimmed_len as u8,
            }
        } else {
            Self::Heap(slice[..trimmed_len].to_vec())
        }
    }

    #[inline]
    pub(crate) fn from_canonical_vec(words: Vec<u64>) -> Self {
        if words.len() <= INLINE_LIMBS {
            let mut limbs = [0u64; INLINE_LIMBS];
            let len = words.len();
            limbs[..len].copy_from_slice(&words);
            Self::Inline {
                limbs,
                len: len as u8,
            }
        } else {
            Self::Heap(words)
        }
    }

    #[inline]
    pub(crate) fn from_vec(mut words: Vec<u64>) -> Self {
        while words.last() == Some(&0) {
            words.pop();
        }
        Self::from_canonical_vec(words)
    }

    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        if capacity <= INLINE_LIMBS {
            Self::ZERO
        } else {
            Self::Heap(Vec::with_capacity(capacity))
        }
    }

    #[inline]
    pub(crate) fn zeroed(length: usize) -> Self {
        if length <= INLINE_LIMBS {
            Self::Inline {
                limbs: [0u64; INLINE_LIMBS],
                len: length as u8,
            }
        } else {
            Self::Heap(vec![0u64; length])
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[u64] {
        match self {
            Self::Inline { limbs, len } => &limbs[..usize::from(*len)],
            Self::Heap(words) => words.as_slice(),
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Inline { limbs, len } => &mut limbs[..usize::from(*len)],
            Self::Heap(words) => words.as_mut_slice(),
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, limb: u64) {
        match self {
            Self::Inline { limbs, len } => {
                let current_len = usize::from(*len);
                if current_len < INLINE_LIMBS {
                    limbs[current_len] = limb;
                    *len += 1;
                } else {
                    let mut words = Vec::with_capacity(INLINE_LIMBS + 1);
                    words.extend_from_slice(limbs);
                    words.push(limb);
                    *self = Self::Heap(words);
                }
            }
            Self::Heap(words) => words.push(limb),
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        *self = Self::ZERO;
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, slice: &[u64]) {
        match self {
            Self::Inline { limbs, len } => {
                let current_len = usize::from(*len);
                let new_len = current_len + slice.len();
                if new_len <= INLINE_LIMBS {
                    limbs[current_len..new_len].copy_from_slice(slice);
                    *len = new_len as u8;
                } else {
                    let mut words = Vec::with_capacity(new_len);
                    words.extend_from_slice(&limbs[..current_len]);
                    words.extend_from_slice(slice);
                    *self = Self::Heap(words);
                }
            }
            Self::Heap(words) => words.extend_from_slice(slice),
        }
    }

    #[inline]
    pub(crate) fn resize(&mut self, new_len: usize, fill_value: u64) {
        match self {
            Self::Inline { limbs, len } => {
                let current_len = usize::from(*len);
                if new_len <= INLINE_LIMBS {
                    if new_len > current_len {
                        limbs[current_len..new_len].fill(fill_value);
                    } else if new_len < current_len {
                        limbs[new_len..current_len].fill(0);
                    }
                    *len = new_len as u8;
                } else {
                    let mut words = Vec::with_capacity(new_len);
                    words.extend_from_slice(&limbs[..current_len]);
                    words.resize(new_len, fill_value);
                    *self = Self::Heap(words);
                }
            }
            Self::Heap(words) => {
                words.resize(new_len, fill_value);
            }
        }
    }

    #[inline]
    pub(crate) fn normalize(&mut self) {
        match self {
            Self::Inline { limbs, len } => {
                let mut current_len = usize::from(*len);
                while current_len > 0 && limbs[current_len - 1] == 0 {
                    current_len -= 1;
                }
                *len = current_len as u8;
            }
            Self::Heap(words) => {
                while words.last() == Some(&0) {
                    words.pop();
                }
                if words.len() <= INLINE_LIMBS {
                    let mut limbs = [0u64; INLINE_LIMBS];
                    let current_len = words.len();
                    limbs[..current_len].copy_from_slice(words);
                    *self = Self::Inline {
                        limbs,
                        len: current_len as u8,
                    };
                }
            }
        }
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn is_inline(&self) -> bool {
        matches!(self, Self::Inline { .. })
    }
}

/// Stack-first scratch buffer of up to `INLINE_LIMBS + 1` limbs for Knuth
/// division and signed two's-complement bitwise operations, transparently
/// spilling to heap for wider operands.
pub(crate) enum ScratchLimbs {
    Inline {
        limbs: [u64; INLINE_SCRATCH_LIMBS],
        len: usize,
    },
    Heap(Vec<u64>),
}

impl ScratchLimbs {
    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        if capacity <= INLINE_SCRATCH_LIMBS {
            Self::Inline {
                limbs: [0u64; INLINE_SCRATCH_LIMBS],
                len: 0,
            }
        } else {
            Self::Heap(Vec::with_capacity(capacity))
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, limb: u64) {
        match self {
            Self::Inline { limbs, len } => {
                if *len < INLINE_SCRATCH_LIMBS {
                    limbs[*len] = limb;
                    *len += 1;
                } else {
                    let mut words = Vec::with_capacity(INLINE_SCRATCH_LIMBS + 1);
                    words.extend_from_slice(limbs);
                    words.push(limb);
                    *self = Self::Heap(words);
                }
            }
            Self::Heap(words) => words.push(limb),
        }
    }

    #[inline]
    pub(crate) fn truncate(&mut self, new_len: usize) {
        match self {
            Self::Inline { len, .. } => {
                if new_len < *len {
                    *len = new_len;
                }
            }
            Self::Heap(words) => words.truncate(new_len),
        }
    }

    #[inline]
    pub(crate) fn into_magnitude(self) -> Magnitude {
        match self {
            Self::Inline { limbs, len } => Magnitude::from_slice(&limbs[..len]),
            Self::Heap(words) => Magnitude::from_vec(words),
        }
    }
}

impl Deref for ScratchLimbs {
    type Target = [u64];

    #[inline]
    fn deref(&self) -> &[u64] {
        match self {
            Self::Inline { limbs, len } => &limbs[..*len],
            Self::Heap(words) => words.as_slice(),
        }
    }
}

impl DerefMut for ScratchLimbs {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u64] {
        match self {
            Self::Inline { limbs, len } => &mut limbs[..*len],
            Self::Heap(words) => words.as_mut_slice(),
        }
    }
}

enum NormalizedDivisor<'a> {
    Borrowed(&'a [u64]), // Already normalized (`shift == 0`), zero copy.
    Inline {
        limbs: [u64; INLINE_DIVISOR_LIMBS],
        len: usize,
    },
    Heap(Vec<u64>),
}

impl Deref for NormalizedDivisor<'_> {
    type Target = [u64];

    #[inline]
    fn deref(&self) -> &[u64] {
        match self {
            Self::Borrowed(limbs) => limbs,
            Self::Inline { limbs, len } => &limbs[..*len],
            Self::Heap(limbs) => limbs.as_slice(),
        }
    }
}

pub(super) fn cmp_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Ordering {
    if left_limbs.len() != right_limbs.len() {
        return left_limbs.len().cmp(&right_limbs.len());
    }
    for (left_limb, right_limb) in left_limbs.iter().rev().zip(right_limbs.iter().rev()) {
        match left_limb.cmp(right_limb) {
            Ordering::Equal => continue,
            unequal @ (Ordering::Less | Ordering::Greater) => return unequal,
        }
    }
    Ordering::Equal
}

pub(super) fn cmp_shifted_magnitudes(
    left_limbs: &[u64],
    right_limbs: &[u64],
    right_shift_bits: usize,
) -> Ordering {
    if right_limbs.is_empty() {
        return if left_limbs.is_empty() {
            Ordering::Equal
        } else {
            Ordering::Greater
        };
    }
    if left_limbs.is_empty() {
        return Ordering::Less;
    }
    let left_bits = (left_limbs.len() - 1) * 64
        + (64 - left_limbs[left_limbs.len() - 1].leading_zeros() as usize);
    let right_base_bits = (right_limbs.len() - 1) * 64
        + (64 - right_limbs[right_limbs.len() - 1].leading_zeros() as usize);
    let Some(right_bits) = right_base_bits.checked_add(right_shift_bits) else {
        return Ordering::Less;
    };
    if left_bits != right_bits {
        return left_bits.cmp(&right_bits);
    }
    let word_shift = right_shift_bits / 64;
    let bit_shift = right_shift_bits % 64;
    for index in (0..left_limbs.len()).rev() {
        let right_limb = if index < word_shift {
            0
        } else {
            let source_index = index - word_shift;
            let low = right_limbs
                .get(source_index)
                .map_or(0, |&limb| limb << bit_shift);
            let high = if bit_shift != 0 && source_index > 0 {
                right_limbs
                    .get(source_index - 1)
                    .map_or(0, |&limb| limb >> (64 - bit_shift))
            } else {
                0
            };
            low | high
        };
        match left_limbs[index].cmp(&right_limb) {
            Ordering::Equal => continue,
            unequal @ (Ordering::Less | Ordering::Greater) => return unequal,
        }
    }
    Ordering::Equal
}

pub(super) fn add_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Magnitude {
    if let ([left], [right]) = (left_limbs, right_limbs) {
        let (sum, overflow) = left.overflowing_add(*right);
        return if overflow {
            Magnitude::from_u128(u128::from(sum) | (1u128 << 64))
        } else {
            Magnitude::from_u64(sum)
        };
    }
    let (longer_limbs, shorter_limbs) = if left_limbs.len() >= right_limbs.len() {
        (left_limbs, right_limbs)
    } else {
        (right_limbs, left_limbs)
    };
    if shorter_limbs.is_empty() {
        return Magnitude::from_slice(longer_limbs);
    }
    // Keep 16-limb inputs inline unless a final carry actually spills to limb 17.
    let mut sum_limbs = if longer_limbs.len() <= INLINE_LIMBS {
        Magnitude::ZERO
    } else {
        Magnitude::with_capacity(longer_limbs.len() + 1)
    };
    let mut carry = 0u64;
    for (&longer_limb, &shorter_limb) in longer_limbs[..shorter_limbs.len()]
        .iter()
        .zip(shorter_limbs)
    {
        let (sum, carry_overflow) = longer_limb.overflowing_add(carry);
        let (sum, limb_overflow) = sum.overflowing_add(shorter_limb);
        carry = u64::from(carry_overflow) + u64::from(limb_overflow);
        sum_limbs.push(sum);
    }
    let tail = &longer_limbs[shorter_limbs.len()..];
    for (tail_limb_index, &limb) in tail.iter().enumerate() {
        if carry == 0 {
            sum_limbs.extend_from_slice(&tail[tail_limb_index..]);
            return sum_limbs;
        }
        let (sum, overflow) = limb.overflowing_add(carry);
        carry = u64::from(overflow);
        sum_limbs.push(sum);
    }
    if carry != 0 {
        sum_limbs.push(carry);
    }
    sum_limbs
}

pub(super) fn sub_magnitudes(original_limbs: &[u64], subtracted_limbs: &[u64]) -> Magnitude {
    debug_assert!(cmp_magnitudes(original_limbs, subtracted_limbs) != Ordering::Less);
    if subtracted_limbs.is_empty() {
        return Magnitude::from_slice(original_limbs);
    }
    if let ([left], [right]) = (original_limbs, subtracted_limbs) {
        return Magnitude::from_u64(left - right);
    }
    let mut difference_limbs = Magnitude::with_capacity(original_limbs.len());
    let mut borrow = 0u64;
    for (&original_limb, &subtracted_limb) in original_limbs[..subtracted_limbs.len()]
        .iter()
        .zip(subtracted_limbs)
    {
        let (difference, borrow_underflow) = original_limb.overflowing_sub(borrow);
        let (difference, limb_underflow) = difference.overflowing_sub(subtracted_limb);
        borrow = u64::from(borrow_underflow) + u64::from(limb_underflow);
        difference_limbs.push(difference);
    }
    let tail = &original_limbs[subtracted_limbs.len()..];
    for (tail_limb_index, &limb) in tail.iter().enumerate() {
        if borrow == 0 {
            difference_limbs.extend_from_slice(&tail[tail_limb_index..]);
            break;
        }
        let (difference, underflow) = limb.overflowing_sub(borrow);
        borrow = u64::from(underflow);
        difference_limbs.push(difference);
    }
    difference_limbs.normalize();
    difference_limbs
}

pub(super) fn mul_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Magnitude {
    if left_limbs.is_empty() || right_limbs.is_empty() {
        return Magnitude::ZERO;
    }
    if let ([left], [right]) = (left_limbs, right_limbs) {
        return Magnitude::from_u128(u128::from(*left) * u128::from(*right));
    }
    if left_limbs.len() >= 4
        && left_limbs.len() == right_limbs.len()
        && std::ptr::eq(left_limbs.as_ptr(), right_limbs.as_ptr())
    {
        return square_magnitudes(left_limbs);
    }
    let (outer_limbs, inner_limbs) = if left_limbs.len() <= right_limbs.len() {
        (left_limbs, right_limbs)
    } else {
        (right_limbs, left_limbs)
    };
    if let [factor] = outer_limbs {
        if *factor == 1 {
            return Magnitude::from_slice(inner_limbs);
        }
        let factor = u128::from(*factor);
        let mut product_limbs = if inner_limbs.len() <= INLINE_LIMBS {
            Magnitude::ZERO
        } else {
            Magnitude::with_capacity(inner_limbs.len() + 1)
        };
        let mut carry = 0u128;
        for &limb in inner_limbs {
            let product = u128::from(limb) * factor + carry;
            product_limbs.push(product as u64);
            carry = product >> 64;
        }
        if carry != 0 {
            product_limbs.push(carry as u64);
        }
        return product_limbs;
    }
    // Only the final carry can require limb 17. For larger products reserve
    // the full width up front so a carry never reallocates a heap buffer.
    let width = outer_limbs.len() + inner_limbs.len();
    let mut product_limbs = Magnitude::zeroed(if width == INLINE_LIMBS + 1 {
        INLINE_LIMBS
    } else {
        width
    });
    for (offset, &outer_limb) in outer_limbs.iter().enumerate() {
        if outer_limb == 0 {
            continue;
        }
        let outer_limb = u128::from(outer_limb);
        let (row, tail) = product_limbs.as_mut_slice()[offset..].split_at_mut(inner_limbs.len());
        let mut carry = 0u128;
        for (product_limb, &inner_limb) in row.iter_mut().zip(inner_limbs) {
            let product = outer_limb * u128::from(inner_limb) + u128::from(*product_limb) + carry;
            *product_limb = product as u64;
            carry = product >> 64;
        }
        // Earlier rows end before this slot, so it cannot already hold a partial sum.
        if let Some(high) = tail.first_mut() {
            *high = carry as u64;
        } else if carry != 0 {
            product_limbs.push(carry as u64);
        }
    }
    product_limbs.normalize();
    product_limbs
}

// Symmetric multi-limb squaring (`a^2 = 2 * sum_{i<j} a_i a_j B^(i+j) + sum_i a_i^2 B^(2i)`),
// computing roughly half the limb-by-limb products of general multiplication.
fn square_magnitudes(limbs: &[u64]) -> Magnitude {
    let limb_count = limbs.len();
    let mut out = Magnitude::zeroed(2 * limb_count);
    // 1. Accumulate strictly upper-triangular cross products `outer_index < inner_index`.
    for outer_index in 0..limb_count {
        let outer_limb = limbs[outer_index];
        if outer_limb == 0 {
            continue;
        }
        let outer_wide = u128::from(outer_limb);
        let mut carry = 0u128;
        let slice = out.as_mut_slice();
        for (slot, &inner_limb) in slice[2 * outer_index + 1..outer_index + limb_count]
            .iter_mut()
            .zip(&limbs[outer_index + 1..])
        {
            let prod = outer_wide * u128::from(inner_limb) + u128::from(*slot) + carry;
            *slot = prod as u64;
            carry = prod >> 64;
        }
        slice[outer_index + limb_count] = carry as u64;
    }
    // 2. Double the off-diagonal sum (`<< 1`).
    let mut shift_carry = 0u64;
    for limb in out.as_mut_slice().iter_mut().skip(1) {
        let next_carry = *limb >> 63;
        *limb = (*limb << 1) | shift_carry;
        shift_carry = next_carry;
    }
    debug_assert_eq!(shift_carry, 0);
    // 3. Add diagonal squares `limbs[limb_index]^2` at `(2*limb_index, 2*limb_index + 1)`.
    let slice = out.as_mut_slice();
    let mut carry = 0u128;
    for (limb_index, &limb) in limbs.iter().enumerate() {
        let square = u128::from(limb) * u128::from(limb);
        let low = u128::from(slice[2 * limb_index]) + (square & u128::from(u64::MAX)) + carry;
        slice[2 * limb_index] = low as u64;
        let high = u128::from(slice[2 * limb_index + 1]) + (square >> 64) + (low >> 64);
        slice[2 * limb_index + 1] = high as u64;
        carry = high >> 64;
    }
    debug_assert_eq!(carry, 0);
    out.normalize();
    out
}

pub(super) fn mul_add_u64_in_place(magnitude: &mut Magnitude, factor: u64, addend: u64) {
    if factor == 0 {
        magnitude.clear();
        if addend != 0 {
            magnitude.push(addend);
        }
        return;
    }
    if factor == 1 {
        if addend == 0 {
            return;
        }
        let mut carry = addend;
        for limb in magnitude.iter_mut() {
            let (sum, overflow) = limb.overflowing_add(carry);
            *limb = sum;
            if !overflow {
                return;
            }
            carry = 1;
        }
        magnitude.push(carry);
        return;
    }
    let mut carry = u128::from(addend);
    let factor = u128::from(factor);
    for limb in magnitude.iter_mut() {
        let value = u128::from(*limb) * factor + carry;
        *limb = value as u64;
        carry = value >> 64;
    }
    if carry != 0 {
        magnitude.push(carry as u64);
    }
    magnitude.normalize();
}

pub(super) fn div_rem_magnitudes(dividend: &[u64], divisor: &[u64]) -> (Magnitude, Magnitude) {
    debug_assert!(!divisor.is_empty());
    if divisor == [1] {
        return (Magnitude::from_slice(dividend), Magnitude::ZERO);
    }
    if cmp_magnitudes(dividend, divisor) == Ordering::Less {
        return (Magnitude::ZERO, Magnitude::from_slice(dividend));
    }
    match (dividend, divisor) {
        ([dividend_limb], [divisor_limb]) => {
            let quotient = dividend_limb / divisor_limb;
            let remainder = dividend_limb % divisor_limb;
            return (
                Magnitude::from_u64(quotient),
                Magnitude::from_u64(remainder),
            );
        }
        ([dividend_low, dividend_high], [divisor_limb]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            let divisor_value = u128::from(*divisor_limb);
            let quotient = dividend_value / divisor_value;
            let remainder = (dividend_value % divisor_value) as u64;
            return (
                Magnitude::from_u128(quotient),
                Magnitude::from_u64(remainder),
            );
        }
        ([dividend_low, dividend_high], [divisor_low, divisor_high]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            let divisor_value = (u128::from(*divisor_high) << 64) | u128::from(*divisor_low);
            let quotient = (dividend_value / divisor_value) as u64;
            let remainder = dividend_value % divisor_value;
            return (
                Magnitude::from_u64(quotient),
                Magnitude::from_u128(remainder),
            );
        }
        (_, [divisor_limb]) => {
            let (quotient, remainder) = divide_by_limb(dividend, *divisor_limb);
            return (quotient, Magnitude::from_u64(remainder));
        }
        _ => {}
    }
    div_rem_knuth::<true>(dividend, divisor)
}

pub(super) fn rem_magnitudes(dividend: &[u64], divisor: &[u64]) -> Magnitude {
    debug_assert!(!divisor.is_empty());
    if divisor == [1] {
        return Magnitude::ZERO;
    }
    if cmp_magnitudes(dividend, divisor) == Ordering::Less {
        return Magnitude::from_slice(dividend);
    }
    match (dividend, divisor) {
        ([dividend_limb], [divisor_limb]) => Magnitude::from_u64(dividend_limb % divisor_limb),
        ([dividend_low, dividend_high], [divisor_limb]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            Magnitude::from_u64((dividend_value % u128::from(*divisor_limb)) as u64)
        }
        ([dividend_low, dividend_high], [divisor_low, divisor_high]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            let divisor_value = (u128::from(*divisor_high) << 64) | u128::from(*divisor_low);
            Magnitude::from_u128(dividend_value % divisor_value)
        }
        (_, [divisor_limb]) => {
            let mut remainder = 0u128;
            let divisor_value = u128::from(*divisor_limb);
            for &limb in dividend.iter().rev() {
                remainder = ((remainder << 64) | u128::from(limb)) % divisor_value;
            }
            Magnitude::from_u64(remainder as u64)
        }
        _ => div_rem_knuth::<false>(dividend, divisor).1,
    }
}

/// Knuth Algorithm D (TAOCP Vol. 2, 4.3.1) for base-2^64 multi-limb division.
/// Requires `divisor.len() >= 2`, `dividend.len() >= divisor.len()`, and `divisor` canonical.
fn div_rem_knuth<const COMPUTE_QUOTIENT: bool>(
    dividend: &[u64],
    divisor: &[u64],
) -> (Magnitude, Magnitude) {
    let divisor_len = divisor.len();
    let quotient_high_index = dividend.len() - divisor_len;
    let shift = divisor[divisor_len - 1].leading_zeros();

    // D1. Normalize divisor so its leading bit is set (`v[n - 1] >= 2^63`),
    // borrowing `divisor` directly when already normalized (`shift == 0`) and
    // keeping up to 16-limb shifted divisors on the stack. Shift dividend left
    // by the same amount into `u` of length `m + n + 1` (stack-allocated for
    // `dividend.len() <= INLINE_LIMBS`).
    let normalized_divisor = if shift == 0 {
        NormalizedDivisor::Borrowed(divisor)
    } else if divisor_len <= INLINE_DIVISOR_LIMBS {
        let inv_shift = 64 - shift;
        let mut limbs = [0u64; INLINE_DIVISOR_LIMBS];
        let mut carry = 0u64;
        for (destination, &limb) in limbs[..divisor_len].iter_mut().zip(divisor) {
            *destination = (limb << shift) | carry;
            carry = limb >> inv_shift;
        }
        NormalizedDivisor::Inline {
            limbs,
            len: divisor_len,
        }
    } else {
        let inv_shift = 64 - shift;
        let mut limbs = Vec::with_capacity(divisor_len);
        let mut carry = 0u64;
        for &limb in divisor {
            limbs.push((limb << shift) | carry);
            carry = limb >> inv_shift;
        }
        NormalizedDivisor::Heap(limbs)
    };
    let dividend_total_len = quotient_high_index + divisor_len + 1;
    let mut normalized_dividend = if dividend_total_len <= INLINE_SCRATCH_LIMBS {
        let mut limbs = [0u64; INLINE_SCRATCH_LIMBS];
        if shift == 0 {
            limbs[..dividend.len()].copy_from_slice(dividend);
        } else {
            let inv_shift = 64 - shift;
            let mut carry = 0u64;
            for (destination, &limb) in limbs[..dividend.len()].iter_mut().zip(dividend) {
                *destination = (limb << shift) | carry;
                carry = limb >> inv_shift;
            }
            limbs[dividend.len()] = carry;
        }
        ScratchLimbs::Inline {
            limbs,
            len: dividend_total_len,
        }
    } else {
        let mut words = Vec::with_capacity(dividend_total_len);
        if shift == 0 {
            words.extend_from_slice(dividend);
            words.push(0);
        } else {
            let inv_shift = 64 - shift;
            let mut carry = 0u64;
            for &limb in dividend {
                words.push((limb << shift) | carry);
                carry = limb >> inv_shift;
            }
            words.push(carry);
        }
        ScratchLimbs::Heap(words)
    };

    let divisor_slice: &[u64] = &normalized_divisor;
    let divisor_high = divisor_slice[divisor_len - 1];
    let divisor_second = divisor_slice[divisor_len - 2];
    let mut quotient = if COMPUTE_QUOTIENT {
        Magnitude::zeroed(quotient_high_index + 1)
    } else {
        Magnitude::ZERO
    };
    {
        let dividend_slice: &mut [u64] = &mut normalized_dividend;
        let quotient_slice: &mut [u64] = quotient.as_mut_slice();

        // D2. Main loop over quotient limbs from most significant to least significant.
        for quotient_index in (0..=quotient_high_index).rev() {
            // D3. Estimate quotient limb `q_hat` using the top two limbs of the
            // current dividend window divided by `divisor_high`, then refine with `divisor_second`.
            let window_high = dividend_slice[quotient_index + divisor_len];
            let window_mid = dividend_slice[quotient_index + divisor_len - 1];
            let window_low = dividend_slice[quotient_index + divisor_len - 2];

            let (mut q_hat, mut r_hat) = if window_high >= divisor_high {
                (
                    u128::from(u64::MAX),
                    u128::from(window_mid) + u128::from(divisor_high),
                )
            } else {
                let top = (u128::from(window_high) << 64) | u128::from(window_mid);
                (
                    top / u128::from(divisor_high),
                    top % u128::from(divisor_high),
                )
            };

            while r_hat < (1u128 << 64)
                && q_hat * u128::from(divisor_second) > ((r_hat << 64) | u128::from(window_low))
            {
                q_hat -= 1;
                r_hat += u128::from(divisor_high);
            }

            // D4. Multiply and subtract `u[j..=j + n] -= q_digit * v`.
            let mut q_digit = q_hat as u64;
            if q_digit != 0 {
                let mut borrow = 0u128;
                for limb_index in 0..divisor_len {
                    let product =
                        u128::from(q_digit) * u128::from(divisor_slice[limb_index]) + borrow;
                    let (difference, underflow) =
                        dividend_slice[quotient_index + limb_index].overflowing_sub(product as u64);
                    dividend_slice[quotient_index + limb_index] = difference;
                    borrow = (product >> 64) + u128::from(underflow);
                }
                debug_assert!(borrow <= u128::from(u64::MAX));
                let (difference, underflow) =
                    dividend_slice[quotient_index + divisor_len].overflowing_sub(borrow as u64);
                dividend_slice[quotient_index + divisor_len] = difference;

                // D6. Add back if `q_digit` overestimated by 1 (occurs with probability <= 2 / 2^64).
                if underflow {
                    q_digit -= 1;
                    let mut carry = 0u64;
                    for limb_index in 0..divisor_len {
                        let (sum, carry_divisor) = dividend_slice[quotient_index + limb_index]
                            .overflowing_add(divisor_slice[limb_index]);
                        let (sum, carry_prev) = sum.overflowing_add(carry);
                        dividend_slice[quotient_index + limb_index] = sum;
                        carry = u64::from(carry_divisor) + u64::from(carry_prev);
                    }
                    dividend_slice[quotient_index + divisor_len] =
                        dividend_slice[quotient_index + divisor_len].wrapping_add(carry);
                }
            }

            // D5. Store quotient limb.
            if COMPUTE_QUOTIENT {
                quotient_slice[quotient_index] = q_digit;
            }
        }
    }

    // D8. Unnormalize remainder (`u[..n] >> shift`) and strip trailing zero limbs.
    normalized_dividend.truncate(divisor_len);
    if shift != 0 {
        let inv_shift = 64 - shift;
        let dividend_slice: &mut [u64] = &mut normalized_dividend;
        for limb_index in 0..divisor_len {
            let low = dividend_slice[limb_index] >> shift;
            let high = dividend_slice.get(limb_index + 1).copied().unwrap_or(0) << inv_shift;
            dividend_slice[limb_index] = low | high;
        }
    }
    if COMPUTE_QUOTIENT {
        quotient.normalize();
    }
    let remainder = normalized_dividend.into_magnitude();
    (quotient, remainder)
}

pub(super) fn divide_by_limb(dividend_limbs: &[u64], divisor_limb: u64) -> (Magnitude, u64) {
    debug_assert!(divisor_limb != 0);
    let mut quotient = Magnitude::from_slice(dividend_limbs);
    let remainder = divide_by_limb_in_place(&mut quotient, divisor_limb);
    (quotient, remainder)
}

pub(super) fn divide_by_limb_in_place(dividend_limbs: &mut Magnitude, divisor_limb: u64) -> u64 {
    debug_assert!(divisor_limb != 0);
    if dividend_limbs.is_empty() || divisor_limb == 1 {
        return 0;
    }
    if let [limb] = dividend_limbs.as_mut_slice() {
        let quotient = *limb / divisor_limb;
        let remainder = *limb % divisor_limb;
        if quotient == 0 {
            dividend_limbs.clear();
        } else {
            *limb = quotient;
        }
        return remainder;
    }
    if divisor_limb.is_power_of_two() {
        let shift = divisor_limb.trailing_zeros();
        let inv_shift = 64 - shift;
        let remainder = dividend_limbs[0] & (divisor_limb - 1);
        let len = dividend_limbs.len();
        for index in 0..len {
            let low = dividend_limbs[index] >> shift;
            let high = if index + 1 < len {
                dividend_limbs[index + 1] << inv_shift
            } else {
                0
            };
            dividend_limbs[index] = low | high;
        }
        dividend_limbs.normalize();
        return remainder;
    }
    let mut remainder = 0u128;
    let divisor_limb = u128::from(divisor_limb);
    for limb in dividend_limbs.iter_mut().rev() {
        let combined_dividend = (remainder << 64) | u128::from(*limb);
        *limb = (combined_dividend / divisor_limb) as u64;
        remainder = combined_dividend % divisor_limb;
    }
    dividend_limbs.normalize();
    remainder as u64
}
