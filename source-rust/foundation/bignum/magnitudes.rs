use std::cmp::Ordering;
use std::ops::Deref;

const INLINE_DIVISOR_LIMBS: usize = 8;

enum NormalizedDivisor<'a> {
    Borrowed(&'a [u64]),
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
            unequal => return unequal,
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
            unequal => return unequal,
        }
    }
    Ordering::Equal
}

pub(super) fn add_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Vec<u64> {
    if let ([left], [right]) = (left_limbs, right_limbs) {
        let (sum, overflow) = left.overflowing_add(*right);
        return if overflow { vec![sum, 1] } else { vec![sum] };
    }
    let (longer_limbs, shorter_limbs) = if left_limbs.len() >= right_limbs.len() {
        (left_limbs, right_limbs)
    } else {
        (right_limbs, left_limbs)
    };
    if shorter_limbs.is_empty() {
        return longer_limbs.to_vec();
    }
    let mut sum_limbs = Vec::with_capacity(longer_limbs.len() + 1);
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

pub(super) fn sub_magnitudes(original_limbs: &[u64], subtracted_limbs: &[u64]) -> Vec<u64> {
    debug_assert!(cmp_magnitudes(original_limbs, subtracted_limbs) != Ordering::Less);
    if subtracted_limbs.is_empty() {
        return original_limbs.to_vec();
    }
    if let ([left], [right]) = (original_limbs, subtracted_limbs) {
        let difference = left - right;
        return if difference == 0 {
            Vec::new()
        } else {
            vec![difference]
        };
    }
    let mut difference_limbs = Vec::with_capacity(original_limbs.len());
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
    while difference_limbs.last() == Some(&0) {
        difference_limbs.pop();
    }
    difference_limbs
}

pub(super) fn mul_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Vec<u64> {
    if left_limbs.is_empty() || right_limbs.is_empty() {
        return Vec::new();
    }
    if let ([left], [right]) = (left_limbs, right_limbs) {
        let product = u128::from(*left) * u128::from(*right);
        let low = product as u64;
        let high = (product >> 64) as u64;
        return if high == 0 {
            vec![low]
        } else {
            vec![low, high]
        };
    }
    let (outer_limbs, inner_limbs) = if left_limbs.len() <= right_limbs.len() {
        (left_limbs, right_limbs)
    } else {
        (right_limbs, left_limbs)
    };
    if let [factor] = outer_limbs {
        if *factor == 1 {
            return inner_limbs.to_vec();
        }
        let factor = u128::from(*factor);
        let mut product_limbs = Vec::with_capacity(inner_limbs.len() + 1);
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
    let mut product_limbs = vec![0u64; outer_limbs.len() + inner_limbs.len()];
    for (outer_limb_index, &outer_limb) in outer_limbs.iter().enumerate() {
        if outer_limb == 0 {
            continue;
        }
        let outer_limb = u128::from(outer_limb);
        let product_tail = &mut product_limbs[outer_limb_index..];
        let mut carry = 0u128;
        for (product_limb, &inner_limb) in product_tail[..inner_limbs.len()]
            .iter_mut()
            .zip(inner_limbs)
        {
            let product = outer_limb * u128::from(inner_limb) + u128::from(*product_limb) + carry;
            *product_limb = product as u64;
            carry = product >> 64;
        }
        for product_limb in &mut product_tail[inner_limbs.len()..] {
            if carry == 0 {
                break;
            }
            let sum = u128::from(*product_limb) + carry;
            *product_limb = sum as u64;
            carry = sum >> 64;
        }
    }
    while product_limbs.last() == Some(&0) {
        product_limbs.pop();
    }
    product_limbs
}

pub(super) fn mul_add_u64_in_place(magnitude: &mut Vec<u64>, factor: u64, addend: u64) {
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
    while magnitude.last() == Some(&0) {
        magnitude.pop();
    }
}

pub(super) fn div_rem_magnitudes(dividend: &[u64], divisor: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(!divisor.is_empty());
    if divisor == [1] {
        return (dividend.to_vec(), Vec::new());
    }
    if cmp_magnitudes(dividend, divisor) == Ordering::Less {
        return (Vec::new(), dividend.to_vec());
    }
    match (dividend, divisor) {
        ([dividend_limb], [divisor_limb]) => {
            let quotient = dividend_limb / divisor_limb;
            let remainder = dividend_limb % divisor_limb;
            return (
                vec![quotient],
                if remainder == 0 {
                    Vec::new()
                } else {
                    vec![remainder]
                },
            );
        }
        ([dividend_low, dividend_high], [divisor_limb]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            let divisor_value = u128::from(*divisor_limb);
            let quotient = dividend_value / divisor_value;
            let remainder = (dividend_value % divisor_value) as u64;
            let quotient_low = quotient as u64;
            let quotient_high = (quotient >> 64) as u64;
            return (
                if quotient_high != 0 {
                    vec![quotient_low, quotient_high]
                } else {
                    vec![quotient_low]
                },
                if remainder == 0 {
                    Vec::new()
                } else {
                    vec![remainder]
                },
            );
        }
        ([dividend_low, dividend_high], [divisor_low, divisor_high]) => {
            let dividend_value = (u128::from(*dividend_high) << 64) | u128::from(*dividend_low);
            let divisor_value = (u128::from(*divisor_high) << 64) | u128::from(*divisor_low);
            let quotient = (dividend_value / divisor_value) as u64;
            let remainder = dividend_value % divisor_value;
            let remainder_low = remainder as u64;
            let remainder_high = (remainder >> 64) as u64;
            let remainder_limbs = if remainder_high != 0 {
                vec![remainder_low, remainder_high]
            } else if remainder_low != 0 {
                vec![remainder_low]
            } else {
                Vec::new()
            };
            return (vec![quotient], remainder_limbs);
        }
        (_, [divisor_limb]) => {
            let (quotient, remainder) = divide_by_limb(dividend, *divisor_limb);
            return (
                quotient,
                if remainder == 0 {
                    Vec::new()
                } else {
                    vec![remainder]
                },
            );
        }
        _ => {}
    }
    div_rem_knuth(dividend, divisor)
}

/// Knuth Algorithm D (TAOCP Vol. 2, 4.3.1) for base-2^64 multi-limb division.
/// Requires `divisor.len() >= 2`, `dividend.len() >= divisor.len()`, and `divisor` canonical.
fn div_rem_knuth(dividend: &[u64], divisor: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let n = divisor.len();
    let m = dividend.len() - n;
    let shift = divisor[n - 1].leading_zeros();

    // D1. Normalize divisor so its leading bit is set (`v[n - 1] >= 2^63`),
    // borrowing `divisor` directly when already normalized (`shift == 0`) and
    // keeping up to 8-limb shifted divisors on the stack. Shift dividend left
    // by the same amount into `u` of length `m + n + 1`.
    let v = if shift == 0 {
        NormalizedDivisor::Borrowed(divisor)
    } else if n <= INLINE_DIVISOR_LIMBS {
        let inv_shift = 64 - shift;
        let mut limbs = [0u64; INLINE_DIVISOR_LIMBS];
        let mut carry = 0u64;
        for (dst, &limb) in limbs[..n].iter_mut().zip(divisor) {
            *dst = (limb << shift) | carry;
            carry = limb >> inv_shift;
        }
        NormalizedDivisor::Inline { limbs, len: n }
    } else {
        let inv_shift = 64 - shift;
        let mut limbs = Vec::with_capacity(n);
        let mut carry = 0u64;
        for &limb in divisor {
            limbs.push((limb << shift) | carry);
            carry = limb >> inv_shift;
        }
        NormalizedDivisor::Heap(limbs)
    };
    let mut u = Vec::with_capacity(m + n + 1);
    if shift == 0 {
        u.extend_from_slice(dividend);
        u.push(0);
    } else {
        let inv_shift = 64 - shift;
        let mut carry = 0u64;
        for &limb in dividend {
            u.push((limb << shift) | carry);
            carry = limb >> inv_shift;
        }
        u.push(carry);
    }

    let v_hi = v[n - 1];
    let v_lo = v[n - 2];
    let mut quotient = vec![0u64; m + 1];

    // D2. Main loop over quotient limbs from most significant to least significant.
    for j in (0..=m).rev() {
        // D3. Estimate quotient limb `q_hat` using the top two limbs of the
        // current dividend window divided by `v_hi`, then refine with `v_lo`.
        let u_hi = u[j + n];
        let u_mid = u[j + n - 1];
        let u_lo = u[j + n - 2];

        let (mut q_hat, mut r_hat) = if u_hi >= v_hi {
            (u128::from(u64::MAX), u128::from(u_mid) + u128::from(v_hi))
        } else {
            let top = (u128::from(u_hi) << 64) | u128::from(u_mid);
            (top / u128::from(v_hi), top % u128::from(v_hi))
        };

        while r_hat < (1u128 << 64) && q_hat * u128::from(v_lo) > ((r_hat << 64) | u128::from(u_lo))
        {
            q_hat -= 1;
            r_hat += u128::from(v_hi);
        }

        // D4. Multiply and subtract `u[j..=j + n] -= q_digit * v`.
        let mut q_digit = q_hat as u64;
        if q_digit != 0 {
            let mut borrow = 0u128;
            for i in 0..n {
                let prod = u128::from(q_digit) * u128::from(v[i]) + borrow;
                let (diff, underflow) = u[j + i].overflowing_sub(prod as u64);
                u[j + i] = diff;
                borrow = (prod >> 64) + u128::from(underflow);
            }
            debug_assert!(borrow <= u128::from(u64::MAX));
            let (diff, underflow) = u[j + n].overflowing_sub(borrow as u64);
            u[j + n] = diff;

            // D6. Add back if `q_digit` overestimated by 1 (occurs with probability <= 2 / 2^64).
            if underflow {
                q_digit -= 1;
                let mut carry = 0u64;
                for i in 0..n {
                    let (sum, carry_v) = u[j + i].overflowing_add(v[i]);
                    let (sum, carry_c) = sum.overflowing_add(carry);
                    u[j + i] = sum;
                    carry = u64::from(carry_v) + u64::from(carry_c);
                }
                u[j + n] = u[j + n].wrapping_add(carry);
            }
        }

        // D5. Store quotient limb.
        quotient[j] = q_digit;
    }

    // D8. Unnormalize remainder (`u[..n] >> shift`) and strip trailing zero limbs.
    u.truncate(n);
    if shift != 0 {
        let inv_shift = 64 - shift;
        for i in 0..n {
            let low = u[i] >> shift;
            let high = u.get(i + 1).copied().unwrap_or(0) << inv_shift;
            u[i] = low | high;
        }
    }
    while quotient.last() == Some(&0) {
        quotient.pop();
    }
    while u.last() == Some(&0) {
        u.pop();
    }
    (quotient, u)
}

pub(super) fn divide_by_limb(dividend_limbs: &[u64], divisor_limb: u64) -> (Vec<u64>, u64) {
    debug_assert!(divisor_limb != 0);
    let mut quotient = dividend_limbs.to_vec();
    let remainder = divide_by_limb_in_place(&mut quotient, divisor_limb);
    (quotient, remainder)
}

pub(super) fn divide_by_limb_in_place(dividend_limbs: &mut Vec<u64>, divisor_limb: u64) -> u64 {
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
        if dividend_limbs.last() == Some(&0) {
            dividend_limbs.pop();
        }
        return remainder;
    }
    let mut remainder = 0u128;
    let divisor_limb = u128::from(divisor_limb);
    for limb in dividend_limbs.iter_mut().rev() {
        let combined_dividend = (remainder << 64) | u128::from(*limb);
        *limb = (combined_dividend / divisor_limb) as u64;
        remainder = combined_dividend % divisor_limb;
    }
    while dividend_limbs.last() == Some(&0) {
        dividend_limbs.pop();
    }
    remainder as u64
}
