use std::cmp::Ordering;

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
    let mut quotient = vec![0u64; dividend.len() - divisor.len() + 1];
    let mut remainder: Vec<u64> = Vec::with_capacity(divisor.len() + 1);
    for (dividend_limb_index, &dividend_limb) in dividend.iter().enumerate().rev() {
        let bit_count = if dividend_limb_index + 1 == dividend.len() {
            64 - dividend_limb.leading_zeros() as usize
        } else {
            64
        };
        for bit_index in (0..bit_count).rev() {
            shift_left_one_in_place(&mut remainder);
            if (dividend_limb >> bit_index) & 1 == 1 {
                if remainder.is_empty() {
                    remainder.push(1);
                } else {
                    remainder[0] |= 1;
                }
            }
            if cmp_magnitudes(&remainder, divisor) != Ordering::Less {
                sub_magnitudes_in_place(&mut remainder, divisor);
                quotient[dividend_limb_index] |= 1 << bit_index;
            }
        }
    }
    while quotient.last() == Some(&0) {
        quotient.pop();
    }
    (quotient, remainder)
}

fn shift_left_one_in_place(magnitude: &mut Vec<u64>) {
    let mut carry = 0u64;
    for limb in magnitude.iter_mut() {
        let next_carry = *limb >> 63;
        *limb = (*limb << 1) | carry;
        carry = next_carry;
    }
    if carry != 0 {
        magnitude.push(carry);
    }
}

fn sub_magnitudes_in_place(original_limbs: &mut Vec<u64>, subtracted_limbs: &[u64]) {
    debug_assert!(cmp_magnitudes(original_limbs, subtracted_limbs) != Ordering::Less);
    let mut borrow = 0u64;
    for (original_limb, &subtracted_limb) in original_limbs[..subtracted_limbs.len()]
        .iter_mut()
        .zip(subtracted_limbs)
    {
        let (difference, borrow_underflow) = original_limb.overflowing_sub(borrow);
        let (difference, limb_underflow) = difference.overflowing_sub(subtracted_limb);
        borrow = u64::from(borrow_underflow) + u64::from(limb_underflow);
        *original_limb = difference;
    }
    for limb in &mut original_limbs[subtracted_limbs.len()..] {
        if borrow == 0 {
            break;
        }
        let (difference, underflow) = limb.overflowing_sub(borrow);
        borrow = u64::from(underflow);
        *limb = difference;
    }
    while original_limbs.last() == Some(&0) {
        original_limbs.pop();
    }
}

pub(super) fn divide_by_limb(dividend_limbs: &[u64], divisor_limb: u64) -> (Vec<u64>, u64) {
    debug_assert!(divisor_limb != 0);
    let mut quotient = dividend_limbs.to_vec();
    let remainder = divide_by_limb_in_place(&mut quotient, divisor_limb);
    (quotient, remainder)
}

pub(super) fn divide_by_limb_in_place(dividend_limbs: &mut Vec<u64>, divisor_limb: u64) -> u64 {
    debug_assert!(divisor_limb != 0);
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
