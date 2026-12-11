use std::cmp::Ordering;

pub(super) fn cmp_magnitudes(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for (limb_a, limb_b) in a.iter().rev().zip(b.iter().rev()) {
        match limb_a.cmp(limb_b) {
            Ordering::Equal => continue,
            unequal => return unequal,
        }
    }
    Ordering::Equal
}

pub(super) fn add_magnitudes(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (longer, shorter) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if shorter.is_empty() {
        return longer.to_vec();
    }
    let mut result = Vec::with_capacity(longer.len() + 1);
    let mut carry = 0u64;
    for (&limb_l, &limb_s) in longer[..shorter.len()].iter().zip(shorter) {
        let (sum, overflow_a) = limb_l.overflowing_add(carry);
        let (sum, overflow_b) = sum.overflowing_add(limb_s);
        carry = u64::from(overflow_a) + u64::from(overflow_b);
        result.push(sum);
    }
    let tail = &longer[shorter.len()..];
    for (offset, &limb) in tail.iter().enumerate() {
        if carry == 0 {
            result.extend_from_slice(&tail[offset..]);
            return result;
        }
        let (sum, overflow) = limb.overflowing_add(carry);
        carry = u64::from(overflow);
        result.push(sum);
    }
    if carry != 0 {
        result.push(carry);
    }
    result
}

pub(super) fn sub_magnitudes(a: &[u64], b: &[u64]) -> Vec<u64> {
    debug_assert!(cmp_magnitudes(a, b) != Ordering::Less);
    if b.is_empty() {
        return a.to_vec();
    }
    let mut result = Vec::with_capacity(a.len());
    let mut borrow = 0u64;
    for (&limb_a, &limb_b) in a[..b.len()].iter().zip(b) {
        let (difference, underflow_a) = limb_a.overflowing_sub(borrow);
        let (difference, underflow_b) = difference.overflowing_sub(limb_b);
        borrow = u64::from(underflow_a) + u64::from(underflow_b);
        result.push(difference);
    }
    let tail = &a[b.len()..];
    for (offset, &limb) in tail.iter().enumerate() {
        if borrow == 0 {
            result.extend_from_slice(&tail[offset..]);
            break;
        }
        let (difference, underflow) = limb.overflowing_sub(borrow);
        borrow = u64::from(underflow);
        result.push(difference);
    }
    while result.last() == Some(&0) {
        result.pop();
    }
    result
}

pub(super) fn mul_magnitudes(left_limbs: &[u64], right_limbs: &[u64]) -> Vec<u64> {
    if left_limbs.is_empty() || right_limbs.is_empty() {
        return Vec::new();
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
    if divisor.len() == 1 {
        let (quotient, remainder) = divide_by_limb(dividend, divisor[0]);
        return (
            quotient,
            if remainder == 0 {
                Vec::new()
            } else {
                vec![remainder]
            },
        );
    }
    let mut quotient = vec![0u64; dividend.len() - divisor.len() + 1];
    let mut remainder: Vec<u64> = Vec::with_capacity(divisor.len() + 1);
    for (word_index, &word) in dividend.iter().enumerate().rev() {
        let bit_count = if word_index + 1 == dividend.len() {
            64 - word.leading_zeros() as usize
        } else {
            64
        };
        for bit_index in (0..bit_count).rev() {
            shift_left_one_in_place(&mut remainder);
            if (word >> bit_index) & 1 == 1 {
                if remainder.is_empty() {
                    remainder.push(1);
                } else {
                    remainder[0] |= 1;
                }
            }
            if cmp_magnitudes(&remainder, divisor) != Ordering::Less {
                sub_magnitudes_in_place(&mut remainder, divisor);
                quotient[word_index] |= 1 << bit_index;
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

fn sub_magnitudes_in_place(a: &mut Vec<u64>, b: &[u64]) {
    debug_assert!(cmp_magnitudes(a, b) != Ordering::Less);
    let mut borrow = 0u64;
    for (limb_a, &limb_b) in a[..b.len()].iter_mut().zip(b) {
        let (difference, underflow_a) = limb_a.overflowing_sub(borrow);
        let (difference, underflow_b) = difference.overflowing_sub(limb_b);
        borrow = u64::from(underflow_a) + u64::from(underflow_b);
        *limb_a = difference;
    }
    for limb in &mut a[b.len()..] {
        if borrow == 0 {
            break;
        }
        let (difference, underflow) = limb.overflowing_sub(borrow);
        borrow = u64::from(underflow);
        *limb = difference;
    }
    while a.last() == Some(&0) {
        a.pop();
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
