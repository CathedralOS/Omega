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
    let mut result = Vec::with_capacity(longer.len() + 1);
    let mut carry = 0u64;
    for (index, limb) in longer.iter().enumerate() {
        let (sum, overflow_a) = limb.overflowing_add(carry);
        let (sum, overflow_b) = sum.overflowing_add(*shorter.get(index).unwrap_or(&0));
        carry = u64::from(overflow_a) + u64::from(overflow_b);
        result.push(sum);
    }
    if carry != 0 {
        result.push(carry);
    }
    result
}

pub(super) fn sub_magnitudes(a: &[u64], b: &[u64]) -> Vec<u64> {
    debug_assert!(cmp_magnitudes(a, b) != Ordering::Less);
    let mut result = Vec::with_capacity(a.len());
    let mut borrow = 0u64;
    for (index, limb) in a.iter().enumerate() {
        let (difference, underflow_a) = limb.overflowing_sub(borrow);
        let (difference, underflow_b) = difference.overflowing_sub(*b.get(index).unwrap_or(&0));
        borrow = u64::from(underflow_a) + u64::from(underflow_b);
        result.push(difference);
    }
    while result.last() == Some(&0) {
        result.pop();
    }
    result
}

pub(super) fn mul_magnitudes(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut result = vec![0u64; a.len() + b.len()];
    for (index_a, limb_a) in a.iter().enumerate() {
        if *limb_a == 0 {
            continue;
        }
        let mut carry = 0u128;
        for (index_b, limb_b) in b.iter().enumerate() {
            let product = u128::from(*limb_a) * u128::from(*limb_b)
                + u128::from(result[index_a + index_b])
                + carry;
            result[index_a + index_b] = product as u64;
            carry = product >> 64;
        }
        let mut index = index_a + b.len();
        while carry != 0 {
            let sum = u128::from(result[index]) + carry;
            result[index] = sum as u64;
            carry = sum >> 64;
            index += 1;
        }
    }
    while result.last() == Some(&0) {
        result.pop();
    }
    result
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
        let (quotient, remainder) = short_div_rem(dividend, divisor[0]);
        return (
            quotient,
            if remainder == 0 {
                Vec::new()
            } else {
                vec![remainder]
            },
        );
    }
    let top_limb = *dividend.last().expect("dividend >= divisor is non-empty");
    let total_bits = (dividend.len() - 1) * 64 + (64 - top_limb.leading_zeros() as usize);
    let mut quotient = vec![0u64; dividend.len()];
    let mut remainder: Vec<u64> = Vec::with_capacity(divisor.len() + 1);
    for bit in (0..total_bits).rev() {
        shift_left_one_in_place(&mut remainder);
        if (dividend[bit / 64] >> (bit % 64)) & 1 == 1 {
            if remainder.is_empty() {
                remainder.push(1);
            } else {
                remainder[0] |= 1;
            }
        }
        if cmp_magnitudes(&remainder, divisor) != Ordering::Less {
            sub_magnitudes_in_place(&mut remainder, divisor);
            quotient[bit / 64] |= 1 << (bit % 64);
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
    for (index, limb) in a.iter_mut().enumerate() {
        let subtrahend = *b.get(index).unwrap_or(&0);
        let (difference, underflow_a) = limb.overflowing_sub(borrow);
        let (difference, underflow_b) = difference.overflowing_sub(subtrahend);
        borrow = u64::from(underflow_a) + u64::from(underflow_b);
        *limb = difference;
        if borrow == 0 && index + 1 >= b.len() {
            break;
        }
    }
    while a.last() == Some(&0) {
        a.pop();
    }
}

pub(super) fn short_div_rem(magnitude: &[u64], divisor: u64) -> (Vec<u64>, u64) {
    debug_assert!(divisor != 0);
    let mut quotient = magnitude.to_vec();
    let remainder = short_div_rem_in_place(&mut quotient, divisor);
    (quotient, remainder)
}

pub(super) fn short_div_rem_in_place(magnitude: &mut Vec<u64>, divisor: u64) -> u64 {
    debug_assert!(divisor != 0);
    let mut remainder = 0u128;
    let divisor = u128::from(divisor);
    for limb in magnitude.iter_mut().rev() {
        let accumulator = (remainder << 64) | u128::from(*limb);
        *limb = (accumulator / divisor) as u64;
        remainder = accumulator % divisor;
    }
    while magnitude.last() == Some(&0) {
        magnitude.pop();
    }
    remainder as u64
}
