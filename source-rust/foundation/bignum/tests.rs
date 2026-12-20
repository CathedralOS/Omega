// Unit tests for `BigInt`, `BigRational`, and `ExactFloat` arithmetic, IEEE rounding,
// canonical encoding, and inline-to-heap limb boundary transitions.

use super::{BigInt, BigRational, ExactFloat, div_rem_magnitudes};

fn big(value: i128) -> BigInt {
    BigInt::from_i128(value)
}

#[test]
fn zero_is_default_and_signless() {
    assert_eq!(BigInt::default(), BigInt::zero());
    assert_eq!(big(0), big(-0));
    assert!(!big(0).is_negative());
    assert_eq!(big(5).sub(&big(5)), BigInt::zero());
    assert!(!big(5).sub(&big(5)).is_negative());
}

#[test]
fn canonical_words_round_trip_unbounded_signed_values() {
    let wide = BigInt::from_u64(7).shl_bits(260).add(&BigInt::from_u64(19));
    for value in [BigInt::zero(), big(1), big(-1), wide.clone(), wide.negate()] {
        let decoded =
            BigInt::from_canonical_words(value.is_negative(), value.magnitude_words().to_vec())
                .expect("canonical magnitude");
        assert_eq!(decoded, value);
    }
}

#[test]
fn canonical_words_reject_alternate_zero_and_high_zero_encodings() {
    for (negative, words) in [
        (true, vec![]),
        (false, vec![0]),
        (true, vec![0]),
        (false, vec![7, 0]),
    ] {
        assert_eq!(
            BigInt::from_canonical_words(negative, words),
            Err("integer magnitude is not canonical"),
        );
    }
    assert_eq!(
        BigInt::from_canonical_words(false, vec![]),
        Ok(BigInt::zero())
    );
}

#[test]
fn ring_ops_match_i128_on_a_grid() {
    let samples: &[i128] = &[
        0,
        1,
        -1,
        2,
        -3,
        63,
        64,
        65,
        i128::from(i64::MAX),
        i128::from(i64::MIN),
        i128::from(u64::MAX),
        i128::from(u64::MAX) + 1,
        -(i128::from(u64::MAX) + 7),
        1 << 100,
    ];
    for &left_operand in samples {
        for &right_operand in samples {
            assert_eq!(
                big(left_operand).add(&big(right_operand)),
                big(left_operand + right_operand),
                "{left_operand} + {right_operand}"
            );
            assert_eq!(
                big(left_operand).sub(&big(right_operand)),
                big(left_operand - right_operand),
                "{left_operand} - {right_operand}"
            );
            if let Some(product) = left_operand.checked_mul(right_operand) {
                assert_eq!(
                    big(left_operand).mul(&big(right_operand)),
                    big(product),
                    "{left_operand} * {right_operand}"
                );
            }
            assert_eq!(
                big(left_operand).cmp(&big(right_operand)),
                left_operand.cmp(&right_operand),
                "cmp {left_operand} {right_operand}"
            );
            for (operation, expected) in [
                (
                    super::IntegerBitwiseOperation::And,
                    left_operand & right_operand,
                ),
                (
                    super::IntegerBitwiseOperation::Or,
                    left_operand | right_operand,
                ),
                (
                    super::IntegerBitwiseOperation::Xor,
                    left_operand ^ right_operand,
                ),
            ] {
                assert_eq!(
                    big(left_operand).bitwise(&big(right_operand), operation),
                    big(expected)
                );
            }
            if right_operand != 0 {
                let (quotient, remainder) = big(left_operand).div_rem(&big(right_operand)).unwrap();
                assert_eq!(
                    quotient,
                    big(left_operand / right_operand),
                    "{left_operand} / {right_operand}"
                );
                assert_eq!(
                    remainder,
                    big(left_operand % right_operand),
                    "{left_operand} % {right_operand}"
                );
            }
        }
        for amount in [0, 1, 63, 64, 65, 100, 127] {
            assert_eq!(
                big(left_operand).shr_bits(amount),
                big(left_operand >> amount)
            );
        }
    }
    let wide_integer = big(1).shl_bits(257).add(&big(17));
    assert_eq!(wide_integer.shr_bits(257), big(1));
    assert_eq!(wide_integer.negate().shr_bits(257), big(-2));
    assert_eq!(
        wide_integer.bitwise(&big(-1), super::IntegerBitwiseOperation::And),
        wide_integer
    );
    assert_eq!(big(i128::MIN).to_i128(), Some(i128::MIN));
    assert_eq!(big(i128::MAX).to_i128(), Some(i128::MAX));
    assert_eq!(wide_integer.to_i128(), None);
}

#[test]
fn division_by_zero_is_none() {
    assert!(big(42).div_rem(&big(0)).is_none());
}

#[test]
fn multi_limb_mul_div_round_trips() {
    let left_factor = big((1 << 100) + 7);
    let right_factor = big((1 << 90) + 13);
    let product = left_factor.mul(&right_factor);
    let (quotient, remainder) = product.div_rem(&left_factor).unwrap();
    assert_eq!(quotient, right_factor);
    assert!(remainder.is_zero());
    let (quotient, remainder) = product.div_rem(&right_factor).unwrap();
    assert_eq!(quotient, left_factor);
    assert!(remainder.is_zero());
}

#[test]
fn gcd_is_euclid() {
    assert_eq!(big(12).gcd(&big(18)), big(6));
    assert_eq!(big(-12).gcd(&big(18)), big(6));
    assert_eq!(big(0).gcd(&big(0)), big(0));
    assert_eq!(big(0).gcd(&big(5)), big(5));
    let a = big(1 << 100);
    assert_eq!(a.gcd(&big(1 << 60)), big(1 << 60));
}

#[test]
fn display_and_parse_round_trip() {
    let decimal_inputs = [
        "0",
        "1",
        "-1",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551615",
        "18446744073709551616",
        "-340282366920938463463374607431768211456",
        "10000000000000000000000000000000000000000000000000000000001",
    ];
    for decimal_text in decimal_inputs {
        let parsed_integer = BigInt::from_decimal_str(decimal_text).unwrap();
        assert_eq!(
            parsed_integer.to_string(),
            decimal_text,
            "round trip {decimal_text}"
        );
    }
    assert!(BigInt::from_decimal_str("").is_none());
    assert!(BigInt::from_decimal_str("-").is_none());
    assert!(BigInt::from_decimal_str("12x3").is_none());
    assert_eq!(
        BigInt::from_decimal_str("18446744073709551615").unwrap(),
        BigInt::from_u64(u64::MAX)
    );
    assert_eq!(
        BigInt::from_str_radix("ffffffffffffffff", 16).unwrap(),
        BigInt::from_u64(u64::MAX)
    );
    assert_eq!(
        BigInt::from_str_radix("-ff", 16).unwrap(),
        BigInt::from_i64(-255)
    );
    assert_eq!(
        BigInt::from_str_radix("10000000000000000", 16).unwrap(),
        BigInt::from_u128(1u128 << 64)
    );
    assert_eq!(
        BigInt::from_str_radix("777", 8).unwrap(),
        BigInt::from_i64(0o777)
    );
    assert_eq!(
        BigInt::from_str_radix("1010", 2).unwrap(),
        BigInt::from_i64(10)
    );
    assert!(BigInt::from_str_radix("f", 8).is_none());
}

#[test]
fn narrowing_conversions_are_exact() {
    assert_eq!(big(i128::from(i64::MAX)).to_i64(), Some(i64::MAX));
    assert_eq!(big(i128::from(i64::MIN)).to_i64(), Some(i64::MIN));
    assert_eq!(big(i128::from(i64::MAX) + 1).to_i64(), None);
    assert_eq!(big(i128::from(i64::MIN) - 1).to_i64(), None);
    assert_eq!(big(i128::from(u64::MAX)).to_u64(), Some(u64::MAX));
    assert_eq!(big(i128::from(u64::MAX) + 1).to_u64(), None);
    assert_eq!(big(-1).to_u64(), None);
    assert_eq!(big(0).to_u64(), Some(0));
}

#[test]
fn rational_exact_integer_conversion_requires_complete_cancellation() {
    let seven = BigRational::from_integer(BigInt::from_u64(7));
    let two = BigRational::from_integer(BigInt::from_u64(2));
    let quotient = seven.div(&two).unwrap();
    assert_eq!(quotient.to_integer_exact(), None);
    assert_eq!(quotient.to_string(), "7/2");
    assert_eq!(
        quotient.mul(&two).to_integer_exact(),
        Some(BigInt::from_u64(7))
    );
    assert_eq!(
        quotient.add(&quotient).to_integer_exact(),
        Some(BigInt::from_u64(7))
    );
    assert_eq!(
        quotient.sub(&quotient).to_integer_exact(),
        Some(BigInt::zero())
    );
    assert_eq!(quotient.negate().to_integer_exact(), None);
    assert_eq!(
        quotient.negate().mul(&two).to_integer_exact(),
        Some(BigInt::from_i64(-7))
    );
    assert!(seven.div(&BigRational::zero()).is_none());
}

#[test]
fn rational_display_normalizes_fraction_sign_and_zero() {
    for (numerator, denominator, expected) in [
        (6, 8, "3/4"),
        (-6, 8, "-3/4"),
        (6, -8, "-3/4"),
        (-6, -8, "3/4"),
        (-8, 2, "-4"),
        (8, -2, "-4"),
        (0, -2, "0"),
    ] {
        let value = BigRational::from_integer(BigInt::from_i64(numerator))
            .div(&BigRational::from_integer(BigInt::from_i64(denominator)))
            .unwrap();
        assert_eq!(value.to_string(), expected);
    }
    let negative_zero = BigRational::from_decimal_str("-0.000").unwrap();
    assert_eq!(negative_zero.to_string(), "0");
    assert_eq!(negative_zero.to_integer_exact(), Some(BigInt::zero()));
    assert_eq!(
        BigRational::from_decimal_str("1.2500").unwrap().to_string(),
        "5/4"
    );
}

#[test]
fn rational_exact_conversion_and_display_preserve_unbounded_values() {
    let huge = BigInt::from_u64(1).shl_bits(256).add(&BigInt::from_u64(1));
    let whole = BigRational::from_integer(huge.clone());
    assert_eq!(whole.to_integer_exact(), Some(huge.clone()));
    assert_eq!(whole.to_string(), huge.to_string());
    let fraction = BigRational::from_integer(huge.mul(&BigInt::from_u64(7)))
        .div(&BigRational::from_integer(BigInt::from_u64(21)))
        .unwrap();
    assert_eq!(fraction.to_integer_exact(), None);
    assert_eq!(fraction.to_string(), format!("{huge}/3"));
    let cancelled = fraction.mul(&BigRational::from_integer(BigInt::from_u64(3)));
    assert_eq!(cancelled.to_integer_exact(), Some(huge.clone()));
    assert_eq!(cancelled.negate().to_integer_exact(), Some(huge.negate()));
    assert_eq!(cancelled.negate().to_string(), format!("-{huge}"));
}

#[test]
fn rational_decimal_arithmetic_stays_exact_until_rounding() {
    let one_tenth = BigRational::from_decimal_str("0.1").unwrap();
    let two_tenths = BigRational::from_decimal_str("0.2").unwrap();
    let exact = one_tenth.add(&two_tenths);
    assert_eq!(exact.to_f64().to_bits(), 0.3f64.to_bits());
    assert_ne!((0.1f64 + 0.2f64).to_bits(), 0.3f64.to_bits());

    let quotient = BigRational::from_decimal_str("1")
        .unwrap()
        .div(&BigRational::from_decimal_str("3").unwrap())
        .unwrap();
    assert_eq!(quotient.to_f32().to_bits(), (1.0f32 / 3.0).to_bits());
}

#[test]
fn rational_rounds_directly_to_binary32_with_ties_to_even() {
    let witness = BigRational::from_decimal_str("8388609.499999999999999").unwrap();
    assert_eq!(witness.to_f32().to_bits(), 0x4b00_0001);

    let halfway = BigRational::from_decimal_str("1.000000059604644775390625").unwrap();
    assert_eq!(halfway.to_f32().to_bits(), 1.0f32.to_bits());
    let above =
        BigRational::from_decimal_str("1.0000000596046447753906250000000000000000000000001")
            .unwrap();
    assert_eq!(above.to_f32().to_bits(), 1.0f32.to_bits() + 1);
}

#[test]
fn rational_ieee_conversion_handles_zero_subnormal_and_overflow() {
    assert_eq!(
        BigRational::from_decimal_str("-0.0")
            .unwrap()
            .to_f32()
            .to_bits(),
        1 << 31
    );
    assert_eq!(
        BigRational::from_decimal_str("1e-50").unwrap().to_f32(),
        0.0
    );
    assert_eq!(
        BigRational::from_decimal_str(
            "1.401298464324817070923729583289916131280261941876515771757068283e-45",
        )
        .unwrap()
        .to_f32()
        .to_bits(),
        1
    );
    assert!(
        BigRational::from_decimal_str("1e100")
            .unwrap()
            .to_f32()
            .is_infinite()
    );
    assert!(
        BigRational::from_decimal_str("1e400")
            .unwrap()
            .to_f64()
            .is_infinite()
    );
}

#[test]
fn exact_float_arithmetic_produces_specials_at_landing() {
    let zero = ExactFloat::from_decimal_str("0.0").unwrap();
    let negative_zero = ExactFloat::from_decimal_str("-0.0").unwrap();
    let one = ExactFloat::from_decimal_str("1.0").unwrap();
    assert!(zero.div(&zero).to_f64().is_nan());
    assert_eq!(one.div(&zero).to_f32(), f32::INFINITY);
    assert_eq!(one.div(&negative_zero).to_f32(), f32::NEG_INFINITY);
    assert!(
        one.div(&zero)
            .add(&one.div(&negative_zero))
            .to_f64()
            .is_nan()
    );
    assert_eq!(
        zero.div(&one.div(&zero)).to_f32().to_bits(),
        0.0f32.to_bits()
    );
}

#[test]
fn rational_decimal_rounding_matches_rust_parsers_on_a_grid() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..2_000 {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let whole = seed % 10_000_000_000;
        seed = seed.rotate_left(17) ^ 0xa076_1d64_78bd_642f;
        let fraction = seed % 1_000_000_000;
        let exponent = (seed.rotate_left(11) % 241) as i32 - 120;
        let sign = if seed & 1 == 0 { "" } else { "-" };
        let text = format!("{sign}{whole}.{fraction:09}e{exponent}");
        let exact = BigRational::from_decimal_str(&text).unwrap();
        assert_eq!(
            exact.clone().to_f32().to_bits(),
            text.parse::<f32>().unwrap().to_bits(),
            "binary32 rounding for {text}"
        );
        assert_eq!(
            exact.to_f64().to_bits(),
            text.parse::<f64>().unwrap().to_bits(),
            "binary64 rounding for {text}"
        );
    }
}

#[test]
fn dyadic_division_and_gcd_match_generic_long_division_across_limb_edges() {
    for divisor_exponent in [0, 1, 31, 63, 64, 65, 127, 128, 1024, 1074] {
        let divisor = BigInt::from_u64(1).shl_bits(divisor_exponent);
        for numerator in [
            BigInt::zero(),
            BigInt::from_u64(19),
            divisor.sub(&BigInt::from_u64(1)),
            divisor.add(&BigInt::from_u64(1)),
            BigInt::from_u64(53).shl_bits(1100),
        ] {
            for left in [numerator.clone(), numerator.negate()] {
                for right in [divisor.clone(), divisor.negate()] {
                    let (quotient_magnitude, remainder_magnitude) =
                        div_rem_magnitudes(&left.magnitude, &right.magnitude);
                    let expected = (
                        BigInt {
                            negative: left.negative != right.negative,
                            magnitude: quotient_magnitude,
                        }
                        .normalized(),
                        BigInt {
                            negative: left.negative,
                            magnitude: remainder_magnitude,
                        }
                        .normalized(),
                    );
                    assert_eq!(left.div_rem(&right), Some(expected));
                    let mut dividend = left.abs();
                    let mut divisor_in_step = right.abs();
                    while !divisor_in_step.is_zero() {
                        let (_, remainder_magnitude) =
                            div_rem_magnitudes(&dividend.magnitude, &divisor_in_step.magnitude);
                        dividend = divisor_in_step;
                        divisor_in_step = BigInt {
                            negative: false,
                            magnitude: remainder_magnitude,
                        }
                        .normalized();
                    }
                    assert_eq!(left.gcd(&right), dividend);
                    assert_eq!(right.gcd(&left), dividend);
                }
            }
        }
    }
}

#[test]
fn multi_limb_tail_propagation_shifts_pow10_and_same_den_rationals() {
    // Carry propagation across multiple limbs + early-exit tail copy.
    let all_ones_3 =
        BigInt::from_canonical_words(false, vec![u64::MAX, u64::MAX, u64::MAX]).unwrap();
    let carry_sum = all_ones_3.add(&BigInt::from_u64(1));
    assert_eq!(carry_sum, BigInt::from_u64(1).shl_bits(192));
    assert_eq!(carry_sum.sub(&BigInt::from_u64(1)), all_ones_3);

    // Partial carry stopping before the top limbs (exercises tail extend_from_slice).
    let with_tail = BigInt::from_canonical_words(false, vec![u64::MAX, 5, 9, 13]).unwrap();
    assert_eq!(
        with_tail.add(&BigInt::from_u64(1)).magnitude_words(),
        &[0, 6, 9, 13]
    );
    let borrow_tail = BigInt::from_canonical_words(false, vec![0, 6, 9, 13]).unwrap();
    assert_eq!(
        borrow_tail.sub(&BigInt::from_u64(1)).magnitude_words(),
        &[u64::MAX, 5, 9, 13]
    );

    // Asymmetric multi-limb multiply and exact quotient length division.
    let small = BigInt::from_canonical_words(false, vec![0xdead_beef_cafe_babe, 3]).unwrap();
    let wide = BigInt::from_canonical_words(
        false,
        vec![0x1111_2222_3333_4444, 0, u64::MAX, 0x8000_0000_0000_0001],
    )
    .unwrap();
    let prod_lr = small.mul(&wide);
    let prod_rl = wide.mul(&small);
    assert_eq!(prod_lr, prod_rl);
    let (q, r) = prod_lr.div_rem(&small).unwrap();
    assert_eq!(q, wide);
    assert!(r.is_zero());
    let (q2, r2) = prod_lr.div_rem(&wide).unwrap();
    assert_eq!(q2, small);
    assert!(r2.is_zero());

    // Word-aligned shifts and pow10 lookup boundary (0..=25).
    assert_eq!(wide.shl_bits(128).shr_bits(128), wide);
    assert_eq!(wide.negate().shl_bits(64).shr_bits(64), wide.negate());
    let mut expected_pow10 = BigInt::from_u64(1);
    let ten = BigInt::from_u64(10);
    for exp in 0..=25 {
        assert_eq!(super::pow10(exp), expected_pow10, "10^{exp}");
        expected_pow10 = expected_pow10.mul(&ten);
    }

    // BigRational same-denominator, sign, and zero fast paths.
    let q1 = BigRational::new(BigInt::from_i64(3), BigInt::from_i64(8)).unwrap();
    let q2 = BigRational::new(BigInt::from_i64(5), BigInt::from_i64(8)).unwrap();
    assert_eq!(q1.cmp_value(&q2), std::cmp::Ordering::Less);
    assert_eq!(q2.cmp_value(&q1), std::cmp::Ordering::Greater);
    assert_eq!(q1.add(&q2), BigRational::from_integer(BigInt::from_i64(1)));
    assert_eq!(
        q2.sub(&q1),
        BigRational::new(BigInt::from_i64(1), BigInt::from_i64(4)).unwrap()
    );
    assert_eq!(q1.negate().cmp_value(&q2), std::cmp::Ordering::Less);
    assert_eq!(BigRational::zero().add(&q1), q1);
    assert_eq!(q1.add(&BigRational::zero()), q1);
    assert_eq!(BigRational::zero().sub(&q1), q1.negate());
    let neg_zero_prod = BigRational::signed_zero(true).mul(&q1);
    assert!(neg_zero_prod.is_zero() && neg_zero_prod.is_negative());
}

#[test]
fn knuth_multi_limb_division_handles_add_back_q_hat_saturation_and_grid() {
    // 1. Trigger Knuth Algorithm D step D6 (add-back): v = [B-1, 0, B/2] (shift=0),
    // u = (B-1)*v - 2 has q_hat = B-1 with r_hat = 0 and v_lo = 0, so D3 does not
    // decrement q_hat and D4 underflows by 2, exercising D6 add-back.
    let v_addback = BigInt::from_canonical_words(false, vec![u64::MAX, 0, 1u64 << 63]).unwrap();
    let u_addback = v_addback
        .mul(&BigInt::from_u64(u64::MAX))
        .sub(&BigInt::from_u64(2));
    let (q, r) = u_addback.div_rem(&v_addback).unwrap();
    assert_eq!(q, BigInt::from_u64(u64::MAX - 1));
    assert_eq!(r, v_addback.sub(&BigInt::from_u64(2)));
    assert_eq!(q.mul(&v_addback).add(&r), u_addback);

    // 2. Trigger u_hi == v_hi (q_hat saturates to u64::MAX) both with shift=0 and shift>0.
    for divisor_limbs in [
        vec![1, u64::MAX, 1u64 << 63],
        vec![u64::MAX, u64::MAX, 1],
        vec![0, 0, 1u64 << 63],
        vec![0x1234, 0x5678, 0x9abc, 1],
    ] {
        let divisor = BigInt::from_canonical_words(false, divisor_limbs).unwrap();
        let dividend = divisor
            .shl_bits(64)
            .sub(&BigInt::from_u64(1))
            .add(&BigInt::from_u64(0));
        let (q, r) = dividend.div_rem(&divisor).unwrap();
        assert_eq!(q.mul(&divisor).add(&r), dividend);
        assert!(r < divisor);
    }

    // 3. Deterministic multi-limb grid across shift=0..63, 2..6 divisor limbs, 2..10 dividend limbs.
    let mut seed = 0x517c_c1b7_2722_0a95u64;
    let mut next_u64 = || {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        seed ^ (seed >> 29)
    };
    for case_index in 0..400usize {
        let divisor_len = 2 + (case_index % 5);
        let dividend_len = divisor_len + (case_index % 6);
        let mut divisor_limbs = Vec::with_capacity(divisor_len);
        for _ in 0..divisor_len - 1 {
            divisor_limbs.push(next_u64());
        }
        let top_shift = (case_index % 64) as u32;
        let top_limb = (next_u64() >> top_shift).max(1);
        divisor_limbs.push(top_limb);

        let mut dividend_limbs = Vec::with_capacity(dividend_len);
        for _ in 0..dividend_len - 1 {
            dividend_limbs.push(next_u64());
        }
        dividend_limbs.push(next_u64().max(1));

        let (q_limbs, r_limbs) = div_rem_magnitudes(&dividend_limbs, &divisor_limbs);
        assert_ne!(q_limbs.last(), Some(&0));
        assert_ne!(r_limbs.last(), Some(&0));
        let dividend = BigInt::from_canonical_words(false, dividend_limbs).unwrap();
        let divisor = BigInt::from_canonical_words(false, divisor_limbs).unwrap();
        let q = BigInt::from_canonical_words(false, q_limbs.to_vec()).unwrap();
        let r = BigInt::from_canonical_words(false, r_limbs.to_vec()).unwrap();
        assert_eq!(q.mul(&divisor).add(&r), dividend, "case {case_index}");
        assert!(r < divisor, "case {case_index} remainder not smaller");
    }

    // 4. Verify pow10 across the u64 (0..=19), u128 (20..=38), and multi-block (>= 39) boundaries.
    let mut expected = BigInt::from_u64(1);
    let ten = BigInt::from_u64(10);
    for exp in 0..=85 {
        assert_eq!(super::pow10(exp), expected, "pow10({exp})");
        expected = expected.mul(&ten);
    }
    let pow308 = super::pow10(308);
    assert_eq!(pow308.to_string(), format!("1{}", "0".repeat(308)));

    // 5. Verify Knuth division across borrowed (shift=0), inline (n <= 8), and heap (n > 8) divisor paths.
    for (divisor_len, top_limb) in [
        (3usize, 1u64 << 63),      // borrowed (shift == 0)
        (8usize, 0x0012_3456u64),  // inline stack ceiling (n == 8, shift > 0)
        (10usize, 0x0000_0007u64), // heap spill (n > 8, shift > 0)
        (11usize, u64::MAX),       // heap-sized but borrowed (shift == 0)
    ] {
        let mut divisor_limbs = vec![0x9e37_79b9_7f4a_7c15u64; divisor_len - 1];
        divisor_limbs.push(top_limb);
        let mut dividend_limbs = vec![0x517c_c1b7_2722_0a95u64; divisor_len + 4];
        dividend_limbs.push(0x0fed_cba9_8765_4321u64);
        let (q_limbs, r_limbs) = div_rem_magnitudes(&dividend_limbs, &divisor_limbs);
        let dividend = BigInt::from_canonical_words(false, dividend_limbs).unwrap();
        let divisor = BigInt::from_canonical_words(false, divisor_limbs).unwrap();
        let q = BigInt::from_canonical_words(false, q_limbs.to_vec()).unwrap();
        let r = BigInt::from_canonical_words(false, r_limbs.to_vec()).unwrap();
        assert_eq!(q.mul(&divisor).add(&r), dividend);
        assert!(r < divisor);
    }
}

#[test]
fn rational_unit_den_cross_cancel_and_trailing_zero_decimal_fast_paths() {
    // Huge-exponent zeros must short-circuit without constructing pow10(1_000_000).
    let pos_zero = BigRational::from_decimal_str("0.000e-1000000").unwrap();
    assert!(pos_zero.is_zero() && !pos_zero.is_negative());
    let neg_zero = BigRational::from_decimal_str("-0.000e+1000000").unwrap();
    assert!(neg_zero.is_zero() && neg_zero.is_negative());

    // Trailing fractional and whole zeros cancel with fractional places before pow10/gcd.
    assert_eq!(
        BigRational::from_decimal_str("12.500000e-1").unwrap(),
        BigRational::new(BigInt::from_i64(5), BigInt::from_i64(4)).unwrap()
    );
    assert_eq!(
        BigRational::from_decimal_str("12000e-5").unwrap(),
        BigRational::new(BigInt::from_i64(3), BigInt::from_i64(25)).unwrap()
    );
    assert_eq!(
        BigRational::from_decimal_str("12.500e+1").unwrap(),
        BigRational::from_integer(BigInt::from_i64(125))
    );

    // Unit-denominator add/sub fast paths.
    let int_val = BigRational::from_integer(BigInt::from_i64(-3));
    let frac = BigRational::new(BigInt::from_i64(5), BigInt::from_i64(7)).unwrap();
    assert_eq!(
        int_val.add(&frac),
        BigRational::new(BigInt::from_i64(-16), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        frac.add(&int_val),
        BigRational::new(BigInt::from_i64(-16), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        int_val.sub(&frac),
        BigRational::new(BigInt::from_i64(-26), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        frac.sub(&int_val),
        BigRational::new(BigInt::from_i64(26), BigInt::from_i64(7)).unwrap()
    );

    // Cross-cancelled mul & div keep exact reduced form and signed zeros.
    let a = BigRational::new(BigInt::from_i64(-14), BigInt::from_i64(15)).unwrap();
    let b = BigRational::new(BigInt::from_i64(25), BigInt::from_i64(21)).unwrap();
    assert_eq!(
        a.mul(&b),
        BigRational::new(BigInt::from_i64(-10), BigInt::from_i64(9)).unwrap()
    );
    assert_eq!(
        a.div(&b).unwrap(),
        BigRational::new(BigInt::from_i64(-98), BigInt::from_i64(125)).unwrap()
    );
    let neg_div_zero = BigRational::from_decimal_str("-0.0")
        .unwrap()
        .div(&a)
        .unwrap();
    assert!(neg_div_zero.is_zero() && !neg_div_zero.is_negative());

    // BigInt div_rem zero / +-1 and single-limb non-negative bitwise fast paths.
    let big = BigInt::from_i64(-42);
    assert_eq!(
        BigInt::zero().div_rem(&big),
        Some((BigInt::zero(), BigInt::zero()))
    );
    assert_eq!(
        big.div_rem(&BigInt::from_i64(1)),
        Some((big.clone(), BigInt::zero()))
    );
    assert_eq!(
        big.div_rem(&BigInt::from_i64(-1)),
        Some((BigInt::from_i64(42), BigInt::zero()))
    );
    assert_eq!(
        BigInt::from_u64(0b1100).bitwise(
            &BigInt::from_u64(0b1010),
            crate::IntegerBitwiseOperation::Xor
        ),
        BigInt::from_u64(0b0110)
    );

    // 1xN multiplication, power-of-two multi-limb limb division, and equal-magnitude division.
    let wide = BigInt::from_u128(0x1234_5678_9abc_def0_fedc_ba98_7654_3211).shl_bits(64);
    assert_eq!(wide.mul(&BigInt::from_u64(1)), wide);
    assert_eq!(BigInt::from_u64(1).mul(&wide), wide);
    let scaled = wide.mul(&BigInt::from_u64(7));
    assert_eq!(
        scaled.div_rem(&BigInt::from_u64(7)),
        Some((wide.clone(), BigInt::zero()))
    );
    let pow2_div = BigInt::from_u64(1u64 << 13);
    let with_rem = wide.add(&BigInt::from_u64(1234));
    let (q_pow2, r_pow2) = with_rem.div_rem(&pow2_div).unwrap();
    assert_eq!(r_pow2, BigInt::from_u64(1234));
    assert_eq!(q_pow2.mul(&pow2_div).add(&r_pow2), with_rem);
    let high_bit = BigInt::from_u64(1u64 << 63);
    let (q_hi, r_hi) = with_rem.div_rem(&high_bit).unwrap();
    assert_eq!(q_hi.mul(&high_bit).add(&r_hi), with_rem);
    assert!(r_hi < high_bit);
}

#[test]
fn knuth_rational_add_sub_zero_cmp_and_nonnegative_shr_fast_paths() {
    // Coprime denominators (g == 1): 2/3 + 3/5 = 19/15, 2/3 - 3/5 = 1/15.
    let two_thirds = BigRational::new(BigInt::from_i64(2), BigInt::from_i64(3)).unwrap();
    let three_fifths = BigRational::new(BigInt::from_i64(3), BigInt::from_i64(5)).unwrap();
    assert_eq!(
        two_thirds.add(&three_fifths),
        BigRational::new(BigInt::from_i64(19), BigInt::from_i64(15)).unwrap()
    );
    assert_eq!(
        two_thirds.sub(&three_fifths),
        BigRational::new(BigInt::from_i64(1), BigInt::from_i64(15)).unwrap()
    );

    // Shared denominator factor with g2 > 1: 1/6 + 1/10 = 4/15; 1/6 - 1/15 = 1/10.
    let one_sixth = BigRational::new(BigInt::from_i64(1), BigInt::from_i64(6)).unwrap();
    let one_tenth = BigRational::new(BigInt::from_i64(1), BigInt::from_i64(10)).unwrap();
    let one_fifteenth = BigRational::new(BigInt::from_i64(1), BigInt::from_i64(15)).unwrap();
    assert_eq!(
        one_sixth.add(&one_tenth),
        BigRational::new(BigInt::from_i64(4), BigInt::from_i64(15)).unwrap()
    );
    assert_eq!(one_sixth.sub(&one_fifteenth), one_tenth);

    // Shared denominator factor with g2 == 1: 1/12 + 5/18 = 13/36.
    let one_twelfth = BigRational::new(BigInt::from_i64(1), BigInt::from_i64(12)).unwrap();
    let five_eighteenths = BigRational::new(BigInt::from_i64(5), BigInt::from_i64(18)).unwrap();
    assert_eq!(
        one_twelfth.add(&five_eighteenths),
        BigRational::new(BigInt::from_i64(13), BigInt::from_i64(36)).unwrap()
    );

    // Exact cancellation to zero across shared factors: -1/6 + 1/6 and 2/6 via 1/10 + (-1/10).
    let neg_one_sixth = one_sixth.negate();
    assert_eq!(one_sixth.add(&neg_one_sixth), BigRational::zero());
    assert_eq!(one_sixth.sub(&one_sixth), BigRational::zero());

    // Large power-of-two shared denominators avoid forming d1 * d2.
    let p60 = BigInt::from_u64(1).shl_bits(60);
    let p80 = BigInt::from_u64(1).shl_bits(80);
    let r60 = BigRational::new(BigInt::from_i64(1), p60).unwrap();
    let r80 = BigRational::new(BigInt::from_i64(1), p80.clone()).unwrap();
    let sum_p = r60.add(&r80);
    assert_eq!(sum_p.numerator(), &BigInt::from_u64((1u64 << 20) + 1));
    assert_eq!(sum_p.denominator(), &p80);

    // Zero & opposite-sign cmp_value fast paths.
    assert_eq!(
        BigRational::zero().cmp_value(&one_sixth),
        std::cmp::Ordering::Less
    );
    assert_eq!(
        BigRational::zero().cmp_value(&neg_one_sixth),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        one_sixth.cmp_value(&BigRational::zero()),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        neg_one_sixth.cmp_value(&BigRational::zero()),
        std::cmp::Ordering::Less
    );

    // Non-negative and negative shr_bits across whole-limb and intra-limb boundaries.
    let pos_multi = BigInt::from_u128(0x0001_0000_0000_0000_0000_0000_0000_00ff).shl_bits(64);
    assert_eq!(
        pos_multi.shr_bits(72),
        BigInt::from_u128(0x0001_0000_0000_0000_0000_0000_0000_00ff >> 8)
    );
    let neg_multi = pos_multi.negate();
    assert_eq!(
        neg_multi.shr_bits(72),
        BigInt::from_u128((0x0001_0000_0000_0000_0000_0000_0000_00ff >> 8) + 1).negate()
    );
}

#[test]
fn radix_parsing_packs_power_of_two_limbs_and_chunks_general_bases() {
    // Hexadecimal multi-limb parsing across 1, 2, and 3 limbs (mixed case + leading zeros).
    let hex_3limb = BigInt::from_str_radix("0000123456789abcdef0FEDCBA9876543210a", 16).unwrap();
    let expected_hex =
        BigInt::from_canonical_words(false, vec![0xedcba987_6543210a, 0x23456789_abcdef0f, 0x1])
            .unwrap();
    assert_eq!(hex_3limb, expected_hex);
    assert_eq!(BigInt::from_str_radix("-0000", 16).unwrap(), BigInt::zero());
    assert_eq!(BigInt::from_str_radix("0000g", 16), None);

    // Binary multi-limb parsing across > 128 bits.
    let bin_str = format!("0001{}101", "0".repeat(127));
    let bin_val = BigInt::from_str_radix(&bin_str, 2).unwrap();
    assert_eq!(
        bin_val,
        BigInt::from_u64(1).shl_bits(130).add(&BigInt::from_u64(5))
    );
    assert_eq!(
        BigInt::from_str_radix("-1010", 2).unwrap(),
        BigInt::from_i64(-10)
    );
    assert_eq!(BigInt::from_str_radix("0102", 2), None);

    // General radix (base 8 and base 36) single-limb & multi-limb chunked parsing.
    assert_eq!(
        BigInt::from_str_radix("777", 8).unwrap(),
        BigInt::from_u64(511)
    );
    let b36_large = BigInt::from_str_radix("zzzzzzzzzzzzzzzzzzzzzzzz", 36).unwrap();
    let expected_b36 = BigInt::from_u64(36)
        .mul(&BigInt::from_u64(36))
        .mul(&BigInt::from_u64(36));
    let expected_b36 = expected_b36.mul(&expected_b36); // 36^6
    let expected_b36 = expected_b36.mul(&expected_b36); // 36^12
    let expected_b36 = expected_b36.mul(&expected_b36).sub(&BigInt::from_u64(1)); // 36^24 - 1
    assert_eq!(b36_large, expected_b36);
    assert_eq!(BigInt::from_str_radix("10", 1), None);
    assert_eq!(BigInt::from_str_radix("10", 37), None);
}

#[test]
fn rational_cmp_fast_paths_and_negative_ieee_rounding_match_exact_arithmetic() {
    // Single-limb u128 cross-multiply fast path (including near-u64::MAX operands and negatives).
    let max_over_m1 =
        BigRational::new(BigInt::from_u64(u64::MAX), BigInt::from_u64(u64::MAX - 1)).unwrap();
    let m1_over_m2 = BigRational::new(
        BigInt::from_u64(u64::MAX - 1),
        BigInt::from_u64(u64::MAX - 2),
    )
    .unwrap();
    assert_eq!(max_over_m1.cmp_value(&m1_over_m2), std::cmp::Ordering::Less);
    assert_eq!(
        max_over_m1.negate().cmp_value(&m1_over_m2.negate()),
        std::cmp::Ordering::Greater
    );

    // Multi-limb O(1) bit-length fast reject (separated by >= 2 bits) and exact 1-bit boundary.
    let big_a = BigRational::new(
        BigInt::from_u64(3).shl_bits(120),
        BigInt::from_u64(5).shl_bits(60).add(&BigInt::from_u64(1)),
    )
    .unwrap();
    let big_b = BigRational::new(
        BigInt::from_u64(3).shl_bits(125),
        BigInt::from_u64(5).shl_bits(60).add(&BigInt::from_u64(3)),
    )
    .unwrap();
    assert_eq!(big_a.cmp_value(&big_b), std::cmp::Ordering::Less);
    assert_eq!(big_b.cmp_value(&big_a), std::cmp::Ordering::Greater);
    assert_eq!(
        big_a.negate().cmp_value(&big_b.negate()),
        std::cmp::Ordering::Greater
    );

    // Adjacent bit-length boundary where left_bits + 1 == right_bits yet left > right:
    // (3*2^70 / 2*2^70) vs (4*2^70 / 3*2^70) => 9/6 > 8/6 with bit lengths (72+72)=144 vs (73+72)=145.
    let near_left = BigRational::new(
        BigInt::from_u64(3).shl_bits(70).add(&BigInt::from_u64(1)),
        BigInt::from_u64(2).shl_bits(70).add(&BigInt::from_u64(1)),
    )
    .unwrap();
    let near_right = BigRational::new(
        BigInt::from_u64(4).shl_bits(70).add(&BigInt::from_u64(1)),
        BigInt::from_u64(3).shl_bits(70).add(&BigInt::from_u64(1)),
    )
    .unwrap();
    assert_eq!(
        near_left.cmp_value(&near_right),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        near_left.negate().cmp_value(&near_right.negate()),
        std::cmp::Ordering::Less
    );

    // Negative IEEE rounding without abs-clone (shift == 0 exact integer, power-of-two, general denominator).
    let exact_neg = BigRational::from_integer(BigInt::from_i64(-(1i64 << 52) - 3));
    assert_eq!(
        exact_neg
            .to_f64_with_rounding(super::IeeeRounding::NearestTiesToEven)
            .to_bits(),
        (-((1i64 << 52) as f64 + 3.0)).to_bits()
    );
    let neg_third = BigRational::new(BigInt::from_i64(-1), BigInt::from_i64(3)).unwrap();
    assert_eq!(
        neg_third
            .to_f64_with_rounding(super::IeeeRounding::NearestTiesToEven)
            .to_bits(),
        (-1.0_f64 / 3.0_f64).to_bits()
    );
    assert_eq!(
        neg_third
            .to_f64_with_rounding(super::IeeeRounding::TowardNegative)
            .to_bits(),
        f64::from_bits((-1.0_f64 / 3.0_f64).to_bits() + 1).to_bits()
    );
    assert_eq!(
        neg_third
            .to_f64_with_rounding(super::IeeeRounding::TowardPositive)
            .to_bits(),
        (-1.0_f64 / 3.0_f64).to_bits()
    );
}

#[test]
fn inline_16_limb_fast_path_and_transparent_heap_spill_boundaries() {
    use super::magnitudes::INLINE_LIMBS;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    let hash_of = |value: &BigInt| {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    };

    // Exact 16-limb (1024-bit) maximum: 2^1024 - 1 stays inline.
    let max_inline = BigInt::from_canonical_words(false, vec![u64::MAX; INLINE_LIMBS]).unwrap();
    assert!(max_inline.is_inline());
    assert_eq!(max_inline.bit_length(), 1024);
    assert_eq!(max_inline.magnitude_words().len(), INLINE_LIMBS);

    // 2^1024 - 1 + 1 = 2^1024 transparently spills to 17 limbs (heap).
    let min_heap = max_inline.add(&BigInt::from_u64(1));
    assert!(!min_heap.is_inline());
    assert_eq!(min_heap.bit_length(), 1025);
    assert_eq!(min_heap.magnitude_words().len(), INLINE_LIMBS + 1);
    assert_eq!(min_heap, BigInt::from_u64(1).shl_bits(1024));

    // Subtracting 1 demotes back to inline and preserves exact equality & hash.
    let demoted = min_heap.sub(&BigInt::from_u64(1));
    assert!(demoted.is_inline());
    assert_eq!(demoted, max_inline);
    assert_eq!(hash_of(&demoted), hash_of(&max_inline));

    // Shift left across 1024 bits spills; shift right back demotes to inline.
    let shifted_up = BigInt::from_u64(1).shl_bits(1023);
    assert!(shifted_up.is_inline());
    let shifted_spill = shifted_up.shl_bits(1);
    assert!(!shifted_spill.is_inline());
    assert_eq!(shifted_spill, min_heap);
    let shifted_back = shifted_spill.shr_bits(1);
    assert!(shifted_back.is_inline());
    assert_eq!(shifted_back, shifted_up);

    // Negative shift right across boundary demotes cleanly.
    let neg_spill = min_heap.negate();
    assert!(!neg_spill.is_inline());
    let neg_demoted = neg_spill.shr_bits(1);
    assert!(neg_demoted.is_inline());
    assert_eq!(neg_demoted, shifted_up.negate());

    // Multiplication: 8 limbs * 8 limbs = 16 limbs (stays inline);
    // 8 limbs * 9 limbs = 17 limbs (spills to heap); dividing back demotes to inline.
    let eight_limb = BigInt::from_canonical_words(false, vec![u64::MAX; 8]).unwrap();
    assert!(eight_limb.is_inline());
    let prod_16 = eight_limb.mul(&eight_limb);
    assert!(prod_16.is_inline());
    assert_eq!(prod_16.magnitude_words().len(), 16);

    let nine_limb = BigInt::from_canonical_words(false, vec![u64::MAX; 9]).unwrap();
    assert!(nine_limb.is_inline());
    let prod_17 = eight_limb.mul(&nine_limb);
    assert!(!prod_17.is_inline());
    assert_eq!(prod_17.magnitude_words().len(), 17);
    let (quotient, remainder) = prod_17.div_rem(&nine_limb).unwrap();
    assert!(quotient.is_inline());
    assert!(remainder.is_inline());
    assert_eq!(quotient, eight_limb);
    assert!(remainder.is_zero());

    // 16-limb * 1-limb without carry stays inline; with carry spills to 17 limbs.
    let almost_max = BigInt::from_u64(1).shl_bits(1022);
    assert!(almost_max.mul(&BigInt::from_u64(3)).is_inline());
    let spilled_1x16 = max_inline.mul(&BigInt::from_u64(2));
    assert!(!spilled_1x16.is_inline());
    let (q_half, r_half) = spilled_1x16.div_rem(&BigInt::from_u64(2)).unwrap();
    assert!(q_half.is_inline());
    assert_eq!(q_half, max_inline);
    assert!(r_half.is_zero());

    // Knuth multi-limb division with 16-limb dividend & 8-limb divisor stays inline,
    // and >16-limb dividend & >16-limb divisor transparently spills and computes exact results.
    let big_divisor = BigInt::from_u64(3)
        .shl_bits(1088)
        .add(&BigInt::from_u64(17));
    let big_factor = BigInt::from_u64(5)
        .shl_bits(1088)
        .add(&BigInt::from_u64(29));
    assert!(!big_divisor.is_inline());
    assert!(!big_factor.is_inline());
    let big_product = big_divisor.mul(&big_factor).add(&BigInt::from_u64(12345));
    let (big_q, big_r) = big_product.div_rem(&big_divisor).unwrap();
    assert!(!big_q.is_inline());
    assert!(big_r.is_inline());
    assert_eq!(big_q, big_factor);
    assert_eq!(big_r, BigInt::from_u64(12345));

    // Bitwise across 16-limb / 17-limb boundary (positive & negative).
    let masked = min_heap.bitwise(&max_inline, super::IntegerBitwiseOperation::And);
    assert!(masked.is_inline());
    assert!(masked.is_zero());
    let or_spilled = min_heap.bitwise(&max_inline, super::IntegerBitwiseOperation::Or);
    assert!(!or_spilled.is_inline());
    assert_eq!(
        or_spilled,
        BigInt::from_u64(1).shl_bits(1025).sub(&BigInt::from_u64(1))
    );
    let xor_demoted = or_spilled.bitwise(&min_heap, super::IntegerBitwiseOperation::Xor);
    assert!(xor_demoted.is_inline());
    assert_eq!(xor_demoted, max_inline);
    let neg_and = max_inline
        .negate()
        .bitwise(&BigInt::from_i64(-1), super::IntegerBitwiseOperation::And);
    assert!(neg_and.is_inline());
    assert_eq!(neg_and, max_inline.negate());

    // Decimal, hex, binary parsing and Display round-trip on both sides of 1024 bits.
    let max_inline_decimal = max_inline.to_string();
    let parsed_max_inline = BigInt::from_decimal_str(&max_inline_decimal).unwrap();
    assert!(parsed_max_inline.is_inline());
    assert_eq!(parsed_max_inline, max_inline);

    let min_heap_decimal = min_heap.to_string();
    let parsed_min_heap = BigInt::from_decimal_str(&min_heap_decimal).unwrap();
    assert!(!parsed_min_heap.is_inline());
    assert_eq!(parsed_min_heap, min_heap);

    let hex_16 = "f".repeat(256);
    let parsed_hex_16 = BigInt::from_str_radix(&hex_16, 16).unwrap();
    assert!(parsed_hex_16.is_inline());
    assert_eq!(parsed_hex_16, max_inline);

    let hex_17 = format!("1{}", "0".repeat(256));
    let parsed_hex_17 = BigInt::from_str_radix(&hex_17, 16).unwrap();
    assert!(!parsed_hex_17.is_inline());
    assert_eq!(parsed_hex_17, min_heap);

    // Record encode/decode round-trip for zero, inline, 16-limb max, and >16-limb heap values.
    let limits = record_storage::RecordLimits::default();
    for sample in [
        BigInt::zero(),
        BigInt::from_i64(-42),
        max_inline.clone(),
        max_inline.negate(),
        min_heap.clone(),
        min_heap.negate(),
        big_product,
    ] {
        let encoded = record_storage::encode(&sample, limits).expect("encode BigInt");
        let decoded: BigInt = record_storage::decode(&encoded, limits).expect("decode BigInt");
        assert_eq!(decoded, sample);
        assert_eq!(decoded.is_inline(), sample.is_inline());
    }
}

#[test]
fn symmetric_squaring_and_shifted_gcd_match_reference() {
    // 1. Symmetric squaring (`&a * &a`) must match distinct-buffer multiplication (`&a * &a.clone()`)
    //    across inline (4..=16 limbs) and heap-spilled (17..=24 limbs) values, including all-MAX and sparse.
    for len in [4usize, 5, 8, 9, 15, 16, 17, 20, 24] {
        let all_max = BigInt::from_canonical_words(false, vec![u64::MAX; len]).unwrap();
        let all_max_clone = all_max.clone();
        assert_eq!(all_max.mul(&all_max), all_max.mul(&all_max_clone));

        let mut pattern = Vec::with_capacity(len);
        for i in 0..len {
            let word = if i % 3 == 1 && i + 1 < len {
                0
            } else {
                0x9e37_79b9_7f4a_7c15u64.wrapping_mul((i as u64) + 1)
            };
            pattern.push(word);
        }
        let patterned = BigInt::from_canonical_words(false, pattern).unwrap();
        let patterned_clone = patterned.clone();
        let sq = patterned.mul(&patterned);
        assert_eq!(sq, patterned.mul(&patterned_clone));
        let (q, r) = sq.div_rem(&patterned).unwrap();
        assert_eq!(q, patterned);
        assert!(r.is_zero());
    }

    // 2. Shared trailing-zero factor stripping in multi-limb `BigInt::gcd` and `gcd_u128` -> `gcd_u64`.
    let g_base = BigInt::from_u64(0x1234_5678_9abc_def1u64);
    let a = g_base.mul(&BigInt::from_u64(1_000_000_007)).shl_bits(320);
    let b = g_base.mul(&BigInt::from_u64(1_000_000_009)).shl_bits(385);
    assert_eq!(a.gcd(&b), g_base.shl_bits(320));
    assert_eq!(a.negate().gcd(&b), g_base.shl_bits(320));

    // 128-bit GCD that drops below u64::MAX after the first step.
    let big_128_a = BigInt::from_u128(((1u128 << 100) + 12345) * 97);
    let big_128_b = BigInt::from_u128(((1u128 << 70) + 6789) * 97);
    assert_eq!(big_128_a.gcd(&big_128_b), BigInt::from_u64(97));
}

#[test]
fn rational_ieee_conversion_short_circuits_extreme_magnitudes_and_preserves_exact_boundaries() {
    use super::IeeeRounding;

    // Extreme magnitudes (200,000-bit exponents) must round in O(1) across all four rounding modes.
    let huge_positive =
        BigRational::new(BigInt::from_u64(1).shl_bits(200_000), BigInt::from_u64(3))
            .expect("nonzero denominator");
    let huge_negative = huge_positive.negate();
    let tiny_positive =
        BigRational::new(BigInt::from_u64(3), BigInt::from_u64(1).shl_bits(200_000))
            .expect("nonzero denominator");
    let tiny_negative = tiny_positive.negate();

    for (rounding, pos_big_f64, neg_big_f64, pos_tiny_f64, neg_tiny_f64) in [
        (
            IeeeRounding::NearestTiesToEven,
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            0.0f64.to_bits(),
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardZero,
            f64::MAX.to_bits(),
            (-f64::MAX).to_bits(),
            0.0f64.to_bits(),
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardPositive,
            f64::INFINITY.to_bits(),
            (-f64::MAX).to_bits(),
            1u64,
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardNegative,
            f64::MAX.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            0.0f64.to_bits(),
            (1u64 << 63) | 1u64,
        ),
    ] {
        assert_eq!(
            huge_positive.to_f64_with_rounding(rounding).to_bits(),
            pos_big_f64
        );
        assert_eq!(
            huge_negative.to_f64_with_rounding(rounding).to_bits(),
            neg_big_f64
        );
        assert_eq!(
            tiny_positive.to_f64_with_rounding(rounding).to_bits(),
            pos_tiny_f64
        );
        assert_eq!(
            tiny_negative.to_f64_with_rounding(rounding).to_bits(),
            neg_tiny_f64
        );
    }

    for (rounding, pos_big_f32, neg_big_f32, pos_tiny_f32, neg_tiny_f32) in [
        (
            IeeeRounding::NearestTiesToEven,
            f32::INFINITY.to_bits(),
            f32::NEG_INFINITY.to_bits(),
            0.0f32.to_bits(),
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardZero,
            f32::MAX.to_bits(),
            (-f32::MAX).to_bits(),
            0.0f32.to_bits(),
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardPositive,
            f32::INFINITY.to_bits(),
            (-f32::MAX).to_bits(),
            1u32,
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardNegative,
            f32::MAX.to_bits(),
            f32::NEG_INFINITY.to_bits(),
            0.0f32.to_bits(),
            (1u32 << 31) | 1u32,
        ),
    ] {
        assert_eq!(
            huge_positive.to_f32_with_rounding(rounding).to_bits(),
            pos_big_f32
        );
        assert_eq!(
            huge_negative.to_f32_with_rounding(rounding).to_bits(),
            neg_big_f32
        );
        assert_eq!(
            tiny_positive.to_f32_with_rounding(rounding).to_bits(),
            pos_tiny_f32
        );
        assert_eq!(
            tiny_negative.to_f32_with_rounding(rounding).to_bits(),
            neg_tiny_f32
        );
    }

    // Exact boundary around `half_subnormal_exponent` for f64: 0.5 * MIN_SUBNORMAL = 2^-1075.
    let half_min_subnormal =
        BigRational::new(BigInt::from_u64(1), BigInt::from_u64(1).shl_bits(1075))
            .expect("nonzero denominator");
    let epsilon = BigRational::new(BigInt::from_u64(1), BigInt::from_u64(1).shl_bits(1200))
        .expect("nonzero denominator");
    let just_below_half = half_min_subnormal.sub(&epsilon);
    let just_above_half = half_min_subnormal.add(&epsilon);

    // Exact tie at 0.5 * MIN_SUBNORMAL rounds to even (0.0); strictly above rounds to 1 ULP;
    // strictly below hits strict underflow (0.0 under nearest/zero, 1 ULP under +inf for positive).
    assert_eq!(
        half_min_subnormal
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        0
    );
    assert_eq!(
        just_above_half
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        1
    );
    assert_eq!(
        just_below_half
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        0
    );
    assert_eq!(
        just_below_half
            .to_f64_with_rounding(IeeeRounding::TowardPositive)
            .to_bits(),
        1
    );
    assert_eq!(
        just_below_half
            .negate()
            .to_f64_with_rounding(IeeeRounding::TowardNegative)
            .to_bits(),
        (1u64 << 63) | 1u64
    );

    // Exact boundary around `maximum_exponent + 1` for f64: 2^1024 vs 2^1024 - 2^970 (overflow tie).
    let two_to_1024 = BigRational::from_integer(BigInt::from_u64(1).shl_bits(1024));
    let overflow_tie = two_to_1024.sub(&BigRational::from_integer(
        BigInt::from_u64(1).shl_bits(970),
    ));
    let just_below_tie = overflow_tie.sub(&BigRational::from_integer(BigInt::from_u64(1)));
    assert_eq!(
        two_to_1024
            .to_f64_with_rounding(IeeeRounding::TowardZero)
            .to_bits(),
        f64::MAX.to_bits()
    );
    assert_eq!(
        two_to_1024
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        overflow_tie
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        just_below_tie
            .to_f64_with_rounding(IeeeRounding::NearestTiesToEven)
            .to_bits(),
        f64::MAX.to_bits()
    );
}

#[test]
fn decimal_ieee_rounding_short_circuit_preserves_all_directed_rounding_modes() {
    use super::IeeeRounding;

    let huge_pos_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("1e1000000", 310, -326)
        .expect("huge positive decimal");
    let huge_neg_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e1000000", 310, -326)
        .expect("huge negative decimal");
    let tiny_pos_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("1e-1000000", 310, -326)
        .expect("tiny positive decimal");
    let tiny_neg_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e-1000000", 310, -326)
        .expect("tiny negative decimal");
    let zero_pos_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("0e-1000000", 310, -326)
        .expect("zero positive decimal");
    let zero_neg_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("-0.0e1000000", 310, -326)
        .expect("zero negative decimal");

    for (rounding, pos_big, neg_big, pos_tiny, neg_tiny) in [
        (
            IeeeRounding::NearestTiesToEven,
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            0.0f64.to_bits(),
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardZero,
            f64::MAX.to_bits(),
            (-f64::MAX).to_bits(),
            0.0f64.to_bits(),
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardPositive,
            f64::INFINITY.to_bits(),
            (-f64::MAX).to_bits(),
            1u64,
            (-0.0f64).to_bits(),
        ),
        (
            IeeeRounding::TowardNegative,
            f64::MAX.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            0.0f64.to_bits(),
            (1u64 << 63) | 1u64,
        ),
    ] {
        assert_eq!(
            huge_pos_f64.to_f64_with_rounding(rounding).to_bits(),
            pos_big
        );
        assert_eq!(
            huge_neg_f64.to_f64_with_rounding(rounding).to_bits(),
            neg_big
        );
        assert_eq!(
            tiny_pos_f64.to_f64_with_rounding(rounding).to_bits(),
            pos_tiny
        );
        assert_eq!(
            tiny_neg_f64.to_f64_with_rounding(rounding).to_bits(),
            neg_tiny
        );
        assert_eq!(
            zero_pos_f64.to_f64_with_rounding(rounding).to_bits(),
            0.0f64.to_bits()
        );
        assert_eq!(
            zero_neg_f64.to_f64_with_rounding(rounding).to_bits(),
            (-0.0f64).to_bits()
        );
    }

    let huge_pos_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("1e1000000", 40, -48)
        .expect("huge positive f32 decimal");
    let huge_neg_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e1000000", 40, -48)
        .expect("huge negative f32 decimal");
    let tiny_pos_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("1e-1000000", 40, -48)
        .expect("tiny positive f32 decimal");
    let tiny_neg_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e-1000000", 40, -48)
        .expect("tiny negative f32 decimal");

    for (rounding, pos_big, neg_big, pos_tiny, neg_tiny) in [
        (
            IeeeRounding::NearestTiesToEven,
            f32::INFINITY.to_bits(),
            f32::NEG_INFINITY.to_bits(),
            0.0f32.to_bits(),
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardZero,
            f32::MAX.to_bits(),
            (-f32::MAX).to_bits(),
            0.0f32.to_bits(),
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardPositive,
            f32::INFINITY.to_bits(),
            (-f32::MAX).to_bits(),
            1u32,
            (-0.0f32).to_bits(),
        ),
        (
            IeeeRounding::TowardNegative,
            f32::MAX.to_bits(),
            f32::NEG_INFINITY.to_bits(),
            0.0f32.to_bits(),
            (1u32 << 31) | 1u32,
        ),
    ] {
        assert_eq!(
            huge_pos_f32.to_f32_with_rounding(rounding).to_bits(),
            pos_big
        );
        assert_eq!(
            huge_neg_f32.to_f32_with_rounding(rounding).to_bits(),
            neg_big
        );
        assert_eq!(
            tiny_pos_f32.to_f32_with_rounding(rounding).to_bits(),
            pos_tiny
        );
        assert_eq!(
            tiny_neg_f32.to_f32_with_rounding(rounding).to_bits(),
            neg_tiny
        );
    }

    // Explicit infinity spellings remain infinite even under finite-saturating rounding modes.
    let explicit_pos_inf =
        ExactFloat::from_decimal_str_for_ieee_rounding("+inf", 310, -326).expect("positive inf");
    let explicit_neg_inf = ExactFloat::from_decimal_str_for_ieee_rounding("-infinity", 310, -326)
        .expect("negative inf");
    assert_eq!(
        explicit_pos_inf
            .to_f64_with_rounding(IeeeRounding::TowardZero)
            .to_bits(),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        explicit_neg_inf
            .to_f64_with_rounding(IeeeRounding::TowardPositive)
            .to_bits(),
        f64::NEG_INFINITY.to_bits()
    );
}

#[test]
fn bigint_record_decode_rejects_non_canonical_encodings() {
    use record_storage::{Record, RecordError, RecordLimits, RecordReader, RecordWriter};

    struct RawBigInt {
        negative: bool,
        words: Vec<u64>,
    }

    impl Record for RawBigInt {
        fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
            output.record(|output| {
                self.negative.write(output)?;
                output.record(|output| {
                    output.sequence(self.words.len())?;
                    u64::write_slice(&self.words, output)
                })
            })
        }

        fn read<Context>(_: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
            unreachable!("RawBigInt is only used for encoding test payloads")
        }
    }

    let limits = RecordLimits::default();
    let mut heap_with_trailing_zero = vec![1u64; 17];
    heap_with_trailing_zero.push(0);

    for (negative, words) in [
        (true, vec![]),
        (false, vec![0]),
        (true, vec![0]),
        (false, vec![7, 0]),
        (true, vec![7, 0]),
        (false, heap_with_trailing_zero),
    ] {
        let encoded = record_storage::encode(&RawBigInt { negative, words }, limits)
            .expect("encode non-canonical test payload");
        let error = record_storage::decode::<BigInt>(&encoded, limits)
            .expect_err("non-canonical BigInt record must be rejected");
        assert!(
            error.reason.contains("not canonical"),
            "unexpected error reason: {}",
            error.reason
        );
    }

    // Canonical zero, inline, and heap-spilled BigInt records still decode cleanly.
    let heap_canonical = vec![1u64; 18];
    for (negative, words) in [
        (false, vec![]),
        (false, vec![7]),
        (true, vec![7, 9]),
        (false, heap_canonical.clone()),
        (true, heap_canonical),
    ] {
        let expected = BigInt::from_canonical_words(negative, words.clone()).unwrap();
        let encoded =
            record_storage::encode(&RawBigInt { negative, words }, limits).expect("encode");
        let decoded: BigInt = record_storage::decode(&encoded, limits).expect("decode");
        assert_eq!(decoded, expected);
    }
}
