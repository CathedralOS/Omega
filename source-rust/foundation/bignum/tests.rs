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
    let two_to_100 = big(1 << 100);
    assert_eq!(two_to_100.gcd(&big(1 << 60)), big(1 << 60));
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
    let three_full_limbs =
        BigInt::from_canonical_words(false, vec![u64::MAX, u64::MAX, u64::MAX]).unwrap();
    let carry_sum = three_full_limbs.add(&BigInt::from_u64(1));
    assert_eq!(carry_sum, BigInt::from_u64(1).shl_bits(192));
    assert_eq!(carry_sum.sub(&BigInt::from_u64(1)), three_full_limbs);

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
    let small_times_wide = small.mul(&wide);
    let wide_times_small = wide.mul(&small);
    assert_eq!(small_times_wide, wide_times_small);
    let (quotient, remainder) = small_times_wide.div_rem(&small).unwrap();
    assert_eq!(quotient, wide);
    assert!(remainder.is_zero());
    let (small_quotient, small_remainder) = small_times_wide.div_rem(&wide).unwrap();
    assert_eq!(small_quotient, small);
    assert!(small_remainder.is_zero());

    // Word-aligned shifts and pow10 lookup boundary (0..=25).
    assert_eq!(wide.shl_bits(128).shr_bits(128), wide);
    assert_eq!(wide.negate().shl_bits(64).shr_bits(64), wide.negate());
    let mut expected_power_of_ten = BigInt::from_u64(1);
    let ten = BigInt::from_u64(10);
    for exponent in 0..=25 {
        assert_eq!(
            super::pow10(exponent),
            expected_power_of_ten,
            "10^{exponent}"
        );
        expected_power_of_ten = expected_power_of_ten.mul(&ten);
    }

    // BigRational same-denominator, sign, and zero fast paths.
    let three_eighths = BigRational::new(BigInt::from_i64(3), BigInt::from_i64(8)).unwrap();
    let five_eighths = BigRational::new(BigInt::from_i64(5), BigInt::from_i64(8)).unwrap();
    assert_eq!(
        three_eighths.cmp_value(&five_eighths),
        std::cmp::Ordering::Less
    );
    assert_eq!(
        five_eighths.cmp_value(&three_eighths),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        three_eighths.add(&five_eighths),
        BigRational::from_integer(BigInt::from_i64(1))
    );
    assert_eq!(
        five_eighths.sub(&three_eighths),
        BigRational::new(BigInt::from_i64(1), BigInt::from_i64(4)).unwrap()
    );
    assert_eq!(
        three_eighths.negate().cmp_value(&five_eighths),
        std::cmp::Ordering::Less
    );
    assert_eq!(BigRational::zero().add(&three_eighths), three_eighths);
    assert_eq!(three_eighths.add(&BigRational::zero()), three_eighths);
    assert_eq!(
        BigRational::zero().sub(&three_eighths),
        three_eighths.negate()
    );
    let negative_zero_product = BigRational::signed_zero(true).mul(&three_eighths);
    assert!(negative_zero_product.is_zero() && negative_zero_product.is_negative());
}

#[test]
fn knuth_multi_limb_division_handles_add_back_q_hat_saturation_and_grid() {
    // 1. Trigger Knuth Algorithm D step D6 (add-back): v = [B-1, 0, B/2] (shift=0),
    // u = (B-1)*v - 2 has q_hat = B-1 with r_hat = 0 and v_lo = 0, so D3 does not
    // decrement q_hat and D4 underflows by 2, exercising D6 add-back.
    let addback_divisor =
        BigInt::from_canonical_words(false, vec![u64::MAX, 0, 1u64 << 63]).unwrap();
    let addback_dividend = addback_divisor
        .mul(&BigInt::from_u64(u64::MAX))
        .sub(&BigInt::from_u64(2));
    let (quotient, remainder) = addback_dividend.div_rem(&addback_divisor).unwrap();
    assert_eq!(quotient, BigInt::from_u64(u64::MAX - 1));
    assert_eq!(remainder, addback_divisor.sub(&BigInt::from_u64(2)));
    assert_eq!(
        quotient.mul(&addback_divisor).add(&remainder),
        addback_dividend
    );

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
        let (quotient, remainder) = dividend.div_rem(&divisor).unwrap();
        assert_eq!(quotient.mul(&divisor).add(&remainder), dividend);
        assert!(remainder < divisor);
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
        let divisor_length = 2 + (case_index % 5);
        let dividend_length = divisor_length + (case_index % 6);
        let mut divisor_limbs = Vec::with_capacity(divisor_length);
        for _ in 0..divisor_length - 1 {
            divisor_limbs.push(next_u64());
        }
        let top_shift = (case_index % 64) as u32;
        let top_limb = (next_u64() >> top_shift).max(1);
        divisor_limbs.push(top_limb);

        let mut dividend_limbs = Vec::with_capacity(dividend_length);
        for _ in 0..dividend_length - 1 {
            dividend_limbs.push(next_u64());
        }
        dividend_limbs.push(next_u64().max(1));

        let (quotient_limbs, remainder_limbs) = div_rem_magnitudes(&dividend_limbs, &divisor_limbs);
        assert_ne!(quotient_limbs.last(), Some(&0));
        assert_ne!(remainder_limbs.last(), Some(&0));
        let dividend = BigInt::from_canonical_words(false, dividend_limbs).unwrap();
        let divisor = BigInt::from_canonical_words(false, divisor_limbs).unwrap();
        let quotient = BigInt::from_canonical_words(false, quotient_limbs.to_vec()).unwrap();
        let remainder = BigInt::from_canonical_words(false, remainder_limbs.to_vec()).unwrap();
        assert_eq!(
            quotient.mul(&divisor).add(&remainder),
            dividend,
            "case {case_index}"
        );
        assert!(
            remainder < divisor,
            "case {case_index} remainder not smaller"
        );
    }

    // 4. Verify pow10 across the u64 (0..=19), u128 (20..=38), and multi-block (>= 39) boundaries.
    let mut expected = BigInt::from_u64(1);
    let ten = BigInt::from_u64(10);
    for exponent in 0..=85 {
        assert_eq!(super::pow10(exponent), expected, "pow10({exponent})");
        expected = expected.mul(&ten);
    }
    let pow308 = super::pow10(308);
    assert_eq!(pow308.to_string(), format!("1{}", "0".repeat(308)));

    // 5. Verify Knuth division across borrowed (shift=0), inline (n <= 8), and heap (n > 8) divisor paths.
    for (divisor_length, top_limb) in [
        (3usize, 1u64 << 63),      // borrowed (shift == 0)
        (8usize, 0x0012_3456u64),  // inline stack ceiling (n == 8, shift > 0)
        (10usize, 0x0000_0007u64), // heap spill (n > 8, shift > 0)
        (11usize, u64::MAX),       // heap-sized but borrowed (shift == 0)
    ] {
        let mut divisor_limbs = vec![0x9e37_79b9_7f4a_7c15u64; divisor_length - 1];
        divisor_limbs.push(top_limb);
        let mut dividend_limbs = vec![0x517c_c1b7_2722_0a95u64; divisor_length + 4];
        dividend_limbs.push(0x0fed_cba9_8765_4321u64);
        let (quotient_limbs, remainder_limbs) = div_rem_magnitudes(&dividend_limbs, &divisor_limbs);
        let dividend = BigInt::from_canonical_words(false, dividend_limbs).unwrap();
        let divisor = BigInt::from_canonical_words(false, divisor_limbs).unwrap();
        let quotient = BigInt::from_canonical_words(false, quotient_limbs.to_vec()).unwrap();
        let remainder = BigInt::from_canonical_words(false, remainder_limbs.to_vec()).unwrap();
        assert_eq!(quotient.mul(&divisor).add(&remainder), dividend);
        assert!(remainder < divisor);
    }
}

#[test]
fn rational_unit_den_cross_cancel_and_trailing_zero_decimal_fast_paths() {
    // Huge-exponent zeros must short-circuit without constructing pow10(1_000_000).
    let positive_zero = BigRational::from_decimal_str("0.000e-1000000").unwrap();
    assert!(positive_zero.is_zero() && !positive_zero.is_negative());
    let negative_zero = BigRational::from_decimal_str("-0.000e+1000000").unwrap();
    assert!(negative_zero.is_zero() && negative_zero.is_negative());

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
    let integer_value = BigRational::from_integer(BigInt::from_i64(-3));
    let fraction = BigRational::new(BigInt::from_i64(5), BigInt::from_i64(7)).unwrap();
    assert_eq!(
        integer_value.add(&fraction),
        BigRational::new(BigInt::from_i64(-16), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        fraction.add(&integer_value),
        BigRational::new(BigInt::from_i64(-16), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        integer_value.sub(&fraction),
        BigRational::new(BigInt::from_i64(-26), BigInt::from_i64(7)).unwrap()
    );
    assert_eq!(
        fraction.sub(&integer_value),
        BigRational::new(BigInt::from_i64(26), BigInt::from_i64(7)).unwrap()
    );

    // Cross-cancelled mul & div keep exact reduced form and signed zeros.
    let left_fraction = BigRational::new(BigInt::from_i64(-14), BigInt::from_i64(15)).unwrap();
    let right_fraction = BigRational::new(BigInt::from_i64(25), BigInt::from_i64(21)).unwrap();
    assert_eq!(
        left_fraction.mul(&right_fraction),
        BigRational::new(BigInt::from_i64(-10), BigInt::from_i64(9)).unwrap()
    );
    assert_eq!(
        left_fraction.div(&right_fraction).unwrap(),
        BigRational::new(BigInt::from_i64(-98), BigInt::from_i64(125)).unwrap()
    );
    let zero_quotient = BigRational::from_decimal_str("-0.0")
        .unwrap()
        .div(&left_fraction)
        .unwrap();
    assert!(zero_quotient.is_zero() && !zero_quotient.is_negative());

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
    let power_of_two_divisor = BigInt::from_u64(1u64 << 13);
    let with_remainder = wide.add(&BigInt::from_u64(1234));
    let (power_of_two_quotient, power_of_two_remainder) =
        with_remainder.div_rem(&power_of_two_divisor).unwrap();
    assert_eq!(power_of_two_remainder, BigInt::from_u64(1234));
    assert_eq!(
        power_of_two_quotient
            .mul(&power_of_two_divisor)
            .add(&power_of_two_remainder),
        with_remainder
    );
    let high_bit = BigInt::from_u64(1u64 << 63);
    let (high_bit_quotient, high_bit_remainder) = with_remainder.div_rem(&high_bit).unwrap();
    assert_eq!(
        high_bit_quotient.mul(&high_bit).add(&high_bit_remainder),
        with_remainder
    );
    assert!(high_bit_remainder < high_bit);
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
    let negative_one_sixth = one_sixth.negate();
    assert_eq!(one_sixth.add(&negative_one_sixth), BigRational::zero());
    assert_eq!(one_sixth.sub(&one_sixth), BigRational::zero());

    // Large power-of-two shared denominators avoid forming d1 * d2.
    let two_to_60 = BigInt::from_u64(1).shl_bits(60);
    let two_to_80 = BigInt::from_u64(1).shl_bits(80);
    let one_over_two_to_60 = BigRational::new(BigInt::from_i64(1), two_to_60).unwrap();
    let one_over_two_to_80 = BigRational::new(BigInt::from_i64(1), two_to_80.clone()).unwrap();
    let power_sum = one_over_two_to_60.add(&one_over_two_to_80);
    assert_eq!(power_sum.numerator(), &BigInt::from_u64((1u64 << 20) + 1));
    assert_eq!(power_sum.denominator(), &two_to_80);

    // Zero & opposite-sign cmp_value fast paths.
    assert_eq!(
        BigRational::zero().cmp_value(&one_sixth),
        std::cmp::Ordering::Less
    );
    assert_eq!(
        BigRational::zero().cmp_value(&negative_one_sixth),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        one_sixth.cmp_value(&BigRational::zero()),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        negative_one_sixth.cmp_value(&BigRational::zero()),
        std::cmp::Ordering::Less
    );

    // Non-negative and negative shr_bits across whole-limb and intra-limb boundaries.
    let positive_multi_limb_value =
        BigInt::from_u128(0x0001_0000_0000_0000_0000_0000_0000_00ff).shl_bits(64);
    assert_eq!(
        positive_multi_limb_value.shr_bits(72),
        BigInt::from_u128(0x0001_0000_0000_0000_0000_0000_0000_00ff >> 8)
    );
    let negative_multi_limb_value = positive_multi_limb_value.negate();
    assert_eq!(
        negative_multi_limb_value.shr_bits(72),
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
    let binary_text = format!("0001{}101", "0".repeat(127));
    let binary_value = BigInt::from_str_radix(&binary_text, 2).unwrap();
    assert_eq!(
        binary_value,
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
    let large_base36_value = BigInt::from_str_radix("zzzzzzzzzzzzzzzzzzzzzzzz", 36).unwrap();
    let expected_base36_value = BigInt::from_u64(36)
        .mul(&BigInt::from_u64(36))
        .mul(&BigInt::from_u64(36));
    let expected_base36_value = expected_base36_value.mul(&expected_base36_value); // 36^6
    let expected_base36_value = expected_base36_value.mul(&expected_base36_value); // 36^12
    let expected_base36_value = expected_base36_value
        .mul(&expected_base36_value)
        .sub(&BigInt::from_u64(1)); // 36^24 - 1
    assert_eq!(large_base36_value, expected_base36_value);
    assert_eq!(BigInt::from_str_radix("10", 1), None);
    assert_eq!(BigInt::from_str_radix("10", 37), None);
}

#[test]
fn rational_cmp_fast_paths_and_negative_ieee_rounding_match_exact_arithmetic() {
    // Single-limb u128 cross-multiply fast path (including near-u64::MAX operands and negatives).
    let maximum_over_previous =
        BigRational::new(BigInt::from_u64(u64::MAX), BigInt::from_u64(u64::MAX - 1)).unwrap();
    let previous_over_two_below_maximum = BigRational::new(
        BigInt::from_u64(u64::MAX - 1),
        BigInt::from_u64(u64::MAX - 2),
    )
    .unwrap();
    assert_eq!(
        maximum_over_previous.cmp_value(&previous_over_two_below_maximum),
        std::cmp::Ordering::Less
    );
    assert_eq!(
        maximum_over_previous
            .negate()
            .cmp_value(&previous_over_two_below_maximum.negate()),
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
    let exact_negative = BigRational::from_integer(BigInt::from_i64(-(1i64 << 52) - 3));
    assert_eq!(
        exact_negative
            .to_f64_with_rounding(super::IeeeRounding::NearestTiesToEven)
            .to_bits(),
        (-((1i64 << 52) as f64 + 3.0)).to_bits()
    );
    let negative_third = BigRational::new(BigInt::from_i64(-1), BigInt::from_i64(3)).unwrap();
    assert_eq!(
        negative_third
            .to_f64_with_rounding(super::IeeeRounding::NearestTiesToEven)
            .to_bits(),
        (-1.0_f64 / 3.0_f64).to_bits()
    );
    assert_eq!(
        negative_third
            .to_f64_with_rounding(super::IeeeRounding::TowardNegative)
            .to_bits(),
        f64::from_bits((-1.0_f64 / 3.0_f64).to_bits() + 1).to_bits()
    );
    assert_eq!(
        negative_third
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
    let maximum_inline = BigInt::from_canonical_words(false, vec![u64::MAX; INLINE_LIMBS]).unwrap();
    assert!(maximum_inline.is_inline());
    assert_eq!(maximum_inline.bit_length(), 1024);
    assert_eq!(maximum_inline.magnitude_words().len(), INLINE_LIMBS);

    // 2^1024 - 1 + 1 = 2^1024 transparently spills to 17 limbs (heap).
    let minimum_heap = maximum_inline.add(&BigInt::from_u64(1));
    assert!(!minimum_heap.is_inline());
    assert_eq!(minimum_heap.bit_length(), 1025);
    assert_eq!(minimum_heap.magnitude_words().len(), INLINE_LIMBS + 1);
    assert_eq!(minimum_heap, BigInt::from_u64(1).shl_bits(1024));

    // Subtracting 1 demotes back to inline and preserves exact equality & hash.
    let demoted = minimum_heap.sub(&BigInt::from_u64(1));
    assert!(demoted.is_inline());
    assert_eq!(demoted, maximum_inline);
    assert_eq!(hash_of(&demoted), hash_of(&maximum_inline));

    // Shift left across 1024 bits spills; shift right back demotes to inline.
    let shifted_up = BigInt::from_u64(1).shl_bits(1023);
    assert!(shifted_up.is_inline());
    let shifted_spill = shifted_up.shl_bits(1);
    assert!(!shifted_spill.is_inline());
    assert_eq!(shifted_spill, minimum_heap);
    let shifted_back = shifted_spill.shr_bits(1);
    assert!(shifted_back.is_inline());
    assert_eq!(shifted_back, shifted_up);

    // Negative shift right across boundary demotes cleanly.
    let negative_spill = minimum_heap.negate();
    assert!(!negative_spill.is_inline());
    let negative_demoted = negative_spill.shr_bits(1);
    assert!(negative_demoted.is_inline());
    assert_eq!(negative_demoted, shifted_up.negate());

    // Multiplication: 8 limbs * 8 limbs = 16 limbs (stays inline);
    // 8 limbs * 9 limbs = 17 limbs (spills to heap); dividing back demotes to inline.
    let eight_limb = BigInt::from_canonical_words(false, vec![u64::MAX; 8]).unwrap();
    assert!(eight_limb.is_inline());
    let product_16 = eight_limb.mul(&eight_limb);
    assert!(product_16.is_inline());
    assert_eq!(product_16.magnitude_words().len(), 16);

    let nine_limb = BigInt::from_canonical_words(false, vec![u64::MAX; 9]).unwrap();
    assert!(nine_limb.is_inline());
    let product_17 = eight_limb.mul(&nine_limb);
    assert!(!product_17.is_inline());
    assert_eq!(product_17.magnitude_words().len(), 17);
    let (quotient, remainder) = product_17.div_rem(&nine_limb).unwrap();
    assert!(quotient.is_inline());
    assert!(remainder.is_inline());
    assert_eq!(quotient, eight_limb);
    assert!(remainder.is_zero());

    // 16-limb * 1-limb without carry stays inline; with carry spills to 17 limbs.
    let almost_maximum = BigInt::from_u64(1).shl_bits(1022);
    assert!(almost_maximum.mul(&BigInt::from_u64(3)).is_inline());
    let spilled_1x16 = maximum_inline.mul(&BigInt::from_u64(2));
    assert!(!spilled_1x16.is_inline());
    let (quotient_half, remainder_half) = spilled_1x16.div_rem(&BigInt::from_u64(2)).unwrap();
    assert!(quotient_half.is_inline());
    assert_eq!(quotient_half, maximum_inline);
    assert!(remainder_half.is_zero());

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
    let (big_quotient, big_remainder) = big_product.div_rem(&big_divisor).unwrap();
    assert!(!big_quotient.is_inline());
    assert!(big_remainder.is_inline());
    assert_eq!(big_quotient, big_factor);
    assert_eq!(big_remainder, BigInt::from_u64(12345));

    // Bitwise across 16-limb / 17-limb boundary (positive & negative).
    let masked = minimum_heap.bitwise(&maximum_inline, super::IntegerBitwiseOperation::And);
    assert!(masked.is_inline());
    assert!(masked.is_zero());
    let or_spilled = minimum_heap.bitwise(&maximum_inline, super::IntegerBitwiseOperation::Or);
    assert!(!or_spilled.is_inline());
    assert_eq!(
        or_spilled,
        BigInt::from_u64(1).shl_bits(1025).sub(&BigInt::from_u64(1))
    );
    let xor_demoted = or_spilled.bitwise(&minimum_heap, super::IntegerBitwiseOperation::Xor);
    assert!(xor_demoted.is_inline());
    assert_eq!(xor_demoted, maximum_inline);
    let negative_and = maximum_inline
        .negate()
        .bitwise(&BigInt::from_i64(-1), super::IntegerBitwiseOperation::And);
    assert!(negative_and.is_inline());
    assert_eq!(negative_and, maximum_inline.negate());

    // Decimal, hex, binary parsing and Display round-trip on both sides of 1024 bits.
    let maximum_inline_decimal = maximum_inline.to_string();
    let parsed_maximum_inline = BigInt::from_decimal_str(&maximum_inline_decimal).unwrap();
    assert!(parsed_maximum_inline.is_inline());
    assert_eq!(parsed_maximum_inline, maximum_inline);

    let minimum_heap_decimal = minimum_heap.to_string();
    let parsed_minimum_heap = BigInt::from_decimal_str(&minimum_heap_decimal).unwrap();
    assert!(!parsed_minimum_heap.is_inline());
    assert_eq!(parsed_minimum_heap, minimum_heap);

    let inline_hex = "f".repeat(256);
    let parsed_inline_hex = BigInt::from_str_radix(&inline_hex, 16).unwrap();
    assert!(parsed_inline_hex.is_inline());
    assert_eq!(parsed_inline_hex, maximum_inline);

    let heap_hex = format!("1{}", "0".repeat(256));
    let parsed_heap_hex = BigInt::from_str_radix(&heap_hex, 16).unwrap();
    assert!(!parsed_heap_hex.is_inline());
    assert_eq!(parsed_heap_hex, minimum_heap);

    // Record encode/decode round-trip for zero, inline, 16-limb max, and >16-limb heap values.
    let limits = record_storage::RecordLimits::default();
    for sample in [
        BigInt::zero(),
        BigInt::from_i64(-42),
        maximum_inline.clone(),
        maximum_inline.negate(),
        minimum_heap.clone(),
        minimum_heap.negate(),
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
    for limb_count in [4usize, 5, 8, 9, 15, 16, 17, 20, 24] {
        let all_maximum = BigInt::from_canonical_words(false, vec![u64::MAX; limb_count]).unwrap();
        let all_maximum_clone = all_maximum.clone();
        assert_eq!(
            all_maximum.mul(&all_maximum),
            all_maximum.mul(&all_maximum_clone)
        );

        let mut pattern = Vec::with_capacity(limb_count);
        for limb_index in 0..limb_count {
            let word = if limb_index % 3 == 1 && limb_index + 1 < limb_count {
                0
            } else {
                0x9e37_79b9_7f4a_7c15u64.wrapping_mul((limb_index as u64) + 1)
            };
            pattern.push(word);
        }
        let patterned = BigInt::from_canonical_words(false, pattern).unwrap();
        let patterned_clone = patterned.clone();
        let square = patterned.mul(&patterned);
        assert_eq!(square, patterned.mul(&patterned_clone));
        let (quotient, remainder) = square.div_rem(&patterned).unwrap();
        assert_eq!(quotient, patterned);
        assert!(remainder.is_zero());
    }

    // 2. Shared trailing-zero factor stripping in multi-limb `BigInt::gcd` and `gcd_u128` -> `gcd_u64`.
    let common_factor = BigInt::from_u64(0x1234_5678_9abc_def1u64);
    let left_multiple = common_factor
        .mul(&BigInt::from_u64(1_000_000_007))
        .shl_bits(320);
    let right_multiple = common_factor
        .mul(&BigInt::from_u64(1_000_000_009))
        .shl_bits(385);
    assert_eq!(
        left_multiple.gcd(&right_multiple),
        common_factor.shl_bits(320)
    );
    assert_eq!(
        left_multiple.negate().gcd(&right_multiple),
        common_factor.shl_bits(320)
    );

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

    for (rounding, positive_big_f64, negative_big_f64, positive_tiny_f64, negative_tiny_f64) in [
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
            positive_big_f64
        );
        assert_eq!(
            huge_negative.to_f64_with_rounding(rounding).to_bits(),
            negative_big_f64
        );
        assert_eq!(
            tiny_positive.to_f64_with_rounding(rounding).to_bits(),
            positive_tiny_f64
        );
        assert_eq!(
            tiny_negative.to_f64_with_rounding(rounding).to_bits(),
            negative_tiny_f64
        );
    }

    for (rounding, positive_big_f32, negative_big_f32, positive_tiny_f32, negative_tiny_f32) in [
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
            positive_big_f32
        );
        assert_eq!(
            huge_negative.to_f32_with_rounding(rounding).to_bits(),
            negative_big_f32
        );
        assert_eq!(
            tiny_positive.to_f32_with_rounding(rounding).to_bits(),
            positive_tiny_f32
        );
        assert_eq!(
            tiny_negative.to_f32_with_rounding(rounding).to_bits(),
            negative_tiny_f32
        );
    }

    // Exact boundary around `half_subnormal_exponent` for f64: 0.5 * MIN_SUBNORMAL = 2^-1075.
    let half_minimum_subnormal =
        BigRational::new(BigInt::from_u64(1), BigInt::from_u64(1).shl_bits(1075))
            .expect("nonzero denominator");
    let epsilon = BigRational::new(BigInt::from_u64(1), BigInt::from_u64(1).shl_bits(1200))
        .expect("nonzero denominator");
    let just_below_half = half_minimum_subnormal.sub(&epsilon);
    let just_above_half = half_minimum_subnormal.add(&epsilon);

    // Exact tie at 0.5 * MIN_SUBNORMAL rounds to even (0.0); strictly above rounds to 1 ULP;
    // strictly below hits strict underflow (0.0 under nearest/zero, 1 ULP under +inf for positive).
    assert_eq!(
        half_minimum_subnormal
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

    let huge_positive_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("1e1000000", 310, -326)
        .expect("huge positive decimal");
    let huge_negative_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e1000000", 310, -326)
        .expect("huge negative decimal");
    let tiny_positive_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("1e-1000000", 310, -326)
        .expect("tiny positive decimal");
    let tiny_negative_f64 =
        ExactFloat::from_decimal_str_for_ieee_rounding("-1e-1000000", 310, -326)
            .expect("tiny negative decimal");
    let zero_positive_f64 = ExactFloat::from_decimal_str_for_ieee_rounding("0e-1000000", 310, -326)
        .expect("zero positive decimal");
    let zero_negative_f64 =
        ExactFloat::from_decimal_str_for_ieee_rounding("-0.0e1000000", 310, -326)
            .expect("zero negative decimal");

    for (rounding, positive_big, negative_big, positive_tiny, negative_tiny) in [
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
            huge_positive_f64.to_f64_with_rounding(rounding).to_bits(),
            positive_big
        );
        assert_eq!(
            huge_negative_f64.to_f64_with_rounding(rounding).to_bits(),
            negative_big
        );
        assert_eq!(
            tiny_positive_f64.to_f64_with_rounding(rounding).to_bits(),
            positive_tiny
        );
        assert_eq!(
            tiny_negative_f64.to_f64_with_rounding(rounding).to_bits(),
            negative_tiny
        );
        assert_eq!(
            zero_positive_f64.to_f64_with_rounding(rounding).to_bits(),
            0.0f64.to_bits()
        );
        assert_eq!(
            zero_negative_f64.to_f64_with_rounding(rounding).to_bits(),
            (-0.0f64).to_bits()
        );
    }

    let huge_positive_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("1e1000000", 40, -48)
        .expect("huge positive f32 decimal");
    let huge_negative_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e1000000", 40, -48)
        .expect("huge negative f32 decimal");
    let tiny_positive_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("1e-1000000", 40, -48)
        .expect("tiny positive f32 decimal");
    let tiny_negative_f32 = ExactFloat::from_decimal_str_for_ieee_rounding("-1e-1000000", 40, -48)
        .expect("tiny negative f32 decimal");

    for (rounding, positive_big, negative_big, positive_tiny, negative_tiny) in [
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
            huge_positive_f32.to_f32_with_rounding(rounding).to_bits(),
            positive_big
        );
        assert_eq!(
            huge_negative_f32.to_f32_with_rounding(rounding).to_bits(),
            negative_big
        );
        assert_eq!(
            tiny_positive_f32.to_f32_with_rounding(rounding).to_bits(),
            positive_tiny
        );
        assert_eq!(
            tiny_negative_f32.to_f32_with_rounding(rounding).to_bits(),
            negative_tiny
        );
    }

    // Explicit infinity spellings remain infinite even under finite-saturating rounding modes.
    let explicit_positive_infinity =
        ExactFloat::from_decimal_str_for_ieee_rounding("+inf", 310, -326).expect("positive inf");
    let explicit_negative_infinity =
        ExactFloat::from_decimal_str_for_ieee_rounding("-infinity", 310, -326)
            .expect("negative inf");
    assert_eq!(
        explicit_positive_infinity
            .to_f64_with_rounding(IeeeRounding::TowardZero)
            .to_bits(),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        explicit_negative_infinity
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
