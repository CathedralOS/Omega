// Support test module for `numerics::float_semantics`: verifies host-independent
// IEEE-754 rounding, directed modes, square root, policies, and catalog contract identities.

use std::collections::HashSet;

use bignum::{BigInt, ExactFloat};

#[test]
fn width_parameterized_conversion_catalog_accepts_exact_unusual_carriers() {
    let integer = super::FloatSemanticValueKind::from_spelling("u13")
        .expect("positive integer widths are semantic carriers");
    let operation = super::FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[super::FloatSemanticValueKind::Format, integer],
        super::FloatSemanticValueKind::Meaning,
    )
    .expect("conversion selection is parameterized by its carrier");
    let identity = operation.contract_identity();
    assert_eq!(
        super::FloatSemanticOperation::for_contract_identity(&identity),
        Some(operation)
    );
    assert!(
        super::FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "to_u13",
            &[super::FloatSemanticValueKind::Meaning],
            integer,
        )
        .is_some()
    );
    assert!(
        super::FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "to_i13",
            &[super::FloatSemanticValueKind::Meaning],
            integer,
        )
        .is_none()
    );
}

#[test]
fn width_parameterized_conversions_keep_validity_and_resource_refusal_distinct() {
    use super::{FloatSemanticEvaluationError, FloatSemanticOperationIdentity};
    for carrier in [
        FixedInteger::signed(1),
        FixedInteger::unsigned(13),
        FixedInteger::signed(257),
        FixedInteger::unsigned(u64::MAX),
    ] {
        for identity in [
            FloatSemanticOperationIdentity::FromInteger(carrier),
            FloatSemanticOperationIdentity::ToIntegerExact(carrier),
            FloatSemanticOperationIdentity::ToIntegerSaturating(carrier),
        ] {
            let operation = FloatSemanticOperation::from_operation_identity(identity).unwrap();
            let contract = operation.contract_identity();
            assert_eq!(
                FloatSemanticOperation::for_contract_identity(&contract),
                Some(operation)
            );
            let mut altered = contract;
            altered.operation =
                FloatSemanticOperationIdentity::ToIntegerExact(FixedInteger::unsigned(7));
            assert!(FloatSemanticOperation::for_contract_identity(&altered).is_none());
            let arguments = if matches!(identity, FloatSemanticOperationIdentity::FromInteger(_)) {
                vec![
                    FloatSemanticOperand::Format(FloatFormat::BINARY64),
                    FloatSemanticOperand::Integer(BigInt::zero()),
                ]
            } else {
                vec![FloatSemanticOperand::Meaning(FloatMeaning::from_f64(0.0))]
            };
            operation
                .kernel_discharge(&arguments, 0)
                .expect("zero needs no endpoint");
        }
    }
    let huge = FixedInteger::unsigned(u64::MAX);
    assert_eq!(
        FloatSemantics::to_integer_exact(&FloatMeaning::from_f64(42.75), huge).unwrap(),
        BigInt::from_u64(42)
    );
    let saturated = FloatSemanticOperation::from_operation_identity(
        FloatSemanticOperationIdentity::ToIntegerSaturating(huge),
    )
    .unwrap();
    assert_eq!(
        saturated.kernel_discharge(
            &[FloatSemanticOperand::Meaning(FloatMeaning::from_f64(
                f64::INFINITY
            ))],
            4096
        ),
        Err(FloatSemanticEvaluationError::IntegerConversion(
            FloatToIntegerError::MaterializationLimit {
                required_bits: u64::MAX,
                maximum_bits: 4096
            }
        ))
    );
    let u13 = FixedInteger::unsigned(13);
    let overflow = FloatMeaning::from_f64(8192.0);
    assert_eq!(
        FloatSemantics::to_integer_exact(&overflow, u13),
        Err(FloatToIntegerError::OutOfRange)
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(&overflow, u13, 13).unwrap(),
        BigInt::from_u64(8191)
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(&overflow, u13, 12),
        Err(FloatToIntegerError::MaterializationLimit {
            required_bits: 13,
            maximum_bits: 12
        })
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(
            &FloatMeaning::from_f64(f64::NEG_INFINITY),
            FixedInteger::signed(1),
            1
        )
        .unwrap(),
        BigInt::from_i64(-1)
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(
            &FloatMeaning::from_f64(f64::INFINITY),
            FixedInteger::signed(1),
            0
        )
        .unwrap(),
        BigInt::zero()
    );
}

use super::{
    FLOAT_SEMANTIC_OPERATIONS, FixedInteger, FloatClass, FloatFormat, FloatMeaning,
    FloatPolicyTrap, FloatSemanticComparison, FloatSemanticOperand, FloatSemanticOperation,
    FloatSemanticResult, FloatSemanticValueKind, FloatSemantics, FloatToIntegerError,
    RoundingDirection,
};

fn meaning32(value: f32) -> FloatMeaning {
    FloatMeaning::from_f32(value)
}

#[test]
fn format_records_match_the_core_surface() {
    assert_eq!(FloatFormat::BINARY32.precision, 24);
    assert_eq!(FloatFormat::BINARY32.minimum_subnormal_exponent, -149);
    assert_eq!(FloatFormat::BINARY64.precision, 53);
    assert_eq!(FloatFormat::BINARY64.minimum_subnormal_exponent, -1074);
}

#[test]
fn decode_encode_round_trips_non_nan_binary_values() {
    for bits in [
        0u32,
        1,
        0x007f_ffff,
        0x0080_0000,
        0x3f80_0000,
        0x7f7f_ffff,
        0x7f80_0000,
        0x8000_0000,
        0xff80_0000,
    ] {
        let value = f32::from_bits(bits);
        assert_eq!(FloatMeaning::from_f32(value).to_f32().to_bits(), bits);
    }
    for bits in [
        0u64,
        1,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
        0x7ff0_0000_0000_0000,
        0x8000_0000_0000_0000,
        0xfff0_0000_0000_0000,
    ] {
        let value = f64::from_bits(bits);
        assert_eq!(FloatMeaning::from_f64(value).to_f64().to_bits(), bits);
    }
}

#[test]
fn binary32_arithmetic_rounds_at_each_named_operation() {
    let large = meaning32(16_777_216.0);
    let one = meaning32(1.0);
    let rounded_sum = FloatSemantics::add(FloatFormat::BINARY32, &large, &one);
    assert_eq!(rounded_sum.to_f32(), 16_777_216.0);
    let difference = FloatSemantics::subtract(FloatFormat::BINARY32, &rounded_sum, &large);
    assert_eq!(difference.to_f32().to_bits(), 0.0f32.to_bits());
}

#[test]
fn specials_and_partial_comparisons_follow_the_settled_laws() {
    let positive_zero = meaning32(0.0);
    let negative_zero = meaning32(-0.0);
    let one = meaning32(1.0);
    let infinity = FloatSemantics::divide(FloatFormat::BINARY32, &one, &positive_zero);
    let negative_infinity = FloatSemantics::divide(FloatFormat::BINARY32, &one, &negative_zero);
    let nan = FloatSemantics::divide(FloatFormat::BINARY32, &positive_zero, &positive_zero);

    assert_eq!(infinity.to_f32(), f32::INFINITY);
    assert_eq!(negative_infinity.to_f32(), f32::NEG_INFINITY);
    assert!(nan.is_nan());
    assert!(!FloatSemantics::equal(&nan, &nan));
    assert!(FloatSemantics::not_equal(&nan, &nan));
    assert!(!FloatSemantics::less(&nan, &one));
    assert!(!FloatSemantics::greater_or_equal(&nan, &one));
    assert_eq!(
        FloatSemantics::minimum(&nan, &one).to_f32().to_bits(),
        one.to_f32().to_bits()
    );
    assert!(FloatSemantics::minimum(&one, &nan).is_nan());
}

#[test]
fn signed_zero_survives_exact_arithmetic_and_rounding() {
    let negative_zero = meaning32(-0.0);
    let sum = FloatSemantics::add(FloatFormat::BINARY32, &negative_zero, &negative_zero);
    assert_eq!(sum.to_f32().to_bits(), (-0.0f32).to_bits());
    let negated = FloatSemantics::negate(FloatFormat::BINARY32, &negative_zero);
    assert_eq!(negated.to_f32().to_bits(), 0.0f32.to_bits());
}

#[test]
fn exact_directed_cancellation_sign_depends_on_the_mode_and_both_inputs() {
    let one = FloatMeaning::from_f64(1.0);
    let minus_one = FloatMeaning::from_f64(-1.0);
    let positive_zero = FloatMeaning::Zero { negative: false };
    let negative_zero = FloatMeaning::Zero { negative: true };
    for format in [FloatFormat::BINARY32, FloatFormat::BINARY64] {
        for (direction, expected) in [
            (RoundingDirection::TowardNegative, &negative_zero),
            (RoundingDirection::TowardZero, &positive_zero),
            (RoundingDirection::TowardPositive, &positive_zero),
            (RoundingDirection::NearestTiesToEven, &positive_zero),
        ] {
            assert_eq!(
                &FloatSemantics::fused_multiply_add_directed(
                    format, &one, &one, &minus_one, direction
                ),
                expected
            );
            assert_eq!(
                &FloatSemantics::fused_multiply_add_directed(
                    format,
                    &one,
                    &positive_zero,
                    &positive_zero,
                    direction
                ),
                &positive_zero
            );
            assert_eq!(
                &FloatSemantics::fused_multiply_add_directed(
                    format,
                    &one,
                    &negative_zero,
                    &negative_zero,
                    direction
                ),
                &negative_zero
            );
        }
        assert_eq!(
            FloatSemantics::add_toward_negative(format, &one, &minus_one),
            negative_zero
        );
        assert_eq!(
            FloatSemantics::subtract_toward_negative(format, &one, &one),
            negative_zero
        );
    }
}

#[test]
fn fused_and_multiply_then_add_are_distinct_operations() {
    let left = meaning32(f32::from_bits(0x3f80_0001));
    let right = left.clone();
    let addend = meaning32(f32::from_bits(0xbf80_0002));
    let unfused = FloatSemantics::multiply_then_add(FloatFormat::BINARY32, &left, &right, &addend);
    let fused = FloatSemantics::fused_multiply_add(FloatFormat::BINARY32, &left, &right, &addend);

    assert_eq!(unfused.to_f32().to_bits(), 0.0f32.to_bits());
    assert_eq!(
        fused.to_f32().to_bits(),
        left.to_f32()
            .mul_add(right.to_f32(), addend.to_f32())
            .to_bits()
    );
    assert_ne!(fused.to_f32().to_bits(), unfused.to_f32().to_bits());
}

#[test]
fn directed_rounding_is_explicit_and_sign_aware() {
    let positive_halfway = ExactFloat::from_decimal_str("1.000000059604644775390625").unwrap();
    let negative_halfway = ExactFloat::from_decimal_str("-1.000000059604644775390625").unwrap();

    let nearest = FloatSemantics::round_exact(FloatFormat::BINARY32, positive_halfway.clone());
    let upward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        positive_halfway,
        RoundingDirection::TowardPositive,
    );
    let downward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        negative_halfway,
        RoundingDirection::TowardNegative,
    );

    assert_eq!(nearest.to_f32().to_bits(), 1.0f32.to_bits());
    assert_eq!(upward.to_f32().to_bits(), 1.0f32.to_bits() + 1);
    assert_eq!(downward.to_f32().to_bits(), (-1.0f32).to_bits() + 1);
}

#[test]
fn directed_named_arithmetic_rounds_the_exact_operation_result() {
    let one = meaning32(1.0);
    let half_ulp = meaning32(f32::from_bits((127 - 24) << 23));
    let nearest = FloatSemantics::add(FloatFormat::BINARY32, &one, &half_ulp);
    let upward = FloatSemantics::add_toward_positive(FloatFormat::BINARY32, &one, &half_ulp);
    assert_eq!(nearest.to_f32().to_bits(), 1.0f32.to_bits());
    assert_eq!(upward.to_f32().to_bits(), 1.0f32.to_bits() + 1);

    let three = meaning32(3.0);
    let quotient = FloatSemantics::divide_toward_zero(FloatFormat::BINARY32, &one, &three);
    assert_eq!(quotient.to_f32().to_bits(), 0x3eaa_aaaa);
}

#[test]
fn directed_underflow_preserves_the_outward_minimum_subnormal() {
    let minimum_subnormal = ExactFloat::from_f32(f32::from_bits(1));
    let two = ExactFloat::from_decimal_str("2").unwrap();
    let positive_half = minimum_subnormal.div(&two);
    let negative_half = positive_half.negate();

    let nearest = FloatSemantics::round_exact(FloatFormat::BINARY32, positive_half.clone());
    let upward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        positive_half,
        RoundingDirection::TowardPositive,
    );
    let downward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        negative_half,
        RoundingDirection::TowardNegative,
    );

    assert_eq!(nearest.to_f32().to_bits(), 0.0f32.to_bits());
    assert_eq!(upward.to_f32().to_bits(), 1);
    assert_eq!(downward.to_f32().to_bits(), 0x8000_0001);
}

#[test]
fn directed_overflow_chooses_infinity_or_max_finite_by_sign() {
    let positive = ExactFloat::from_decimal_str("1e1000").unwrap();
    let negative = ExactFloat::from_decimal_str("-1e1000").unwrap();

    let toward_zero = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        positive.clone(),
        RoundingDirection::TowardZero,
    );
    let upward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        positive,
        RoundingDirection::TowardPositive,
    );
    let negative_upward = FloatSemantics::round_exact_directed(
        FloatFormat::BINARY32,
        negative,
        RoundingDirection::TowardPositive,
    );

    assert_eq!(toward_zero.to_f32().to_bits(), f32::MAX.to_bits());
    assert_eq!(upward.to_f32(), f32::INFINITY);
    assert_eq!(negative_upward.to_f32().to_bits(), (-f32::MAX).to_bits());
}

#[test]
fn trapping_policy_checks_the_result_including_propagated_nonfinites() {
    let finite = meaning32(1.0);
    let nan = FloatMeaning::NaN;
    let infinity = FloatMeaning::Infinity { negative: false };

    assert_eq!(
        FloatSemantics::apply_trapping_policy(finite.clone()),
        Ok(finite)
    );
    assert_eq!(
        FloatSemantics::apply_trapping_policy(nan),
        Err(FloatPolicyTrap::NaNResult)
    );
    assert_eq!(
        FloatSemantics::apply_trapping_policy(infinity),
        Err(FloatPolicyTrap::InfinityResult)
    );
}

#[test]
fn saturating_policy_clamps_only_finite_operand_magnitude_overflow() {
    let one = meaning32(1.0);
    let zero = meaning32(0.0);
    let infinity = FloatMeaning::Infinity { negative: false };
    let negative_infinity = FloatMeaning::Infinity { negative: true };
    let nan = FloatMeaning::NaN;

    assert_eq!(
        FloatSemantics::apply_saturating_policy(
            FloatFormat::BINARY32,
            &[&one, &one],
            infinity.clone(),
        )
        .to_f32()
        .to_bits(),
        f32::MAX.to_bits()
    );
    assert_eq!(
        FloatSemantics::apply_saturating_policy(
            FloatFormat::BINARY32,
            &[&one, &one],
            negative_infinity,
        )
        .to_f32()
        .to_bits(),
        (-f32::MAX).to_bits()
    );
    assert_eq!(
        FloatSemantics::apply_saturating_policy(
            FloatFormat::BINARY32,
            &[&infinity, &one],
            infinity.clone(),
        ),
        infinity
    );
    assert_eq!(
        FloatSemantics::apply_saturating_policy(FloatFormat::BINARY32, &[&one, &one], nan.clone()),
        nan
    );
    assert_eq!(
        FloatSemantics::apply_saturating_policy(
            FloatFormat::BINARY32,
            &[&one, &one, &zero],
            FloatMeaning::Infinity { negative: false },
        )
        .to_f32()
        .to_bits(),
        f32::MAX.to_bits()
    );
    assert_eq!(
        FloatSemantics::apply_saturating_divide_policy(
            FloatFormat::BINARY32,
            &one,
            &zero,
            FloatMeaning::Infinity { negative: false },
        ),
        FloatMeaning::Infinity { negative: false }
    );
}

#[test]
fn classification_distinguishes_normal_subnormal_zero_and_specials() {
    assert_eq!(
        FloatSemantics::classify(FloatFormat::BINARY32, &meaning32(f32::MIN_POSITIVE)),
        FloatClass::Normal { negative: false }
    );
    assert_eq!(
        FloatSemantics::classify(FloatFormat::BINARY32, &meaning32(f32::from_bits(1))),
        FloatClass::Subnormal { negative: false }
    );
    assert_eq!(
        FloatSemantics::classify(FloatFormat::BINARY32, &meaning32(-0.0)),
        FloatClass::Zero { negative: true }
    );
    assert_eq!(
        FloatSemantics::classify(FloatFormat::BINARY32, &meaning32(f32::NEG_INFINITY)),
        FloatClass::Infinity { negative: true }
    );
    assert_eq!(
        FloatSemantics::classify(FloatFormat::BINARY32, &meaning32(f32::NAN)),
        FloatClass::NaN
    );
}

#[test]
fn float_to_integer_operations_share_truncation_and_policy_edges() {
    let negative_fraction = FloatMeaning::from_f64(-0.5);
    let negative_one = FloatMeaning::from_f64(-1.0);
    let positive_overflow = FloatMeaning::from_f64(256.0);
    let nan = FloatMeaning::from_f64(f64::NAN);

    assert_eq!(
        FloatSemantics::to_integer_exact(&negative_fraction, FixedInteger::unsigned(8))
            .unwrap()
            .to_u64(),
        Some(0)
    );
    assert_eq!(
        FloatSemantics::to_integer_exact(&negative_one, FixedInteger::unsigned(8)),
        Err(FloatToIntegerError::OutOfRange)
    );
    assert_eq!(
        FloatSemantics::to_integer_trapping(&nan, FixedInteger::signed(32)),
        Err(FloatToIntegerError::NonFinite)
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(&positive_overflow, FixedInteger::unsigned(8), 4096)
            .unwrap()
            .to_u64(),
        Some(255)
    );
    assert_eq!(
        FloatSemantics::to_integer_saturating(&nan, FixedInteger::signed(32), 4096)
            .unwrap()
            .to_i64(),
        Some(0)
    );
}

#[test]
fn integer_to_float_conversion_rounds_exact_full_width_values() {
    let maximum_u64 = BigInt::from_u64(u64::MAX);
    let nearest = FloatSemantics::from_integer(FloatFormat::BINARY64, &maximum_u64).to_f64();
    let downward =
        FloatSemantics::from_integer_toward_zero(FloatFormat::BINARY64, &maximum_u64).to_f64();

    assert_eq!(nearest.to_bits(), (u64::MAX as f64).to_bits());
    assert!(downward < nearest);
    assert_eq!(
        FloatSemantics::to_integer_saturating(
            &FloatMeaning::from_f64(f64::INFINITY),
            FixedInteger::unsigned(64),
            4096,
        )
        .unwrap()
        .to_u64(),
        Some(u64::MAX)
    );
}

#[test]
fn square_root_is_exactly_rounded_without_host_arithmetic() {
    let two32 = meaning32(2.0);
    let nearest32 = FloatSemantics::square_root(FloatFormat::BINARY32, &two32);
    let upward32 = FloatSemantics::square_root_toward_positive(FloatFormat::BINARY32, &two32);
    assert_eq!(nearest32.to_f32().to_bits(), 0x3fb5_04f3);
    assert_eq!(upward32.to_f32().to_bits(), 0x3fb5_04f4);

    let two64 = FloatMeaning::from_f64(2.0);
    let nearest64 = FloatSemantics::square_root(FloatFormat::BINARY64, &two64);
    assert_eq!(nearest64.to_f64().to_bits(), 2.0f64.sqrt().to_bits());

    let perfect = FloatMeaning::from_f64(64.0);
    assert_eq!(
        FloatSemantics::square_root(FloatFormat::BINARY64, &perfect).to_f64(),
        8.0
    );
}

#[test]
fn square_root_preserves_signed_zero_and_rejects_negative_values() {
    let negative_zero = meaning32(-0.0);
    let negative_one = meaning32(-1.0);
    let positive_infinity = meaning32(f32::INFINITY);

    assert_eq!(
        FloatSemantics::square_root(FloatFormat::BINARY32, &negative_zero)
            .to_f32()
            .to_bits(),
        (-0.0f32).to_bits()
    );
    assert!(FloatSemantics::square_root(FloatFormat::BINARY32, &negative_one).is_nan());
    assert_eq!(
        FloatSemantics::square_root(FloatFormat::BINARY32, &positive_infinity).to_f32(),
        f32::INFINITY
    );
}

#[test]
fn square_root_matches_ieee_reference_across_format_boundaries() {
    for bits in [
        1u32,
        2,
        0x007f_ffff,
        0x0080_0000,
        0x3f00_0000,
        0x3f80_0000,
        0x4000_0000,
        0x4b00_0001,
        0x7f7f_ffff,
    ] {
        let value = f32::from_bits(bits);
        let actual =
            FloatSemantics::square_root(FloatFormat::BINARY32, &FloatMeaning::from_f32(value))
                .to_f32();
        assert_eq!(
            actual.to_bits(),
            value.sqrt().to_bits(),
            "binary32 {bits:#x}"
        );
    }
    for bits in [
        1u64,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x3fe0_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0x4000_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
    ] {
        let value = f64::from_bits(bits);
        let actual =
            FloatSemantics::square_root(FloatFormat::BINARY64, &FloatMeaning::from_f64(value))
                .to_f64();
        assert_eq!(
            actual.to_bits(),
            value.sqrt().to_bits(),
            "binary64 {bits:#x}"
        );
    }
}

#[test]
fn rows_are_distinct_by_complete_signature_and_overloads_do_not_collide() {
    assert_eq!(FLOAT_SEMANTIC_OPERATIONS.len(), 41);
    let keys = FLOAT_SEMANTIC_OPERATIONS
        .iter()
        .map(|row| (row.name, row.parameters(), row.result))
        .collect::<HashSet<_>>();
    assert_eq!(keys.len(), FLOAT_SEMANTIC_OPERATIONS.len());
    let commitments = FLOAT_SEMANTIC_OPERATIONS
        .iter()
        .map(|row| row.contract_identity().commitment)
        .collect::<HashSet<_>>();
    assert_eq!(commitments.len(), FLOAT_SEMANTIC_OPERATIONS.len());
    let i8_row = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Integer(FixedInteger::signed(8)),
        ],
        FloatSemanticValueKind::Meaning,
    )
    .expect("i8 overload");
    let u64_row = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Integer(FixedInteger::unsigned(64)),
        ],
        FloatSemanticValueKind::Meaning,
    )
    .expect("u64 overload");
    assert_ne!(i8_row.identity(), u64_row.identity());
    assert_ne!(i8_row.contract_identity(), u64_row.contract_identity());
}

#[test]
fn leaf_spelling_alone_selects_nothing() {
    assert!(
        FloatSemanticOperation::from_source_identity(
            "Other",
            "add",
            &[
                FloatSemanticValueKind::Format,
                FloatSemanticValueKind::Meaning,
                FloatSemanticValueKind::Meaning
            ],
            FloatSemanticValueKind::Meaning,
        )
        .is_none()
    );
    assert!(
        FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "add",
            &[
                FloatSemanticValueKind::Meaning,
                FloatSemanticValueKind::Meaning
            ],
            FloatSemanticValueKind::Meaning,
        )
        .is_none(),
        "a drifted signature matches no row"
    );
    use FloatSemanticValueKind::{Format, Meaning};
    let binary = [Format, Meaning, Meaning];
    assert!(
        FloatSemanticOperation::from_source_identity("FloatSemantics", "add", &binary, Meaning)
            .is_some()
    );
    assert!(
        FloatSemanticOperation::from_source_identity("FloatSemantics", "hypot", &binary, Meaning)
            .is_none()
    );
    for invalid in ["to_u08", "to_u16", "to_u8_saturating_extra", "Other::to_u8"] {
        assert!(
            FloatSemanticOperation::from_source_identity(
                "FloatSemantics",
                invalid,
                &[Meaning],
                FloatSemanticValueKind::Integer(FixedInteger::U8)
            )
            .is_none()
        );
    }
}

fn signature_operands(row: &FloatSemanticOperation) -> Vec<FloatSemanticOperand> {
    row.parameters()
        .iter()
        .map(|kind| match kind {
            FloatSemanticValueKind::Format => FloatSemanticOperand::Format(FloatFormat::BINARY32),
            FloatSemanticValueKind::Meaning => {
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(1.0))
            }
            FloatSemanticValueKind::Integer(_) => {
                FloatSemanticOperand::Integer(BigInt::from_u64(1))
            }
            other @ (FloatSemanticValueKind::Class | FloatSemanticValueKind::Bool) => {
                unreachable!("{other:?} is not a declared parameter kind")
            }
        })
        .collect()
}

fn row_named(
    name: &str,
    parameters: &[FloatSemanticValueKind],
    result: FloatSemanticValueKind,
) -> FloatSemanticOperation {
    FloatSemanticOperation::from_source_identity("FloatSemantics", name, parameters, result)
        .expect("catalog row")
}

#[test]
fn contract_identities_rejoin_to_their_own_rows_only() {
    for row in FLOAT_SEMANTIC_OPERATIONS {
        let identity = row.contract_identity();
        let rejoined = FloatSemanticOperation::for_contract_identity(&identity).expect("rejoin");
        assert_eq!(
            rejoined.identity(),
            row.identity(),
            "{} rejoins to the declared row ordinal",
            row.name
        );
        assert_eq!(rejoined.contract_identity(), identity);
        let mut drifted = identity;
        drifted.commitment[0] ^= 1;
        assert!(FloatSemanticOperation::for_contract_identity(&drifted).is_none());
        let mut stale_version = identity;
        stale_version.catalog_version += 1;
        assert!(FloatSemanticOperation::for_contract_identity(&stale_version).is_none());
    }
    let mut out_of_range = FLOAT_SEMANTIC_OPERATIONS[0].contract_identity();
    out_of_range.operation = super::FloatSemanticOperationIdentity::Fixed(u8::MAX);
    assert!(FloatSemanticOperation::for_contract_identity(&out_of_range).is_none());
}

#[test]
fn every_row_discharges_a_signature_shaped_application() {
    for row in FLOAT_SEMANTIC_OPERATIONS {
        let arguments = signature_operands(row);
        let discharge = row
            .kernel_discharge(&arguments, 4096)
            .unwrap_or_else(|error| panic!("{} failed to discharge: {error:?}", row.name));
        assert_eq!(discharge.contract, row.contract_identity());
        assert!(discharge.result.matches_kind(row.result));
    }
}

#[test]
fn discharged_results_match_the_kernel_directly() {
    let left = FloatMeaning::from_f32(0.1);
    let right = FloatMeaning::from_f32(0.2);
    let add = row_named(
        "add",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    );
    let discharge = add
        .kernel_discharge(
            &[
                FloatSemanticOperand::Format(FloatFormat::BINARY32),
                FloatSemanticOperand::Meaning(left.clone()),
                FloatSemanticOperand::Meaning(right.clone()),
            ],
            4096,
        )
        .expect("add discharges");
    assert_eq!(
        discharge.result,
        FloatSemanticResult::Meaning(FloatSemantics::add(FloatFormat::BINARY32, &left, &right))
    );
    let equal = row_named(
        "equal",
        &[
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Bool,
    );
    assert_eq!(
        equal
            .kernel_discharge(
                &[
                    FloatSemanticOperand::Meaning(left.clone()),
                    FloatSemanticOperand::Meaning(right.clone()),
                ],
                4096
            )
            .expect("equal discharges")
            .result,
        FloatSemanticResult::Bool(FloatSemantics::equal(&left, &right))
    );
}

#[test]
fn completed_comparison_laws_agree_with_ieee_kernels() {
    let comparisons = [
        FloatSemanticComparison::Equal,
        FloatSemanticComparison::NotEqual,
        FloatSemanticComparison::Less,
        FloatSemanticComparison::LessOrEqual,
        FloatSemanticComparison::Greater,
        FloatSemanticComparison::GreaterOrEqual,
    ];
    let values = [
        FloatMeaning::from_f32(0.0),
        FloatMeaning::from_f32(-0.0),
        FloatMeaning::from_f32(1.0),
        FloatMeaning::from_f32(-1.0),
        FloatMeaning::from_f32(f32::MIN_POSITIVE),
        FloatMeaning::from_f32(f32::MAX),
        FloatMeaning::from_f32(f32::INFINITY),
        FloatMeaning::from_f32(f32::NEG_INFINITY),
        FloatMeaning::NaN,
    ];
    for comparison in comparisons {
        for value in &values {
            assert_eq!(
                comparison.same_meaning_truth(Some(FloatSemantics::is_nan(value))),
                Some(comparison.evaluate(value, value))
            );
            assert_eq!(
                comparison.unordered_truth(),
                comparison.evaluate(value, &FloatMeaning::NaN)
            );
            assert_eq!(
                comparison.unordered_truth(),
                comparison.evaluate(&FloatMeaning::NaN, value)
            );
        }
    }
    assert_eq!(
        FloatSemanticComparison::Equal.same_meaning_truth(None),
        None
    );
    assert_eq!(
        FloatSemanticComparison::NotEqual.same_meaning_truth(None),
        None
    );
    assert_eq!(
        FloatSemanticComparison::Less.same_meaning_truth(None),
        Some(false)
    );
    assert_eq!(
        FloatSemanticComparison::Greater.same_meaning_truth(None),
        Some(false)
    );
}

#[test]
fn discharge_keeps_meaning_equality_distinct_from_ieee_comparison() {
    let add = row_named(
        "add",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    );
    let discharged_nan = add
        .kernel_discharge(
            &[
                FloatSemanticOperand::Format(FloatFormat::BINARY32),
                FloatSemanticOperand::Meaning(FloatMeaning::NaN),
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(1.0)),
            ],
            4096,
        )
        .expect("add(NaN, 1) discharges")
        .result;
    assert_eq!(
        discharged_nan,
        FloatSemanticResult::Meaning(FloatMeaning::NaN)
    );
    let equal = row_named(
        "equal",
        &[
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Bool,
    );
    assert_eq!(
        equal
            .kernel_discharge(
                &[
                    FloatSemanticOperand::Meaning(FloatMeaning::NaN),
                    FloatSemanticOperand::Meaning(FloatMeaning::NaN),
                ],
                4096
            )
            .expect("equal(NaN, NaN) discharges")
            .result,
        FloatSemanticResult::Bool(false)
    );
}

#[test]
fn discharge_preserves_the_signed_zero_distinction() {
    let add = row_named(
        "add",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    );
    let discharged = add
        .kernel_discharge(
            &[
                FloatSemanticOperand::Format(FloatFormat::BINARY32),
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(0.0)),
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(-0.0)),
            ],
            4096,
        )
        .expect("add(+0, -0) discharges")
        .result;
    assert_eq!(
        discharged,
        FloatSemanticResult::Meaning(FloatMeaning::Zero { negative: false })
    );
    assert_ne!(
        discharged,
        FloatSemanticResult::Meaning(FloatMeaning::Zero { negative: true })
    );
    let equal = row_named(
        "equal",
        &[
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Bool,
    );
    assert_eq!(
        equal
            .kernel_discharge(
                &[
                    FloatSemanticOperand::Meaning(FloatMeaning::from_f32(0.0)),
                    FloatSemanticOperand::Meaning(FloatMeaning::from_f32(-0.0)),
                ],
                4096
            )
            .expect("equal(+0, -0) discharges")
            .result,
        FloatSemanticResult::Bool(true)
    );
}

#[test]
fn discharge_enforces_declared_carriers_and_conversion_domains() {
    let from_i8 = row_named(
        "from_integer",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Integer(FixedInteger::signed(8)),
        ],
        FloatSemanticValueKind::Meaning,
    );
    for value in [300_u64, 200_u64] {
        let literal = if value == 200_u64 {
            BigInt::from_u64(value).negate()
        } else {
            BigInt::from_u64(value)
        };
        assert!(
            from_i8
                .kernel_discharge(
                    &[
                        FloatSemanticOperand::Format(FloatFormat::BINARY32),
                        FloatSemanticOperand::Integer(literal),
                    ],
                    4096
                )
                .is_err(),
            "out-of-carrier integer operand must not discharge"
        );
    }
    let discharged = from_i8
        .kernel_discharge(
            &[
                FloatSemanticOperand::Format(FloatFormat::BINARY32),
                FloatSemanticOperand::Integer(BigInt::from_u64(100)),
            ],
            4096,
        )
        .expect("in-carrier from_integer discharges")
        .result;
    assert_eq!(
        discharged,
        FloatSemanticResult::Meaning(FloatMeaning::from_f32(100.0))
    );

    let to_i8 = row_named(
        "to_i8",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::signed(8)),
    );
    assert!(
        to_i8
            .kernel_discharge(
                &[FloatSemanticOperand::Meaning(FloatMeaning::from_f32(300.0))],
                4096
            )
            .is_err()
    );
    let to_i8_saturating = row_named(
        "to_i8_saturating",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::signed(8)),
    );
    assert_eq!(
        to_i8_saturating
            .kernel_discharge(
                &[FloatSemanticOperand::Meaning(FloatMeaning::from_f32(300.0))],
                4096
            )
            .expect("saturating conversion discharges")
            .result,
        FloatSemanticResult::Integer(BigInt::from_u64(127))
    );
}

#[test]
fn integer_carrier_images_preserve_rounded_bounds_and_signature() {
    for carrier in [
        FixedInteger::signed(8),
        FixedInteger::signed(16),
        FixedInteger::signed(32),
        FixedInteger::signed(64),
        FixedInteger::unsigned(8),
        FixedInteger::unsigned(16),
        FixedInteger::unsigned(32),
        FixedInteger::unsigned(64),
    ] {
        let conversion = row_named(
            "from_integer",
            &[
                FloatSemanticValueKind::Format,
                FloatSemanticValueKind::Integer(carrier),
            ],
            FloatSemanticValueKind::Meaning,
        );
        let minimum = FloatSemantics::integer_endpoint(carrier, true, 4096).unwrap();
        let maximum = FloatSemantics::integer_endpoint(carrier, false, 4096).unwrap();
        for format in [FloatFormat::BINARY32, FloatFormat::BINARY64] {
            let (lower, upper) = conversion
                .integer_operand_image(format, carrier, &minimum, &maximum)
                .expect("every builtin Integer image is finite");
            assert!(FloatSemantics::is_finite(&lower));
            assert!(FloatSemantics::is_finite(&upper));
            assert!(FloatSemantics::less_or_equal(&lower, &upper));
            if carrier == FixedInteger::unsigned(64) {
                assert_eq!(upper, FloatMeaning::from_f64(18446744073709551616.0));
            }
        }
        assert!(
            conversion
                .integer_operand_image(
                    FloatFormat::BINARY32,
                    carrier,
                    &minimum,
                    &maximum.add(&BigInt::from_u64(1))
                )
                .is_none()
        );
        assert!(
            conversion
                .integer_operand_image(FloatFormat::BINARY32, carrier, &maximum, &minimum)
                .is_none()
        );
        let other = if carrier == FixedInteger::signed(8) {
            FixedInteger::unsigned(8)
        } else {
            FixedInteger::signed(8)
        };
        assert!(
            conversion
                .integer_operand_image(
                    FloatFormat::BINARY32,
                    other,
                    &BigInt::zero(),
                    &BigInt::from_u64(1)
                )
                .is_none()
        );
        assert!(
            conversion
                .integer_operand_image(
                    FloatFormat {
                        precision: 8,
                        ..FloatFormat::BINARY32
                    },
                    carrier,
                    &minimum,
                    &maximum
                )
                .is_none()
        );
    }
}

#[test]
fn ordered_predicate_images_follow_classification_laws() {
    let finite = row_named(
        "is_finite",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Bool,
    );
    let infinite = row_named(
        "is_infinite",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Bool,
    );
    let nan = row_named(
        "is_nan",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Bool,
    );
    let lower = FloatMeaning::from_f64(-1.0);
    let upper = FloatMeaning::from_f64(1.0);
    assert_eq!(
        finite.ordered_interval_predicate(&lower, &upper),
        Some(true)
    );
    assert_eq!(
        infinite.ordered_interval_predicate(&lower, &upper),
        Some(false)
    );
    assert_eq!(nan.ordered_interval_predicate(&lower, &upper), Some(false));
    let negative_infinity = FloatMeaning::from_f64(f64::NEG_INFINITY);
    let positive_infinity = FloatMeaning::from_f64(f64::INFINITY);
    assert_eq!(
        finite.ordered_interval_predicate(&negative_infinity, &positive_infinity),
        None
    );
    assert_eq!(
        infinite.ordered_interval_predicate(&negative_infinity, &positive_infinity),
        None
    );
    assert_eq!(
        infinite.ordered_interval_predicate(&positive_infinity, &positive_infinity),
        Some(true)
    );
    assert_eq!(finite.ordered_interval_predicate(&upper, &lower), None);
    for predicate in [finite, infinite, nan] {
        assert_eq!(
            predicate.ordered_interval_predicate(&FloatMeaning::NaN, &FloatMeaning::NaN),
            None
        );
    }
}

#[test]
fn malformed_applications_do_not_discharge() {
    let add = row_named(
        "add",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    );
    let one = FloatMeaning::from_f32(1.0);
    assert!(
        add.kernel_discharge(
            &[
                FloatSemanticOperand::Format(FloatFormat::BINARY32),
                FloatSemanticOperand::Meaning(one.clone()),
            ],
            4096
        )
        .is_err()
    );
    assert!(
        add.kernel_discharge(
            &[
                FloatSemanticOperand::Meaning(one.clone()),
                FloatSemanticOperand::Meaning(one.clone()),
                FloatSemanticOperand::Meaning(one),
            ],
            4096
        )
        .is_err(),
        "a Meaning cannot stand at the declared Format position"
    );
    let other_format = FloatFormat {
        precision: 8,
        ..FloatFormat::BINARY32
    };
    assert!(
        add.kernel_discharge(
            &[
                FloatSemanticOperand::Format(other_format),
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(1.0)),
                FloatSemanticOperand::Meaning(FloatMeaning::from_f32(2.0)),
            ],
            4096
        )
        .is_err()
    );
}

#[test]
fn direct_meaning_comparisons_and_zero_alloc_contract_identities_agree_with_reference() {
    use super::FloatSemanticOperationIdentity;
    let neg_inf = FloatMeaning::Infinity { negative: true };
    let neg_one = FloatMeaning::from_f64(-1.0);
    let neg_zero = FloatMeaning::Zero { negative: true };
    let pos_zero = FloatMeaning::Zero { negative: false };
    let pos_one = FloatMeaning::from_f64(1.0);
    let pos_inf = FloatMeaning::Infinity { negative: false };
    let nan = FloatMeaning::NaN;

    let samples = [
        &neg_inf, &neg_one, &neg_zero, &pos_zero, &pos_one, &pos_inf, &nan,
    ];
    for left in samples {
        for right in samples {
            let left_exact = left.to_exact();
            let right_exact = right.to_exact();
            assert_eq!(
                FloatSemantics::equal(left, right),
                left_exact.equal_value(&right_exact)
            );
            assert_eq!(
                FloatSemantics::not_equal(left, right),
                !left_exact.equal_value(&right_exact)
            );
            assert_eq!(
                FloatSemantics::less(left, right),
                left_exact.partial_cmp_value(&right_exact) == Some(std::cmp::Ordering::Less)
            );
            assert_eq!(
                FloatSemantics::less_or_equal(left, right),
                matches!(
                    left_exact.partial_cmp_value(&right_exact),
                    Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                )
            );
            assert_eq!(
                FloatSemantics::greater(left, right),
                left_exact.partial_cmp_value(&right_exact) == Some(std::cmp::Ordering::Greater)
            );
            assert_eq!(
                FloatSemantics::greater_or_equal(left, right),
                matches!(
                    left_exact.partial_cmp_value(&right_exact),
                    Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                )
            );
        }
    }

    // Special-value negation flips sign bit without changing kind.
    assert_eq!(
        FloatSemantics::negate(FloatFormat::BINARY64, &pos_zero),
        neg_zero
    );
    assert_eq!(
        FloatSemantics::negate(FloatFormat::BINARY64, &neg_zero),
        pos_zero
    );
    assert_eq!(
        FloatSemantics::negate(FloatFormat::BINARY64, &pos_inf),
        neg_inf
    );
    assert_eq!(FloatSemantics::negate(FloatFormat::BINARY64, &nan), nan);

    // Zero-allocation contract_identity matches reference format! hashing byte-for-byte.
    let mut operations: Vec<FloatSemanticOperation> = FLOAT_SEMANTIC_OPERATIONS.to_vec();
    for carrier in [
        FixedInteger::signed(1),
        FixedInteger::unsigned(13),
        FixedInteger::signed(64),
        FixedInteger::unsigned(u64::MAX),
    ] {
        operations.push(
            FloatSemanticOperation::from_operation_identity(
                FloatSemanticOperationIdentity::FromInteger(carrier),
            )
            .unwrap(),
        );
        operations.push(
            FloatSemanticOperation::from_operation_identity(
                FloatSemanticOperationIdentity::ToIntegerExact(carrier),
            )
            .unwrap(),
        );
        operations.push(
            FloatSemanticOperation::from_operation_identity(
                FloatSemanticOperationIdentity::ToIntegerSaturating(carrier),
            )
            .unwrap(),
        );
    }
    for operation in operations {
        let mut reference_hasher =
            crate::digest_encoder::DomainDigestEncoder::new(super::FLOAT_SEMANTICS_CONTRACT_DOMAIN);
        reference_hasher.raw(&super::FLOAT_SEMANTICS_CATALOG_VERSION.to_le_bytes());
        reference_hasher.raw(
            format!(
                "toolchain::{}::{}",
                super::FLOAT_SEMANTICS_NAMESPACE,
                operation.name
            )
            .as_bytes(),
        );
        reference_hasher.byte(0);
        for parameter in operation.parameters() {
            reference_hasher.raw(parameter.to_string().as_bytes());
            reference_hasher.byte(0);
        }
        reference_hasher.raw(b"->");
        reference_hasher.raw(operation.result.to_string().as_bytes());
        assert_eq!(
            operation.contract_identity().commitment,
            reference_hasher.finish()
        );
    }
}
