// Bound-mapping tests for correlated, direct, shift, remainder, bitwise, wrapping, and saturating affine forms.

use super::{check_direct_witness, order_bound, rectangle_evidence, typed_lit};
use crate::affine_witness;
use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitness,
    IntegerAffineWitnessError, check_integer_affine_bound_conversion, check_integer_affine_witness,
    integer_affine_truth_bounds, map_integer_affine_bound,
};
use crate::test_dsl::{
    bit_and, bit_or, conjunction, exact_add, exact_div, exact_mul, exact_rem, exact_shl, exact_shr,
    exact_sub, int_context, int_var, math_add, math_le, math_mul, math_shl, math_signed, math_sub,
    math_var, prop_eq, prop_le, prop_lt, saturating_add, saturating_sub, signed_lit, signed_type,
    typed_context, unsigned_lit, unsigned_type, wrapping_add, wrapping_sub,
};
use bignum::BigInt;
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
};

macro_rules! check {
    ($form:expr => $premise:expr => $conclusion:expr) => {
        check_integer_affine_bound_conversion($form, $premise, $conclusion)
    };
}

mod correlated {
    use super::*;

    #[test]
    fn correlated_add_bound_replays_exact_complement_identity_and_relation() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let correlated = int_var(3, integer_type);
        let redirected = int_var(4, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_add(integer_type, left.clone(), right.clone());
        let sum = math_add(math_var(1, integer_type), math_var(2, integer_type));
        let context = int_context(5, integer_type);
        for (endpoint, evidence, expected) in [
            (
                127,
                prop_le(left.clone(), correlated.clone()),
                math_le(sum.clone(), math_signed(127)),
            ),
            (
                -128,
                prop_le(correlated.clone(), left.clone()),
                math_le(math_signed(-128), sum.clone()),
            ),
        ] {
            let axiom = prop_eq(
                correlated.clone(),
                exact_sub(integer_type, lit(endpoint), right.clone()),
            );
            let witness = affine_witness(correlated.clone(), target.clone(), vec![0], vec![None]);
            let checked =
                check_integer_affine_witness(&context, std::slice::from_ref(&axiom), &witness)
                    .expect("correlated add witness");
            assert_eq!(map_integer_affine_bound(&checked, &evidence), Ok(expected));
            assert_eq!(
                map_integer_affine_bound(&checked, &prop_le(left.clone(), redirected.clone())),
                Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)
            );
            assert!(
                check_integer_affine_witness(
                    &context,
                    &[prop_eq(
                        correlated.clone(),
                        exact_sub(integer_type, lit(endpoint), redirected.clone()),
                    )],
                    &witness,
                )
                .is_err(),
                "redirecting the complement operand invalidates the witness",
            );
            assert!(
                check_integer_affine_witness(
                    &context,
                    std::slice::from_ref(&axiom),
                    &IntegerAffineWitness {
                        definition_axioms: Vec::new(),
                        literal_axioms: Vec::new(),
                        ..witness
                    },
                )
                .is_err(),
                "omitting correlated definition custody invalidates the witness",
            );
        }

        let landed_endpoint = int_var(5, integer_type);
        let landing = prop_eq(landed_endpoint.clone(), lit(127));
        let complement = prop_eq(
            correlated.clone(),
            exact_sub(integer_type, landed_endpoint.clone(), right),
        );
        let landed_witness = affine_witness(correlated.clone(), target, vec![1], vec![Some(0)]);
        let landed = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &landed_witness,
        )
        .expect("landed carrier endpoint and complement are replayed in order");
        let comparison = prop_le(left, correlated.clone());
        let claimed = map_integer_affine_bound(&landed, &comparison).unwrap();
        assert_eq!(claimed, math_le(sum.clone(), math_signed(127)));

        let symbolic = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &IntegerAffineWitness {
                literal_axioms: vec![None],
                ..landed_witness.clone()
            },
        )
        .expect("the exact complement also retains its symbolic endpoint");
        assert_eq!(
            map_integer_affine_bound(&symbolic, &comparison),
            Ok(math_le(sum, math_var(5, integer_type)))
        );

        let redirected_complement = prop_eq(
            correlated,
            exact_sub(integer_type, landed_endpoint.clone(), redirected.clone()),
        );
        for (mutation, (axioms, witness)) in [
            (
                vec![landing.clone(), complement.clone()],
                IntegerAffineWitness {
                    literal_axioms: vec![None],
                    ..landed_witness.clone()
                },
            ),
            (
                vec![complement.clone(), landing.clone()],
                IntegerAffineWitness {
                    definition_axioms: vec![0],
                    literal_axioms: vec![Some(1)],
                    ..landed_witness.clone()
                },
            ),
            (
                vec![
                    prop_eq(landed_endpoint.clone(), lit(126)),
                    complement.clone(),
                ],
                landed_witness.clone(),
            ),
            (
                vec![
                    prop_eq(landed_endpoint, ScalarTerm::boolean(true)),
                    complement.clone(),
                ],
                landed_witness.clone(),
            ),
            (
                vec![prop_eq(redirected, lit(127)), complement],
                landed_witness.clone(),
            ),
            (vec![landing, redirected_complement], landed_witness),
        ]
        .into_iter()
        .enumerate()
        {
            assert!(
                check_integer_affine_witness(&context, &axioms, &witness)
                    .and_then(|form| {
                        check!(&form => &comparison => &claimed)
                            .map_err(|_| IntegerAffineWitnessError::TargetMismatch)
                    })
                    .is_err(),
                "the original literal conclusion requires its exact landing: {mutation}",
            );
        }
    }

    #[test]
    fn correlated_subtract_replays_complement_definition_and_endpoint_landing() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let correlated = int_var(3, integer_type);
        let landed_endpoint = int_var(4, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_sub(integer_type, left.clone(), right.clone());
        let context = int_context(5, integer_type);
        let landing = prop_eq(landed_endpoint.clone(), lit(-128));
        let complement = prop_eq(
            correlated.clone(),
            exact_add(integer_type, landed_endpoint, right),
        );
        let witness = affine_witness(correlated.clone(), target, vec![1], vec![Some(0)]);
        let checked = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &witness,
        )
        .expect("landed MIN plus right complement");
        assert_eq!(
            map_integer_affine_bound(&checked, &prop_le(correlated.clone(), left.clone())),
            Ok(math_le(
                math_signed(-128),
                math_sub(math_var(1, integer_type), math_var(2, integer_type)),
            ))
        );
        assert!(
            check_integer_affine_witness(
                &context,
                &[landing, complement.clone()],
                &IntegerAffineWitness {
                    literal_axioms: vec![None],
                    ..witness.clone()
                },
            )
            .is_err(),
            "omitting the endpoint landing rejects",
        );
        let stale = prop_eq(int_var(5, integer_type), lit(-128));
        assert!(
            check_integer_affine_witness(&context, &[stale, complement], &witness).is_err(),
            "redirecting the endpoint landing rejects",
        );
        assert!(
            map_integer_affine_bound(&checked, &prop_le(left, correlated)).is_err(),
            "reversing the authored guard rejects",
        );
    }

    #[test]
    fn correlated_negative_multiply_uses_target_endpoint_and_sign_orientation() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let quotient = int_var(3, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let context = int_context(5, integer_type);
        let target = exact_mul(integer_type, left.clone(), right.clone());
        let product = math_mul(math_var(1, integer_type), math_var(2, integer_type));
        let negative = prop_le(right.clone(), lit(-2));
        for (endpoint, comparison, reversed, expected) in [
            (
                -128,
                prop_le(left.clone(), quotient.clone()),
                prop_le(quotient.clone(), left.clone()),
                math_le(math_signed(-128), product.clone()),
            ),
            (
                127,
                prop_le(quotient.clone(), left.clone()),
                prop_le(left, quotient.clone()),
                math_le(product, math_signed(127)),
            ),
        ] {
            let axiom = prop_eq(
                quotient.clone(),
                exact_div(integer_type, lit(endpoint), right.clone()),
            );
            let checked = check_integer_affine_witness(
                &context,
                std::slice::from_ref(&axiom),
                &affine_witness(quotient.clone(), target.clone(), vec![0], vec![None]),
            )
            .expect("negative quotient witness");
            assert_eq!(
                map_integer_affine_bound(&checked, &conjunction([negative.clone(), comparison])),
                Ok(expected)
            );
            assert_eq!(
                map_integer_affine_bound(&checked, &conjunction([negative.clone(), reversed])),
                Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch),
                "for right=-2, lower uses left<=MIN/right (64) and upper uses MAX/right (-63)<=left",
            );
        }

        let landed_endpoint = int_var(4, integer_type);
        let landing = prop_eq(landed_endpoint.clone(), lit(-128));
        let definition = prop_eq(
            quotient.clone(),
            exact_div(integer_type, landed_endpoint.clone(), right),
        );
        let landed_witness = affine_witness(quotient.clone(), target, vec![1], vec![Some(0)]);
        assert!(
            check_integer_affine_witness(
                &context,
                &[landing.clone(), definition.clone()],
                &landed_witness,
            )
            .is_ok(),
            "an exact earlier endpoint landing is replayed",
        );
        for (axioms, witness) in [
            (
                vec![landing.clone(), definition.clone()],
                IntegerAffineWitness {
                    literal_axioms: vec![None],
                    ..landed_witness.clone()
                },
            ),
            (
                vec![definition.clone(), landing.clone()],
                IntegerAffineWitness {
                    definition_axioms: vec![0],
                    literal_axioms: vec![Some(1)],
                    ..landed_witness.clone()
                },
            ),
            (
                vec![prop_eq(landed_endpoint.clone(), lit(-127)), definition],
                landed_witness.clone(),
            ),
            (
                vec![
                    landing,
                    prop_eq(
                        quotient,
                        exact_div(integer_type, landed_endpoint, int_var(5, integer_type)),
                    ),
                ],
                landed_witness,
            ),
        ] {
            assert!(check_integer_affine_witness(&context, &axioms, &witness).is_err());
        }
    }
}

mod direct {
    use super::*;

    #[test]
    fn direct_add_bound_replays_both_ordered_endpoints_and_rejects_mutations() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_add(integer_type, left.clone(), right.clone());
        let context = int_context(3, integer_type);
        let checked = check_direct_witness(&context, &left, &target)
            .expect("direct mathematical add endpoint");
        let sum = math_add(math_var(1, integer_type), math_var(2, integer_type));
        for (evidence, expected) in [
            (
                conjunction([
                    prop_le(lit(-100), left.clone()),
                    prop_le(lit(20), right.clone()),
                ]),
                math_le(math_signed(-80), sum.clone()),
            ),
            (
                conjunction([
                    prop_le(left.clone(), lit(100)),
                    prop_le(right.clone(), lit(20)),
                ]),
                math_le(sum.clone(), math_signed(120)),
            ),
            (
                conjunction([
                    prop_eq(left.clone(), lit(7)),
                    prop_le(right.clone(), lit(100)),
                ]),
                math_le(sum.clone(), math_signed(107)),
            ),
            (
                conjunction([Proposition::Truth, prop_le(lit(0), right.clone())]),
                math_le(math_signed(-128), sum.clone()),
            ),
            (
                conjunction([Proposition::Truth, prop_le(right.clone(), lit(0))]),
                math_le(sum, math_signed(127)),
            ),
        ] {
            assert_eq!(map_integer_affine_bound(&checked, &evidence), Ok(expected));
        }
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &conjunction([Proposition::Truth, Proposition::Truth])
            ),
            Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)
        );

        let seven = lit(7);
        for (target, root, evidence, expected_sum) in [
            (
                exact_add(integer_type, left.clone(), seven.clone()),
                left.clone(),
                conjunction([prop_le(left.clone(), lit(100)), Proposition::Truth]),
                math_add(math_var(1, integer_type), math_signed(7)),
            ),
            (
                exact_add(integer_type, seven.clone(), right.clone()),
                seven,
                conjunction([Proposition::Truth, prop_le(right.clone(), lit(100))]),
                math_add(math_signed(7), math_var(2, integer_type)),
            ),
        ] {
            let literal_checked = check_direct_witness(&context, &root, &target)
                .expect("direct add with embedded literal");
            assert_eq!(
                map_integer_affine_bound(&literal_checked, &evidence),
                Ok(math_le(expected_sum, math_signed(107)))
            );
        }

        for malformed in [
            prop_le(left.clone(), lit(100)),
            conjunction([
                prop_le(lit(-100), left.clone()),
                prop_le(right.clone(), lit(20)),
            ]),
            conjunction([
                prop_le(int_var(3, integer_type), lit(100)),
                prop_le(right.clone(), lit(20)),
            ]),
            conjunction([prop_le(right, lit(20)), prop_le(left, lit(100))]),
        ] {
            assert_eq!(
                map_integer_affine_bound(&checked, &malformed),
                Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch)
            );
        }

        let wide = signed_type(128);
        let wide_left = int_var(4, wide);
        let wide_right = int_var(5, wide);
        let wide_context = typed_context(&[
            (4, ScalarType::Integer(wide)),
            (5, ScalarType::Integer(wide)),
        ]);
        let wide_target = exact_add(wide, wide_left.clone(), wide_right.clone());
        let wide_checked = check_direct_witness(&wide_context, &wide_left, &wide_target).unwrap();
        assert_eq!(
            map_integer_affine_bound(
                &wide_checked,
                &conjunction([
                    prop_le(signed_lit(wide, i128::MIN), wide_left),
                    prop_le(signed_lit(wide, i128::MIN), wide_right),
                ]),
            ),
            Ok(math_le(
                IntegerMathTerm::big_literal(&BigInt::from_i128(i128::MIN).shl_bits(1)),
                math_add(math_var(4, wide), math_var(5, wide)),
            ))
        );
    }

    #[test]
    fn direct_subtract_bound_replays_opposite_ordered_endpoints_and_rejects_mutations() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_sub(integer_type, left.clone(), right.clone());
        let checked = check_direct_witness(&int_context(5, integer_type), &left, &target)
            .expect("direct subtract witness");
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &conjunction([
                    prop_le(lit(-100), left.clone()),
                    prop_le(right.clone(), lit(20))
                ]),
            ),
            Ok(math_le(
                math_signed(-120),
                math_sub(math_var(1, integer_type), math_var(2, integer_type)),
            ))
        );
        assert!(
            map_integer_affine_bound(
                &checked,
                &conjunction([
                    prop_le(left.clone(), lit(100)),
                    prop_le(lit(-20), right.clone())
                ]),
            )
            .is_ok()
        );
        for malformed in [
            conjunction([
                prop_le(lit(-100), left.clone()),
                prop_le(lit(-20), right.clone()),
            ]),
            conjunction([
                prop_le(right.clone(), lit(20)),
                prop_le(lit(-100), left.clone()),
            ]),
            conjunction([
                prop_le(lit(-100), int_var(3, integer_type)),
                prop_le(right, lit(20)),
            ]),
        ] {
            assert!(
                map_integer_affine_bound(&checked, &malformed).is_err(),
                "mixed orientation, reordered evidence, and redirected operands reject",
            );
        }
        assert!(
            map_integer_affine_bound(
                &checked,
                &conjunction([prop_eq(left.clone(), lit(127)), Proposition::Truth])
            )
            .is_ok(),
            "an exact MAX minuend and carrier-wide subtrahend derive the lower endpoint",
        );
        assert!(
            map_integer_affine_bound(
                &checked,
                &conjunction([prop_eq(left, lit(100)), Proposition::Truth])
            )
            .is_err(),
            "a noncarrier exact minuend cannot orient bare subtrahend inclusion",
        );
    }

    #[test]
    fn direct_multiply_replays_four_corners_and_rejects_order_mutations() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_mul(integer_type, left.clone(), right.clone());
        let checked = check_direct_witness(&int_context(3, integer_type), &left, &target)
            .expect("direct multiply witness");
        let lower = rectangle_evidence(&left, (lit(-4), lit(5)), &right, (lit(-3), lit(2)), true);
        let product = math_mul(math_var(1, integer_type), math_var(2, integer_type));
        assert_eq!(
            map_integer_affine_bound(&checked, &lower),
            Ok(math_le(math_signed(-15), product))
        );
        for malformed in [
            conjunction([
                prop_le(left.clone(), lit(5)),
                prop_le(lit(-4), left.clone()),
                prop_le(lit(-3), right.clone()),
                prop_le(right.clone(), lit(2)),
            ]),
            conjunction([
                prop_le(lit(-4), left.clone()),
                prop_le(left.clone(), lit(5)),
                prop_le(lit(-3), int_var(3, integer_type)),
                prop_le(right.clone(), lit(2)),
            ]),
            conjunction([
                prop_le(lit(-4), left.clone()),
                prop_le(left, lit(5)),
                prop_le(lit(-3), right),
            ]),
        ] {
            assert!(map_integer_affine_bound(&checked, &malformed).is_err());
        }
    }

    #[test]
    fn direct_multiply_requires_oriented_zero_evidence_for_exact_zero_bounds() {
        let integer_type = signed_type(8);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let target = exact_mul(integer_type, left.clone(), right.clone());
        let checked = check_direct_witness(&int_context(2, integer_type), &left, &target)
            .expect("direct multiply witness");
        let zero = signed_lit(integer_type, 0);
        let product = math_mul(math_var(1, integer_type), math_var(2, integer_type));
        let lower = conjunction([
            Proposition::Truth,
            Proposition::Truth,
            prop_le(zero.clone(), right.clone()),
            prop_le(right.clone(), zero.clone()),
        ]);
        assert_eq!(
            map_integer_affine_bound(&checked, &lower),
            Ok(math_le(math_signed(0), product.clone()))
        );
        let upper = conjunction([
            Proposition::Truth,
            Proposition::Truth,
            prop_le(right.clone(), zero.clone()),
            prop_le(zero, right.clone()),
        ]);
        assert_eq!(
            map_integer_affine_bound(&checked, &upper),
            Ok(math_le(product, math_signed(0)))
        );
        let one_equality = prop_eq(right, signed_lit(integer_type, 1));
        assert!(
            map_integer_affine_bound(
                &checked,
                &conjunction([
                    Proposition::Truth,
                    Proposition::Truth,
                    one_equality.clone(),
                    one_equality
                ]),
            )
            .is_err()
        );
    }

    #[test]
    fn direct_shift_bound_replays_count_range_and_sign_oriented_endpoint() {
        let integer_type = signed_type(8);
        let root = int_var(1, integer_type);
        let count = int_var(2, integer_type);
        let lit = |value| signed_lit(integer_type, value);
        let target = exact_shl(integer_type, integer_type, root.clone(), count.clone());
        let checked = check_direct_witness(&int_context(2, integer_type), &root, &target)
            .expect("direct mathematical shift endpoint");
        let lower_count = prop_le(lit(0), count.clone());
        let upper_count = prop_le(count.clone(), lit(3));
        let shifted = math_shl(math_var(1, integer_type), math_var(2, integer_type));
        let mapped = |root_bound| {
            map_integer_affine_bound(
                &checked,
                &conjunction([root_bound, lower_count.clone(), upper_count.clone()]),
            )
        };
        assert_eq!(
            mapped(prop_le(lit(-16), root.clone())),
            Ok(math_le(math_signed(-128), shifted.clone()))
        );
        assert_eq!(
            mapped(prop_le(root.clone(), lit(15))),
            Ok(math_le(shifted.clone(), math_signed(120)))
        );
        assert_eq!(
            mapped(prop_le(lit(2), root.clone())),
            Ok(math_le(math_signed(2), shifted.clone()))
        );
        assert_eq!(
            mapped(prop_le(root.clone(), lit(-2))),
            Ok(math_le(shifted, math_signed(-2)))
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &conjunction([prop_le(root.clone(), lit(15)), upper_count])
            ),
            Err(IntegerAffineBoundConversionError::DirectShiftCountLowerMissing)
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &conjunction([prop_le(root, lit(15)), lower_count, prop_le(count, lit(8))]),
            ),
            Err(IntegerAffineBoundConversionError::DirectShiftCountOutsideValueWidth)
        );
    }
}

#[test]
fn direct_shift_bound_uses_arithmetic_right_shift_for_signed_endpoints() {
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let count = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let target = exact_shr(integer_type, integer_type, root.clone(), count.clone());
    let checked = check_direct_witness(&int_context(2, integer_type), &root, &target).unwrap();
    let lower_count = prop_le(lit(1), count.clone());
    let upper_count = prop_le(count, lit(3));
    for (endpoint, image, lower) in [(-9, -5, true), (-9, -2, false), (9, 1, true), (9, 4, false)] {
        let premise = order_bound(root.clone(), lit(endpoint), lower);
        let expected = order_bound(target.clone(), lit(image), lower);
        let premises = conjunction([premise, lower_count.clone(), upper_count.clone()]);
        assert_eq!(map_integer_affine_bound(&checked, &premises), Ok(expected));
    }
}

#[test]
fn unsigned_remainder_intersects_dividend_bounds_and_rejects_total_image() {
    let integer_type = unsigned_type(32);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |number| unsigned_lit(integer_type, number);
    let definition = prop_eq(
        target.clone(),
        exact_rem(integer_type, root.clone(), lit(256)),
    );
    let form = check_integer_affine_witness(
        &int_context(2, integer_type),
        &[definition],
        &affine_witness(root.clone(), target.clone(), vec![0], vec![None]),
    )
    .unwrap();
    for (bound, expected) in [
        (0, 0),
        (57, 57),
        (255, 255),
        (256, 255),
        (u32::MAX as u128, 255),
    ] {
        let premise = prop_le(root.clone(), lit(bound));
        let conclusion = prop_le(target.clone(), lit(expected));
        assert_eq!(
            map_integer_affine_bound(&form, &premise),
            Ok(conclusion.clone())
        );
        assert_eq!(check!(&form => &premise => &conclusion), Ok(()));
        if expected < 255 {
            assert_eq!(
                check!(&form => &premise => &prop_le(target.clone(), lit(255))),
                Err(IntegerAffineBoundConversionError::ConclusionMismatch),
                "non-Truth total-image remainder conclusion is rejected",
            );
        }
    }
    assert_eq!(
        integer_affine_truth_bounds(&form),
        Ok(vec![
            prop_le(lit(0), target.clone()),
            prop_le(target.clone(), lit(255))
        ])
    );
    for wrong in [56, 58, 255] {
        assert_eq!(
            check!(&form => &prop_le(root.clone(), lit(57)) => &prop_le(target.clone(), lit(wrong))),
            Err(IntegerAffineBoundConversionError::ConclusionMismatch),
            "only the intersected mapping is admitted; relaxation needs order evidence",
        );
    }
    assert_eq!(
        map_integer_affine_bound(&form, &prop_le(lit(57), root.clone())),
        Ok(prop_le(lit(0), target))
    );
    assert_eq!(
        map_integer_affine_bound(&form, &prop_lt(root, lit(57))),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation)
    );
}

#[test]
fn direct_remainder_requires_a_safe_divisor_interval() {
    let integer_type = signed_type(8);
    let dividend = int_var(1, integer_type);
    let divisor = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let target = exact_rem(integer_type, dividend.clone(), divisor.clone());
    let checked = check_direct_witness(&int_context(2, integer_type), &dividend, &target).unwrap();
    let mapped = |dividend_min, divisor_min, divisor_max| {
        let evidence = rectangle_evidence(
            &dividend,
            (lit(dividend_min), lit(127)),
            &divisor,
            (lit(divisor_min), lit(divisor_max)),
            true,
        );
        map_integer_affine_bound(&checked, &evidence)
    };
    let bound = prop_le(lit(-4), target);
    assert_eq!(mapped(-128, 2, 5), Ok(bound.clone()));
    assert_eq!(mapped(-128, -5, -2), Ok(bound.clone()));
    assert_eq!(mapped(-127, -5, -1), Ok(bound));
    assert!(mapped(-128, -5, -1).is_err());
    assert!(mapped(-128, -5, 2).is_err());
}

#[test]
fn signed_remainder_keeps_truncation_bounds_for_both_divisor_signs() {
    let integer_type = signed_type(16);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(2, integer_type);
    for divisor in [-256, 256] {
        let definition = prop_eq(
            target.clone(),
            exact_rem(integer_type, root.clone(), lit(divisor)),
        );
        let form = check_integer_affine_witness(
            &context,
            &[definition],
            &affine_witness(root.clone(), target.clone(), vec![0], vec![None]),
        )
        .unwrap();
        for (bound, upper, expected) in [
            (-57, true, 0),
            (0, true, 0),
            (57, true, 255),
            (-57, false, -255),
            (0, false, 0),
            (57, false, 0),
        ] {
            let premise = order_bound(root.clone(), lit(bound), !upper);
            let conclusion = order_bound(target.clone(), lit(expected), !upper);
            assert_eq!(map_integer_affine_bound(&form, &premise), Ok(conclusion));
        }
    }
}

#[test]
fn maps_upper_and_lower_bounds_across_every_coefficient_sign() {
    let integer_type = signed_type(16);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let form = |coefficient, offset| CheckedIntegerAffineForm {
        root: root.clone(),
        target: target.clone(),
        integer_type,
        coefficient,
        offset,
        endpoint_steps: vec![
            CheckedIntegerEndpointStep::Multiply(coefficient),
            CheckedIntegerEndpointStep::Add(offset),
        ],
    };
    let upper = prop_le(root.clone(), lit(4));
    let lower = prop_le(lit(-3), root.clone());
    for (coefficient, offset, premise, conclusion) in [
        (2, 1, &upper, prop_le(target.clone(), lit(9))),
        (2, 1, &lower, prop_le(lit(-5), target.clone())),
        (-2, 1, &upper, prop_le(lit(-7), target.clone())),
        (-2, 1, &lower, prop_le(target.clone(), lit(7))),
        (0, 5, &upper, prop_le(target.clone(), lit(5))),
        (0, 5, &lower, prop_le(lit(5), target.clone())),
    ] {
        assert_eq!(
            check!(&form(coefficient, offset) => premise => &conclusion),
            Ok(())
        );
    }
    assert_eq!(
        integer_affine_truth_bounds(&form(0, 5)),
        Ok(vec![
            prop_le(lit(5), target.clone()),
            prop_le(target, lit(5))
        ])
    );
}

#[test]
fn affine_bound_mapping_rejects_shape_direction_and_arithmetic_drift() {
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let form = CheckedIntegerAffineForm {
        root: root.clone(),
        target: target.clone(),
        integer_type,
        coefficient: 2,
        offset: 1,
        endpoint_steps: vec![
            CheckedIntegerEndpointStep::Multiply(2),
            CheckedIntegerEndpointStep::Add(1),
        ],
    };
    for (premise, conclusion, expected) in [
        (
            prop_eq(root.clone(), lit(4)),
            prop_le(target.clone(), lit(9)),
            IntegerAffineBoundConversionError::RootBoundNotLessOrEqual,
        ),
        (
            prop_le(int_var(3, integer_type), lit(4)),
            prop_le(target.clone(), lit(9)),
            IntegerAffineBoundConversionError::RootBoundMismatch,
        ),
        (
            prop_le(root.clone(), int_var(3, integer_type)),
            prop_le(target.clone(), lit(9)),
            IntegerAffineBoundConversionError::RootBoundNotTypedLiteral,
        ),
        (
            prop_le(root.clone(), lit(4)),
            prop_le(lit(9), target.clone()),
            IntegerAffineBoundConversionError::ConclusionMismatch,
        ),
        (
            prop_le(root.clone(), lit(100)),
            prop_le(target.clone(), lit(127)),
            IntegerAffineBoundConversionError::MappedBoundOutsideCarrier,
        ),
    ] {
        assert_eq!(check!(&form => &premise => &conclusion), Err(expected));
    }
    let overflow_form = CheckedIntegerAffineForm {
        endpoint_steps: vec![
            CheckedIntegerEndpointStep::Multiply(i128::MAX),
            CheckedIntegerEndpointStep::Add(i128::MAX),
        ],
        ..form
    };
    assert_eq!(
        check!(&overflow_form => &prop_le(root, lit(2)) => &prop_le(target, lit(1))),
        Err(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
    );
}

#[test]
fn a_wide_signed_shift_rounds_negative_endpoints_down() {
    let integer_type = signed_type(257);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let big_lit = |value| ScalarTerm::integer_literal(integer_type, value).unwrap();
    let expression = exact_shr(
        integer_type,
        integer_type,
        root.clone(),
        big_lit(BigInt::from_i64(129)),
    );
    let form = check_integer_affine_witness(
        &int_context(2, integer_type),
        &[prop_eq(target.clone(), expression)],
        &affine_witness(root.clone(), target.clone(), vec![0], vec![None]),
    )
    .unwrap();
    let one = BigInt::from_i64(1);
    let premise = prop_le(root, big_lit(one.shl_bits(130).negate().sub(&one)));
    let result_at_most = |value| prop_le(target.clone(), big_lit(BigInt::from_i64(value)));
    assert_eq!(
        map_integer_affine_bound(&form, &premise),
        Ok(result_at_most(-3))
    );
    assert!(check!(&form => &premise => &result_at_most(-4)).is_err());
    assert_eq!(
        integer_affine_truth_bounds(&form).unwrap(),
        vec![
            prop_le(big_lit(one.shl_bits(127).negate()), target.clone()),
            prop_le(target, big_lit(one.shl_bits(127).sub(&one))),
        ]
    );
}

#[test]
fn maps_mixed_exact_shift_endpoints_and_rejects_witness_tamper() {
    let value_type = unsigned_type(16);
    let i8_type = signed_type(8);
    let i32_type = signed_type(32);
    let root = int_var(1, value_type);
    let first = int_var(2, value_type);
    let second = int_var(3, value_type);
    let target = int_var(4, value_type);
    let landed_count = int_var(5, i8_type);
    let integer = |integer_type: IntegerType, value: i128| {
        ScalarTerm::integer(
            integer_type,
            IntegerValue::for_sign(integer_type.sign(), value).unwrap(),
        )
        .unwrap()
    };
    let axioms = [
        prop_eq(landed_count.clone(), integer(i8_type, 1)),
        prop_eq(
            first.clone(),
            exact_shl(value_type, i8_type, root.clone(), landed_count),
        ),
        prop_eq(
            second.clone(),
            exact_shr(value_type, value_type, first, integer(value_type, 2)),
        ),
        prop_eq(
            target.clone(),
            exact_shl(value_type, i32_type, second, integer(i32_type, 3)),
        ),
    ];
    let context = typed_context(&[
        (1, ScalarType::Integer(value_type)),
        (2, ScalarType::Integer(value_type)),
        (3, ScalarType::Integer(value_type)),
        (4, ScalarType::Integer(value_type)),
        (5, ScalarType::Integer(i8_type)),
    ]);
    let witness = affine_witness(
        root.clone(),
        target.clone(),
        vec![1, 2, 3],
        vec![Some(0), None, None],
    );
    let checked = check_integer_affine_witness(&context, &axioms, &witness)
        .expect("ordered mixed shift witness");
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_le(root, integer(value_type, 63))),
        Ok(prop_le(target, integer(value_type, 248)))
    );
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &axioms,
            &IntegerAffineWitness {
                definition_axioms: vec![1, 3, 2],
                ..witness.clone()
            },
        ),
        Err(IntegerAffineWitnessError::NonCanonicalDefinitionOrder)
    );
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &axioms,
            &IntegerAffineWitness {
                literal_axioms: vec![None, None, None],
                ..witness
            },
        ),
        Err(IntegerAffineWitnessError::ShiftCountNotLanded(1))
    );
}

#[test]
fn wide_bitwise_bounds_replay_embedded_and_landed_literals() {
    let integer_type = unsigned_type(257);
    let root = int_var(1, integer_type);
    let sibling = int_var(2, integer_type);
    let target = int_var(3, integer_type);
    let context = int_context(3, integer_type);
    let one = BigInt::from_u64(1);
    let wide = one.shl_bits(128);
    let big_lit = |value| ScalarTerm::integer_literal(integer_type, value).unwrap();
    let root_bound = prop_le(root.clone(), big_lit(wide.clone()));
    for is_and in [false, true] {
        let operation = if is_and { bit_and } else { bit_or };
        let maximum = if is_and {
            wide.clone()
        } else {
            wide.shl_bits(1).sub(&one)
        };
        let inline = operation(integer_type, root.clone(), big_lit(wide.clone()));
        let form = check_direct_witness(&context, &root, &inline).unwrap();
        assert_eq!(
            map_integer_affine_bound(&form, &root_bound),
            Ok(prop_le(inline, big_lit(maximum.clone())))
        );
        for landed in [false, true] {
            let mask = big_lit(wide.clone());
            let (mut axioms, operand, landing) = if landed {
                (
                    vec![prop_eq(sibling.clone(), mask)],
                    sibling.clone(),
                    Some(0),
                )
            } else {
                (Vec::new(), mask, None)
            };
            let index = axioms.len();
            axioms.push(prop_eq(
                target.clone(),
                operation(integer_type, root.clone(), operand),
            ));
            let form = check_integer_affine_witness(
                &context,
                &axioms,
                &affine_witness(root.clone(), target.clone(), vec![index], vec![landing]),
            )
            .unwrap();
            assert_eq!(
                map_integer_affine_bound(&form, &root_bound),
                Ok(prop_le(target.clone(), big_lit(maximum.clone())))
            );
            if is_and {
                assert_eq!(
                    integer_affine_truth_bounds(&form),
                    Ok(vec![
                        prop_le(big_lit(BigInt::zero()), target.clone()),
                        prop_le(target.clone(), big_lit(maximum.clone())),
                    ])
                );
            }
        }
    }
}

#[test]
fn bitwise_and_mask_maps_every_root_endpoint_to_the_mask_image() {
    let integer_type = signed_type(32);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let definition = prop_eq(target.clone(), bit_and(integer_type, root.clone(), lit(15)));
    let checked = check_integer_affine_witness(
        &int_context(2, integer_type),
        std::slice::from_ref(&definition),
        &affine_witness(root.clone(), target.clone(), vec![0], vec![None]),
    )
    .expect("bitwise-and mask witness");

    assert_eq!(
        integer_affine_truth_bounds(&checked),
        Ok(vec![
            prop_le(lit(0), target.clone()),
            prop_le(target.clone(), lit(15))
        ])
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_le(root.clone(), lit(259))),
        Ok(prop_le(target.clone(), lit(15)))
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_le(lit(5), root.clone())),
        Ok(prop_le(lit(0), target.clone()))
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &prop_lt(root.clone(), lit(259))),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation)
    );
    assert_eq!(
        check!(&checked => &prop_le(root.clone(), lit(259)) => &prop_le(target.clone(), lit(16))),
        Err(IntegerAffineBoundConversionError::ConclusionMismatch)
    );
    assert_eq!(
        check!(&checked => &prop_le(lit(0), root.clone()) => &prop_le(lit(1), target.clone())),
        Err(IntegerAffineBoundConversionError::ConclusionMismatch)
    );

    let widened = int_var(3, integer_type);
    let axioms = [
        definition,
        prop_eq(widened.clone(), exact_sub(integer_type, target, lit(3))),
    ];
    let chained = check_integer_affine_witness(
        &int_context(3, integer_type),
        &axioms,
        &affine_witness(root.clone(), widened.clone(), vec![0, 1], vec![None, None]),
    )
    .expect("mask then subtract chain");
    assert_eq!(
        map_integer_affine_bound(&chained, &prop_le(root.clone(), lit(259))),
        Ok(prop_le(widened.clone(), lit(12)))
    );
    assert_eq!(
        map_integer_affine_bound(&chained, &prop_le(lit(0), root)),
        Ok(prop_le(lit(-3), widened))
    );
}

#[test]
fn wide_wrapping_endpoints_require_both_results_to_fit() {
    let integer_type = signed_type(257);
    let left = int_var(1, integer_type);
    let right = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let one = BigInt::from_u64(1);
    let offset = one.shl_bits(128);
    let big_lit = |value| ScalarTerm::integer_literal(integer_type, value).unwrap();
    let zero = big_lit(BigInt::zero());
    for subtract in [false, true] {
        let (edge, safe_edge, unsafe_edge, overflow) = if subtract {
            let minimum = integer_type.minimum_big().unwrap();
            (
                minimum.clone(),
                minimum.add(&offset),
                minimum.add(&offset).sub(&one),
                IntegerAffineBoundConversionError::DirectSubtractBoundOverflow,
            )
        } else {
            let maximum = integer_type.maximum_big().unwrap();
            (
                maximum.clone(),
                maximum.sub(&offset),
                maximum.sub(&offset).add(&one),
                IntegerAffineBoundConversionError::DirectAddBoundOverflow,
            )
        };
        let target = if subtract {
            wrapping_sub(integer_type, left.clone(), right.clone())
        } else {
            wrapping_add(integer_type, left.clone(), right.clone())
        };
        let form = check_direct_witness(&context, &left, &target).unwrap();
        let evidence = |edge_value, lower: bool| {
            let left_bounds = if subtract {
                (big_lit(edge_value), zero.clone())
            } else {
                (zero.clone(), big_lit(edge_value))
            };
            rectangle_evidence(
                &left,
                left_bounds,
                &right,
                (zero.clone(), big_lit(offset.clone())),
                lower,
            )
        };
        for lower in [true, false] {
            let endpoint = if lower == subtract {
                big_lit(edge.clone())
            } else {
                zero.clone()
            };
            let expected = order_bound(target.clone(), endpoint, lower);
            assert_eq!(
                map_integer_affine_bound(&form, &evidence(safe_edge.clone(), lower)),
                Ok(expected)
            );
            assert_eq!(
                map_integer_affine_bound(&form, &evidence(unsafe_edge.clone(), lower)),
                Err(overflow.clone())
            );
        }
    }
}

#[test]
fn wide_saturating_endpoints_clamp_at_the_declared_width() {
    let integer_type = signed_type(257);
    let left = int_var(1, integer_type);
    let right = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let offset =
        ScalarTerm::integer_literal(integer_type, BigInt::from_u64(1).shl_bits(128)).unwrap();
    for (subtract, endpoint) in [
        (false, integer_type.maximum_big().unwrap()),
        (true, integer_type.minimum_big().unwrap()),
    ] {
        let target = if subtract {
            saturating_sub(integer_type, left.clone(), right.clone())
        } else {
            saturating_add(integer_type, left.clone(), right.clone())
        };
        let form = check_direct_witness(&context, &left, &target).unwrap();
        let edge = ScalarTerm::integer_literal(integer_type, endpoint).unwrap();
        let evidence = conjunction([
            order_bound(left.clone(), edge.clone(), subtract),
            prop_le(right.clone(), offset.clone()),
        ]);
        assert_eq!(
            map_integer_affine_bound(&form, &evidence),
            Ok(order_bound(target, edge, subtract))
        );
    }
}

#[test]
fn saturating_endpoints_cover_every_byte_input_and_reject_plateau_strictness() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer_type = IntegerType::new(sign, 8).unwrap();
        let (minimum, maximum): (i128, i128) = match sign {
            IntegerSign::Signed => (-128, 127),
            IntegerSign::Unsigned => (0, 255),
        };
        let lit = |value: i128| typed_lit(integer_type, value);
        let root = int_var(1, integer_type);
        let target = int_var(2, integer_type);
        let context = int_context(3, integer_type);
        for amount in [minimum, 1, maximum] {
            for operation in 0..3 {
                let expression = match operation {
                    0 => saturating_add(integer_type, root.clone(), lit(amount)),
                    1 => saturating_add(integer_type, lit(amount), root.clone()),
                    _ => saturating_sub(integer_type, root.clone(), lit(amount)),
                };
                for inline in [false, true] {
                    let axioms = if inline {
                        vec![]
                    } else {
                        vec![prop_eq(target.clone(), expression.clone())]
                    };
                    let result = if inline {
                        expression.clone()
                    } else {
                        target.clone()
                    };
                    let witness = affine_witness(
                        root.clone(),
                        result.clone(),
                        if inline { vec![] } else { vec![0] },
                        if inline { vec![] } else { vec![None] },
                    );
                    let checked =
                        check_integer_affine_witness(&context, &axioms, &witness).unwrap();
                    let execute = |input: i128| match (sign, operation) {
                        (IntegerSign::Signed, 2) => {
                            (input as i8).saturating_sub(amount as i8) as i128
                        }
                        (IntegerSign::Signed, _) => {
                            (input as i8).saturating_add(amount as i8) as i128
                        }
                        (IntegerSign::Unsigned, 2) => {
                            (input as u8).saturating_sub(amount as u8) as i128
                        }
                        (IntegerSign::Unsigned, _) => {
                            (input as u8).saturating_add(amount as u8) as i128
                        }
                    };
                    for bound in minimum..=maximum {
                        for upper in [false, true] {
                            let premise = order_bound(root.clone(), lit(bound), !upper);
                            let endpoint = execute(bound);
                            let conclusion = order_bound(result.clone(), lit(endpoint), !upper);
                            assert_eq!(
                                map_integer_affine_bound(&checked, &premise),
                                Ok(conclusion.clone())
                            );
                            assert_eq!(check!(&checked => &premise => &conclusion), Ok(()));
                            for input in minimum..=maximum {
                                if upper && input <= bound {
                                    assert!(execute(input) <= endpoint);
                                }
                                if !upper && bound <= input {
                                    assert!(endpoint <= execute(input));
                                }
                            }
                        }
                    }
                    assert_eq!(
                        map_integer_affine_bound(&checked, &prop_lt(root.clone(), lit(maximum))),
                        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation)
                    );
                    assert_eq!(
                        integer_affine_truth_bounds(&checked),
                        Ok(vec![
                            prop_le(lit(execute(minimum)), result.clone()),
                            prop_le(result.clone(), lit(execute(maximum))),
                        ])
                    );
                    if !inline {
                        assert!(
                            check_integer_affine_witness(
                                &context,
                                &axioms,
                                &IntegerAffineWitness {
                                    root: target.clone(),
                                    target: root.clone(),
                                    ..witness.clone()
                                },
                            )
                            .is_err()
                        );
                        let changed = prop_eq(
                            target.clone(),
                            saturating_add(integer_type, int_var(3, integer_type), lit(amount)),
                        );
                        assert!(
                            check_integer_affine_witness(&context, &[changed], &witness).is_err()
                        );
                    }
                }
            }
        }
    }
}
