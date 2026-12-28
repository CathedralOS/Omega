// Bound-mapping tests for correlated, direct, shift, remainder, bitwise, wrapping, and saturating affine forms.

use super::{literal, unsigned_literal, value};
use crate::integer_rules::integer_affine::witness_checking::CheckedIntegerEndpointStep;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitness,
    IntegerAffineWitnessError, check_integer_affine_bound_conversion, check_integer_affine_witness,
    integer_affine_truth_bounds, map_integer_affine_bound,
};
use crate::{affine_witness, value_context};
use semantic_vocabulary::IntegerMathTerm;
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::Proposition;
use semantic_vocabulary::PropositionContext;
use semantic_vocabulary::ScalarTerm;
use semantic_vocabulary::ScalarType;
use semantic_vocabulary::{IntegerSign, ValueId};

macro_rules! check {
    ($form:expr => $premise:expr => $conclusion:expr) => {
        check_integer_affine_bound_conversion($form, $premise, $conclusion)
    };
}

mod correlated {
    use super::*;

    macro_rules! math_value {
        ($source_type:expr => $value:expr) => {
            IntegerMathTerm::MathValue {
                source_type: $source_type,
                value: $value,
            }
        };
    }

    #[test]
    fn correlated_add_bound_replays_exact_complement_identity_and_relation() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let correlated = value(3, integer_type);
        let redirected = value(4, integer_type);
        let target = ScalarTerm::exact_integer_add(integer_type, left.clone(), right.clone())
            .expect("exact add");
        let context = value_context(ScalarType::Integer(integer_type), 5);
        for (endpoint, evidence, expected) in [
            (
                127,
                Proposition::LessOrEqual(left.clone(), correlated.clone()),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(
                        Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                        Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                    ),
                    IntegerMathTerm::literal(IntegerValue::Signed(127)),
                ),
            ),
            (
                -128,
                Proposition::LessOrEqual(correlated.clone(), left.clone()),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::literal(IntegerValue::Signed(-128)),
                    IntegerMathTerm::Add(
                        Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                        Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                    ),
                ),
            ),
        ] {
            let axiom = Proposition::Equal(
                correlated.clone(),
                ScalarTerm::exact_integer_subtract(
                    integer_type,
                    literal(integer_type, endpoint),
                    right.clone(),
                )
                .unwrap(),
            );
            let witness = affine_witness(correlated.clone(), target.clone(), vec![0], vec![None]);
            let checked =
                check_integer_affine_witness(&context, std::slice::from_ref(&axiom), &witness)
                    .expect("correlated add witness");
            assert_eq!(map_integer_affine_bound(&checked, &evidence), Ok(expected));
            assert_eq!(
                map_integer_affine_bound(
                    &checked,
                    &Proposition::LessOrEqual(left.clone(), redirected.clone()),
                ),
                Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
            );
            assert!(
                check_integer_affine_witness(
                    &context,
                    &[Proposition::Equal(
                        correlated.clone(),
                        ScalarTerm::exact_integer_subtract(
                            integer_type,
                            literal(integer_type, endpoint),
                            redirected.clone(),
                        )
                        .unwrap(),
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

        let landed_endpoint = value(5, integer_type);
        let landing = Proposition::Equal(landed_endpoint.clone(), literal(integer_type, 127));
        let complement = Proposition::Equal(
            correlated.clone(),
            ScalarTerm::exact_integer_subtract(
                integer_type,
                landed_endpoint.clone(),
                right.clone(),
            )
            .unwrap(),
        );
        let landed_witness =
            affine_witness(correlated.clone(), target.clone(), vec![1], vec![Some(0)]);
        let landed = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &landed_witness,
        )
        .expect("landed carrier endpoint and complement are replayed in order");
        assert_eq!(
            map_integer_affine_bound(
                &landed,
                &Proposition::LessOrEqual(left.clone(), correlated.clone()),
            ),
            Ok(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::Add(
                    Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                    Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                ),
                IntegerMathTerm::literal(IntegerValue::Signed(127)),
            )),
        );
        let redirected_complement = Proposition::Equal(
            correlated.clone(),
            ScalarTerm::exact_integer_subtract(
                integer_type,
                landed_endpoint.clone(),
                redirected.clone(),
            )
            .unwrap(),
        );
        let comparison = Proposition::LessOrEqual(left.clone(), correlated.clone());
        let claimed = map_integer_affine_bound(&landed, &comparison).unwrap();
        let symbolic_witness = IntegerAffineWitness {
            literal_axioms: vec![None],
            ..landed_witness.clone()
        };
        let symbolic = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &symbolic_witness,
        )
        .expect("the exact complement also retains its symbolic endpoint");
        let Proposition::IntegerMathLessOrEqual(sum, _) = &claimed else {
            unreachable!();
        };
        assert_eq!(
            map_integer_affine_bound(&symbolic, &comparison),
            Ok(Proposition::IntegerMathLessOrEqual(
                sum.clone(),
                math_value!(integer_type => ValueId::new(5).unwrap()),
            )),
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
                    Proposition::Equal(landed_endpoint.clone(), literal(integer_type, 126)),
                    complement.clone(),
                ],
                landed_witness.clone(),
            ),
            (
                vec![
                    Proposition::Equal(landed_endpoint.clone(), ScalarTerm::boolean(true)),
                    complement.clone(),
                ],
                landed_witness.clone(),
            ),
            (
                vec![
                    Proposition::Equal(redirected, literal(integer_type, 127)),
                    complement,
                ],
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
                        check_integer_affine_bound_conversion(&form, &comparison, &claimed)
                            .map_err(|_| IntegerAffineWitnessError::TargetMismatch)
                    })
                    .is_err(),
                "the original literal conclusion requires its exact landing: {mutation}",
            );
        }
    }

    #[test]
    fn correlated_subtract_replays_complement_definition_and_endpoint_landing() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let correlated = value(3, integer_type);
        let landed_endpoint = value(4, integer_type);
        let target =
            ScalarTerm::exact_integer_subtract(integer_type, left.clone(), right.clone()).unwrap();
        let context = value_context(ScalarType::Integer(integer_type), 5);
        let landing = Proposition::Equal(landed_endpoint.clone(), literal(integer_type, -128));
        let complement = Proposition::Equal(
            correlated.clone(),
            ScalarTerm::exact_integer_add(integer_type, landed_endpoint.clone(), right.clone())
                .unwrap(),
        );
        let witness = affine_witness(correlated.clone(), target.clone(), vec![1], vec![Some(0)]);
        let checked = check_integer_affine_witness(
            &context,
            &[landing.clone(), complement.clone()],
            &witness,
        )
        .expect("landed MIN plus right complement");
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::LessOrEqual(correlated.clone(), left.clone()),
            ),
            Ok(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::literal(IntegerValue::Signed(-128)),
                IntegerMathTerm::Subtract(
                    Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                    Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                ),
            )),
        );
        assert!(
            check_integer_affine_witness(
                &context,
                &[landing.clone(), complement.clone()],
                &IntegerAffineWitness {
                    literal_axioms: vec![None],
                    ..witness.clone()
                },
            )
            .is_err(),
            "omitting the endpoint landing rejects",
        );
        let stale = Proposition::Equal(value(5, integer_type), literal(integer_type, -128));
        assert!(
            check_integer_affine_witness(&context, &[stale, complement], &witness).is_err(),
            "redirecting the endpoint landing rejects",
        );
        assert!(
            map_integer_affine_bound(&checked, &Proposition::LessOrEqual(left, correlated),)
                .is_err(),
            "reversing the authored guard rejects",
        );
    }

    #[test]
    fn correlated_negative_multiply_uses_target_endpoint_and_sign_orientation() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let quotient = value(3, integer_type);
        let context = value_context(ScalarType::Integer(integer_type), 5);
        let target =
            ScalarTerm::exact_integer_multiply(integer_type, left.clone(), right.clone()).unwrap();
        let negative = Proposition::LessOrEqual(right.clone(), literal(integer_type, -2));
        for (endpoint, comparison, expected) in [
            (
                -128,
                Proposition::LessOrEqual(left.clone(), quotient.clone()),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::literal(IntegerValue::Signed(-128)),
                    IntegerMathTerm::Multiply(
                        Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                        Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                    ),
                ),
            ),
            (
                127,
                Proposition::LessOrEqual(quotient.clone(), left.clone()),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Multiply(
                        Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                        Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                    ),
                    IntegerMathTerm::literal(IntegerValue::Signed(127)),
                ),
            ),
        ] {
            let axiom = Proposition::Equal(
                quotient.clone(),
                ScalarTerm::exact_integer_divide(
                    integer_type,
                    literal(integer_type, endpoint),
                    right.clone(),
                )
                .unwrap(),
            );
            let checked = check_integer_affine_witness(
                &context,
                std::slice::from_ref(&axiom),
                &affine_witness(quotient.clone(), target.clone(), vec![0], vec![None]),
            )
            .expect("negative quotient witness");
            let evidence = Proposition::Conjunction(vec![negative.clone(), comparison.clone()]);
            assert_eq!(map_integer_affine_bound(&checked, &evidence), Ok(expected));
            let Proposition::LessOrEqual(comparison_left, comparison_right) = &comparison else {
                unreachable!("correlated comparison is ordered")
            };
            assert_eq!(
                map_integer_affine_bound(
                    &checked,
                    &Proposition::Conjunction(vec![
                        negative.clone(),
                        Proposition::LessOrEqual(comparison_right.clone(), comparison_left.clone(),),
                    ]),
                ),
                Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch),
                "for right=-2, lower uses left<=MIN/right (64) and upper uses MAX/right (-63)<=left",
            );
        }

        let landed_endpoint = value(4, integer_type);
        let landing = Proposition::Equal(landed_endpoint.clone(), literal(integer_type, -128));
        let definition = Proposition::Equal(
            quotient.clone(),
            ScalarTerm::exact_integer_divide(integer_type, landed_endpoint.clone(), right.clone())
                .unwrap(),
        );
        let landed_witness = IntegerAffineWitness {
            root: quotient,
            target,
            definition_axioms: vec![1],
            literal_axioms: vec![Some(0)],
        };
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
                vec![
                    Proposition::Equal(landed_endpoint.clone(), literal(integer_type, -127)),
                    definition.clone(),
                ],
                landed_witness.clone(),
            ),
            (
                vec![
                    landing,
                    Proposition::Equal(
                        landed_witness.root.clone(),
                        ScalarTerm::exact_integer_divide(
                            integer_type,
                            landed_endpoint,
                            value(5, integer_type),
                        )
                        .unwrap(),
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

    macro_rules! math_value {
        ($source_type:expr => $value:expr) => {
            IntegerMathTerm::MathValue {
                source_type: $source_type,
                value: $value,
            }
        };
    }

    macro_rules! le {
        ($left:expr => $right:expr) => {
            Proposition::IntegerMathLessOrEqual($left, $right)
        };
    }

    #[test]
    fn direct_add_bound_replays_both_ordered_endpoints_and_rejects_mutations() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let target = ScalarTerm::exact_integer_add(integer_type, left.clone(), right.clone())
            .expect("exact add");
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(integer_type)),
        ])
        .unwrap();
        let checked = check_integer_affine_witness(
            &context,
            &[],
            &IntegerAffineWitness {
                root: left.clone(),
                target,
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .expect("direct mathematical add endpoint");
        let sum = IntegerMathTerm::Add(
            Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
            Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(literal(integer_type, -100), left.clone()),
                    Proposition::LessOrEqual(literal(integer_type, 20), right.clone()),
                ]),
            ),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(-80)) => sum.clone())),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(left.clone(), literal(integer_type, 100)),
                    Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
                ]),
            ),
            Ok(le!(sum.clone() => IntegerMathTerm::literal(IntegerValue::Signed(120)))),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::Equal(left.clone(), literal(integer_type, 7)),
                    Proposition::LessOrEqual(right.clone(), literal(integer_type, 100)),
                ]),
            ),
            Ok(le!(sum.clone() => IntegerMathTerm::literal(IntegerValue::Signed(107)))),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::Truth,
                    Proposition::LessOrEqual(literal(integer_type, 0), right.clone()),
                ]),
            ),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(-128)) => sum.clone())),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::Truth,
                    Proposition::LessOrEqual(right.clone(), literal(integer_type, 0)),
                ]),
            ),
            Ok(le!(sum.clone() => IntegerMathTerm::literal(IntegerValue::Signed(127)))),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![Proposition::Truth, Proposition::Truth]),
            ),
            Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
        );

        let seven = literal(integer_type, 7);
        for (target, root, evidence, expected_sum) in [
            (
                ScalarTerm::exact_integer_add(integer_type, left.clone(), seven.clone()).unwrap(),
                left.clone(),
                Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(left.clone(), literal(integer_type, 100)),
                    Proposition::Truth,
                ]),
                IntegerMathTerm::Add(
                    Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Signed(7))),
                ),
            ),
            (
                ScalarTerm::exact_integer_add(integer_type, seven.clone(), right.clone()).unwrap(),
                seven,
                Proposition::Conjunction(vec![
                    Proposition::Truth,
                    Proposition::LessOrEqual(right.clone(), literal(integer_type, 100)),
                ]),
                IntegerMathTerm::Add(
                    Box::new(IntegerMathTerm::literal(IntegerValue::Signed(7))),
                    Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                ),
            ),
        ] {
            let literal_checked = check_integer_affine_witness(
                &context,
                &[],
                &IntegerAffineWitness {
                    root,
                    target,
                    definition_axioms: Vec::new(),
                    literal_axioms: Vec::new(),
                },
            )
            .expect("direct add with embedded literal");
            assert_eq!(
                map_integer_affine_bound(&literal_checked, &evidence),
                Ok(le!(expected_sum => IntegerMathTerm::literal(IntegerValue::Signed(107)))),
            );
        }

        for malformed in [
            Proposition::LessOrEqual(left.clone(), literal(integer_type, 100)),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, -100), left.clone()),
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(value(3, integer_type), literal(integer_type, 100)),
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
                Proposition::LessOrEqual(left.clone(), literal(integer_type, 100)),
            ]),
        ] {
            assert_eq!(
                map_integer_affine_bound(&checked, &malformed),
                Err(IntegerAffineBoundConversionError::DirectAddEvidenceMismatch),
            );
        }

        let i128_type = IntegerType::new(IntegerSign::Signed, 128).expect("i128");
        let i128_left = value(4, i128_type);
        let i128_right = value(5, i128_type);
        let i128_context = PropositionContext::from_value_types([
            (ValueId::new(4).unwrap(), ScalarType::Integer(i128_type)),
            (ValueId::new(5).unwrap(), ScalarType::Integer(i128_type)),
        ])
        .unwrap();
        let i128_checked = check_integer_affine_witness(
            &i128_context,
            &[],
            &IntegerAffineWitness {
                root: i128_left.clone(),
                target: ScalarTerm::exact_integer_add(
                    i128_type,
                    i128_left.clone(),
                    i128_right.clone(),
                )
                .unwrap(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .unwrap();
        assert_eq!(
            map_integer_affine_bound(
                &i128_checked,
                &Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(literal(i128_type, i128::MIN), i128_left,),
                    Proposition::LessOrEqual(literal(i128_type, i128::MIN), i128_right,),
                ]),
            ),
            Ok(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::big_literal(&bignum::BigInt::from_i128(i128::MIN).shl_bits(1)),
                IntegerMathTerm::Add(
                    Box::new(math_value!(i128_type => ValueId::new(4).unwrap())),
                    Box::new(math_value!(i128_type => ValueId::new(5).unwrap())),
                ),
            )),
        );
    }

    #[test]
    fn direct_subtract_bound_replays_opposite_ordered_endpoints_and_rejects_mutations() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let target =
            ScalarTerm::exact_integer_subtract(integer_type, left.clone(), right.clone()).unwrap();
        let context = value_context(ScalarType::Integer(integer_type), 5);
        let checked = check_integer_affine_witness(
            &context,
            &[],
            &IntegerAffineWitness {
                root: left.clone(),
                target,
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .expect("direct subtract witness");
        let lower = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(literal(integer_type, -100), left.clone()),
            Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
        ]);
        assert_eq!(
            map_integer_affine_bound(&checked, &lower),
            Ok(Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::literal(IntegerValue::Signed(-120)),
                IntegerMathTerm::Subtract(
                    Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
                    Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
                ),
            )),
        );
        let upper = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(left.clone(), literal(integer_type, 100)),
            Proposition::LessOrEqual(literal(integer_type, -20), right.clone()),
        ]);
        assert!(map_integer_affine_bound(&checked, &upper).is_ok());
        for malformed in [
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, -100), left.clone()),
                Proposition::LessOrEqual(literal(integer_type, -20), right.clone()),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
                Proposition::LessOrEqual(literal(integer_type, -100), left.clone()),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, -100), value(3, integer_type)),
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 20)),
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
                &Proposition::Conjunction(vec![
                    Proposition::Equal(left.clone(), literal(integer_type, 127)),
                    Proposition::Truth,
                ]),
            )
            .is_ok(),
            "an exact MAX minuend and carrier-wide subtrahend derive the lower endpoint",
        );
        assert!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::Equal(left, literal(integer_type, 100)),
                    Proposition::Truth,
                ]),
            )
            .is_err(),
            "a noncarrier exact minuend cannot orient bare subtrahend inclusion",
        );
    }

    #[test]
    fn direct_multiply_replays_four_corners_and_rejects_order_mutations() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(3).unwrap(), ScalarType::Integer(integer_type)),
        ])
        .unwrap();
        let checked = check_integer_affine_witness(
            &context,
            &[],
            &IntegerAffineWitness {
                root: left.clone(),
                target: ScalarTerm::exact_integer_multiply(
                    integer_type,
                    left.clone(),
                    right.clone(),
                )
                .unwrap(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .expect("direct multiply witness");
        let lower = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(literal(integer_type, -4), left.clone()),
            Proposition::LessOrEqual(left.clone(), literal(integer_type, 5)),
            Proposition::LessOrEqual(literal(integer_type, -3), right.clone()),
            Proposition::LessOrEqual(right.clone(), literal(integer_type, 2)),
        ]);
        let product = IntegerMathTerm::Multiply(
            Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
            Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
        );
        assert_eq!(
            map_integer_affine_bound(&checked, &lower),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(-15)) => product)),
        );
        for malformed in [
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(left.clone(), literal(integer_type, 5)),
                Proposition::LessOrEqual(literal(integer_type, -4), left.clone()),
                Proposition::LessOrEqual(literal(integer_type, -3), right.clone()),
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 2)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, -4), left.clone()),
                Proposition::LessOrEqual(left.clone(), literal(integer_type, 5)),
                Proposition::LessOrEqual(literal(integer_type, -3), value(3, integer_type)),
                Proposition::LessOrEqual(right.clone(), literal(integer_type, 2)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, -4), left.clone()),
                Proposition::LessOrEqual(left, literal(integer_type, 5)),
                Proposition::LessOrEqual(literal(integer_type, -3), right),
            ]),
        ] {
            assert!(map_integer_affine_bound(&checked, &malformed).is_err());
        }
    }

    #[test]
    fn direct_multiply_requires_oriented_zero_evidence_for_exact_zero_bounds() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
        ])
        .unwrap();
        let checked = check_integer_affine_witness(
            &context,
            &[],
            &IntegerAffineWitness {
                root: left.clone(),
                target: ScalarTerm::exact_integer_multiply(
                    integer_type,
                    left.clone(),
                    right.clone(),
                )
                .unwrap(),
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .expect("direct multiply witness");
        let zero = literal(integer_type, 0);
        let product = IntegerMathTerm::Multiply(
            Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
            Box::new(math_value!(integer_type => ValueId::new(2).unwrap())),
        );
        let lower = Proposition::Conjunction(vec![
            Proposition::Truth,
            Proposition::Truth,
            Proposition::LessOrEqual(zero.clone(), right.clone()),
            Proposition::LessOrEqual(right.clone(), zero.clone()),
        ]);
        assert_eq!(
            map_integer_affine_bound(&checked, &lower),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(0)) => product.clone())),
        );
        let upper = Proposition::Conjunction(vec![
            Proposition::Truth,
            Proposition::Truth,
            Proposition::LessOrEqual(right.clone(), zero.clone()),
            Proposition::LessOrEqual(zero, right.clone()),
        ]);
        assert_eq!(
            map_integer_affine_bound(&checked, &upper),
            Ok(le!(product => IntegerMathTerm::literal(IntegerValue::Signed(0)))),
        );

        let one_equality = Proposition::Equal(right, literal(integer_type, 1));
        let unoriented_nonzero = Proposition::Conjunction(vec![
            Proposition::Truth,
            Proposition::Truth,
            one_equality.clone(),
            one_equality,
        ]);
        assert!(map_integer_affine_bound(&checked, &unoriented_nonzero).is_err());
    }

    #[test]
    fn direct_shift_bound_replays_count_range_and_sign_oriented_endpoint() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
        let count_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8 count");
        let root = value(1, integer_type);
        let count = value(2, count_type);
        let target = ScalarTerm::exact_integer_shift_left(
            integer_type,
            count_type,
            root.clone(),
            count.clone(),
        )
        .unwrap();
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(count_type)),
        ])
        .unwrap();
        let checked = check_integer_affine_witness(
            &context,
            &[],
            &IntegerAffineWitness {
                root: root.clone(),
                target,
                definition_axioms: Vec::new(),
                literal_axioms: Vec::new(),
            },
        )
        .expect("direct mathematical shift endpoint");
        let lower_count = Proposition::LessOrEqual(literal(count_type, 0), count.clone());
        let upper_count = Proposition::LessOrEqual(count.clone(), literal(count_type, 3));
        let shifted = IntegerMathTerm::ShiftLeft {
            value: Box::new(math_value!(integer_type => ValueId::new(1).unwrap())),
            count: Box::new(math_value!(count_type => ValueId::new(2).unwrap())),
        };
        let mapped = |root_bound| {
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    root_bound,
                    lower_count.clone(),
                    upper_count.clone(),
                ]),
            )
        };
        assert_eq!(
            mapped(Proposition::LessOrEqual(
                literal(integer_type, -16),
                root.clone(),
            )),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(-128)) => shifted.clone())),
        );
        assert_eq!(
            mapped(Proposition::LessOrEqual(
                root.clone(),
                literal(integer_type, 15),
            )),
            Ok(le!(shifted.clone() => IntegerMathTerm::literal(IntegerValue::Signed(120)))),
        );
        assert_eq!(
            mapped(Proposition::LessOrEqual(
                literal(integer_type, 2),
                root.clone(),
            )),
            Ok(le!(IntegerMathTerm::literal(IntegerValue::Signed(2)) => shifted.clone())),
        );
        assert_eq!(
            mapped(Proposition::LessOrEqual(
                root.clone(),
                literal(integer_type, -2),
            )),
            Ok(le!(shifted => IntegerMathTerm::literal(IntegerValue::Signed(-2)))),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(root.clone(), literal(integer_type, 15)),
                    upper_count,
                ]),
            ),
            Err(IntegerAffineBoundConversionError::DirectShiftCountLowerMissing),
        );
        assert_eq!(
            map_integer_affine_bound(
                &checked,
                &Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(root, literal(integer_type, 15)),
                    lower_count,
                    Proposition::LessOrEqual(count, literal(count_type, 8)),
                ]),
            ),
            Err(IntegerAffineBoundConversionError::DirectShiftCountOutsideValueWidth),
        );
    }
}

#[test]
fn direct_shift_bound_uses_arithmetic_right_shift_for_signed_endpoints() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let root = value(1, integer_type);
    let count = value(2, integer_type);
    let target = ScalarTerm::exact_integer_shift_right(
        integer_type,
        integer_type,
        root.clone(),
        count.clone(),
    )
    .unwrap();
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let checked = check_integer_affine_witness(
        &context,
        &[],
        &IntegerAffineWitness {
            root: root.clone(),
            target: target.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        },
    )
    .unwrap();
    let lower_count = Proposition::LessOrEqual(literal(integer_type, 1), count.clone());
    let upper_count = Proposition::LessOrEqual(count, literal(integer_type, 3));
    for (endpoint, image, lower) in [(-9, -5, true), (-9, -2, false), (9, 1, true), (9, 4, false)] {
        let (endpoint, image) = (
            literal(integer_type, endpoint),
            literal(integer_type, image),
        );
        let (premise, expected) = if lower {
            (
                Proposition::LessOrEqual(endpoint, root.clone()),
                Proposition::LessOrEqual(image, target.clone()),
            )
        } else {
            (
                Proposition::LessOrEqual(root.clone(), endpoint),
                Proposition::LessOrEqual(target.clone(), image),
            )
        };
        let premises =
            Proposition::Conjunction(vec![premise, lower_count.clone(), upper_count.clone()]);
        assert_eq!(map_integer_affine_bound(&checked, &premises), Ok(expected));
    }
}

#[test]
fn unsigned_remainder_intersects_dividend_bounds_and_rejects_total_image() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let literal = |number| unsigned_literal(integer_type, number);
    let definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::exact_integer_remainder(integer_type, root.clone(), literal(256)).unwrap(),
    );
    let form = check_integer_affine_witness(
        &context,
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
        let premise = Proposition::LessOrEqual(root.clone(), literal(bound));
        let conclusion = Proposition::LessOrEqual(target.clone(), literal(expected));
        assert_eq!(
            map_integer_affine_bound(&form, &premise),
            Ok(conclusion.clone())
        );
        assert_eq!(
            check_integer_affine_bound_conversion(&form, &premise, &conclusion),
            Ok(())
        );
        if expected < 255 {
            assert_eq!(
                check!(&form => &premise => &Proposition::LessOrEqual(target.clone(), literal(255))),
                Err(IntegerAffineBoundConversionError::ConclusionMismatch),
                "non-Truth total-image remainder conclusion is rejected",
            );
        }
    }
    assert_eq!(
        integer_affine_truth_bounds(&form),
        Ok(vec![
            Proposition::LessOrEqual(literal(0), target.clone()),
            Proposition::LessOrEqual(target.clone(), literal(255)),
        ]),
    );
    for wrong in [56, 58, 255] {
        assert_eq!(
            check_integer_affine_bound_conversion(
                &form,
                &Proposition::LessOrEqual(root.clone(), literal(57)),
                &Proposition::LessOrEqual(target.clone(), literal(wrong)),
            ),
            Err(IntegerAffineBoundConversionError::ConclusionMismatch),
            "only the intersected mapping is admitted; relaxation needs order evidence",
        );
    }
    assert_eq!(
        map_integer_affine_bound(&form, &Proposition::LessOrEqual(literal(57), root.clone())),
        Ok(Proposition::LessOrEqual(literal(0), target)),
    );
    assert_eq!(
        map_integer_affine_bound(&form, &Proposition::LessThan(root, literal(57))),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation),
    );
}

#[test]
fn direct_remainder_requires_a_safe_divisor_interval() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let dividend = value(1, integer_type);
    let divisor = value(2, integer_type);
    let target = ScalarTerm::ExactIntegerRemainder {
        scalar_type: integer_type,
        left: Box::new(dividend.clone()),
        right: Box::new(divisor.clone()),
    };
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let checked = check_integer_affine_witness(
        &context,
        &[],
        &IntegerAffineWitness {
            root: dividend.clone(),
            target: target.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        },
    )
    .unwrap();
    let mapped = |dividend_min, divisor_min, divisor_max| {
        map_integer_affine_bound(
            &checked,
            &Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(integer_type, dividend_min), dividend.clone()),
                Proposition::LessOrEqual(dividend.clone(), literal(integer_type, 127)),
                Proposition::LessOrEqual(literal(integer_type, divisor_min), divisor.clone()),
                Proposition::LessOrEqual(divisor.clone(), literal(integer_type, divisor_max)),
            ]),
        )
    };
    let bound = Proposition::LessOrEqual(literal(integer_type, -4), target);
    assert_eq!(mapped(-128, 2, 5), Ok(bound.clone()));
    assert_eq!(mapped(-128, -5, -2), Ok(bound.clone()));
    assert_eq!(mapped(-127, -5, -1), Ok(bound));
    assert!(mapped(-128, -5, -1).is_err());
    assert!(mapped(-128, -5, 2).is_err());
}

#[test]
fn signed_remainder_keeps_truncation_bounds_for_both_divisor_signs() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 16).unwrap();
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    for divisor in [-256, 256] {
        let definition = Proposition::Equal(
            target.clone(),
            ScalarTerm::exact_integer_remainder(
                integer_type,
                root.clone(),
                literal(integer_type, divisor),
            )
            .unwrap(),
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
            let premise = if upper {
                Proposition::LessOrEqual(root.clone(), literal(integer_type, bound))
            } else {
                Proposition::LessOrEqual(literal(integer_type, bound), root.clone())
            };
            let conclusion = if upper {
                Proposition::LessOrEqual(target.clone(), literal(integer_type, expected))
            } else {
                Proposition::LessOrEqual(literal(integer_type, expected), target.clone())
            };
            assert_eq!(map_integer_affine_bound(&form, &premise), Ok(conclusion));
        }
    }
}

#[test]
fn maps_upper_and_lower_bounds_across_every_coefficient_sign() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let literal = |value| literal(integer_type, value);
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
    let upper = Proposition::LessOrEqual(root.clone(), literal(4));
    let lower = Proposition::LessOrEqual(literal(-3), root.clone());

    assert_eq!(
        check!(&form(2, 1) => &upper => &Proposition::LessOrEqual(target.clone(), literal(9))),
        Ok(()),
    );
    assert_eq!(
        check!(&form(2, 1) => &lower => &Proposition::LessOrEqual(literal(-5), target.clone())),
        Ok(()),
    );
    assert_eq!(
        check!(&form(-2, 1) => &upper => &Proposition::LessOrEqual(literal(-7), target.clone())),
        Ok(()),
    );
    assert_eq!(
        check!(&form(-2, 1) => &lower => &Proposition::LessOrEqual(target.clone(), literal(7))),
        Ok(()),
    );
    assert_eq!(
        check!(&form(0, 5) => &upper => &Proposition::LessOrEqual(target.clone(), literal(5))),
        Ok(()),
    );
    assert_eq!(
        check!(&form(0, 5) => &lower => &Proposition::LessOrEqual(literal(5), target.clone())),
        Ok(()),
    );
    assert_eq!(
        integer_affine_truth_bounds(&form(0, 5)),
        Ok(vec![
            Proposition::LessOrEqual(literal(5), target.clone()),
            Proposition::LessOrEqual(target, literal(5)),
        ]),
    );
}

#[test]
fn affine_bound_mapping_rejects_shape_direction_and_arithmetic_drift() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let literal = |value| literal(integer_type, value);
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
    assert_eq!(
        check_integer_affine_bound_conversion(
            &form,
            &Proposition::Equal(root.clone(), literal(4)),
            &Proposition::LessOrEqual(target.clone(), literal(9)),
        ),
        Err(IntegerAffineBoundConversionError::RootBoundNotLessOrEqual),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &form,
            &Proposition::LessOrEqual(value(3, integer_type), literal(4)),
            &Proposition::LessOrEqual(target.clone(), literal(9)),
        ),
        Err(IntegerAffineBoundConversionError::RootBoundMismatch),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &form,
            &Proposition::LessOrEqual(root.clone(), value(3, integer_type)),
            &Proposition::LessOrEqual(target.clone(), literal(9)),
        ),
        Err(IntegerAffineBoundConversionError::RootBoundNotTypedLiteral),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &form,
            &Proposition::LessOrEqual(root.clone(), literal(4)),
            &Proposition::LessOrEqual(literal(9), target.clone()),
        ),
        Err(IntegerAffineBoundConversionError::ConclusionMismatch),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &CheckedIntegerAffineForm {
                endpoint_steps: vec![
                    CheckedIntegerEndpointStep::Multiply(i128::MAX),
                    CheckedIntegerEndpointStep::Add(i128::MAX),
                ],
                ..form
            },
            &Proposition::LessOrEqual(root, literal(2)),
            &Proposition::LessOrEqual(target, literal(1)),
        ),
        Err(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &CheckedIntegerAffineForm {
                root: value(1, integer_type),
                target: value(2, integer_type),
                integer_type,
                coefficient: 2,
                offset: 1,
                endpoint_steps: vec![
                    CheckedIntegerEndpointStep::Multiply(2),
                    CheckedIntegerEndpointStep::Add(1),
                ],
            },
            &Proposition::LessOrEqual(value(1, integer_type), literal(100)),
            &Proposition::LessOrEqual(value(2, integer_type), literal(127)),
        ),
        Err(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier),
    );
}

#[test]
fn a_wide_signed_shift_rounds_negative_endpoints_down() {
    use bignum::BigInt;
    let integer_type = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let lit = |n| ScalarTerm::integer_literal(integer_type, n).unwrap();
    let expression = ScalarTerm::exact_integer_shift_right(
        integer_type,
        integer_type,
        root.clone(),
        lit(BigInt::from_i64(129)),
    )
    .unwrap();
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    let form = check_integer_affine_witness(
        &value_context(ScalarType::Integer(integer_type), 2),
        &[Proposition::Equal(target.clone(), expression)],
        &witness,
    )
    .unwrap();
    let one = BigInt::from_i64(1);
    let limit = lit(one.shl_bits(130).negate().sub(&one));
    let premise = Proposition::LessOrEqual(root, limit);
    let result_at_most = |n| Proposition::LessOrEqual(target.clone(), lit(BigInt::from_i64(n)));
    assert_eq!(
        map_integer_affine_bound(&form, &premise),
        Ok(result_at_most(-3))
    );
    assert!(check_integer_affine_bound_conversion(&form, &premise, &result_at_most(-4)).is_err());

    let image = integer_affine_truth_bounds(&form).unwrap();
    assert_eq!(
        image,
        vec![
            Proposition::LessOrEqual(lit(one.shl_bits(127).negate()), target.clone()),
            Proposition::LessOrEqual(target, lit(one.shl_bits(127).sub(&one))),
        ]
    );
}

#[test]
fn maps_mixed_exact_shift_endpoints_and_rejects_witness_tamper() {
    let value_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let i32_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
    let root = value(1, value_type);
    let first = value(2, value_type);
    let second = value(3, value_type);
    let target = value(4, value_type);
    let landed_count = value(5, i8_type);
    let integer = |integer_type: IntegerType, value: i128| {
        let value = IntegerValue::for_sign(integer_type.sign(), value).unwrap();
        ScalarTerm::integer(integer_type, value).unwrap()
    };
    let axioms = vec![
        Proposition::Equal(landed_count.clone(), integer(i8_type, 1)),
        Proposition::Equal(
            first.clone(),
            ScalarTerm::exact_integer_shift_left(value_type, i8_type, root.clone(), landed_count)
                .unwrap(),
        ),
        Proposition::Equal(
            second.clone(),
            ScalarTerm::exact_integer_shift_right(
                value_type,
                u16_type,
                first,
                integer(u16_type, 2),
            )
            .unwrap(),
        ),
        Proposition::Equal(
            target.clone(),
            ScalarTerm::exact_integer_shift_left(
                value_type,
                i32_type,
                second,
                integer(i32_type, 3),
            )
            .unwrap(),
        ),
    ];
    let context = PropositionContext::from_value_types(
        (1..=4)
            .map(|id| (ValueId::new(id).unwrap(), ScalarType::Integer(value_type)))
            .chain([(ValueId::new(5).unwrap(), ScalarType::Integer(i8_type))]),
    )
    .unwrap();
    let witness = affine_witness(
        root.clone(),
        target.clone(),
        vec![1, 2, 3],
        vec![Some(0), None, None],
    );
    let checked = check_integer_affine_witness(&context, &axioms, &witness)
        .expect("ordered mixed shift witness");
    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(root.clone(), integer(value_type, 63)),
        ),
        Ok(Proposition::LessOrEqual(target, integer(value_type, 248),)),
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
        Err(IntegerAffineWitnessError::NonCanonicalDefinitionOrder),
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
        Err(IntegerAffineWitnessError::ShiftCountNotLanded(1)),
    );
}

#[test]
fn wide_bitwise_bounds_replay_embedded_and_landed_literals() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 257).unwrap();
    let root = value(1, integer_type);
    let sibling = value(2, integer_type);
    let target = value(3, integer_type);
    let context = value_context(ScalarType::Integer(integer_type), 3);
    let one = bignum::BigInt::from_u64(1);
    let wide = one.shl_bits(128);
    let literal = |value| ScalarTerm::integer_literal(integer_type, value).unwrap();
    let root_bound = Proposition::LessOrEqual(root.clone(), literal(wide.clone()));
    for and in [false, true] {
        let operation = if and {
            ScalarTerm::integer_bitwise_and
        } else {
            ScalarTerm::integer_bitwise_or
        };
        let maximum = if and {
            wide.clone()
        } else {
            wide.shl_bits(1).sub(&one)
        };
        let inline = operation(integer_type, root.clone(), literal(wide.clone())).unwrap();
        let witness = affine_witness(root.clone(), inline.clone(), Vec::new(), Vec::new());
        let form = check_integer_affine_witness(&context, &[], &witness).unwrap();
        assert_eq!(
            map_integer_affine_bound(&form, &root_bound),
            Ok(Proposition::LessOrEqual(inline, literal(maximum.clone())))
        );
        for landed in [false, true] {
            let mask = literal(wide.clone());
            let (mut axioms, operand, landing) = if landed {
                (
                    vec![Proposition::Equal(sibling.clone(), mask)],
                    sibling.clone(),
                    Some(0),
                )
            } else {
                (Vec::new(), mask, None)
            };
            let index = axioms.len();
            axioms.push(Proposition::Equal(
                target.clone(),
                operation(integer_type, root.clone(), operand).unwrap(),
            ));
            let witness = affine_witness(root.clone(), target.clone(), vec![index], vec![landing]);
            let form = check_integer_affine_witness(&context, &axioms, &witness).unwrap();
            assert_eq!(
                map_integer_affine_bound(&form, &root_bound),
                Ok(Proposition::LessOrEqual(
                    target.clone(),
                    literal(maximum.clone())
                ))
            );
            if and {
                assert_eq!(
                    integer_affine_truth_bounds(&form),
                    Ok(vec![
                        Proposition::LessOrEqual(literal(bignum::BigInt::zero()), target.clone()),
                        Proposition::LessOrEqual(target.clone(), literal(maximum.clone())),
                    ])
                );
            }
        }
    }
}

#[test]
fn bitwise_and_mask_maps_every_root_endpoint_to_the_mask_image() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let literal = |value| literal(integer_type, value);
    let context = value_context(ScalarType::Integer(integer_type), 2);
    let definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::integer_bitwise_and(integer_type, root.clone(), literal(15)).unwrap(),
    );
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    let checked =
        check_integer_affine_witness(&context, std::slice::from_ref(&definition), &witness)
            .expect("bitwise-and mask witness");

    assert_eq!(
        integer_affine_truth_bounds(&checked),
        Ok(vec![
            Proposition::LessOrEqual(literal(0), target.clone()),
            Proposition::LessOrEqual(target.clone(), literal(15)),
        ]),
    );

    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(root.clone(), literal(259)),
        ),
        Ok(Proposition::LessOrEqual(target.clone(), literal(15))),
    );
    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(literal(5), root.clone()),
        ),
        Ok(Proposition::LessOrEqual(literal(0), target.clone())),
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &Proposition::LessThan(root.clone(), literal(259)),),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &checked,
            &Proposition::LessOrEqual(root.clone(), literal(259)),
            &Proposition::LessOrEqual(target.clone(), literal(16)),
        ),
        Err(IntegerAffineBoundConversionError::ConclusionMismatch),
    );
    assert_eq!(
        check_integer_affine_bound_conversion(
            &checked,
            &Proposition::LessOrEqual(literal(0), root.clone()),
            &Proposition::LessOrEqual(literal(1), target.clone()),
        ),
        Err(IntegerAffineBoundConversionError::ConclusionMismatch),
    );

    let widened = value(3, integer_type);
    let context = value_context(ScalarType::Integer(integer_type), 3);
    let axioms = [
        definition,
        Proposition::Equal(
            widened.clone(),
            ScalarTerm::exact_integer_subtract(integer_type, target.clone(), literal(3)).unwrap(),
        ),
    ];
    let chained = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(root.clone(), widened.clone(), vec![0, 1], vec![None, None]),
    )
    .expect("mask then subtract chain");
    assert_eq!(
        map_integer_affine_bound(
            &chained,
            &Proposition::LessOrEqual(root.clone(), literal(259)),
        ),
        Ok(Proposition::LessOrEqual(widened.clone(), literal(12))),
    );
    assert_eq!(
        map_integer_affine_bound(&chained, &Proposition::LessOrEqual(literal(0), root),),
        Ok(Proposition::LessOrEqual(literal(-3), widened)),
    );
}

#[test]
fn wide_wrapping_endpoints_require_both_results_to_fit() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let left = value(1, integer_type);
    let right = value(2, integer_type);
    let context = value_context(ScalarType::Integer(integer_type), 2);
    let one = bignum::BigInt::from_u64(1);
    let offset = one.shl_bits(128);
    let literal = |value| ScalarTerm::integer_literal(integer_type, value).unwrap();
    let zero = literal(bignum::BigInt::zero());
    for subtract in [false, true] {
        let (edge, safe_edge, unsafe_edge, overflow) = if subtract {
            let min = integer_type.minimum_big().unwrap();
            (
                min.clone(),
                min.add(&offset),
                min.add(&offset).sub(&one),
                IntegerAffineBoundConversionError::DirectSubtractBoundOverflow,
            )
        } else {
            let max = integer_type.maximum_big().unwrap();
            (
                max.clone(),
                max.sub(&offset),
                max.sub(&offset).add(&one),
                IntegerAffineBoundConversionError::DirectAddBoundOverflow,
            )
        };
        let operation = if subtract {
            ScalarTerm::wrapping_integer_subtract
        } else {
            ScalarTerm::wrapping_integer_add
        };
        let target = operation(integer_type, left.clone(), right.clone()).unwrap();
        let form = check_integer_affine_witness(
            &context,
            &[],
            &affine_witness(left.clone(), target.clone(), Vec::new(), Vec::new()),
        )
        .unwrap();
        let evidence = |edge, lower: bool| {
            let [left_lower, left_upper] = if subtract {
                [literal(edge), zero.clone()]
            } else {
                [zero.clone(), literal(edge)]
            };
            let mut left_bounds = [
                Proposition::LessOrEqual(left_lower, left.clone()),
                Proposition::LessOrEqual(left.clone(), left_upper),
            ];
            let mut right_bounds = [
                Proposition::LessOrEqual(zero.clone(), right.clone()),
                Proposition::LessOrEqual(right.clone(), literal(offset.clone())),
            ];
            if !lower {
                left_bounds.reverse();
                right_bounds.reverse();
            }
            Proposition::Conjunction(left_bounds.into_iter().chain(right_bounds).collect())
        };
        for lower in [true, false] {
            let bound = if lower == subtract {
                literal(edge.clone())
            } else {
                zero.clone()
            };
            let expected = if lower {
                Proposition::LessOrEqual(bound, target.clone())
            } else {
                Proposition::LessOrEqual(target.clone(), bound)
            };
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
    let integer_type = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let left = value(1, integer_type);
    let right = value(2, integer_type);
    let context = value_context(ScalarType::Integer(integer_type), 2);
    let offset =
        ScalarTerm::integer_literal(integer_type, bignum::BigInt::from_u64(1).shl_bits(128))
            .unwrap();
    for (subtract, endpoint) in [
        (false, integer_type.maximum_big().unwrap()),
        (true, integer_type.minimum_big().unwrap()),
    ] {
        let operation = if subtract {
            ScalarTerm::saturating_integer_subtract
        } else {
            ScalarTerm::saturating_integer_add
        };
        let target = operation(integer_type, left.clone(), right.clone()).unwrap();
        let form = check_integer_affine_witness(
            &context,
            &[],
            &affine_witness(left.clone(), target.clone(), Vec::new(), Vec::new()),
        )
        .unwrap();
        let edge = ScalarTerm::integer_literal(integer_type, endpoint).unwrap();
        let (left_bound, expected) = if subtract {
            (
                Proposition::LessOrEqual(edge.clone(), left.clone()),
                Proposition::LessOrEqual(edge, target),
            )
        } else {
            (
                Proposition::LessOrEqual(left.clone(), edge.clone()),
                Proposition::LessOrEqual(target, edge),
            )
        };
        let evidence = Proposition::Conjunction(vec![
            left_bound,
            Proposition::LessOrEqual(right.clone(), offset.clone()),
        ]);
        assert_eq!(map_integer_affine_bound(&form, &evidence), Ok(expected));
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
        let integer = |n: i128| match sign {
            IntegerSign::Signed => literal(integer_type, n),
            IntegerSign::Unsigned => unsigned_literal(integer_type, n as u128),
        };
        let root = value(1, integer_type);
        let target = value(2, integer_type);
        let context = value_context(ScalarType::Integer(integer_type), 3);
        for amount in [minimum, 1, maximum] {
            for operation in 0..3 {
                let expression = match operation {
                    0 => ScalarTerm::saturating_integer_add(
                        integer_type,
                        root.clone(),
                        integer(amount),
                    ),
                    1 => ScalarTerm::saturating_integer_add(
                        integer_type,
                        integer(amount),
                        root.clone(),
                    ),
                    _ => ScalarTerm::saturating_integer_subtract(
                        integer_type,
                        root.clone(),
                        integer(amount),
                    ),
                }
                .unwrap();
                for inline in [false, true] {
                    let axioms = if inline {
                        vec![]
                    } else {
                        vec![Proposition::Equal(target.clone(), expression.clone())]
                    };
                    let result = if inline {
                        expression.clone()
                    } else {
                        target.clone()
                    };
                    let witness = IntegerAffineWitness {
                        root: root.clone(),
                        target: result.clone(),
                        definition_axioms: if inline { vec![] } else { vec![0] },
                        literal_axioms: if inline { vec![] } else { vec![None] },
                    };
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
                            let premise = if upper {
                                Proposition::LessOrEqual(root.clone(), integer(bound))
                            } else {
                                Proposition::LessOrEqual(integer(bound), root.clone())
                            };
                            let endpoint = execute(bound);
                            let conclusion = if upper {
                                Proposition::LessOrEqual(result.clone(), integer(endpoint))
                            } else {
                                Proposition::LessOrEqual(integer(endpoint), result.clone())
                            };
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
                        map_integer_affine_bound(
                            &checked,
                            &Proposition::LessThan(root.clone(), integer(maximum))
                        ),
                        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation),
                    );
                    assert_eq!(
                        integer_affine_truth_bounds(&checked),
                        Ok(vec![
                            Proposition::LessOrEqual(integer(execute(minimum)), result.clone()),
                            Proposition::LessOrEqual(result.clone(), integer(execute(maximum))),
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
                                }
                            )
                            .is_err()
                        );
                        let changed = Proposition::Equal(
                            target.clone(),
                            ScalarTerm::saturating_integer_add(
                                integer_type,
                                value(3, integer_type),
                                integer(amount),
                            )
                            .unwrap(),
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
