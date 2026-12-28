// Tests wrapping and saturating bound transport, headroom evidence requirements, and four-corner product/division/remainder checks for integer affine forms.

use super::{literal, unsigned_literal, value};
use crate::integer_rules::integer_affine::{
    IntegerAffineBoundConversionError, IntegerAffineWitnessError, check_integer_affine_witness,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
use crate::{affine_witness, value_context};
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::Proposition;
use semantic_vocabulary::PropositionContext;
use semantic_vocabulary::ScalarTerm;
use semantic_vocabulary::ScalarType;
use semantic_vocabulary::{IntegerSign, ValueId};

macro_rules! map {
    ($checked:expr => $bound:expr) => {
        map_integer_affine_bound($checked, $bound)
    };
}

#[test]
fn wrapping_product_bounds_require_the_entire_rectangle_to_fit() {
    let signed = [
        (-128, -128),
        (-128, 127),
        (-10, -2),
        (-4, 5),
        (-1, -1),
        (0, 0),
        (1, 9),
        (2, 10),
        (20, 20),
        (127, 127),
    ];
    let unsigned = [
        (0, 0),
        (0, 1),
        (1, 9),
        (2, 10),
        (20, 20),
        (255, 255),
        (0, 255),
    ];
    for (sign, intervals) in [
        (IntegerSign::Signed, signed.as_slice()),
        (IntegerSign::Unsigned, unsigned.as_slice()),
    ] {
        let integer_type = IntegerType::new(sign, 8).unwrap();
        let context = value_context(ScalarType::Integer(integer_type), 2);
        let left = value(1, integer_type);
        let right = value(2, integer_type);
        let product =
            ScalarTerm::wrapping_integer_multiply(integer_type, left.clone(), right.clone())
                .unwrap();
        let form = check_integer_affine_witness(
            &context,
            &[],
            &affine_witness(left.clone(), product.clone(), vec![], vec![]),
        )
        .unwrap();
        let integer = |number: i128| {
            if sign == IntegerSign::Signed {
                literal(integer_type, number)
            } else {
                unsigned_literal(integer_type, number as u128)
            }
        };
        for &(left_minimum, left_maximum) in intervals {
            for &(right_minimum, right_maximum) in intervals {
                let mut fits = true;
                let mut minimum = i128::MAX;
                let mut maximum = i128::MIN;
                for left_value in left_minimum..=left_maximum {
                    for right_value in right_minimum..=right_maximum {
                        let mathematical = left_value * right_value;
                        let stored = if sign == IntegerSign::Signed {
                            (mathematical as i8) as i128
                        } else {
                            (mathematical as u8) as i128
                        };
                        fits &= mathematical == stored;
                        minimum = minimum.min(stored);
                        maximum = maximum.max(stored);
                    }
                }
                for lower in [true, false] {
                    let mut parts = vec![
                        Proposition::LessOrEqual(integer(left_minimum), left.clone()),
                        Proposition::LessOrEqual(left.clone(), integer(left_maximum)),
                        Proposition::LessOrEqual(integer(right_minimum), right.clone()),
                        Proposition::LessOrEqual(right.clone(), integer(right_maximum)),
                    ];
                    if !lower {
                        parts.swap(0, 1);
                        parts.swap(2, 3);
                    }
                    let mapped =
                        map_integer_affine_bound(&form, &Proposition::Conjunction(parts.clone()));
                    if !fits {
                        assert_eq!(
                            mapped,
                            Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
                        );
                        continue;
                    }
                    assert_eq!(
                        mapped,
                        Ok(if lower {
                            Proposition::LessOrEqual(integer(minimum), product.clone())
                        } else {
                            Proposition::LessOrEqual(product.clone(), integer(maximum))
                        })
                    );
                    let mut wrong_operand = parts.clone();
                    wrong_operand[2] = parts[0].clone();
                    assert!(
                        map_integer_affine_bound(&form, &Proposition::Conjunction(wrong_operand))
                            .is_err()
                    );
                    parts.swap(0, 1);
                    assert!(
                        map_integer_affine_bound(&form, &Proposition::Conjunction(parts)).is_err()
                    );
                }
            }
        }
    }
}

#[test]
fn wrapping_add_backward_maps_strict_bounds_with_headroom_evidence() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let operand = value(1, integer_type);
    let defined = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let axioms = vec![Proposition::Equal(
        defined.clone(),
        ScalarTerm::wrapping_integer_add(
            integer_type,
            operand.clone(),
            unsigned_literal(integer_type, 1),
        )
        .unwrap(),
    )];
    let checked = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(defined.clone(), operand.clone(), vec![0], vec![None]),
    )
    .expect("wrapping add traverses toward its operand");

    let strict = Proposition::LessThan(defined.clone(), unsigned_literal(integer_type, 2));
    let headroom =
        Proposition::LessOrEqual(operand.clone(), unsigned_literal(integer_type, 65_534));
    assert_eq!(
        integer_affine_wrapping_evidence(&checked, &strict),
        Ok(vec![headroom.clone()]),
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &strict),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing),
    );
    assert_eq!(
        map!(&checked => &Proposition::Conjunction(vec![strict, headroom.clone()])),
        Ok(Proposition::LessThan(
            operand.clone(),
            unsigned_literal(integer_type, 1),
        )),
    );

    let upper = Proposition::LessOrEqual(defined.clone(), unsigned_literal(integer_type, 2));
    assert_eq!(
        map!(&checked => &Proposition::Conjunction(vec![upper, headroom.clone()])),
        Ok(Proposition::LessOrEqual(
            operand.clone(),
            unsigned_literal(integer_type, 1),
        )),
    );

    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(unsigned_literal(integer_type, 1), defined.clone()),
        ),
        Ok(Proposition::LessOrEqual(
            unsigned_literal(integer_type, 0),
            operand.clone(),
        )),
    );
    assert_eq!(
        map!(&checked => &Proposition::LessThan(unsigned_literal(integer_type, 1), defined)),
        Ok(Proposition::LessThan(
            unsigned_literal(integer_type, 0),
            operand,
        )),
    );
}

#[test]
fn wrapping_add_backward_lands_a_sibling_literal_and_rejects_ambiguity() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let operand = value(1, integer_type);
    let defined = value(2, integer_type);
    let sibling = value(3, integer_type);
    let context = value_context(ScalarType::Integer(integer_type), 4);
    let landing = Proposition::Equal(sibling.clone(), unsigned_literal(integer_type, 3));
    let definition = Proposition::Equal(
        defined.clone(),
        ScalarTerm::wrapping_integer_add(integer_type, operand.clone(), sibling.clone()).unwrap(),
    );
    let checked = check_integer_affine_witness(
        &context,
        &[landing.clone(), definition],
        &affine_witness(defined.clone(), operand.clone(), vec![1], vec![Some(0)]),
    )
    .expect("landed sibling resolves the wrapping operand");
    let upper = Proposition::LessOrEqual(defined.clone(), unsigned_literal(integer_type, 10));
    let headroom = Proposition::LessOrEqual(operand.clone(), unsigned_literal(integer_type, 252));
    assert_eq!(
        integer_affine_wrapping_evidence(&checked, &upper),
        Ok(vec![headroom.clone()]),
    );
    assert_eq!(
        map_integer_affine_bound(&checked, &Proposition::Conjunction(vec![upper, headroom]),),
        Ok(Proposition::LessOrEqual(
            operand.clone(),
            unsigned_literal(integer_type, 7),
        )),
    );

    let ambiguous = Proposition::Equal(
        defined.clone(),
        ScalarTerm::wrapping_integer_add(integer_type, operand.clone(), operand.clone()).unwrap(),
    );
    let landed_operand = Proposition::Equal(operand.clone(), unsigned_literal(integer_type, 4));
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[landed_operand, ambiguous],
            &affine_witness(defined, operand, vec![1], vec![Some(0)]),
        ),
        Err(IntegerAffineWitnessError::AmbiguousDefinition(1)),
    );
}

#[test]
fn wrapping_divide_maps_both_directions_and_rejects_zero() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let axioms = vec![Proposition::Equal(
        target.clone(),
        ScalarTerm::wrapping_integer_divide(
            integer_type,
            root.clone(),
            unsigned_literal(integer_type, 3),
        )
        .unwrap(),
    )];
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    let checked = check_integer_affine_witness(&context, &axioms, &witness)
        .expect("unsigned wrapping divide traverses forward");
    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(root.clone(), unsigned_literal(integer_type, 9)),
        ),
        Ok(Proposition::LessOrEqual(
            target.clone(),
            unsigned_literal(integer_type, 3),
        )),
    );
    assert_eq!(
        map_integer_affine_bound(
            &checked,
            &Proposition::LessOrEqual(unsigned_literal(integer_type, 4), root.clone()),
        ),
        Ok(Proposition::LessOrEqual(
            unsigned_literal(integer_type, 1),
            target.clone(),
        )),
    );
    assert_eq!(
        map!(&checked => &Proposition::LessThan(root.clone(), unsigned_literal(integer_type, 9))),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation),
    );

    let zero_divisor = vec![Proposition::Equal(
        target.clone(),
        ScalarTerm::wrapping_integer_divide(
            integer_type,
            root.clone(),
            unsigned_literal(integer_type, 0),
        )
        .unwrap(),
    )];
    assert_eq!(
        check_integer_affine_witness(&context, &zero_divisor, &witness),
        Err(IntegerAffineWitnessError::ZeroDivisionLiteral),
    );
}

#[test]
fn signed_policy_division_maps_truncating_bounds_except_overflow() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    for divisor in [-128, -3, -1, 0, 1, 3, 127] {
        let [wrapping, saturating] = [
            ScalarTerm::wrapping_integer_divide,
            ScalarTerm::saturating_integer_divide,
        ]
        .map(|divide| {
            let axioms = [Proposition::Equal(
                target.clone(),
                divide(integer_type, root.clone(), literal(integer_type, divisor)).unwrap(),
            )];
            check_integer_affine_witness(&context, &axioms, &witness)
        });
        if matches!(divisor, -1 | 0) {
            assert!(wrapping.is_err() && saturating.is_err());
            continue;
        }
        let checked = wrapping.unwrap();
        assert_eq!(saturating.unwrap(), checked);
        for bound in -128..=127 {
            for lower in [false, true] {
                let endpoint = literal(integer_type, bound);
                let premise = if lower {
                    Proposition::LessOrEqual(endpoint, root.clone())
                } else {
                    Proposition::LessOrEqual(root.clone(), endpoint)
                };
                let mapped = literal(integer_type, bound / divisor);
                let expected = if lower == (divisor > 0) {
                    Proposition::LessOrEqual(mapped, target.clone())
                } else {
                    Proposition::LessOrEqual(target.clone(), mapped)
                };
                assert_eq!(map_integer_affine_bound(&checked, &premise), Ok(expected));
                for operand in -128..=127 {
                    if (lower && operand >= bound) || (!lower && operand <= bound) {
                        assert!(if lower == (divisor > 0) {
                            operand / divisor >= bound / divisor
                        } else {
                            operand / divisor <= bound / divisor
                        });
                    }
                }
            }
        }
    }
}

#[test]
fn signed_wrapping_remainder_bounds_include_minimum_by_negative_one() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let root = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    for divisor in [-128_i128, -3, -1, 0, 1, 3, 127] {
        let axioms = [Proposition::Equal(
            target.clone(),
            ScalarTerm::wrapping_integer_remainder(
                integer_type,
                root.clone(),
                literal(integer_type, divisor),
            )
            .unwrap(),
        )];
        let checked = check_integer_affine_witness(&context, &axioms, &witness);
        if divisor == 0 {
            assert_eq!(checked, Err(IntegerAffineWitnessError::ZeroDivisionLiteral));
            continue;
        }
        let checked = checked.unwrap();
        for bound in -128..=127 {
            for lower in [false, true] {
                let premise = if lower {
                    Proposition::LessOrEqual(literal(integer_type, bound), root.clone())
                } else {
                    Proposition::LessOrEqual(root.clone(), literal(integer_type, bound))
                };
                let endpoint = if lower {
                    if bound >= 0 { 0 } else { 1 - divisor.abs() }
                } else if bound <= 0 {
                    0
                } else {
                    divisor.abs() - 1
                };
                let expected = if lower {
                    Proposition::LessOrEqual(literal(integer_type, endpoint), target.clone())
                } else {
                    Proposition::LessOrEqual(target.clone(), literal(integer_type, endpoint))
                };
                assert_eq!(map_integer_affine_bound(&checked, &premise), Ok(expected));
                for operand in -128..=127 {
                    if (lower && operand >= bound) || (!lower && operand <= bound) {
                        let remainder = operand % divisor;
                        assert!(if lower {
                            remainder >= endpoint
                        } else {
                            remainder <= endpoint
                        });
                    }
                }
            }
        }
    }
}

fn signed_wrapping_witnesses(
    addend: i128,
) -> (
    ScalarTerm,
    ScalarTerm,
    crate::integer_rules::integer_affine::CheckedIntegerAffineForm,
    crate::integer_rules::integer_affine::CheckedIntegerAffineForm,
) {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let operand = value(1, integer_type);
    let target = value(2, integer_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(integer_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(integer_type)),
    ])
    .unwrap();
    let axioms = vec![Proposition::Equal(
        target.clone(),
        ScalarTerm::wrapping_integer_add(
            integer_type,
            operand.clone(),
            literal(integer_type, addend),
        )
        .unwrap(),
    )];
    let witness = |root: &ScalarTerm, destination: &ScalarTerm| {
        check_integer_affine_witness(
            &context,
            &axioms,
            &affine_witness(root.clone(), destination.clone(), vec![0], vec![None]),
        )
        .expect("signed wrapping add traverses")
    };
    let forward = witness(&operand, &target);
    let backward = witness(&target, &operand);
    (operand, target, forward, backward)
}

#[test]
fn signed_wrapping_add_demands_evidence_on_the_side_its_addend_can_cross() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let bound = |value| literal(integer_type, value);

    let (operand, target, forward, backward) = signed_wrapping_witnesses(1);
    assert_eq!(
        map!(&forward => &Proposition::LessOrEqual(operand.clone(), bound(9))),
        Ok(Proposition::LessOrEqual(target.clone(), bound(10))),
    );
    let lower = Proposition::LessOrEqual(bound(0), operand.clone());
    let headroom = Proposition::LessOrEqual(operand.clone(), bound(126));
    assert_eq!(
        integer_affine_wrapping_evidence(&forward, &lower),
        Ok(vec![headroom.clone()]),
    );
    assert_eq!(
        map_integer_affine_bound(&forward, &lower),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing),
    );
    assert_eq!(
        map!(&forward => &Proposition::Conjunction(vec![lower, headroom.clone()])),
        Ok(Proposition::LessOrEqual(bound(1), target.clone())),
    );
    assert_eq!(
        map!(&backward => &Proposition::LessOrEqual(bound(5), target.clone())),
        Ok(Proposition::LessOrEqual(bound(4), operand.clone())),
    );
    let upper = Proposition::LessOrEqual(target.clone(), bound(5));
    assert_eq!(
        integer_affine_wrapping_evidence(&backward, &upper),
        Ok(vec![headroom]),
    );

    let (operand, target, forward, backward) = signed_wrapping_witnesses(-1);
    assert_eq!(
        map!(&forward => &Proposition::LessOrEqual(bound(2), operand.clone())),
        Ok(Proposition::LessOrEqual(bound(1), target.clone())),
    );
    let upper = Proposition::LessOrEqual(operand.clone(), bound(9));
    let floor = Proposition::LessOrEqual(bound(-127), operand.clone());
    assert_eq!(
        integer_affine_wrapping_evidence(&forward, &upper),
        Ok(vec![floor.clone()]),
    );
    assert_eq!(
        map_integer_affine_bound(&forward, &upper),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing),
    );
    assert_eq!(
        map!(&forward => &Proposition::Conjunction(vec![upper, floor.clone()])),
        Ok(Proposition::LessOrEqual(target.clone(), bound(8))),
    );
    assert_eq!(
        map_integer_affine_bound(
            &forward,
            &Proposition::Conjunction(vec![
                Proposition::LessOrEqual(operand.clone(), bound(9)),
                Proposition::LessOrEqual(operand.clone(), bound(126)),
            ]),
        ),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected),
    );
    assert_eq!(
        map!(&backward => &Proposition::LessOrEqual(target.clone(), bound(5))),
        Ok(Proposition::LessOrEqual(operand.clone(), bound(6))),
    );
    assert_eq!(
        integer_affine_wrapping_evidence(&backward, &Proposition::LessOrEqual(bound(5), target)),
        Ok(vec![floor]),
    );
}

#[test]
fn an_unsigned_zero_add_keeps_its_existing_guard_in_a_relative_order_proof() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let root = value(1, integer_type);
    let same = value(2, integer_type);
    let target = value(3, integer_type);
    let add = |operand: &ScalarTerm, amount| {
        ScalarTerm::wrapping_integer_add(
            integer_type,
            operand.clone(),
            unsigned_literal(integer_type, amount),
        )
        .unwrap()
    };
    let axioms = [
        Proposition::Equal(same.clone(), add(&root, 0)),
        Proposition::Equal(target.clone(), add(&same, 1)),
    ];
    let form = check_integer_affine_witness(
        &value_context(ScalarType::Integer(integer_type), 3),
        &axioms,
        &affine_witness(root.clone(), target.clone(), vec![0, 1], vec![None, None]),
    )
    .unwrap();
    let guards = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(root.clone(), root.clone()),
        Proposition::LessOrEqual(root.clone(), unsigned_literal(integer_type, 255)),
        Proposition::LessOrEqual(same, unsigned_literal(integer_type, 254)),
    ]);
    assert_eq!(
        map_integer_affine_bound(&form, &guards),
        Ok(Proposition::LessThan(root, target))
    );
}

#[test]
fn wrapping_division_and_remainder_bounds_require_constant_nonzero_divisor_and_no_min_overflow() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let context = value_context(ScalarType::Integer(integer_type), 2);
    let left = value(1, integer_type);
    let right = value(2, integer_type);
    let div = ScalarTerm::WrappingIntegerDivide {
        scalar_type: integer_type,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let rem = ScalarTerm::WrappingIntegerRemainder {
        scalar_type: integer_type,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let div_form = check_integer_affine_witness(
        &context,
        &[],
        &affine_witness(left.clone(), div.clone(), vec![], vec![]),
    )
    .unwrap();
    let rem_form = check_integer_affine_witness(
        &context,
        &[],
        &affine_witness(left.clone(), rem.clone(), vec![], vec![]),
    )
    .unwrap();

    // Positive: left in [10, 127], right in [10, 10] => left /% right >= 1 and left %% right <= 9.
    let lower_evidence = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(literal(integer_type, 10), left.clone()),
        Proposition::LessOrEqual(left.clone(), literal(integer_type, 127)),
        Proposition::LessOrEqual(literal(integer_type, 10), right.clone()),
        Proposition::LessOrEqual(right.clone(), literal(integer_type, 10)),
    ]);
    assert_eq!(
        map!(&div_form => &lower_evidence),
        Ok(Proposition::LessOrEqual(
            literal(integer_type, 1),
            div.clone()
        ))
    );
    let upper_evidence = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(left.clone(), literal(integer_type, 127)),
        Proposition::LessOrEqual(literal(integer_type, 10), left.clone()),
        Proposition::LessOrEqual(right.clone(), literal(integer_type, 10)),
        Proposition::LessOrEqual(literal(integer_type, 10), right.clone()),
    ]);
    assert_eq!(
        map!(&rem_form => &upper_evidence),
        Ok(Proposition::LessOrEqual(
            rem.clone(),
            literal(integer_type, 9)
        ))
    );

    // Negative twin 1: signed MIN /% -1 and MIN %% -1 must reject for overflow.
    let overflow_evidence = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(literal(integer_type, -128), left.clone()),
        Proposition::LessOrEqual(left.clone(), literal(integer_type, 0)),
        Proposition::LessOrEqual(literal(integer_type, -2), right.clone()),
        Proposition::LessOrEqual(right.clone(), literal(integer_type, -1)),
    ]);
    assert_eq!(
        map!(&div_form => &overflow_evidence),
        Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
    );
    assert_eq!(
        map!(&rem_form => &overflow_evidence),
        Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
    );

    // Negative twin 2: divisor interval spanning zero must reject.
    let zero_spanning = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(literal(integer_type, 10), left.clone()),
        Proposition::LessOrEqual(left, literal(integer_type, 20)),
        Proposition::LessOrEqual(literal(integer_type, -1), right.clone()),
        Proposition::LessOrEqual(right, literal(integer_type, 1)),
    ]);
    assert_eq!(
        map!(&div_form => &zero_spanning),
        Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch)
    );
    assert_eq!(
        map!(&rem_form => &zero_spanning),
        Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch)
    );
}
