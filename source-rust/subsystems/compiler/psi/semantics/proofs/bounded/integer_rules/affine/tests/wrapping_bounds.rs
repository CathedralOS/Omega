// Tests wrapping and saturating bound transport, headroom evidence requirements, and four-corner product/division/remainder checks for integer affine forms.

use super::{check_direct_witness, order_bound, rectangle_evidence, typed_lit};
use crate::affine_witness;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitnessError,
    check_integer_affine_witness, integer_affine_wrapping_evidence, map_integer_affine_bound,
};
use crate::test_dsl::{
    conjunction, int_context, int_var, prop_eq, prop_le, prop_lt, saturating_div, signed_lit,
    signed_type, unsigned_lit, unsigned_type, wrapping_add, wrapping_div, wrapping_mul,
    wrapping_rem,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm};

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
        let context = int_context(2, integer_type);
        let left = int_var(1, integer_type);
        let right = int_var(2, integer_type);
        let product = wrapping_mul(integer_type, left.clone(), right.clone());
        let form = check_direct_witness(&context, &left, &product).unwrap();
        let lit = |number: i128| typed_lit(integer_type, number);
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
                        prop_le(lit(left_minimum), left.clone()),
                        prop_le(left.clone(), lit(left_maximum)),
                        prop_le(lit(right_minimum), right.clone()),
                        prop_le(right.clone(), lit(right_maximum)),
                    ];
                    if !lower {
                        parts.swap(0, 1);
                        parts.swap(2, 3);
                    }
                    let mapped = map!(&form => &conjunction(parts.clone()));
                    if !fits {
                        assert_eq!(
                            mapped,
                            Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
                        );
                        continue;
                    }
                    let endpoint = lit(if lower { minimum } else { maximum });
                    assert_eq!(mapped, Ok(order_bound(product.clone(), endpoint, lower)));
                    let mut wrong_operand = parts.clone();
                    wrong_operand[2] = parts[0].clone();
                    assert!(map!(&form => &conjunction(wrong_operand)).is_err());
                    parts.swap(0, 1);
                    assert!(map!(&form => &conjunction(parts)).is_err());
                }
            }
        }
    }
}

#[test]
fn wrapping_add_backward_maps_strict_bounds_with_headroom_evidence() {
    let integer_type = unsigned_type(16);
    let operand = int_var(1, integer_type);
    let defined = int_var(2, integer_type);
    let lit = |value| unsigned_lit(integer_type, value);
    let context = int_context(2, integer_type);
    let axioms = [prop_eq(
        defined.clone(),
        wrapping_add(integer_type, operand.clone(), lit(1)),
    )];
    let checked = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(defined.clone(), operand.clone(), vec![0], vec![None]),
    )
    .expect("wrapping add traverses toward its operand");

    let strict = prop_lt(defined.clone(), lit(2));
    let headroom = prop_le(operand.clone(), lit(65_534));
    assert_eq!(
        integer_affine_wrapping_evidence(&checked, &strict),
        Ok(vec![headroom.clone()])
    );
    assert_eq!(
        map!(&checked => &strict),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
    );
    assert_eq!(
        map!(&checked => &conjunction([strict, headroom.clone()])),
        Ok(prop_lt(operand.clone(), lit(1)))
    );

    let upper = prop_le(defined.clone(), lit(2));
    assert_eq!(
        map!(&checked => &conjunction([upper, headroom])),
        Ok(prop_le(operand.clone(), lit(1)))
    );
    assert_eq!(
        map!(&checked => &prop_le(lit(1), defined.clone())),
        Ok(prop_le(lit(0), operand.clone()))
    );
    assert_eq!(
        map!(&checked => &prop_lt(lit(1), defined)),
        Ok(prop_lt(lit(0), operand))
    );
}

#[test]
fn wrapping_add_backward_lands_a_sibling_literal_and_rejects_ambiguity() {
    let integer_type = unsigned_type(8);
    let operand = int_var(1, integer_type);
    let defined = int_var(2, integer_type);
    let sibling = int_var(3, integer_type);
    let lit = |value| unsigned_lit(integer_type, value);
    let context = int_context(4, integer_type);
    let axioms = [
        prop_eq(sibling.clone(), lit(3)),
        prop_eq(
            defined.clone(),
            wrapping_add(integer_type, operand.clone(), sibling),
        ),
    ];
    let checked = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(defined.clone(), operand.clone(), vec![1], vec![Some(0)]),
    )
    .expect("landed sibling resolves the wrapping operand");
    let upper = prop_le(defined.clone(), lit(10));
    let headroom = prop_le(operand.clone(), lit(252));
    assert_eq!(
        integer_affine_wrapping_evidence(&checked, &upper),
        Ok(vec![headroom.clone()])
    );
    assert_eq!(
        map!(&checked => &conjunction([upper, headroom])),
        Ok(prop_le(operand.clone(), lit(7)))
    );

    let ambiguous = prop_eq(
        defined.clone(),
        wrapping_add(integer_type, operand.clone(), operand.clone()),
    );
    let landed_operand = prop_eq(operand.clone(), lit(4));
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &[landed_operand, ambiguous],
            &affine_witness(defined, operand, vec![1], vec![Some(0)]),
        ),
        Err(IntegerAffineWitnessError::AmbiguousDefinition(1))
    );
}

#[test]
fn wrapping_divide_maps_both_directions_and_rejects_zero() {
    let integer_type = unsigned_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let lit = |value| unsigned_lit(integer_type, value);
    let context = int_context(2, integer_type);
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    let axioms = [prop_eq(
        target.clone(),
        wrapping_div(integer_type, root.clone(), lit(3)),
    )];
    let checked = check_integer_affine_witness(&context, &axioms, &witness)
        .expect("unsigned wrapping divide traverses forward");
    assert_eq!(
        map!(&checked => &prop_le(root.clone(), lit(9))),
        Ok(prop_le(target.clone(), lit(3)))
    );
    assert_eq!(
        map!(&checked => &prop_le(lit(4), root.clone())),
        Ok(prop_le(lit(1), target.clone()))
    );
    assert_eq!(
        map!(&checked => &prop_lt(root.clone(), lit(9))),
        Err(IntegerAffineBoundConversionError::StrictBoundNotTranslation)
    );
    let zero_divisor = [prop_eq(target, wrapping_div(integer_type, root, lit(0)))];
    assert_eq!(
        check_integer_affine_witness(&context, &zero_divisor, &witness),
        Err(IntegerAffineWitnessError::ZeroDivisionLiteral)
    );
}

#[test]
fn signed_policy_division_maps_truncating_bounds_except_overflow() {
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    for divisor in [-128, -3, -1, 0, 1, 3, 127] {
        let [wrapping, saturating] = [wrapping_div, saturating_div].map(|divide| {
            let axioms = [prop_eq(
                target.clone(),
                divide(
                    integer_type,
                    root.clone(),
                    signed_lit(integer_type, divisor),
                ),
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
                let premise = order_bound(root.clone(), signed_lit(integer_type, bound), lower);
                let expected = order_bound(
                    target.clone(),
                    signed_lit(integer_type, bound / divisor),
                    lower == (divisor > 0),
                );
                assert_eq!(map!(&checked => &premise), Ok(expected));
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
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let witness = affine_witness(root.clone(), target.clone(), vec![0], vec![None]);
    for divisor in [-128_i128, -3, -1, 0, 1, 3, 127] {
        let axioms = [prop_eq(
            target.clone(),
            wrapping_rem(
                integer_type,
                root.clone(),
                signed_lit(integer_type, divisor),
            ),
        )];
        let checked = check_integer_affine_witness(&context, &axioms, &witness);
        if divisor == 0 {
            assert_eq!(checked, Err(IntegerAffineWitnessError::ZeroDivisionLiteral));
            continue;
        }
        let checked = checked.unwrap();
        for bound in -128..=127 {
            for lower in [false, true] {
                let premise = order_bound(root.clone(), signed_lit(integer_type, bound), lower);
                let endpoint = if lower {
                    if bound >= 0 { 0 } else { 1 - divisor.abs() }
                } else if bound <= 0 {
                    0
                } else {
                    divisor.abs() - 1
                };
                let expected =
                    order_bound(target.clone(), signed_lit(integer_type, endpoint), lower);
                assert_eq!(map!(&checked => &premise), Ok(expected));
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
    CheckedIntegerAffineForm,
    CheckedIntegerAffineForm,
) {
    let integer_type = signed_type(8);
    let operand = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let axioms = [prop_eq(
        target.clone(),
        wrapping_add(
            integer_type,
            operand.clone(),
            signed_lit(integer_type, addend),
        ),
    )];
    let check_direction = |root: &ScalarTerm, destination: &ScalarTerm| {
        check_integer_affine_witness(
            &context,
            &axioms,
            &affine_witness(root.clone(), destination.clone(), vec![0], vec![None]),
        )
        .expect("signed wrapping add traverses")
    };
    let forward = check_direction(&operand, &target);
    let backward = check_direction(&target, &operand);
    (operand, target, forward, backward)
}

#[test]
fn signed_wrapping_add_demands_evidence_on_the_side_its_addend_can_cross() {
    let integer_type = signed_type(8);
    let lit = |value| signed_lit(integer_type, value);

    let (operand, target, forward, backward) = signed_wrapping_witnesses(1);
    assert_eq!(
        map!(&forward => &prop_le(operand.clone(), lit(9))),
        Ok(prop_le(target.clone(), lit(10)))
    );
    let lower = prop_le(lit(0), operand.clone());
    let headroom = prop_le(operand.clone(), lit(126));
    assert_eq!(
        integer_affine_wrapping_evidence(&forward, &lower),
        Ok(vec![headroom.clone()])
    );
    assert_eq!(
        map!(&forward => &lower),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
    );
    assert_eq!(
        map!(&forward => &conjunction([lower, headroom.clone()])),
        Ok(prop_le(lit(1), target.clone()))
    );
    assert_eq!(
        map!(&backward => &prop_le(lit(5), target.clone())),
        Ok(prop_le(lit(4), operand))
    );
    assert_eq!(
        integer_affine_wrapping_evidence(&backward, &prop_le(target, lit(5))),
        Ok(vec![headroom])
    );

    let (operand, target, forward, backward) = signed_wrapping_witnesses(-1);
    assert_eq!(
        map!(&forward => &prop_le(lit(2), operand.clone())),
        Ok(prop_le(lit(1), target.clone()))
    );
    let upper = prop_le(operand.clone(), lit(9));
    let floor = prop_le(lit(-127), operand.clone());
    assert_eq!(
        integer_affine_wrapping_evidence(&forward, &upper),
        Ok(vec![floor.clone()])
    );
    assert_eq!(
        map!(&forward => &upper),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
    );
    assert_eq!(
        map!(&forward => &conjunction([upper.clone(), floor.clone()])),
        Ok(prop_le(target.clone(), lit(8)))
    );
    assert_eq!(
        map!(&forward => &conjunction([upper, prop_le(operand.clone(), lit(126))])),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected)
    );
    assert_eq!(
        map!(&backward => &prop_le(target.clone(), lit(5))),
        Ok(prop_le(operand, lit(6)))
    );
    assert_eq!(
        integer_affine_wrapping_evidence(&backward, &prop_le(lit(5), target)),
        Ok(vec![floor])
    );
}

#[test]
fn an_unsigned_zero_add_keeps_its_existing_guard_in_a_relative_order_proof() {
    let integer_type = unsigned_type(8);
    let root = int_var(1, integer_type);
    let same = int_var(2, integer_type);
    let target = int_var(3, integer_type);
    let lit = |amount| unsigned_lit(integer_type, amount);
    let axioms = [
        prop_eq(
            same.clone(),
            wrapping_add(integer_type, root.clone(), lit(0)),
        ),
        prop_eq(
            target.clone(),
            wrapping_add(integer_type, same.clone(), lit(1)),
        ),
    ];
    let form = check_integer_affine_witness(
        &int_context(3, integer_type),
        &axioms,
        &affine_witness(root.clone(), target.clone(), vec![0, 1], vec![None, None]),
    )
    .unwrap();
    let guards = conjunction([
        prop_le(root.clone(), root.clone()),
        prop_le(root.clone(), lit(255)),
        prop_le(same, lit(254)),
    ]);
    assert_eq!(map!(&form => &guards), Ok(prop_lt(root, target)));
}

#[test]
fn wrapping_division_and_remainder_bounds_require_constant_nonzero_divisor_and_no_min_overflow() {
    let integer_type = signed_type(8);
    let context = int_context(2, integer_type);
    let left = int_var(1, integer_type);
    let right = int_var(2, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let division = wrapping_div(integer_type, left.clone(), right.clone());
    let remainder = wrapping_rem(integer_type, left.clone(), right.clone());
    let division_form = check_direct_witness(&context, &left, &division).unwrap();
    let remainder_form = check_direct_witness(&context, &left, &remainder).unwrap();

    // Positive: left in [10, 127], right in [10, 10] => left /% right >= 1 and left %% right <= 9.
    let lower_evidence =
        rectangle_evidence(&left, (lit(10), lit(127)), &right, (lit(10), lit(10)), true);
    assert_eq!(
        map!(&division_form => &lower_evidence),
        Ok(prop_le(lit(1), division))
    );
    let upper_evidence = rectangle_evidence(
        &left,
        (lit(10), lit(127)),
        &right,
        (lit(10), lit(10)),
        false,
    );
    assert_eq!(
        map!(&remainder_form => &upper_evidence),
        Ok(prop_le(remainder, lit(9)))
    );

    // Negative twin 1: signed MIN /% -1 and MIN %% -1 must reject for overflow.
    let overflow_evidence =
        rectangle_evidence(&left, (lit(-128), lit(0)), &right, (lit(-2), lit(-1)), true);
    assert_eq!(
        map!(&division_form => &overflow_evidence),
        Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
    );
    assert_eq!(
        map!(&remainder_form => &overflow_evidence),
        Err(IntegerAffineBoundConversionError::DirectMultiplyBoundOverflow)
    );

    // Negative twin 2: divisor interval spanning zero must reject.
    let zero_spanning =
        rectangle_evidence(&left, (lit(10), lit(20)), &right, (lit(-1), lit(1)), true);
    assert_eq!(
        map!(&division_form => &zero_spanning),
        Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch)
    );
    assert_eq!(
        map!(&remainder_form => &zero_spanning),
        Err(IntegerAffineBoundConversionError::DirectMultiplyEvidenceMismatch)
    );
}
