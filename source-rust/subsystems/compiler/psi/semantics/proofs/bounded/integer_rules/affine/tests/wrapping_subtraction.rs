// Tests signed and unsigned wrapping subtraction bound mapping, minuend-floor evidence, and in-place target witnesses.

use super::{check_direct_witness, typed_lit};
use crate::affine_witness;
use crate::integer_rules::integer_affine::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitnessError,
    check_integer_affine_witness, integer_affine_wrapping_evidence, map_integer_affine_bound,
};
use crate::test_dsl::{
    conjunction, int_context, int_var, prop_eq, prop_le, prop_lt, signed_type, typed_context,
    unsigned_lit, unsigned_type, wrapping_add, wrapping_sub,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
};

fn subtraction_row(
    integer_type: IntegerType,
    subtrahend: i128,
) -> (ScalarTerm, ScalarTerm, CheckedIntegerAffineForm) {
    let operand = int_var(1, integer_type);
    let defined = int_var(2, integer_type);
    let axioms = [prop_eq(
        defined.clone(),
        wrapping_sub(
            integer_type,
            operand.clone(),
            typed_lit(integer_type, subtrahend),
        ),
    )];
    let form = check_integer_affine_witness(
        &int_context(2, integer_type),
        &axioms,
        &affine_witness(operand.clone(), defined.clone(), vec![0], vec![None]),
    )
    .expect("a wrapping difference of a literal is one checked step");
    (operand, defined, form)
}

fn holds(relation: &Proposition, operand: &ScalarTerm, input: i128) -> bool {
    let number = |term: &ScalarTerm| match term.integer_value() {
        Some((_, IntegerValue::Signed(value))) => value,
        Some((_, IntegerValue::Unsigned(value))) => value as i128,
        None => panic!("one side of {relation:?} is a literal"),
    };
    if let Proposition::LessOrEqual(left, right) = relation {
        if left == operand {
            return input <= number(right);
        }
        if right == operand {
            return number(left) <= input;
        }
    } else if let Proposition::LessThan(left, right) = relation {
        if left == operand {
            return input < number(right);
        }
        if right == operand {
            return number(left) < input;
        }
    }
    panic!("unexpected relation {relation:?}");
}

fn assert_subtraction_mapping_is_sound(integer_type: IntegerType, subtrahends: &[i128]) {
    let (minimum, maximum) = match integer_type.sign() {
        IntegerSign::Signed => (-128_i128, 127_i128),
        IntegerSign::Unsigned => (0, 255),
    };
    let wrap = |number: i128| match integer_type.sign() {
        IntegerSign::Signed => (number as i8) as i128,
        IntegerSign::Unsigned => (number as u8) as i128,
    };
    for &subtrahend in subtrahends {
        let (operand, defined, form) = subtraction_row(integer_type, subtrahend);
        let mut accepted = 0;
        for bound in minimum..=maximum {
            for (lower, strict) in [(true, false), (false, false), (true, true), (false, true)] {
                let endpoint = typed_lit(integer_type, bound);
                let relation = match (lower, strict) {
                    (true, false) => prop_le(endpoint, operand.clone()),
                    (false, false) => prop_le(operand.clone(), endpoint),
                    (true, true) => prop_lt(endpoint, operand.clone()),
                    (false, true) => prop_lt(operand.clone(), endpoint),
                };
                let required = integer_affine_wrapping_evidence(&form, &relation)
                    .expect("one literal relation on the operand");
                let expected_side = (subtrahend > 0 && !lower) || (subtrahend < 0 && lower);
                assert_eq!(
                    !required.is_empty(),
                    expected_side,
                    "subtrahend={subtrahend}"
                );
                if !required.is_empty() {
                    assert_eq!(
                        map_integer_affine_bound(&form, &relation),
                        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing),
                        "subtrahend={subtrahend} bound={bound}",
                    );
                }
                let premise = if required.is_empty() {
                    relation.clone()
                } else {
                    conjunction(
                        std::iter::once(relation.clone())
                            .chain(required.iter().cloned())
                            .collect::<Vec<_>>(),
                    )
                };
                let Ok(conclusion) = map_integer_affine_bound(&form, &premise) else {
                    continue;
                };
                accepted += 1;
                for input in minimum..=maximum {
                    if !holds(&relation, &operand, input)
                        || !required.iter().all(|fact| holds(fact, &operand, input))
                    {
                        continue;
                    }
                    let difference = wrap(input - subtrahend);
                    assert!(
                        holds(&conclusion, &defined, difference),
                        "{premise:?} admits input={input}, whose difference {difference} breaks {conclusion:?}",
                    );
                }
            }
        }
        assert!(accepted > 0, "subtrahend={subtrahend} maps some bound");
    }
}

#[test]
fn unsigned_wrapping_subtraction_maps_every_accepted_bound_soundly() {
    assert_subtraction_mapping_is_sound(unsigned_type(8), &[0, 1, 5, 200, 255]);
}

#[test]
fn signed_wrapping_subtraction_maps_every_accepted_bound_soundly() {
    assert_subtraction_mapping_is_sound(signed_type(8), &[-128, -3, -1, 0, 1, 5, 127]);
}

#[test]
fn unsigned_wrapping_subtraction_demands_exactly_the_minuend_floor() {
    let integer_type = unsigned_type(8);
    let lit = |number| unsigned_lit(integer_type, number);
    let (operand, defined, form) = subtraction_row(integer_type, 1);

    let upper = prop_le(operand.clone(), lit(10));
    let floor = prop_le(lit(1), operand.clone());
    assert_eq!(
        integer_affine_wrapping_evidence(&form, &upper),
        Ok(vec![floor.clone()])
    );
    assert_eq!(
        map_integer_affine_bound(&form, &upper),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
    );
    assert_eq!(
        map_integer_affine_bound(&form, &conjunction([upper.clone(), floor.clone()])),
        Ok(prop_le(defined.clone(), lit(9)))
    );
    assert_eq!(
        map_integer_affine_bound(
            &form,
            &conjunction([prop_lt(operand.clone(), lit(10)), floor.clone()])
        ),
        Ok(prop_lt(defined.clone(), lit(9)))
    );

    for wrong in [
        prop_le(lit(2), operand.clone()),
        prop_le(lit(0), operand.clone()),
        prop_le(operand.clone(), lit(254)),
        prop_le(lit(1), defined.clone()),
    ] {
        assert_eq!(
            map_integer_affine_bound(&form, &conjunction([upper.clone(), wrong.clone()])),
            Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected),
            "{wrong:?}",
        );
    }

    let lower = prop_le(lit(3), operand.clone());
    assert_eq!(integer_affine_wrapping_evidence(&form, &lower), Ok(vec![]));
    assert_eq!(
        map_integer_affine_bound(&form, &lower),
        Ok(prop_le(lit(2), defined))
    );
    assert_eq!(
        map_integer_affine_bound(&form, &conjunction([lower, floor])),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected)
    );
    assert_eq!(
        map_integer_affine_bound(&form, &prop_le(lit(0), operand)),
        Err(IntegerAffineBoundConversionError::MappedBoundOutsideCarrier)
    );
}

#[test]
fn a_wrapping_target_spelled_in_place_is_its_own_definition() {
    let integer_type = unsigned_type(8);
    let lit = |number| unsigned_lit(integer_type, number);
    let operand = int_var(1, integer_type);
    let context = int_context(2, integer_type);

    let difference = wrapping_sub(integer_type, operand.clone(), lit(1));
    let form = check_direct_witness(&context, &operand, &difference)
        .expect("an in-place difference checks");
    let upper = prop_le(operand.clone(), lit(4));
    let floor = prop_le(lit(1), operand.clone());
    assert_eq!(
        map_integer_affine_bound(&form, &upper),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
    );
    assert_eq!(
        map_integer_affine_bound(&form, &conjunction([upper.clone(), floor])),
        Ok(prop_le(difference.clone(), lit(3)))
    );
    assert_eq!(
        map_integer_affine_bound(
            &form,
            &conjunction([upper.clone(), prop_le(lit(1), difference)])
        ),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected)
    );

    for sum in [
        wrapping_add(integer_type, operand.clone(), lit(1)),
        wrapping_add(integer_type, lit(1), operand.clone()),
    ] {
        let form = check_direct_witness(&context, &operand, &sum).expect("an in-place sum checks");
        assert_eq!(
            map_integer_affine_bound(&form, &upper),
            Ok(prop_le(sum.clone(), lit(5)))
        );
        let lower = prop_le(lit(2), operand.clone());
        assert_eq!(
            map_integer_affine_bound(&form, &lower),
            Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing)
        );
        assert_eq!(
            map_integer_affine_bound(
                &form,
                &conjunction([lower, prop_le(operand.clone(), lit(254))])
            ),
            Ok(prop_le(lit(3), sum))
        );
    }
}

#[test]
fn an_in_place_step_follows_the_chain_it_extends() {
    let integer_type = unsigned_type(8);
    let lit = |number| unsigned_lit(integer_type, number);
    let operand = int_var(1, integer_type);
    let defined = int_var(2, integer_type);
    let context = int_context(2, integer_type);
    let axioms = [prop_eq(
        defined.clone(),
        wrapping_add(integer_type, operand.clone(), lit(2)),
    )];
    let difference = wrapping_sub(integer_type, defined.clone(), lit(1));
    let form = check_integer_affine_witness(
        &context,
        &axioms,
        &affine_witness(operand.clone(), difference.clone(), vec![0], vec![None]),
    )
    .expect("an in-place step extends a cited chain");
    let upper = prop_le(operand.clone(), lit(10));
    let floor = prop_le(lit(1), defined);
    assert_eq!(
        integer_affine_wrapping_evidence(&form, &upper),
        Ok(vec![floor.clone()])
    );
    assert_eq!(
        map_integer_affine_bound(&form, &conjunction([upper.clone(), floor])),
        Ok(prop_le(difference, lit(11)))
    );
    assert_eq!(
        map_integer_affine_bound(
            &form,
            &conjunction([upper, prop_le(lit(1), operand.clone())])
        ),
        Err(IntegerAffineBoundConversionError::WrappingEvidenceUnexpected)
    );
    assert_eq!(
        check_integer_affine_witness(
            &context,
            &axioms,
            &affine_witness(
                operand.clone(),
                wrapping_sub(integer_type, operand, lit(1)),
                vec![0],
                vec![None],
            ),
        ),
        Err(IntegerAffineWitnessError::TargetMismatch)
    );
}

#[test]
fn in_place_targets_outside_one_literal_step_reject() {
    let integer_type = unsigned_type(8);
    let wide = unsigned_type(16);
    let lit = |number| unsigned_lit(integer_type, number);
    let operand = int_var(1, integer_type);
    let other = int_var(2, integer_type);
    let context = typed_context(&[
        (1, ScalarType::Integer(integer_type)),
        (2, ScalarType::Integer(integer_type)),
        (3, ScalarType::Integer(wide)),
    ]);
    for target in [
        wrapping_sub(integer_type, lit(10), operand.clone()),
        wrapping_sub(integer_type, other.clone(), lit(1)),
    ] {
        assert_eq!(
            check_direct_witness(&context, &operand, &target),
            Err(IntegerAffineWitnessError::EmptyDefinitionChain),
            "{target:?}",
        );
    }
    // Two-variable wrapping add/subtract are admitted on the direct four-corner
    // route and require both lower and upper bounds on both operands.
    for target in [
        wrapping_sub(integer_type, operand.clone(), other.clone()),
        wrapping_add(integer_type, operand.clone(), other),
        wrapping_add(integer_type, operand.clone(), operand.clone()),
    ] {
        let form =
            check_direct_witness(&context, &operand, &target).expect("two-variable wrapping form");
        assert!(
            map_integer_affine_bound(&form, &prop_le(operand.clone(), lit(10))).is_err(),
            "single-operand bound must not satisfy two-variable wrapping form {target:?}",
        );
    }
    let wide_target = wrapping_sub(wide, int_var(3, wide), unsigned_lit(wide, 1));
    assert_eq!(
        check_direct_witness(&context, &operand, &wide_target),
        Err(IntegerAffineWitnessError::TargetTypeMismatch)
    );
}
