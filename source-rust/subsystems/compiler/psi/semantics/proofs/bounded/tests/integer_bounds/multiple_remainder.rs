// Integration tests for the integer-multiple remainder form of `IntegerAffineBound`,
// exhaustively validating 8-bit arithmetic plus cast chains, aligned sums, and refusals.

use std::slice::from_ref;

use crate::common::*;
use proof_admission::{
    AcceptedProofRule, PrimitiveJudgment, ProofNode, accept_proof_evidence,
    check_integer_affine_bound_conversion, check_integer_affine_witness, check_proof_evidence,
    decide_primitive,
};
use semantic_vocabulary::{IntegerSign, IntegerValue, Proposition, ScalarType};

const COUNT: u64 = 1;
const PRODUCT: u64 = 2;
const SUM: u64 = 3;
const NARROWED: u64 = 4;
const REMAINDER: u64 = 5;

fn computed_remainder_8bit(sign: IntegerSign, dividend: i128, divisor: i128) -> Option<i128> {
    match sign {
        IntegerSign::Signed => i8::try_from(dividend)
            .ok()?
            .checked_rem(i8::try_from(divisor).ok()?)
            .map(i128::from),
        IntegerSign::Unsigned => u8::try_from(dividend)
            .ok()?
            .checked_rem(u8::try_from(divisor).ok()?)
            .map(i128::from),
    }
}

fn assume_conj_proof(parts: &[Proposition]) -> ProofNode {
    conj_intro_proof(
        parts
            .iter()
            .enumerate()
            .map(|(index, proposition)| assumption_proof(proposition.clone(), index))
            .collect(),
    )
}

#[test]
fn zero_remainder_agrees_with_computed_arithmetic_across_every_small_width_value() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = int_context(&[COUNT, PRODUCT, REMAINDER], integer);
        let (minimum, maximum) = byte_range(sign);
        let zero = typed_lit(integer, 0);
        let count_var = int_var(COUNT, integer);
        let product_var = int_var(PRODUCT, integer);
        let rem_var = int_var(REMAINDER, integer);
        let (mut accepted_pairs, mut refused_pairs) = (0_u32, 0_u32);

        // Exhaust all 65,536 `(operand, divisor_number)` pairs of the 8-bit carrier for `operand * d % d`.
        for divisor_number in minimum..=maximum {
            let divisor = typed_lit(integer, divisor_number);
            let scaled = exact_mul(integer, count_var.clone(), divisor.clone());
            let axioms = [
                prop_eq(product_var.clone(), scaled.clone()),
                prop_eq(
                    rem_var.clone(),
                    exact_rem(integer, product_var.clone(), divisor.clone()),
                ),
            ];
            let witness = affine_witness(
                rem_var.clone(),
                rem_var.clone(),
                vec![0, 1],
                vec![None, None],
            );
            let checked = check_integer_affine_witness(&context, &axioms, &witness);
            let expected_admitted =
                divisor_number != 0 && !(sign == IntegerSign::Signed && divisor_number == -1);
            assert_eq!(
                checked.is_ok(),
                expected_admitted,
                "{sign:?} divisor {divisor_number}"
            );

            for operand in minimum..=maximum {
                let product = operand * divisor_number;
                let in_carrier = (minimum..=maximum).contains(&product);
                if let Ok(form) = &checked {
                    assert!(
                        check_integer_affine_bound_conversion(
                            form,
                            &Proposition::Truth,
                            &prop_le(rem_var.clone(), zero.clone())
                        )
                        .is_ok()
                    );
                    assert!(
                        check_integer_affine_bound_conversion(
                            form,
                            &Proposition::Truth,
                            &prop_le(zero.clone(), rem_var.clone())
                        )
                        .is_ok()
                    );
                    if in_carrier {
                        assert_eq!(
                            computed_remainder_8bit(sign, product, divisor_number),
                            Some(0),
                            "{sign:?} operand {operand} divisor {divisor_number}"
                        );
                        accepted_pairs += 1;
                    }
                } else {
                    refused_pairs += 1;
                }

                // Inline expression without an operation axiom requires the
                // product to fit the 8-bit carrier, refusing every overflow.
                if expected_admitted {
                    let inline_target = exact_rem(integer, scaled.clone(), divisor.clone());
                    let inline_witness =
                        direct_affine_witness(inline_target.clone(), inline_target);
                    let inline_form =
                        check_integer_affine_witness(&context, &[], &inline_witness).unwrap();
                    assert_eq!(inline_form.multiple_remainder_bounds().unwrap().len(), 2);
                    let closed_math = math_mul(
                        math_lit(IntegerValue::for_sign(sign, operand).unwrap()),
                        math_lit(IntegerValue::for_sign(sign, divisor_number).unwrap()),
                    );
                    let lower_holds = decide_primitive(
                        &context,
                        &math_le(
                            math_lit(integer.minimum_value().unwrap()),
                            closed_math.clone(),
                        ),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    )
                    .is_ok();
                    let upper_holds = decide_primitive(
                        &context,
                        &math_le(closed_math, math_lit(integer.maximum_value().unwrap())),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    )
                    .is_ok();
                    assert_eq!(lower_holds && upper_holds, in_carrier);
                }
            }
        }
        assert!(accepted_pairs > 0 && refused_pairs >= 256);
    }
}

#[test]
fn cast_and_axiom_chains_certify_zero_remainder_and_record_provisional_rule() {
    let u64_ty = unsigned_type(64);
    let u16_ty = unsigned_type(16);
    let context = typed_context(&[
        (COUNT, ScalarType::Integer(u64_ty)),
        (PRODUCT, ScalarType::Integer(u64_ty)),
        (SUM, ScalarType::Integer(u64_ty)),
        (NARROWED, ScalarType::Integer(u16_ty)),
    ]);
    let axioms = [
        prop_eq(
            int_var(PRODUCT, u64_ty),
            exact_mul(u64_ty, int_var(COUNT, u64_ty), typed_lit(u64_ty, 2)),
        ),
        prop_eq(
            int_var(SUM, u64_ty),
            exact_add(u64_ty, int_var(PRODUCT, u64_ty), typed_lit(u64_ty, 0)),
        ),
        prop_eq(
            int_var(NARROWED, u16_ty),
            exact_cast(u64_ty, u16_ty, int_var(SUM, u64_ty)),
        ),
    ];
    let remainder = exact_rem(u16_ty, int_var(NARROWED, u16_ty), typed_lit(u16_ty, 2));
    let zero = typed_lit(u16_ty, 0);
    let witness = affine_witness(
        remainder.clone(),
        remainder.clone(),
        vec![0, 1, 2],
        vec![None, None, None],
    );
    for goal in [
        prop_le(remainder.clone(), zero.clone()),
        prop_le(zero.clone(), remainder),
    ] {
        let proof = affine_bound_proof(goal.clone(), truth_proof(), witness.clone());
        let accepted = accept_proof_evidence(&context, &goal, &[], &axioms, &proof).unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerMultipleRemainder)
        );
        assert!(
            !accepted
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound)
        );
        assert_eq!(accepted.semantic_axioms.len(), 3);
    }

    // Inline unfolded cast expression requires all exact representability bounds.
    let unfolded_dividend = exact_cast(
        u64_ty,
        u16_ty,
        exact_add(
            u64_ty,
            exact_mul(u64_ty, int_var(COUNT, u64_ty), typed_lit(u64_ty, 2)),
            typed_lit(u64_ty, 0),
        ),
    );
    let unfolded_remainder = exact_rem(u16_ty, unfolded_dividend, typed_lit(u16_ty, 2));
    let inline_witness =
        direct_affine_witness(unfolded_remainder.clone(), unfolded_remainder.clone());
    let form = check_integer_affine_witness(&context, &[], &inline_witness).unwrap();
    let required = form.multiple_remainder_bounds().unwrap().to_vec();
    assert_eq!(required.len(), 5);
    let goal = prop_le(unfolded_remainder, zero);
    let proof = affine_bound_proof(
        goal.clone(),
        assume_conj_proof(&required),
        inline_witness.clone(),
    );
    let accepted = accept_proof_evidence(&context, &goal, &required, &[], &proof).unwrap();
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::IntegerMultipleRemainder)
    );
    assert_eq!(accepted.assumptions.len(), 5);

    // Forged `Truth` child without the required carrier bounds must reject.
    let forged = affine_bound_proof(goal.clone(), truth_proof(), inline_witness);
    assert!(check_proof_evidence(&context, &goal, &required, &[], &forged).is_err());
}

#[test]
fn near_misses_wrapping_saturating_and_unused_axioms_are_refused() {
    let u64_ty = unsigned_type(64);
    let i16_ty = signed_type(16);
    let context = typed_context(&[
        (COUNT, ScalarType::Integer(u64_ty)),
        (PRODUCT, ScalarType::Integer(u64_ty)),
        (NARROWED, ScalarType::Integer(i16_ty)),
    ]);
    let count = int_var(COUNT, u64_ty);
    let two = typed_lit(u64_ty, 2);

    // Odd offset `count * 2 + 1` modulo 2, wrapping/saturating multiples, and signed divisors 0/-1 must reject.
    for bad_target in [
        exact_rem(
            u64_ty,
            exact_add(
                u64_ty,
                exact_mul(u64_ty, count.clone(), two.clone()),
                typed_lit(u64_ty, 1),
            ),
            two.clone(),
        ),
        exact_rem(
            u64_ty,
            wrapping_mul(u64_ty, count.clone(), two.clone()),
            two.clone(),
        ),
        exact_rem(
            u64_ty,
            saturating_mul(u64_ty, count.clone(), two.clone()),
            two.clone(),
        ),
        exact_rem(
            i16_ty,
            exact_mul(i16_ty, int_var(NARROWED, i16_ty), typed_lit(i16_ty, 2)),
            typed_lit(i16_ty, 0),
        ),
        exact_rem(
            i16_ty,
            exact_mul(i16_ty, int_var(NARROWED, i16_ty), typed_lit(i16_ty, 2)),
            typed_lit(i16_ty, -1),
        ),
    ] {
        assert!(
            check_integer_affine_witness(
                &context,
                &[],
                &direct_affine_witness(bad_target.clone(), bad_target)
            )
            .is_err()
        );
    }

    // Unused extra axiom in `definition_axioms` must reject.
    let axioms = [
        prop_eq(
            int_var(PRODUCT, u64_ty),
            exact_mul(u64_ty, count, two.clone()),
        ),
        prop_eq(int_var(NARROWED, i16_ty), typed_lit(i16_ty, 4)),
    ];
    let remainder = exact_rem(u64_ty, int_var(PRODUCT, u64_ty), two);
    assert!(
        check_integer_affine_witness(
            &context,
            &axioms,
            &affine_witness(remainder.clone(), remainder, vec![0, 1], vec![None, None]),
        )
        .is_err()
    );
}

#[test]
fn aligned_sum_uses_both_addends_and_the_completed_exact_addition() {
    let ty = unsigned_type(32);
    let context = int_context(&[COUNT, PRODUCT, SUM], ty);
    let left = int_var(COUNT, ty);
    let right = int_var(PRODUCT, ty);
    let sum = int_var(SUM, ty);
    let remainder = |term, divisor| exact_rem(ty, term, typed_lit(ty, divisor));
    let aligned = |term, divisor| prop_eq(remainder(term, divisor), typed_lit(ty, 0));
    let exact = prop_eq(sum.clone(), exact_add(ty, left.clone(), right.clone()));
    let target = remainder(sum.clone(), 8);
    let goal = prop_le(target.clone(), typed_lit(ty, 0));
    let premises = [aligned(left.clone(), 8), aligned(right.clone(), 8)];
    let make_proof = |parts: &[Proposition]| {
        affine_bound_proof(
            goal.clone(),
            assume_conj_proof(parts),
            affine_witness(target.clone(), target.clone(), vec![0], vec![None]),
        )
    };
    let accepted = accept_proof_evidence(
        &context,
        &goal,
        &premises,
        from_ref(&exact),
        &make_proof(&premises),
    )
    .unwrap();
    assert_eq!(
        (accepted.assumptions.len(), accepted.semantic_axioms.len()),
        (2, 1)
    );
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::IntegerMultipleRemainder)
    );
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &premises[..1],
            from_ref(&exact),
            &make_proof(&premises)
        )
        .is_err()
    );
    let wrong = [premises[0].clone(), aligned(right.clone(), 4)];
    assert!(accept_proof_evidence(&context, &goal, &wrong, &[exact], &make_proof(&wrong)).is_err());
    let wrapping = prop_eq(sum, wrapping_add(ty, left, right));
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &premises,
            &[wrapping],
            &make_proof(&premises)
        )
        .is_err()
    );
}

#[test]
fn a_product_can_use_either_divisible_factor() {
    let ty = unsigned_type(16);
    let context = int_context(&[COUNT, SUM, PRODUCT], ty);
    let left = int_var(COUNT, ty);
    let right = int_var(SUM, ty);
    let product = int_var(PRODUCT, ty);
    let definitions = [prop_eq(
        product.clone(),
        exact_mul(ty, left.clone(), right.clone()),
    )];
    let remainder = |term| exact_rem(ty, term, typed_lit(ty, 8));
    let factors = [left, right].map(|term| prop_eq(remainder(term), typed_lit(ty, 0)));
    let target = remainder(product);
    let goal = prop_le(target.clone(), typed_lit(ty, 0));
    let witness = affine_witness(target.clone(), target, vec![0], vec![None]);
    for (index, factor) in factors.iter().enumerate() {
        let disj_proof = disj_intro_proof(
            disjunction(factors.to_vec()),
            assumption_proof(factor.clone(), 0),
            index,
        );
        let proof = affine_bound_proof(goal.clone(), disj_proof, witness.clone());
        assert!(
            accept_proof_evidence(&context, &goal, from_ref(factor), &definitions, &proof).is_ok()
        );
        assert!(accept_proof_evidence(&context, &goal, &[], &definitions, &proof).is_err());
    }
}

#[test]
fn mathematical_equality_premises_certify_zero_remainder_and_refuse_odd_and_unused_twins() {
    let u64_ty = unsigned_type(64);
    let u16_ty = unsigned_type(16);
    let context = typed_context(&[
        (COUNT, ScalarType::Integer(u64_ty)),
        (PRODUCT, ScalarType::Integer(u16_ty)),
        (SUM, ScalarType::Integer(u16_ty)),
    ]);
    let count_math = math_var(COUNT, u64_ty);
    let length_math = math_var(PRODUCT, u16_ty);
    let unused_math = math_var(SUM, u16_ty);
    let even_rhs = math_add(
        math_mul(count_math.clone(), math_lit(IntegerValue::Unsigned(2))),
        math_lit(IntegerValue::Unsigned(0)),
    );
    let odd_rhs = math_add(
        math_mul(count_math, math_lit(IntegerValue::Unsigned(2))),
        math_lit(IntegerValue::Unsigned(1)),
    );
    let target = exact_rem(u16_ty, int_var(PRODUCT, u16_ty), typed_lit(u16_ty, 2));
    let witness = direct_affine_witness(target.clone(), target.clone());

    // Direct cross-width mathematical equality (`u16 == u64 * 2 + 0`) certifies both
    // `length % 2 <= 0` and `0 <= length % 2` in the mathematical kernel.
    let direct_premise = canonical_math_eq(length_math.clone(), even_rhs.clone());
    for goal in [
        prop_le(target.clone(), typed_lit(u16_ty, 0)),
        prop_le(typed_lit(u16_ty, 0), target.clone()),
    ] {
        let proof = affine_bound_proof(
            goal.clone(),
            assumption_proof(direct_premise.clone(), 0),
            witness.clone(),
        );
        let accepted =
            accept_proof_evidence(&context, &goal, from_ref(&direct_premise), &[], &proof).unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerMultipleRemainder)
        );
    }

    // Chained mathematical equalities also certify zero remainder.
    let chain = [
        canonical_math_eq(unused_math.clone(), length_math.clone()),
        canonical_math_eq(unused_math.clone(), even_rhs.clone()),
    ];
    let chain_goal = prop_le(target, typed_lit(u16_ty, 0));
    let chain_proof = affine_bound_proof(
        chain_goal.clone(),
        assume_conj_proof(&chain),
        witness.clone(),
    );
    let accepted_chain =
        accept_proof_evidence(&context, &chain_goal, &chain, &[], &chain_proof).unwrap();
    assert!(
        accepted_chain
            .rules
            .contains(&AcceptedProofRule::IntegerMultipleRemainder)
    );

    // Odd twin (`length == count * 2 + 1`) is refused.
    let odd_premise = canonical_math_eq(length_math.clone(), odd_rhs);
    let odd_proof = affine_bound_proof(
        chain_goal.clone(),
        assumption_proof(odd_premise.clone(), 0),
        witness.clone(),
    );
    assert!(
        accept_proof_evidence(
            &context,
            &chain_goal,
            from_ref(&odd_premise),
            &[],
            &odd_proof
        )
        .is_err()
    );

    // Extra unused mathematical equality premise is refused.
    let both = [
        canonical_math_eq(length_math, even_rhs),
        canonical_math_eq(unused_math, math_lit(IntegerValue::Unsigned(4))),
    ];
    let unused_proof = affine_bound_proof(chain_goal.clone(), assume_conj_proof(&both), witness);
    assert!(accept_proof_evidence(&context, &chain_goal, &both, &[], &unused_proof).is_err());
}
