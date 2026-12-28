// Integration tests for the bitwise-within-prefix form of `IntegerAffineBound`,
// exhaustively validating `i8`/`u8` ranges and literals plus side-condition refusals.

use crate::common::*;
use proof_admission::{
    AcceptedProofRule, IntegerAffineWitness, ProofNode, accept_proof_evidence,
    check_integer_affine_bound_conversion, check_integer_affine_witness, check_proof_evidence,
    map_integer_affine_bound,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext,
};

const OPERAND: u64 = 1;
const RESULT: u64 = 2;
const OTHER: u64 = 3;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Operation {
    And,
    Or,
}

fn bit_context(integer: IntegerType) -> PropositionContext {
    int_context(&[OPERAND, RESULT, OTHER], integer)
}

fn definition(integer: IntegerType, operation: Operation, number: i128) -> Proposition {
    let (operand, mask) = (int_var(OPERAND, integer), typed_lit(integer, number));
    let expression = match operation {
        Operation::And => bit_and(integer, operand, mask),
        Operation::Or => bit_or(integer, operand, mask),
    };
    prop_eq(int_var(RESULT, integer), expression)
}

fn bit_witness(integer: IntegerType) -> IntegerAffineWitness {
    affine_witness(
        int_var(OPERAND, integer),
        int_var(RESULT, integer),
        vec![0],
        vec![None],
    )
}

fn at_least(integer: IntegerType, identity: u64, lower: i128) -> Proposition {
    prop_le(typed_lit(integer, lower), int_var(identity, integer))
}

fn at_most(integer: IntegerType, identity: u64, upper: i128) -> Proposition {
    prop_le(int_var(identity, integer), typed_lit(integer, upper))
}

fn bounded(
    integer: IntegerType,
    conclusion: Proposition,
    mapped: ProofNode,
    other: ProofNode,
) -> ProofNode {
    affine_bound_proof(
        conclusion,
        conj_intro_proof(vec![mapped, other]),
        bit_witness(integer),
    )
}

fn compute(operation: Operation, operand: i128, number: i128) -> i128 {
    match operation {
        Operation::And => operand & number,
        Operation::Or => operand | number,
    }
}

fn endpoint(integer: IntegerType, conclusion: &Proposition, lower: bool) -> i128 {
    let Proposition::LessOrEqual(left, right) = conclusion else {
        panic!("not a nonstrict bound: {conclusion:?}");
    };
    let (bound, target) = if lower { (left, right) } else { (right, left) };
    assert_eq!(target, &int_var(RESULT, integer));
    match bound.integer_value().unwrap().1 {
        IntegerValue::Signed(number) => number,
        IntegerValue::Unsigned(number) => i128::try_from(number).unwrap(),
    }
}

fn mask_case(integer: IntegerType) -> ([Proposition; 2], [Proposition; 1], ProofNode) {
    let facts = [
        at_least(integer, OPERAND, 112),
        at_most(integer, OPERAND, 127),
    ];
    let proof = bounded(
        integer,
        at_least(integer, RESULT, 48),
        assumption_proof(facts[0].clone(), 0),
        assumption_proof(facts[1].clone(), 1),
    );
    (facts, [definition(integer, Operation::And, 63)], proof)
}

#[test]
fn both_images_agree_with_computed_arithmetic_on_every_small_range_and_literal() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = bit_context(integer);
        let (minimum, maximum) = byte_range(sign);
        for operation in [Operation::And, Operation::Or] {
            let (mut proved, mut refused) = (0_u32, 0_u32);
            for number in 0..=maximum {
                let form = check_integer_affine_witness(
                    &context,
                    &[definition(integer, operation, number)],
                    &bit_witness(integer),
                )
                .unwrap();
                for low in minimum..=maximum {
                    let (mut least, mut greatest) = (i128::MAX, i128::MIN);
                    for high in low..=maximum {
                        let result = compute(operation, high, number);
                        least = least.min(result);
                        greatest = greatest.max(result);
                        let (lower, upper) = (
                            at_least(integer, OPERAND, low),
                            at_most(integer, OPERAND, high),
                        );
                        let lower_image = map_integer_affine_bound(
                            &form,
                            &conjunction([lower.clone(), upper.clone()]),
                        );
                        let upper_image =
                            map_integer_affine_bound(&form, &conjunction([upper, lower]));
                        assert_eq!(lower_image.is_ok(), low >= 0, "{sign:?} {low}..={high}");
                        assert_eq!(upper_image.is_ok(), low >= 0, "{sign:?} {low}..={high}");
                        if low < 0 {
                            refused += 1;
                            continue;
                        }
                        proved += 1;
                        let image_low = endpoint(integer, &lower_image.unwrap(), true);
                        let image_high = endpoint(integer, &upper_image.unwrap(), false);
                        assert!(
                            image_low <= least && greatest <= image_high,
                            "{sign:?} {operation:?} {number} over {low}..={high}: results {least}..={greatest}, image {image_low}..={image_high}"
                        );
                    }
                }
            }
            match sign {
                IntegerSign::Signed => {
                    assert_eq!(proved, 128 * (128 * 129 / 2));
                    assert!(refused > 0);
                }
                IntegerSign::Unsigned => assert_eq!((proved, refused), (256 * (256 * 257 / 2), 0)),
            }
        }
    }
}

#[test]
fn a_negative_lower_bound_is_refused() {
    let integer = signed_type(8);
    let form = check_integer_affine_witness(
        &bit_context(integer),
        &[definition(integer, Operation::Or, 0)],
        &bit_witness(integer),
    )
    .unwrap();
    for (mapped, other) in [
        (at_least(integer, OPERAND, -1), at_most(integer, OPERAND, 0)),
        (at_most(integer, OPERAND, 0), at_least(integer, OPERAND, -1)),
        (
            at_most(integer, OPERAND, -1),
            at_least(integer, OPERAND, -2),
        ),
    ] {
        assert!(map_integer_affine_bound(&form, &conjunction([mapped, other])).is_err());
    }
}

#[test]
fn whole_proof_evidence_prove_the_sample_bounds_and_refuse_their_near_misses() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = bit_context(integer);
        let (facts, axioms, proof) = mask_case(integer);
        check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).unwrap();
        let mut near = proof;
        near.conclusion = at_least(integer, RESULT, 49);
        assert!(check_proof_evidence(&context, &near.conclusion, &facts, &axioms, &near).is_err());

        // `16 <= operand <= 31` gives `48 <= operand | 32 <= 63`.
        let facts = [
            at_least(integer, OPERAND, 16),
            at_most(integer, OPERAND, 31),
        ];
        let axioms = [definition(integer, Operation::Or, 32)];
        let make = |goal, mapped: usize, other: usize| {
            bounded(
                integer,
                goal,
                assumption_proof(facts[mapped].clone(), mapped),
                assumption_proof(facts[other].clone(), other),
            )
        };
        let upper = make(at_most(integer, RESULT, 63), 1, 0);
        let lower = make(at_least(integer, RESULT, 48), 0, 1);
        check_proof_evidence(&context, &upper.conclusion, &facts, &axioms, &upper).unwrap();
        check_proof_evidence(&context, &lower.conclusion, &facts, &axioms, &lower).unwrap();
        for (goal, mapped, other) in [
            (at_most(integer, RESULT, 62), 1, 0),
            (at_least(integer, RESULT, 49), 0, 1),
            (at_least(integer, RESULT, 48), 1, 0),
        ] {
            let forged = make(goal, mapped, other);
            assert!(
                check_proof_evidence(&context, &forged.conclusion, &facts, &axioms, &forged)
                    .is_err()
            );
        }
    }
}

#[test]
fn each_side_condition_is_needed() {
    let integer = unsigned_type(8);
    let form = check_integer_affine_witness(
        &bit_context(integer),
        &[definition(integer, Operation::And, 63)],
        &bit_witness(integer),
    )
    .unwrap();
    let lower = at_least(integer, OPERAND, 112);
    let upper = at_most(integer, OPERAND, 127);
    let refused = |mapped: Proposition, other: Proposition| {
        map_integer_affine_bound(&form, &conjunction([mapped, other])).is_err()
    };
    assert!(!refused(lower.clone(), upper.clone()));
    for (mapped, other) in [
        (
            prop_lt(typed_lit(integer, 111), int_var(OPERAND, integer)),
            upper.clone(),
        ),
        (
            lower.clone(),
            prop_lt(int_var(OPERAND, integer), typed_lit(integer, 128)),
        ),
        (lower.clone(), at_most(integer, OTHER, 127)),
        (lower.clone(), at_least(integer, OPERAND, 113)),
        (upper.clone(), at_most(integer, OPERAND, 120)),
        (lower.clone(), at_most(integer, OPERAND, 111)),
        (
            lower.clone(),
            prop_le(int_var(OPERAND, integer), int_var(OTHER, integer)),
        ),
    ] {
        assert!(refused(mapped, other));
    }
    assert!(
        map_integer_affine_bound(
            &form,
            &conjunction([lower.clone(), upper.clone(), upper.clone()])
        )
        .is_err()
    );
    let child = conjunction([lower, upper]);
    for stronger in [
        at_least(integer, RESULT, 49),
        at_most(integer, RESULT, 63),
        prop_lt(typed_lit(integer, 47), int_var(RESULT, integer)),
    ] {
        assert!(check_integer_affine_bound_conversion(&form, &child, &stronger).is_err());
    }
}

#[test]
fn one_bound_alone_still_takes_the_one_endpoint_step() {
    let integer = unsigned_type(8);
    let axioms = [definition(integer, Operation::And, 63)];
    let facts = [at_most(integer, OPERAND, 127)];
    let proof = affine_bound_proof(
        at_most(integer, RESULT, 63),
        assumption_proof(facts[0].clone(), 0),
        bit_witness(integer),
    );
    let accepted = accept_proof_evidence(
        &bit_context(integer),
        &proof.conclusion,
        &facts,
        &axioms,
        &proof,
    )
    .unwrap();
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::IntegerAffineBound)
    );
    assert!(
        !accepted
            .rules
            .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
    );
}

#[test]
fn an_acceptance_records_the_checked_row_and_its_definition() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let (facts, axioms, proof) = mask_case(integer);
        let accepted = accept_proof_evidence(
            &bit_context(integer),
            &proof.conclusion,
            &facts,
            &axioms,
            &proof,
        )
        .unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
        );
        assert!(
            !accepted
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound)
        );
        let cited: Vec<usize> = accepted
            .semantic_axioms
            .iter()
            .map(|axiom| axiom.index)
            .collect();
        assert_eq!(cited, [0], "the result equation stays a dependency");
    }
}

#[test]
fn the_operation_itself_can_be_the_target_with_no_definition() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = bit_context(integer);
        let operand = int_var(OPERAND, integer);
        let facts = [
            at_least(integer, OPERAND, 16),
            at_most(integer, OPERAND, 31),
        ];
        let direct = |target| direct_affine_witness(operand.clone(), target);
        for target in [
            bit_or(integer, operand.clone(), typed_lit(integer, 32)),
            bit_or(integer, typed_lit(integer, 32), operand.clone()),
        ] {
            for (conclusion, mapped, other) in [
                (prop_le(typed_lit(integer, 48), target.clone()), 0, 1),
                (prop_le(target.clone(), typed_lit(integer, 63)), 1, 0),
            ] {
                let root_bound = conj_intro_proof(vec![
                    assumption_proof(facts[mapped].clone(), mapped),
                    assumption_proof(facts[other].clone(), other),
                ]);
                let proof = affine_bound_proof(conclusion, root_bound, direct(target.clone()));
                let accepted =
                    accept_proof_evidence(&context, &proof.conclusion, &facts, &[], &proof)
                        .unwrap();
                assert!(
                    accepted
                        .rules
                        .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
                );
                assert!(accepted.semantic_axioms.is_empty());
            }
        }
        assert!(
            check_integer_affine_witness(
                &context,
                &[],
                &direct(bit_or(integer, operand.clone(), int_var(OTHER, integer)))
            )
            .is_err()
        );
        if sign == IntegerSign::Signed {
            assert!(
                check_integer_affine_witness(
                    &context,
                    &[],
                    &direct(bit_and(integer, operand.clone(), typed_lit(integer, -1)))
                )
                .is_err()
            );
        }
        let elsewhere = direct_affine_witness(
            int_var(OTHER, integer),
            bit_and(integer, operand, typed_lit(integer, 63)),
        );
        assert!(check_integer_affine_witness(&context, &[], &elsewhere).is_err());
    }
}
