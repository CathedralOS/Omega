// Integration tests for the remainder-within-dividend form of `IntegerAffineBound`,
// exhaustively checking 8-bit signed/unsigned pairs and divisor/dividend side conditions.

use std::sync::Arc;

use crate::common::*;
use proof_admission::{
    AcceptedProofRule, IntegerAffineWitness, PrimitiveJudgment, ProofNode, ProofRule,
    accept_proof_evidence, check_integer_affine_bound_conversion, check_integer_affine_witness,
    check_proof_evidence, decide_primitive, map_integer_affine_bound,
};
use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, PropositionContext};

const DIVIDEND: u64 = 1;
const DIVISOR: u64 = 2;
const RESULT: u64 = 3;
const OTHER: u64 = 4;

fn rem_context(integer: IntegerType) -> PropositionContext {
    int_context(&[DIVIDEND, DIVISOR, RESULT, OTHER], integer)
}

fn definition(integer: IntegerType) -> Proposition {
    prop_eq(
        int_var(RESULT, integer),
        exact_rem(
            integer,
            int_var(DIVIDEND, integer),
            int_var(DIVISOR, integer),
        ),
    )
}

fn rem_witness(integer: IntegerType) -> IntegerAffineWitness {
    affine_witness(
        int_var(DIVIDEND, integer),
        int_var(RESULT, integer),
        vec![0],
        vec![None],
    )
}

fn bounded(
    integer: IntegerType,
    conclusion: Proposition,
    dividend_bound: ProofNode,
    divisor_premise: ProofNode,
) -> ProofNode {
    affine_bound_proof(
        conclusion,
        conj_intro_proof(vec![dividend_bound, divisor_premise]),
        rem_witness(integer),
    )
}

fn divisor_premise(
    integer: IntegerType,
    facts: &[Proposition; 4],
    divisor_val: i128,
    positive: bool,
) -> ProofNode {
    let closed = |left, right| {
        closed_int_proof(prop_lt(typed_lit(integer, left), typed_lit(integer, right)))
    };
    if positive {
        proof_of(
            prop_lt(typed_lit(integer, 0), int_var(DIVISOR, integer)),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: Arc::new(closed(0, divisor_val)),
                middle_to_right: assume_arc(facts[2].clone(), 2),
            },
        )
    } else {
        proof_of(
            prop_lt(int_var(DIVISOR, integer), typed_lit(integer, -1)),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: assume_arc(facts[3].clone(), 3),
                middle_to_right: Arc::new(closed(divisor_val, -1)),
            },
        )
    }
}

fn upper(integer: IntegerType, endpoint: i128) -> Proposition {
    prop_le(int_var(RESULT, integer), typed_lit(integer, endpoint))
}

fn lower(integer: IntegerType, endpoint: i128) -> Proposition {
    prop_le(typed_lit(integer, endpoint), int_var(RESULT, integer))
}

fn small_case(integer: IntegerType) -> ([Proposition; 2], ProofNode) {
    let facts = [
        prop_le(int_var(DIVIDEND, integer), typed_lit(integer, 7)),
        prop_lt(typed_lit(integer, 0), int_var(DIVISOR, integer)),
    ];
    let proof = bounded(
        integer,
        upper(integer, 7),
        assumption_proof(facts[0].clone(), 0),
        assumption_proof(facts[1].clone(), 1),
    );
    (facts, proof)
}

#[test]
fn the_bounds_agree_with_the_computed_remainder_on_every_pair_of_small_operands() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = rem_context(integer);
        let form =
            check_integer_affine_witness(&context, &[definition(integer)], &rem_witness(integer))
                .unwrap();
        let (minimum, maximum) = byte_range(sign);
        let (dividend, divisor) = (int_var(DIVIDEND, integer), int_var(DIVISOR, integer));
        type Instance = fn(IntegerType, i128) -> Proposition;
        let mut premises: Vec<(Proposition, Instance)> = vec![(
            prop_lt(typed_lit(integer, 0), divisor.clone()),
            |integer, divisor_val| prop_lt(typed_lit(integer, 0), typed_lit(integer, divisor_val)),
        )];
        if sign == IntegerSign::Signed {
            premises.push((
                prop_lt(divisor, typed_lit(integer, -1)),
                |integer, divisor_val| {
                    prop_lt(typed_lit(integer, divisor_val), typed_lit(integer, -1))
                },
            ));
        }
        let holds = |instance: &Proposition| {
            decide_primitive(&context, instance, PrimitiveJudgment::ClosedIntegerRelation).is_ok()
        };
        let (mut proved, mut refused) = (0_u32, 0_u32);
        for dividend_val in minimum..=maximum {
            let (high, low) = (dividend_val.max(0), dividend_val.min(0));
            for (premise, _) in &premises {
                let above = conjunction([
                    prop_le(dividend.clone(), typed_lit(integer, dividend_val)),
                    premise.clone(),
                ]);
                let below = conjunction([
                    prop_le(typed_lit(integer, dividend_val), dividend.clone()),
                    premise.clone(),
                ]);
                assert_eq!(
                    map_integer_affine_bound(&form, &above),
                    Ok(upper(integer, high))
                );
                assert_eq!(
                    map_integer_affine_bound(&form, &below),
                    Ok(lower(integer, low))
                );
                if high > minimum {
                    assert!(
                        check_integer_affine_bound_conversion(
                            &form,
                            &above,
                            &upper(integer, high - 1)
                        )
                        .is_err()
                    );
                }
                if low < maximum {
                    assert!(
                        check_integer_affine_bound_conversion(
                            &form,
                            &below,
                            &lower(integer, low + 1)
                        )
                        .is_err()
                    );
                }
            }
            for divisor_val in minimum..=maximum {
                let mut admitted = false;
                for (index, (_, instance)) in premises.iter().enumerate() {
                    let allowed = if index == 0 {
                        divisor_val > 0
                    } else {
                        divisor_val < -1
                    };
                    assert_eq!(
                        holds(&instance(integer, divisor_val)),
                        allowed,
                        "{sign:?} {divisor_val}"
                    );
                    admitted |= allowed;
                }
                if !admitted {
                    assert!(
                        divisor_val == 0 || divisor_val == -1,
                        "{sign:?} {dividend_val} % {divisor_val}"
                    );
                    refused += 1;
                    continue;
                }
                let remainder = dividend_val % divisor_val;
                assert!(
                    low <= remainder && remainder <= high,
                    "{sign:?} {dividend_val} % {divisor_val}"
                );
                proved += 1;
            }
        }
        let excluded = if sign == IntegerSign::Signed { 2 } else { 1 };
        assert_eq!((refused, proved + refused), (256 * excluded, 256 * 256));
    }
}

#[test]
fn whole_proof_evidence_are_accepted_exactly_where_the_divisor_premise_is_provable() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = rem_context(integer);
        let axioms = [definition(integer)];
        let (minimum, maximum) = byte_range(sign);
        let edges: Vec<i128> = [minimum, minimum + 1, -2, -1, 0, 1, 2, maximum - 1, maximum]
            .into_iter()
            .filter(|edge| (minimum..=maximum).contains(edge))
            .collect();
        for &dividend_val in &edges {
            for &divisor_val in &edges {
                let facts = pin_pair(integer, DIVIDEND, DIVISOR, dividend_val, divisor_val);
                let accepts = |proof: &ProofNode| {
                    check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, proof)
                        .is_ok()
                };
                for positive in [true, false] {
                    if !positive && sign == IntegerSign::Unsigned {
                        continue;
                    }
                    let premise = || divisor_premise(integer, &facts, divisor_val, positive);
                    let above = bounded(
                        integer,
                        upper(integer, dividend_val.max(0)),
                        assumption_proof(facts[1].clone(), 1),
                        premise(),
                    );
                    let below = bounded(
                        integer,
                        lower(integer, dividend_val.min(0)),
                        assumption_proof(facts[0].clone(), 0),
                        premise(),
                    );
                    let allowed = if positive {
                        divisor_val > 0
                    } else {
                        divisor_val < -1
                    };
                    assert_eq!(
                        accepts(&above),
                        allowed,
                        "{sign:?} {dividend_val} % {divisor_val}"
                    );
                    assert_eq!(
                        accepts(&below),
                        allowed,
                        "{sign:?} {dividend_val} % {divisor_val}"
                    );
                }
            }
        }
    }
}

#[test]
fn an_acceptance_records_the_checked_row_and_its_definition() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let (facts, proof) = small_case(integer);
        let accepted = accept_proof_evidence(
            &rem_context(integer),
            &proof.conclusion,
            &facts,
            &[definition(integer)],
            &proof,
        )
        .unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerRemainderWithinDividend)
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
fn a_missing_weaker_or_misdirected_divisor_premise_is_refused() {
    let integer = signed_type(8);
    let context = rem_context(integer);
    let axioms = [definition(integer)];
    let dividend_bound = prop_le(int_var(DIVIDEND, integer), typed_lit(integer, 7));
    let divisor = int_var(DIVISOR, integer);
    for premise in [
        prop_le(typed_lit(integer, 0), divisor.clone()),
        prop_lt(divisor.clone(), typed_lit(integer, 0)),
        prop_le(divisor, typed_lit(integer, -1)),
        prop_lt(typed_lit(integer, 0), int_var(OTHER, integer)),
        prop_lt(typed_lit(integer, 0), int_var(DIVIDEND, integer)),
        Proposition::Truth,
    ] {
        let facts = [dividend_bound.clone(), premise.clone()];
        let proof = bounded(
            integer,
            upper(integer, 7),
            assumption_proof(facts[0].clone(), 0),
            assumption_proof(facts[1].clone(), 1),
        );
        assert!(
            check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).is_err(),
            "{premise:?}"
        );
    }
    let facts = [dividend_bound.clone()];
    for root_bound in [assumption_proof(dividend_bound, 0), truth_proof()] {
        let proof = affine_bound_proof(upper(integer, 7), root_bound, rem_witness(integer));
        assert!(
            check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).is_err()
        );
    }
}

#[test]
fn a_changed_dividend_bound_definition_or_conclusion_is_refused() {
    let integer = signed_type(8);
    let context = rem_context(integer);
    let (facts, proof) = small_case(integer);
    let axioms = [definition(integer)];
    check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).unwrap();

    let refused = |facts: &[Proposition], axioms: &[Proposition], proof: &ProofNode| {
        check_proof_evidence(&context, &proof.conclusion, facts, axioms, proof).is_err()
    };
    let proof_from = |facts: &[Proposition; 2], conclusion: Proposition| {
        bounded(
            integer,
            conclusion,
            assumption_proof(facts[0].clone(), 0),
            assumption_proof(facts[1].clone(), 1),
        )
    };
    let strict = [
        prop_lt(int_var(DIVIDEND, integer), typed_lit(integer, 7)),
        facts[1].clone(),
    ];
    assert!(refused(
        &strict,
        &axioms,
        &proof_from(&strict, upper(integer, 7))
    ));
    let other = [
        prop_le(int_var(OTHER, integer), typed_lit(integer, 7)),
        facts[1].clone(),
    ];
    assert!(refused(
        &other,
        &axioms,
        &proof_from(&other, upper(integer, 7))
    ));
    assert!(refused(
        &facts,
        &axioms,
        &proof_from(&facts, lower(integer, 0))
    ));
    let negative = [
        prop_le(int_var(DIVIDEND, integer), typed_lit(integer, -3)),
        facts[1].clone(),
    ];
    assert!(refused(
        &negative,
        &axioms,
        &proof_from(&negative, upper(integer, -3))
    ));
    assert!(!refused(
        &negative,
        &axioms,
        &proof_from(&negative, upper(integer, 0))
    ));

    assert!(refused(&facts, &[], &proof));
    let (dividend, divisor, result) = (
        int_var(DIVIDEND, integer),
        int_var(DIVISOR, integer),
        int_var(RESULT, integer),
    );
    for bad_rhs in [
        exact_rem(integer, divisor.clone(), dividend.clone()),
        exact_div(integer, dividend.clone(), divisor.clone()),
        wrapping_rem(integer, dividend, divisor),
    ] {
        assert!(refused(&facts, &[prop_eq(result.clone(), bad_rhs)], &proof));
    }
}
