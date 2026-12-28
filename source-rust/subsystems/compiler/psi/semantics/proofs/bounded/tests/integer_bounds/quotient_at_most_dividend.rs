// Integration tests for the quotient-at-most-dividend form of `IntegerAffineBound`,
// exhaustively validating 8-bit signed/unsigned pairs and premise/definition refusals.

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

fn quot_context(integer: IntegerType) -> PropositionContext {
    int_context(&[DIVIDEND, DIVISOR, RESULT, OTHER], integer)
}

fn definition(integer: IntegerType) -> Proposition {
    prop_eq(
        int_var(RESULT, integer),
        exact_div(
            integer,
            int_var(DIVIDEND, integer),
            int_var(DIVISOR, integer),
        ),
    )
}

fn quot_witness(integer: IntegerType) -> IntegerAffineWitness {
    affine_witness(
        int_var(DIVIDEND, integer),
        int_var(RESULT, integer),
        vec![0],
        vec![None],
    )
}

fn conclusion(integer: IntegerType) -> Proposition {
    prop_le(int_var(RESULT, integer), int_var(DIVIDEND, integer))
}

fn at_least(integer: IntegerType, lower: i128) -> Proposition {
    prop_le(typed_lit(integer, lower), int_var(DIVIDEND, integer))
}

fn positive(integer: IntegerType, identity: u64) -> Proposition {
    prop_lt(typed_lit(integer, 0), int_var(identity, integer))
}

fn related(integer: IntegerType, nonnegative: ProofNode, positive: ProofNode) -> ProofNode {
    affine_bound_proof(
        conclusion(integer),
        conj_intro_proof(vec![nonnegative, positive]),
        quot_witness(integer),
    )
}

fn small_case(integer: IntegerType) -> ([Proposition; 2], ProofNode) {
    let facts = [at_least(integer, 0), positive(integer, DIVISOR)];
    let proof = related(
        integer,
        assumption_proof(facts[0].clone(), 0),
        assumption_proof(facts[1].clone(), 1),
    );
    (facts, proof)
}

#[test]
fn the_relation_agrees_with_the_computed_quotient_on_every_pair_of_small_operands() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = quot_context(integer);
        let form =
            check_integer_affine_witness(&context, &[definition(integer)], &quot_witness(integer))
                .unwrap();
        let (minimum, maximum) = byte_range(sign);
        let holds = |instance: &Proposition| {
            decide_primitive(&context, instance, PrimitiveJudgment::ClosedIntegerRelation).is_ok()
        };
        let (mut proved, mut refused, mut false_when_refused, mut above_when_refused) =
            (0_u32, 0_u32, 0_u32, 0_u32);
        for dividend_val in minimum..=maximum {
            let child = conjunction([at_least(integer, dividend_val), positive(integer, DIVISOR)]);
            let dividend_allowed = map_integer_affine_bound(&form, &child).is_ok();
            assert_eq!(
                dividend_allowed,
                dividend_val >= 0,
                "{sign:?} {dividend_val}"
            );
            if dividend_allowed {
                assert_eq!(
                    map_integer_affine_bound(&form, &child),
                    Ok(conclusion(integer))
                );
                for stronger in [
                    prop_lt(int_var(RESULT, integer), int_var(DIVIDEND, integer)),
                    prop_le(int_var(DIVIDEND, integer), int_var(RESULT, integer)),
                ] {
                    assert!(
                        check_integer_affine_bound_conversion(&form, &child, &stronger).is_err()
                    );
                }
            }
            for divisor_val in minimum..=maximum {
                let divisor_allowed = divisor_val > 0;
                assert_eq!(
                    holds(&prop_lt(
                        typed_lit(integer, 0),
                        typed_lit(integer, divisor_val)
                    )),
                    divisor_allowed,
                    "{sign:?} {divisor_val}"
                );
                let quotient = (divisor_val != 0)
                    .then(|| dividend_val / divisor_val)
                    .filter(|quot| *quot <= maximum);
                if dividend_allowed && divisor_allowed {
                    assert!(
                        quotient.unwrap() <= dividend_val && quotient.unwrap() >= 0,
                        "{sign:?} {dividend_val} / {divisor_val}"
                    );
                    proved += 1;
                } else {
                    refused += 1;
                    if quotient.is_none_or(|quot| quot > dividend_val) {
                        false_when_refused += 1;
                    }
                    if quotient.is_some_and(|quot| quot > dividend_val) {
                        above_when_refused += 1;
                    }
                }
            }
        }
        assert_eq!(proved + refused, 256 * 256);
        match sign {
            IntegerSign::Signed => assert_eq!(proved, 128 * 127),
            IntegerSign::Unsigned => assert_eq!(proved, 256 * 255),
        }
        assert!(false_when_refused >= 256);
        assert_eq!(above_when_refused > 0, sign == IntegerSign::Signed);
    }
}

#[test]
fn whole_proof_evidence_are_accepted_exactly_where_both_premises_are_provable() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = quot_context(integer);
        let axioms = [definition(integer)];
        let (minimum, maximum) = byte_range(sign);
        let edges: Vec<i128> = [minimum, minimum + 1, -2, -1, 0, 1, 2, maximum - 1, maximum]
            .into_iter()
            .filter(|edge| (minimum..=maximum).contains(edge))
            .collect();
        for &dividend_val in &edges {
            for &divisor_val in &edges {
                let facts = pin_pair(integer, DIVIDEND, DIVISOR, dividend_val, divisor_val);
                let divisor_premise = proof_of(
                    positive(integer, DIVISOR),
                    ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle: Arc::new(closed_int_proof(prop_lt(
                            typed_lit(integer, 0),
                            typed_lit(integer, divisor_val),
                        ))),
                        middle_to_right: assume_arc(facts[2].clone(), 2),
                    },
                );
                let proof = related(
                    integer,
                    assumption_proof(facts[0].clone(), 0),
                    divisor_premise,
                );
                let accepted =
                    check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof)
                        .is_ok();
                assert_eq!(
                    accepted,
                    dividend_val >= 0 && divisor_val > 0,
                    "{sign:?} {dividend_val} / {divisor_val}"
                );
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
            &quot_context(integer),
            &proof.conclusion,
            &facts,
            &[definition(integer)],
            &proof,
        )
        .unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerQuotientAtMostDividend)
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
fn strict_quotient_order_needs_both_strengthened_premises() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = int_type(sign, 8);
        let context = quot_context(integer);
        let axioms = [definition(integer)];
        let numerator = int_var(DIVIDEND, integer);
        let divisor = int_var(DIVISOR, integer);
        let actual = prop_lt(int_var(RESULT, integer), numerator.clone());
        let premises = [
            positive(integer, DIVIDEND),
            prop_lt(typed_lit(integer, 1), divisor),
        ];
        let mut proof = related(
            integer,
            assumption_proof(premises[0].clone(), 0),
            assumption_proof(premises[1].clone(), 1),
        );
        proof.conclusion = actual.clone();
        let accepted =
            accept_proof_evidence(&context, &actual, &premises, &axioms, &proof).unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerQuotientAtMostDividend)
        );

        let (minimum, maximum) = byte_range(sign);
        let holds = |left, right| {
            decide_primitive(
                &context,
                &prop_lt(typed_lit(integer, left), typed_lit(integer, right)),
                PrimitiveJudgment::ClosedIntegerRelation,
            )
            .is_ok()
        };
        for dividend_val in minimum..=maximum {
            for divisor_val in minimum..=maximum {
                if holds(0, dividend_val) && holds(1, divisor_val) {
                    assert!(
                        holds(dividend_val / divisor_val, dividend_val),
                        "{sign:?}: {dividend_val} / {divisor_val}"
                    );
                }
            }
        }
        let wrong_divisor = prop_eq(
            int_var(RESULT, integer),
            exact_div(integer, numerator, int_var(OTHER, integer)),
        );
        assert!(
            check_proof_evidence(&context, &actual, &premises, &[wrong_divisor], &proof).is_err()
        );
        for other in [
            [at_least(integer, 0), premises[1].clone()],
            [premises[0].clone(), positive(integer, DIVISOR)],
            [
                premises[0].clone(),
                prop_lt(typed_lit(integer, 1), int_var(OTHER, integer)),
            ],
        ] {
            let mut forged = related(
                integer,
                assumption_proof(other[0].clone(), 0),
                assumption_proof(other[1].clone(), 1),
            );
            forged.conclusion = actual.clone();
            assert!(check_proof_evidence(&context, &actual, &other, &axioms, &forged).is_err());
        }
    }
}

#[test]
fn a_missing_weaker_or_misdirected_premise_is_refused() {
    let integer = signed_type(8);
    let context = quot_context(integer);
    let axioms = [definition(integer)];
    let divisor = int_var(DIVISOR, integer);
    let dividend = int_var(DIVIDEND, integer);
    let good = (at_least(integer, 0), positive(integer, DIVISOR));
    let refused = |facts: &[Proposition; 2]| {
        let proof = related(
            integer,
            assumption_proof(facts[0].clone(), 0),
            assumption_proof(facts[1].clone(), 1),
        );
        check_proof_evidence(&context, &proof.conclusion, facts, &axioms, &proof).is_err()
    };
    assert!(!refused(&[good.0.clone(), good.1.clone()]));
    assert!(!refused(&[at_least(integer, 5), good.1.clone()]));
    for divisor_premise in [
        prop_le(typed_lit(integer, 0), divisor.clone()),
        prop_lt(divisor.clone(), typed_lit(integer, 0)),
        prop_lt(divisor, typed_lit(integer, -1)),
        positive(integer, OTHER),
        positive(integer, DIVIDEND),
        Proposition::Truth,
    ] {
        assert!(
            refused(&[good.0.clone(), divisor_premise.clone()]),
            "{divisor_premise:?}"
        );
    }
    for dividend_premise in [
        at_least(integer, -1),
        prop_le(dividend.clone(), typed_lit(integer, 7)),
        prop_lt(typed_lit(integer, 0), dividend),
        prop_le(typed_lit(integer, 0), int_var(OTHER, integer)),
        Proposition::Truth,
    ] {
        assert!(
            refused(&[dividend_premise.clone(), good.1.clone()]),
            "{dividend_premise:?}"
        );
    }
    assert!(refused(&[good.1.clone(), good.0.clone()]));
    let facts = [good.0, good.1];
    for root_bound in [
        assumption_proof(facts[0].clone(), 0),
        assumption_proof(facts[1].clone(), 1),
        truth_proof(),
    ] {
        let proof = affine_bound_proof(conclusion(integer), root_bound, quot_witness(integer));
        assert!(
            check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).is_err()
        );
    }
}

#[test]
fn a_changed_definition_or_conclusion_is_refused() {
    let integer = signed_type(8);
    let context = quot_context(integer);
    let (facts, proof) = small_case(integer);
    let axioms = [definition(integer)];
    check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).unwrap();
    let refused = |axioms: &[Proposition], proof: &ProofNode| {
        check_proof_evidence(&context, &proof.conclusion, &facts, axioms, proof).is_err()
    };
    for stronger in [
        prop_lt(int_var(RESULT, integer), int_var(DIVIDEND, integer)),
        prop_le(int_var(DIVIDEND, integer), int_var(RESULT, integer)),
        prop_le(int_var(RESULT, integer), int_var(DIVISOR, integer)),
    ] {
        let mut changed = proof.clone();
        changed.conclusion = stronger;
        assert!(refused(&axioms, &changed));
    }
    assert!(refused(&[], &proof));
    let (dividend, divisor, result) = (
        int_var(DIVIDEND, integer),
        int_var(DIVISOR, integer),
        int_var(RESULT, integer),
    );
    for bad_rhs in [
        exact_div(integer, divisor.clone(), dividend.clone()),
        wrapping_div(integer, dividend.clone(), divisor.clone()),
        exact_rem(integer, dividend, divisor),
    ] {
        assert!(refused(&[prop_eq(result.clone(), bad_rhs)], &proof));
    }
}
