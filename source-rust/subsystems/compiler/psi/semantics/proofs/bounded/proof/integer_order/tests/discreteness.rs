// Unit tests for `IntegerOrderDiscreteness` over compact, open mathematical, and >128-bit wide carriers.

use super::{IntegerValue, Proposition, ScalarTerm, adjacent, is_adjacent};
use crate::proof::semantic_axiom_proof;
use crate::{
    MathematicalCoreDecision, ProofNode, ProofRule, accept_proof_evidence, check_proof_evidence,
};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, PropositionContext, ScalarType, ValueId,
};
use std::slice::from_ref;

#[test]
fn a_strict_bound_moves_one_literal_endpoint_inward() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer_type = IntegerType::new(sign, 8).unwrap();
        let scalar_type = ScalarType::Integer(integer_type);
        let identity = ValueId::new(1).unwrap();
        let value = ScalarTerm::value(identity, scalar_type);
        let context = PropositionContext::from_value_types([(identity, scalar_type)]).unwrap();
        let literal = |number| {
            ScalarTerm::integer(integer_type, IntegerValue::for_sign(sign, number).unwrap())
                .unwrap()
        };
        for lower in [false, true] {
            let premise = if lower {
                Proposition::LessThan(literal(0), value.clone())
            } else {
                Proposition::LessThan(value.clone(), literal(2))
            };
            let goal = if lower {
                Proposition::LessOrEqual(literal(1), value.clone())
            } else {
                Proposition::LessOrEqual(value.clone(), literal(1))
            };
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerOrderDiscreteness {
                    relation: std::sync::Arc::new(semantic_axiom_proof(premise.clone(), 0)),
                },
            };
            check_proof_evidence(&context, &goal, &[], from_ref(&premise), &proof).unwrap();
            // The strict-to-nonstrict form has no derivation from the
            // adjacency laws, so the core judges it as one named
            // instance of the checked statement instead of skipping it.
            let accepted =
                accept_proof_evidence(&context, &goal, &[], from_ref(&premise), &proof).unwrap();
            let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
            assert!(receipt.assumption_closure >= 1);
            assert!(check_proof_evidence(&context, &goal, &[], &[], &proof).is_err());
            for wrong in [
                Proposition::LessOrEqual(literal(2), value.clone()),
                Proposition::LessOrEqual(value.clone(), literal(0)),
                Proposition::LessOrEqual(literal(0), value.clone()),
                Proposition::LessOrEqual(value.clone(), literal(2)),
                premise.clone(),
            ] {
                let mut altered = proof.clone();
                altered.conclusion = wrong.clone();
                assert!(
                    check_proof_evidence(&context, &wrong, &[], from_ref(&premise), &altered)
                        .is_err(),
                    "{wrong:?}"
                );
            }
        }
    }
}

#[test]
fn the_open_mathematical_form_reaches_the_core_and_rejects_a_wrong_endpoint() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer_type);
    let (a, b) = (ValueId::new(1).unwrap(), ValueId::new(2).unwrap());
    let context =
        PropositionContext::from_value_types([(a, scalar_type), (b, scalar_type)]).unwrap();
    let value = |value| IntegerMathTerm::MathValue {
        source_type: integer_type,
        value,
    };
    let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
    let premise = Proposition::IntegerMathLessThan(value(a), value(b));
    let goal = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(Box::new(value(a)), Box::new(one.clone())),
        value(b),
    );
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::IntegerOrderDiscreteness {
            relation: std::sync::Arc::new(semantic_axiom_proof(premise.clone(), 0)),
        },
    };
    let accepted = accept_proof_evidence(&context, &goal, &[], from_ref(&premise), &proof).unwrap();
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    // Negative twin: `a + 1 <= a` does not follow from `a < b`.
    let wrong = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(Box::new(value(a)), Box::new(one)),
        value(a),
    );
    let mut altered = proof.clone();
    altered.conclusion = wrong.clone();
    assert!(accept_proof_evidence(&context, &wrong, &[], from_ref(&premise), &altered).is_err());
}

#[test]
fn adjacency_never_wraps_at_carrier_or_host_limits() {
    for bits in [8, 32, 64, 128, 257] {
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let integer_type = IntegerType::new(sign, bits).unwrap();
            let minimum =
                ScalarTerm::integer_literal(integer_type, integer_type.minimum_big().unwrap())
                    .unwrap();
            let maximum =
                ScalarTerm::integer_literal(integer_type, integer_type.maximum_big().unwrap())
                    .unwrap();
            assert!(adjacent(&minimum, false).is_none());
            assert!(adjacent(&maximum, true).is_none());
            let above_minimum = adjacent(&minimum, true).unwrap();
            let below_maximum = adjacent(&maximum, false).unwrap();
            assert!(is_adjacent(&minimum, &above_minimum, true));
            assert!(is_adjacent(&above_minimum, &minimum, false));
            assert!(is_adjacent(&maximum, &below_maximum, false));
            assert!(is_adjacent(&below_maximum, &maximum, true));
            assert!(!is_adjacent(&minimum, &maximum, false));
            assert!(!is_adjacent(&maximum, &minimum, true));
        }
    }
    let address =
        ScalarTerm::integer(IntegerType::address(64).unwrap(), IntegerValue::Unsigned(1)).unwrap();
    let zero =
        ScalarTerm::integer(IntegerType::address(64).unwrap(), IntegerValue::Unsigned(0)).unwrap();
    assert!(!is_adjacent(&zero, &address, true));
    assert!(!is_adjacent(&address, &zero, false));
    assert!(adjacent(&address, false).is_none());
    assert!(adjacent(&address, true).is_none());
}

#[test]
fn wide_adjacent_bounds_recheck_in_both_directions() {
    let integer = IntegerType::new(IntegerSign::Signed, 257).unwrap();
    let scalar = ScalarType::Integer(integer);
    let id = ValueId::new(1).unwrap();
    let variable_term = ScalarTerm::value(id, scalar);
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let power = bignum::BigInt::from_u64(1).shl_bits(130);
    for limit in [power.clone(), bignum::BigInt::zero().sub(&power)] {
        let limit_term = ScalarTerm::integer_literal(integer, limit.clone()).unwrap();
        let next =
            ScalarTerm::integer_literal(integer, limit.add(&bignum::BigInt::from_u64(1))).unwrap();
        for (strict, weak) in [
            (
                Proposition::LessThan(variable_term.clone(), next.clone()),
                Proposition::LessOrEqual(variable_term.clone(), limit_term.clone()),
            ),
            (
                Proposition::LessThan(limit_term.clone(), variable_term.clone()),
                Proposition::LessOrEqual(next.clone(), variable_term.clone()),
            ),
        ] {
            for (premise, goal) in [(&strict, &weak), (&weak, &strict)] {
                let proof = ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::IntegerOrderDiscreteness {
                        relation: std::sync::Arc::new(semantic_axiom_proof(premise.clone(), 0)),
                    },
                };
                accept_proof_evidence(&context, goal, &[], from_ref(premise), &proof).unwrap();
            }
        }
    }
}
