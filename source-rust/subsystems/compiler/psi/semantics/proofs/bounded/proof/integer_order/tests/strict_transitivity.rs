// Unit tests for `IntegerStrictOrderTransitivity` across fixed scalar, address, and mathematical integer domains.

use crate::proof::{assumption_proof, semantic_axiom_proof};
use crate::{
    ProofNode, ProofRule, check_proof_evidence, lift_fixed_integer_relation, value_context,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
};

fn fixture(
    strict: [bool; 2],
    mathematical: bool,
) -> (PropositionContext, [Proposition; 2], ProofNode) {
    let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let context = value_context(scalar_type, 4);
    let value = |identity| ScalarTerm::value(ValueId::new(identity).unwrap(), scalar_type);
    let order = |left, right, strict| {
        let proposition = if strict {
            Proposition::LessThan(value(left), value(right))
        } else {
            Proposition::LessOrEqual(value(left), value(right))
        };
        if mathematical {
            lift_fixed_integer_relation(&proposition).unwrap()
        } else {
            proposition
        }
    };
    let premises = [order(1, 2, strict[0]), order(2, 3, strict[1])];
    let proof = ProofNode {
        conclusion: order(1, 3, true),
        rule: ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: std::sync::Arc::new(assumption_proof(premises[0].clone(), 0)),
            middle_to_right: std::sync::Arc::new(semantic_axiom_proof(premises[1].clone(), 0)),
        },
    };
    (context, premises, proof)
}

#[test]
fn nonstrict_chains_and_endpoint_or_domain_drift_reject() {
    for mathematical in [false, true] {
        let (context, premises, proof) = fixture([false, false], mathematical);
        assert!(
            check_proof_evidence(
                &context,
                &proof.conclusion,
                &premises[..1],
                &premises[1..],
                &proof
            )
            .is_err()
        );
        for mutation in [
            "middle",
            "left",
            "right",
            "conclusion kind",
            "mixed domain",
            "false child",
        ] {
            let (context, mut premises, mut proof) = fixture([true, false], mathematical);
            let (_, _, other) = fixture([true, false], !mathematical);
            let ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } = &mut proof.rule
            else {
                unreachable!()
            };
            match mutation {
                "middle" => {
                    premises[1] = premises[0].clone();
                    std::sync::Arc::make_mut(middle_to_right).conclusion = premises[1].clone();
                }
                "left" => proof.conclusion = premises[1].clone(),
                "right" => proof.conclusion = premises[0].clone(),
                "conclusion kind" => {
                    proof.conclusion = match &proof.conclusion {
                        Proposition::LessThan(left, right) => {
                            Proposition::LessOrEqual(left.clone(), right.clone())
                        }
                        Proposition::IntegerMathLessThan(left, right) => {
                            Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
                        | Proposition::Equal(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IeeeFloatComparison { .. }
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
                        | Proposition::Conjunction(_)
                        | Proposition::Disjunction(_)
                        | Proposition::Implication { .. }
                        | Proposition::ContentConservation(_)
                        | Proposition::FloatIntegerConversion(_)
                        | Proposition::IeeeFloatIntegerExact { .. }
                        | Proposition::IntegerIeeeFloatExact { .. }
                        | Proposition::DeclarationIdentity(_)
                        | Proposition::IsMere(_)
                        | Proposition::Squash(_)
                        | Proposition::Boxed(_)
                        | Proposition::Universal { .. }
                        | Proposition::PortWritten { .. }
                        | Proposition::ModelSpecificWritten { .. } => unreachable!(),
                    };
                }
                "mixed domain" => proof.conclusion = other.conclusion,
                "false child" => {
                    std::sync::Arc::make_mut(left_to_middle).rule =
                        ProofRule::SemanticAxiom { index: 0 };
                }
                _ => unreachable!(),
            }
            assert!(
                check_proof_evidence(
                    &context,
                    &proof.conclusion,
                    &premises[..1],
                    &premises[1..],
                    &proof
                )
                .is_err(),
                "{mutation}"
            );
        }
    }
}

#[test]
fn boolean_relations_and_mismatched_integer_carriers_reject() {
    let (context, premises, proof) = fixture([true, false], false);
    let wrong = PropositionContext::from_value_types((1..=4).map(|identity| {
        (
            ValueId::new(identity).unwrap(),
            if identity == 2 {
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
            } else {
                ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
            },
        )
    }))
    .unwrap();
    assert!(
        check_proof_evidence(
            &wrong,
            &proof.conclusion,
            &premises[..1],
            &premises[1..],
            &proof
        )
        .is_err()
    );
    let first = Proposition::LessThan(ScalarTerm::Boolean(false), ScalarTerm::Boolean(true));
    let second = Proposition::LessOrEqual(ScalarTerm::Boolean(true), ScalarTerm::Boolean(true));
    assert!(super::check(&first, &second, &first).is_err());
    check_proof_evidence(
        &context,
        &proof.conclusion,
        &premises[..1],
        &premises[1..],
        &proof,
    )
    .unwrap();
}

#[test]
fn order_composition_preserves_scalar_carriers_without_arithmetic_conversion() {
    for integer in [
        IntegerType::new(IntegerSign::Signed, 8).unwrap(),
        IntegerType::new(IntegerSign::Unsigned, 128).unwrap(),
        IntegerType::address(64).unwrap(),
    ] {
        let scalar_type = ScalarType::Integer(integer);
        let context = value_context(scalar_type, 3);
        let value = |identity| ScalarTerm::value(ValueId::new(identity).unwrap(), scalar_type);
        let premises = [
            Proposition::LessThan(value(1), value(2)),
            Proposition::LessOrEqual(value(2), value(3)),
        ];
        let proof = ProofNode {
            conclusion: Proposition::LessThan(value(1), value(3)),
            rule: ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: std::sync::Arc::new(assumption_proof(premises[0].clone(), 0)),
                middle_to_right: std::sync::Arc::new(assumption_proof(premises[1].clone(), 1)),
            },
        };
        check_proof_evidence(&context, &proof.conclusion, &premises, &[], &proof).unwrap();
    }
}
