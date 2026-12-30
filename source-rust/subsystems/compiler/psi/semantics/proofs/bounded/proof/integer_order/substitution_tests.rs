// Unit tests for `IntegerOrderSubstitution` strictness preservation, endpoint/carrier checks, and literal-width inheritance.

use super::{
    ProofError, ProofNode, ProofRule, Proposition, PropositionContext, ValueId,
    check_proof_evidence, lift_fixed_integer_relation,
};
use crate::PrimitiveJudgment;
use crate::proof::semantic_axiom_proof;
use crate::proof_node;
use crate::value_context;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType};

fn fixture(
    strict: bool,
    mathematical: bool,
    reverse: bool,
) -> (PropositionContext, Vec<Proposition>, ProofNode) {
    let integer_type = IntegerType::new(IntegerSign::Signed, 16).unwrap();
    let scalar_type = ScalarType::Integer(integer_type);
    let context = value_context(scalar_type, 3);
    let value = |identity| ScalarTerm::value(ValueId::new(identity).unwrap(), scalar_type);
    let literal =
        |integer| ScalarTerm::integer(integer_type, IntegerValue::Signed(integer)).unwrap();
    let project = |proposition: Proposition| {
        if mathematical {
            lift_fixed_integer_relation(&proposition).unwrap()
        } else {
            proposition
        }
    };
    let order = |left, right| {
        project(if strict {
            Proposition::LessThan(left, right)
        } else {
            Proposition::LessOrEqual(left, right)
        })
    };
    let mut proof = proof_node!(order(literal(1), literal(2)) => ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation));
    let mut axioms = Vec::new();
    for endpoint in 0..2 {
        let scalar = value(endpoint as u64 + 1);
        let constant = literal(endpoint as i128 + 1);
        let equality = project(if reverse {
            Proposition::Equal(constant, scalar.clone())
        } else {
            Proposition::Equal(scalar.clone(), constant)
        });
        axioms.push(equality.clone());
        let conclusion = if endpoint == 0 {
            order(scalar, literal(2))
        } else {
            order(value(1), scalar)
        };
        proof = ProofNode {
            conclusion,
            rule: ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(proof),
                equality: std::sync::Arc::new(semantic_axiom_proof(equality, endpoint)),
                endpoint,
            },
        };
    }
    (context, axioms, proof)
}

#[test]
fn substitution_cannot_change_order_strictness_in_either_direction() {
    for strict in [false, true] {
        for mathematical in [false, true] {
            let (context, axioms, mut proof) = fixture(strict, mathematical, false);
            proof.conclusion = match &proof.conclusion {
                Proposition::LessThan(left, right) => {
                    Proposition::LessOrEqual(left.clone(), right.clone())
                }
                Proposition::LessOrEqual(left, right) => {
                    Proposition::LessThan(left.clone(), right.clone())
                }
                Proposition::IntegerMathLessThan(left, right) => {
                    Proposition::IntegerMathLessOrEqual(left.clone(), right.clone())
                }
                Proposition::IntegerMathLessOrEqual(left, right) => {
                    Proposition::IntegerMathLessThan(left.clone(), right.clone())
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::IntegerMathEqual(..)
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
            assert_eq!(
                check_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof),
                Err(ProofError::IntegerOrderConclusionMismatch)
            );
        }
    }
}

#[test]
fn substitution_rejects_endpoint_equality_and_carrier_drift() {
    let (context, axioms, original) = fixture(true, false, false);
    for mutation in 0..4 {
        let mut proof = original.clone();
        let ProofRule::IntegerOrderSubstitution {
            equality, endpoint, ..
        } = &mut proof.rule
        else {
            unreachable!()
        };
        match mutation {
            0 => *endpoint = 2,
            1 => *endpoint = 0,
            2 => std::sync::Arc::make_mut(equality).rule = ProofRule::SemanticAxiom { index: 0 },
            _ => {
                let Proposition::LessThan(left, right) = &mut proof.conclusion else {
                    unreachable!()
                };
                *left = right.clone();
            }
        }
        assert!(
            check_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof).is_err(),
            "mutation {mutation}"
        );
    }
    let wrong_context = PropositionContext::from_value_types([
        (
            ValueId::new(1).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            ValueId::new(2).unwrap(),
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 16).unwrap()),
        ),
    ])
    .unwrap();
    assert!(
        check_proof_evidence(
            &wrong_context,
            &original.conclusion,
            &[],
            &axioms,
            &original
        )
        .is_err()
    );
}

#[test]
fn strict_substitution_preserves_existing_fixed_to_math_conclusion_projection() {
    let (context, axioms, mut proof) = fixture(true, false, false);
    proof.conclusion = lift_fixed_integer_relation(&proof.conclusion).unwrap();
    check_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof).unwrap();
}

#[test]
fn a_fixed_premise_supplies_the_width_of_literal_order_endpoints() {
    // x <= 7 and x = 3 establish 3 <= 7 even when its literals carry no width.
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let fixed = |integer_value| {
        ScalarTerm::integer(integer, IntegerValue::Unsigned(integer_value)).unwrap()
    };
    let variable_term = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(integer));
    let relation = Proposition::LessOrEqual(variable_term.clone(), fixed(7));
    let equality = Proposition::Equal(variable_term, fixed(3));
    let math = |integer_value| {
        semantic_vocabulary::IntegerMathTerm::literal(IntegerValue::Unsigned(integer_value))
    };
    let check = |left, right| {
        super::integer_order_rules::endpoint_substitution(
            &relation,
            &equality,
            0,
            &Proposition::IntegerMathLessOrEqual(math(left), math(right)),
        )
    };
    assert!(check(3, 7).is_ok());
    assert!(
        check(259, 7).is_err(),
        "259 cannot represent 3 in a u8 proof"
    );
    assert!(matches!(
        check(4, 7),
        Err(ProofError::IntegerOrderSubstitutionMismatch)
    ));
    assert!(matches!(
        check(3, 8),
        Err(ProofError::IntegerOrderUnchangedEndpointMismatch)
    ));
}
