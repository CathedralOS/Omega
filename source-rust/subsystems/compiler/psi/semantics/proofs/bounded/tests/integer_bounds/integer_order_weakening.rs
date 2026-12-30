// Integration tests for `IntegerOrderWeakening` and `IntegerCastBound`, checking
// carrier mismatches, cross-carrier mathematical weakening, and checked-theorem elaboration.

use proof_admission::{ProofNode, ProofRule, check_proof_evidence};
use semantic_vocabulary::{
    IntegerSign, IntegerType, Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
};

fn integer_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap())
}

fn value(identity: u64, scalar_type: ScalarType) -> ScalarTerm {
    ScalarTerm::value(ValueId::new(identity).unwrap(), scalar_type)
}

fn context(left: ScalarType, right: ScalarType) -> PropositionContext {
    PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), left),
        (ValueId::new(2).unwrap(), right),
        (ValueId::new(3).unwrap(), left),
    ])
    .unwrap()
}

fn proof(premise: Proposition) -> ProofNode {
    let (Proposition::Equal(left, right) | Proposition::LessThan(left, right)) = &premise else {
        unreachable!()
    };
    ProofNode {
        conclusion: Proposition::LessOrEqual(left.clone(), right.clone()),
        rule: ProofRule::IntegerOrderWeakening {
            relation: std::sync::Arc::new(ProofNode {
                conclusion: premise,
                rule: ProofRule::Assumption { index: 0 },
            }),
        },
    }
}

#[test]
fn boolean_and_mixed_carrier_equalities_do_not_establish_integer_order() {
    for (left, right) in [
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            integer_type(),
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
        ),
    ] {
        let premise = Proposition::Equal(value(1, left), value(2, right));
        let proof = proof(premise.clone());
        assert!(
            check_proof_evidence(
                &context(left, right),
                &proof.conclusion,
                &[premise],
                &[],
                &proof
            )
            .is_err()
        );
    }
}

#[test]
fn mathematical_strict_order_weakens_across_carriers_only_at_its_own_endpoints() {
    use semantic_vocabulary::IntegerMathTerm;
    let math = |id, bits| IntegerMathTerm::MathValue {
        source_type: IntegerType::new(IntegerSign::Signed, bits).unwrap(),
        value: ValueId::new(id).unwrap(),
    };
    let left = math(1, 16);
    let right = math(2, 32);
    let ctx = context(
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 16).unwrap()),
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap()),
    );
    let premise = Proposition::IntegerMathLessThan(left.clone(), right.clone());
    for (expected, accepted) in [
        (
            Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
            true,
        ),
        (
            Proposition::IntegerMathLessOrEqual(right.clone(), left.clone()),
            false,
        ),
        (
            Proposition::IntegerMathLessOrEqual(left, math(3, 16)),
            false,
        ),
    ] {
        let proof = ProofNode {
            conclusion: expected.clone(),
            rule: ProofRule::IntegerOrderWeakening {
                relation: std::sync::Arc::new(ProofNode {
                    conclusion: premise.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
            },
        };
        assert_eq!(
            check_proof_evidence(&ctx, &expected, std::slice::from_ref(&premise), &[], &proof)
                .is_ok(),
            accepted
        );
    }
}

#[test]
fn cast_bound_with_exact_cast_uses_checked_theorem() {
    use proof_admission::{IntegerCastChainWitness, Term, denote_bounded_proof_evidence};
    use semantic_vocabulary::IntegerValue;

    let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let x = value(1, ScalarType::Integer(i8_ty));
    let y = value(2, ScalarType::Integer(u64_ty));
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u64_ty)),
    ])
    .unwrap();
    let def = Proposition::Equal(
        y.clone(),
        ScalarTerm::IntegerExactCast {
            source_type: i8_ty,
            target_type: u64_ty,
            operand: Box::new(x.clone()),
        },
    );
    let witness = IntegerCastChainWitness {
        root: x,
        target: y.clone(),
        definition_axioms: vec![0],
    };
    let valid_goal = Proposition::LessOrEqual(
        y.clone(),
        ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(127)).unwrap(),
    );
    let valid_proof = ProofNode {
        conclusion: valid_goal.clone(),
        rule: ProofRule::IntegerCastBound {
            root_bound: std::sync::Arc::new(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(proof_admission::PrimitiveJudgment::Truth),
            }),
            witness: std::sync::Arc::new(witness.clone()),
        },
    };
    let denoted = denote_bounded_proof_evidence(
        &context,
        &valid_goal,
        &[],
        std::slice::from_ref(&def),
        &valid_proof,
    )
    .expect("i8 -> u64 exact cast bound must elaborate");
    let mut head = denoted.proof_evidence.term;
    while let Term::Apply { function, .. } = denoted.arena.get(head) {
        head = function;
    }
    let Term::Constant { declaration, .. } = denoted.arena.get(head) else {
        panic!("expected a checked order theorem application");
    };
    assert!(
        !denoted.proof_evidence.signature[declaration as usize].is_assumption(),
        "cast bound must not fall back to an assumed rule instance"
    );

    // Negative twin: a tighter bound (126) than i8::MAX (127) must be refused.
    let invalid_goal = Proposition::LessOrEqual(
        y,
        ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(126)).unwrap(),
    );
    let invalid_proof = ProofNode {
        conclusion: invalid_goal.clone(),
        rule: ProofRule::IntegerCastBound {
            root_bound: std::sync::Arc::new(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(proof_admission::PrimitiveJudgment::Truth),
            }),
            witness: std::sync::Arc::new(witness),
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &invalid_goal,
            &[],
            std::slice::from_ref(&def),
            &invalid_proof,
        )
        .is_err()
    );
}
