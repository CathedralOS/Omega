use super::{
    ClosedIntegerEvaluationError, KernelError, PrimitiveJudgment, Proposition, PropositionContext,
    ScalarTerm, decide_primitive,
};
use semantic_vocabulary::{IntegerMathTerm, IntegerSign, IntegerType, IntegerValue};

#[test]
fn closed_integer_judgment_is_total_and_refuses_false_relations() {
    let i32_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32 type");
    let three = ScalarTerm::integer(i32_type, IntegerValue::Signed(3)).expect("3:i32");
    let four = ScalarTerm::integer(i32_type, IntegerValue::Signed(4)).expect("4:i32");
    assert!(
        decide_primitive(
            &PropositionContext::default(),
            &Proposition::LessThan(three.clone(), four.clone()),
            PrimitiveJudgment::ClosedIntegerRelation,
        )
        .is_ok()
    );
    assert!(
        decide_primitive(
            &PropositionContext::default(),
            &Proposition::LessThan(four, three),
            PrimitiveJudgment::ClosedIntegerRelation,
        )
        .is_err()
    );
}

#[test]
fn closed_mathematical_integer_relations_use_unbounded_evaluation() {
    let maximum = IntegerMathTerm::literal(IntegerValue::Unsigned(u128::MAX));
    let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
    let sum = IntegerMathTerm::Add(Box::new(maximum.clone()), Box::new(one.clone()));
    let product = IntegerMathTerm::Multiply(Box::new(maximum), Box::new(one));
    assert!(
        decide_primitive(
            &PropositionContext::default(),
            &Proposition::IntegerMathLessThan(product, sum),
            PrimitiveJudgment::ClosedIntegerRelation,
        )
        .is_ok()
    );
}

#[test]
fn closed_mathematical_negation_requires_a_false_relation() {
    use semantic_vocabulary::{ScalarType, ValueId};
    let literal = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
    let negate = |premise| Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(Proposition::Falsehood),
    };
    for (relation, accepted) in [
        (Proposition::IntegerMathEqual(literal(2), literal(3)), true),
        (Proposition::IntegerMathEqual(literal(2), literal(2)), false),
        (
            Proposition::IntegerMathLessThan(literal(3), literal(2)),
            true,
        ),
        (
            Proposition::IntegerMathLessThan(literal(2), literal(3)),
            false,
        ),
        (
            Proposition::IntegerMathLessOrEqual(literal(3), literal(2)),
            true,
        ),
        (
            Proposition::IntegerMathLessOrEqual(literal(2), literal(2)),
            false,
        ),
    ] {
        let goal = negate(relation);
        assert_eq!(
            decide_primitive(
                &PropositionContext::default(),
                &goal,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_ok(),
            accepted
        );
        let proof = crate::ProofNode {
            conclusion: goal.clone(),
            rule: crate::ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        };
        assert_eq!(
            crate::accept_proof_evidence(&PropositionContext::default(), &goal, &[], &[], &proof)
                .is_ok(),
            accepted
        );
    }
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let value = ValueId::new(1).unwrap();
    let context =
        PropositionContext::from_value_types([(value, ScalarType::Integer(integer))]).unwrap();
    let open = Proposition::IntegerMathEqual(
        IntegerMathTerm::MathValue {
            source_type: integer,
            value,
        },
        literal(2),
    );
    assert!(
        decide_primitive(
            &context,
            &negate(open),
            PrimitiveJudgment::ClosedIntegerRelation
        )
        .is_err()
    );
    let over_budget = IntegerMathTerm::ShiftLeft {
        value: Box::new(literal(1)),
        count: Box::new(literal(u128::MAX)),
    };
    assert_eq!(
        decide_primitive(
            &context,
            &negate(Proposition::IntegerMathLessThan(over_budget, literal(0))),
            PrimitiveJudgment::ClosedIntegerRelation
        ),
        Err(KernelError::ClosedIntegerEvaluation(
            ClosedIntegerEvaluationError::ResourceLimitExceeded
        ))
    );
    let forged = Proposition::Implication {
        premise: Box::new(Proposition::IntegerMathEqual(literal(2), literal(3))),
        conclusion: Box::new(Proposition::IntegerMathEqual(literal(2), literal(3))),
    };
    assert!(decide_primitive(&context, &forged, PrimitiveJudgment::ClosedIntegerRelation).is_err());
}

#[test]
fn resource_refusal_is_not_a_false_primitive_judgment() {
    let term = IntegerMathTerm::ShiftLeft {
        value: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        count: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(u128::MAX))),
    };
    assert_eq!(
        decide_primitive(
            &PropositionContext::default(),
            &Proposition::IntegerMathLessThan(
                term,
                IntegerMathTerm::literal(IntegerValue::Unsigned(0))
            ),
            PrimitiveJudgment::ClosedIntegerRelation,
        ),
        Err(KernelError::ClosedIntegerEvaluation(
            ClosedIntegerEvaluationError::ResourceLimitExceeded
        )),
    );
}

#[test]
fn mathematical_term_depth_is_refused_before_recursive_formation() {
    let mut term = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
    for _ in 0..1_024 {
        term = IntegerMathTerm::Add(
            Box::new(term),
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
        );
    }
    let proposition =
        Proposition::IntegerMathLessThan(term, IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
    assert_eq!(
        decide_primitive(
            &PropositionContext::default(),
            &proposition,
            PrimitiveJudgment::ClosedIntegerRelation
        ),
        Err(KernelError::ClosedIntegerEvaluation(
            ClosedIntegerEvaluationError::ResourceLimitExceeded
        )),
    );
}
