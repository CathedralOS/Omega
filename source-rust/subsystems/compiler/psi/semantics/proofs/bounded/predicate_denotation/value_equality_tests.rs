// Unit tests for value-equality substitution, budget charging, cycle rejection, and IEEE predicate preservation.

use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

use super::{
    CheckedPredicateDenotations, PredicateDenotationError,
    check_predicate_denotations_with_value_equalities, check_value_equality_denotation,
    check_value_equality_substitution,
};
use crate::proof::{assumption_proof, semantic_axiom_proof};
use crate::{PrimitiveJudgment, ProofNode, ProofRule, proof_node, value_context};

#[test]
fn projected_float_bits_fold_equally_inside_a_value_definition() {
    use semantic_vocabulary::IeeeFloatValue::{Binary32, Binary64};

    for literal in [Binary32(0x80000000), Binary64(0xfff8000000000042)] {
        let format = literal.format();
        let float_type = ScalarType::IeeeFloat(format);
        let bits_type = ScalarType::Integer(format.bits_type());
        let source_id = ValueId::new(1).unwrap();
        let read_id = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(source_id, float_type), (read_id, bits_type)])
                .unwrap();
        let source = ScalarTerm::value(source_id, float_type);
        let read = ScalarTerm::value(read_id, bits_type);
        let projection = ScalarTerm::ieee_float_bits(format, source.clone()).unwrap();
        let value = ScalarTerm::IeeeFloatLiteral(literal);
        let expected = ScalarTerm::ieee_float_bits(format, value.clone()).unwrap();
        let binding = Proposition::Equal(source, value);
        let definition = Proposition::Equal(read.clone(), projection.clone());
        let goal = Proposition::Equal(read, expected.clone());
        let direct = Proposition::Equal(projection, expected.clone());

        assert_eq!(
            check_value_equality_substitution(&context, &goal, [&definition]).unwrap(),
            direct
        );
        let folded = check_value_equality_substitution(&context, &direct, [&binding]).unwrap();
        assert_eq!(folded, Proposition::Equal(expected.clone(), expected));
        assert_eq!(
            check_value_equality_substitution(&context, &goal, [&definition, &binding]).unwrap(),
            folded
        );
        assert_eq!(
            check_value_equality_denotation(&context, &goal, [&binding, &definition]).unwrap(),
            Proposition::Truth
        );
    }
}

#[test]
fn value_substitution_preserves_boolean_structure_for_reusable_join_predicates() {
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Boolean),
        (ValueId::new(2).unwrap(), ScalarType::Boolean),
    ])
    .unwrap();
    let first = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Boolean);
    let second = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Boolean);
    let definition = ScalarTerm::BooleanNot {
        operand: Box::new(second),
    };
    let equation = Proposition::Equal(first.clone(), definition.clone());
    let original = Proposition::Equal(first, ScalarTerm::Boolean(true));
    let substituted = check_value_equality_substitution(&context, &original, [&equation]).unwrap();
    assert_eq!(
        substituted,
        Proposition::Equal(definition, ScalarTerm::Boolean(true))
    );
    assert_ne!(
        substituted,
        check_value_equality_denotation(&context, &original, [&equation]).unwrap()
    );
}

#[test]
fn checked_equations_retain_their_order_and_charge_the_full_roster_to_each_query() {
    use super::CheckedValueEquations;

    let value_id = ValueId::new(1).unwrap();
    let context = PropositionContext::from_value_types([(value_id, ScalarType::Boolean)]).unwrap();
    let value = ScalarTerm::value(value_id, ScalarType::Boolean);
    let true_equation = Proposition::Equal(value.clone(), ScalarTerm::Boolean(true));
    let false_equation = Proposition::Equal(value, ScalarTerm::Boolean(false));
    let true_first_equations =
        CheckedValueEquations::check(&context, [&true_equation, &false_equation]).unwrap();
    let false_first_equations =
        CheckedValueEquations::check(&context, [&false_equation, &true_equation]).unwrap();
    assert_eq!(
        true_first_equations.denotation(&true_equation),
        Ok(Proposition::Truth)
    );
    assert_eq!(
        false_first_equations.denotation(&true_equation),
        Ok(Proposition::Falsehood)
    );
    assert_eq!(
        true_first_equations.denotation(&false_equation),
        Ok(Proposition::Falsehood)
    );

    // The equations fit by themselves. Adding even a small goal or its
    // transported form exceeds the shared limit, including on a later use.
    let equations = vec![&true_equation; 1365];
    let checked = CheckedValueEquations::check(&context, equations.iter().copied()).unwrap();
    let malformed = Proposition::Conjunction(vec![Proposition::Truth]);
    for goal in [&true_equation, &malformed, &Proposition::Truth] {
        assert_eq!(
            checked.denotation(goal),
            check_value_equality_denotation(&context, goal, equations.iter().copied())
        );
        assert_eq!(
            checked.substitute(goal),
            check_value_equality_substitution(&context, goal, equations.iter().copied())
        );
    }
    assert_eq!(
        checked.denotation(&true_equation),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    );
    assert!(matches!(
        checked.substitute(&malformed),
        Err(PredicateDenotationError::Malformed(_))
    ));
}

#[test]
fn value_substitution_bounds_repeated_arithmetic_definitions() {
    let context = PropositionContext::from_value_types((1..=16).map(|raw| {
        (
            ValueId::new(raw).unwrap(),
            ScalarType::Integer(integer_type()),
        )
    }))
    .unwrap();
    let mut equations = vec![Proposition::Equal(value(1), literal(1))];
    for raw in 2..=15 {
        equations.push(Proposition::Equal(
            value(raw),
            ScalarTerm::exact_integer_add(integer_type(), value(raw - 1), value(raw - 1)).unwrap(),
        ));
    }
    let goal = Proposition::Equal(value(16), value(15));
    assert_eq!(
        check_value_equality_substitution(&context, &goal, &equations),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    );
}

fn integer_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 32).unwrap()
}

fn value(identity: u64) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(identity).unwrap(),
        ScalarType::Integer(integer_type()),
    )
}

fn literal(integer: i128) -> ScalarTerm {
    ScalarTerm::integer(integer_type(), IntegerValue::Signed(integer)).unwrap()
}

fn sum(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::WrappingIntegerAdd {
        scalar_type: integer_type(),
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn fixture() -> (PropositionContext, Proposition, Vec<Proposition>) {
    let context = PropositionContext::from_value_types((1..=5).map(|identity| {
        (
            ValueId::new(identity).unwrap(),
            if identity == 5 {
                ScalarType::Boolean
            } else {
                ScalarType::Integer(integer_type())
            },
        )
    }))
    .unwrap();
    let condition = ScalarTerm::value(ValueId::new(5).unwrap(), ScalarType::Boolean);
    let goal = Proposition::Equal(
        ScalarTerm::Boolean(true),
        ScalarTerm::IntegerLessOrEqual {
            scalar_type: integer_type(),
            left: Box::new(value(2)),
            right: Box::new(sum(value(1), literal(1))),
        },
    );
    let axioms = vec![
        Proposition::Equal(value(3), literal(1)),
        Proposition::Equal(value(4), sum(value(1), value(3))),
        Proposition::Equal(
            condition.clone(),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type: integer_type(),
                left: Box::new(value(2)),
                right: Box::new(value(4)),
            },
        ),
        Proposition::LessOrEqual(value(2), value(4)),
        Proposition::Equal(condition, ScalarTerm::Boolean(true)),
    ];
    (context, goal, axioms)
}

fn citation(checked: &CheckedPredicateDenotations<'_>, index: usize) -> ProofNode {
    proof_node!(checked.goal().clone() => ProofRule::SemanticAxiom { index })
}

#[test]
fn missing_definitions_or_changed_literal_policy_and_order_cannot_prove_the_guard() {
    for mutation in ["constant", "operation", "literal", "policy", "order"] {
        let (context, goal, mut axioms) = fixture();
        match mutation {
            "constant" => axioms[0] = Proposition::Truth,
            "operation" => axioms[1] = Proposition::Truth,
            "literal" => axioms[0] = Proposition::Equal(value(3), literal(2)),
            "policy" => {
                axioms[1] = Proposition::Equal(
                    value(4),
                    ScalarTerm::ExactIntegerAdd {
                        scalar_type: integer_type(),
                        left: Box::new(value(1)),
                        right: Box::new(value(3)),
                    },
                );
            }
            "order" => axioms[1] = Proposition::Equal(value(4), sum(value(3), value(1))),
            _ => unreachable!(),
        }
        let checked =
            check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms)
                .unwrap();
        for index in [3, 4] {
            assert!(
                checked
                    .check_proof_evidence(&context, &citation(&checked, index))
                    .is_err(),
                "{mutation}"
            );
        }
    }
}

#[test]
fn requirements_and_conditional_equalities_never_supply_global_definitions() {
    for location in ["requirements", "conjunction", "disjunction", "implication"] {
        let (context, goal, mut axioms) = fixture();
        let definition = std::mem::replace(&mut axioms[0], Proposition::Truth);
        let mut requirements = Vec::new();
        match location {
            "requirements" => requirements.push(definition),
            "conjunction" => {
                axioms[0] = Proposition::Conjunction(vec![definition, Proposition::Truth])
            }
            "disjunction" => {
                axioms[0] = Proposition::Disjunction(vec![definition, Proposition::Truth])
            }
            "implication" => {
                axioms[0] = Proposition::Implication {
                    premise: Box::new(Proposition::Falsehood),
                    conclusion: Box::new(definition),
                }
            }
            _ => unreachable!(),
        }
        let checked = check_predicate_denotations_with_value_equalities(
            &context,
            &goal,
            &requirements,
            &axioms,
        )
        .unwrap();
        assert!(
            checked
                .check_proof_evidence(&context, &citation(&checked, 3))
                .is_err(),
            "{location}"
        );
    }
    let (context, _, _) = fixture();
    let goal = Proposition::Equal(value(3), literal(1));
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &[]).unwrap();
    assert!(
    checked
        .check_proof_evidence(
            &context,
            &proof_node!(checked.goal().clone() => ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality))
        )
        .is_err(),
    "the goal cannot establish its own equality"
);
}

#[test]
fn wrong_carrier_and_changed_replay_context_reject() {
    let (context, goal, mut axioms) = fixture();
    let wrong = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    axioms[0] = Proposition::Equal(
        value(3),
        ScalarTerm::integer(wrong, IntegerValue::Unsigned(1)).unwrap(),
    );
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms),
        Err(PredicateDenotationError::Malformed(_))
    ));
    let (context, goal, axioms) = fixture();
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms).unwrap();
    let changed = PropositionContext::from_value_types(
        (1..=5).map(|identity| (ValueId::new(identity).unwrap(), ScalarType::Boolean)),
    )
    .unwrap();
    assert!(matches!(
        checked.check_proof_evidence(&changed, &citation(&checked, 3)),
        Err(PredicateDenotationError::Malformed(_))
    ));
}

#[test]
fn cyclic_definitions_reject_but_shared_acyclic_aliases_preserve_identity() {
    let (context, goal, mut axioms) = fixture();
    axioms[0] = Proposition::Equal(value(3), value(4));
    axioms[1] = Proposition::Equal(value(4), value(3));
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms),
        Err(PredicateDenotationError::CyclicValueEquality)
    ));
    let goal = Proposition::Equal(value(4), sum(value(1), value(1)));
    let axioms = [
        Proposition::Equal(value(3), value(1)),
        Proposition::Equal(value(4), sum(value(3), value(3))),
    ];
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms).unwrap();
    checked
    .check_proof_evidence(
        &context,
        &proof_node!(checked.goal().clone() => ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality)),
    )
    .unwrap();
}

#[test]
fn shared_budget_bounds_input_depth_and_repeated_dag_expansion() {
    let context = value_context(ScalarType::Integer(integer_type()), 16);
    let goal = Proposition::Equal(value(16), literal(1));
    let axioms = (2..=16)
        .map(|identity| {
            Proposition::Equal(
                value(identity),
                sum(value(identity - 1), value(identity - 1)),
            )
        })
        .collect::<Vec<_>>();
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));
    let inputs = vec![Proposition::Truth; 4096];
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(
            &context,
            &Proposition::Truth,
            &[],
            &inputs
        ),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));
    let mut deep = value(1);
    for _ in 0..64 {
        deep = sum(deep, literal(1));
    }
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(
            &context,
            &Proposition::Equal(value(2), deep),
            &[],
            &[]
        ),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));
}

#[test]
fn mixed_integer_predicate_denotation_keeps_exact_value_carriers() {
    use semantic_vocabulary::IntegerMathTerm;
    let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let left_id = ValueId::new(1).unwrap();
    let right_id = ValueId::new(2).unwrap();
    let context = PropositionContext::from_value_types([
        (left_id, ScalarType::Integer(signed)),
        (right_id, ScalarType::Integer(unsigned)),
    ])
    .unwrap();
    let left = ScalarTerm::value(left_id, ScalarType::Integer(signed));
    let right = ScalarTerm::value(right_id, ScalarType::Integer(unsigned));
    let comparison = ScalarTerm::integer_less_than(signed, left, right).unwrap();
    let goal = Proposition::Equal(comparison, ScalarTerm::Boolean(true));
    let denotation = super::check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
    assert_eq!(
        denotation.goal(),
        &Proposition::IntegerMathLessThan(
            IntegerMathTerm::MathValue {
                source_type: signed,
                value: left_id
            },
            IntegerMathTerm::MathValue {
                source_type: unsigned,
                value: right_id
            },
        )
    );
    let proof = assumption_proof(denotation.goal().clone(), 0);
    let premises = [goal.clone()];
    let denotation = super::check_predicate_denotations(&context, &goal, &premises, &[]).unwrap();
    denotation.check_proof_evidence(&context, &proof).unwrap();
}

#[test]
fn mixed_math_guard_substitutes_cited_fields_without_a_common_finite_carrier() {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IntegerMathTerm, PlaceId, StructuralFieldId,
        StructuralPlaceKind,
    };
    let signed = integer_type();
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let context = PropositionContext::from_value_types_and_places(
        [
            (ValueId::new(1).unwrap(), ScalarType::Integer(signed)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(unsigned)),
        ],
        [(
            PlaceId::new(1).unwrap(),
            StructuralPlaceKind::Parameter { position: 0 },
        )],
    )
    .unwrap();
    let field = ScalarTerm::integer_field_path(
        PlaceId::new(1).unwrap(),
        vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )],
        signed,
    );
    let right = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(unsigned));
    let guard = Proposition::IntegerMathLessThan(
        IntegerMathTerm::MathValue {
            source_type: signed,
            value: ValueId::new(1).unwrap(),
        },
        IntegerMathTerm::MathValue {
            source_type: unsigned,
            value: ValueId::new(2).unwrap(),
        },
    );
    for bound in [12, u64::MAX as u128] {
        let equations = [
            Proposition::Equal(value(1), field.clone()),
            Proposition::Equal(
                right.clone(),
                ScalarTerm::integer(unsigned, IntegerValue::Unsigned(bound)).unwrap(),
            ),
        ];
        let denotation = check_value_equality_denotation(&context, &guard, &equations).unwrap();
        assert_eq!(
            denotation,
            Proposition::IntegerMathLessThan(
                IntegerMathTerm::embed(field.clone()).unwrap(),
                IntegerMathTerm::literal(IntegerValue::Unsigned(bound)),
            ),
        );
        let missing = check_value_equality_denotation(&context, &guard, &equations[..1]).unwrap();
        assert_ne!(missing, denotation);
    }
}

#[test]
fn concatenated_live_length_sum_uses_only_cited_integer_equations() {
    use semantic_vocabulary::IntegerMathTerm;
    let (context, _, _) = fixture();
    let embedded = |identity| IntegerMathTerm::MathValue {
        source_type: integer_type(),
        value: ValueId::new(identity).unwrap(),
    };
    let goal = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(Box::new(embedded(1)), Box::new(embedded(2))),
        IntegerMathTerm::literal(IntegerValue::Signed(8)),
    );
    let equations = vec![
        Proposition::Equal(value(1), literal(3)),
        Proposition::Equal(value(2), literal(4)),
    ];
    let expected = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::literal(IntegerValue::Signed(3))),
            Box::new(IntegerMathTerm::literal(IntegerValue::Signed(4))),
        ),
        IntegerMathTerm::literal(IntegerValue::Signed(8)),
    );
    assert_eq!(
        check_value_equality_denotation(&context, &goal, &equations).unwrap(),
        expected
    );
    assert_ne!(
        check_value_equality_denotation(&context, &goal, &equations[..1]).unwrap(),
        expected
    );
    let nested = vec![
        Proposition::Equal(
            value(1),
            ScalarTerm::exact_integer_add(integer_type(), value(3), literal(1)).unwrap(),
        ),
        Proposition::Equal(value(3), literal(2)),
        equations[1].clone(),
    ];
    let transported = check_value_equality_denotation(&context, &goal, &nested).unwrap();
    let expected_nested = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::literal(IntegerValue::Signed(2))),
                Box::new(IntegerMathTerm::literal(IntegerValue::Signed(1))),
            )),
            Box::new(IntegerMathTerm::literal(IntegerValue::Signed(4))),
        ),
        IntegerMathTerm::literal(IntegerValue::Signed(8)),
    );
    assert_eq!(transported, expected_nested);
    crate::decide_primitive(
        &context,
        &transported,
        PrimitiveJudgment::ClosedIntegerRelation,
    )
    .unwrap();
    let wrapped = vec![
        Proposition::Equal(value(1), sum(value(3), literal(1))),
        equations[1].clone(),
    ];
    let transported = check_value_equality_denotation(&context, &goal, &wrapped).unwrap();
    let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(left, _), _) = &transported else {
        panic!("exact mathematical sum")
    };
    assert_eq!(
        **left,
        IntegerMathTerm::embed(sum(value(3), literal(1))).unwrap(),
    );
}

#[test]
fn mathematical_equality_keeps_canonical_order_after_exact_value_substitution() {
    use semantic_vocabulary::IntegerMathTerm;
    let (context, _, _) = fixture();
    let integer_math_value = |identity| IntegerMathTerm::MathValue {
        source_type: integer_type(),
        value: ValueId::new(identity).unwrap(),
    };
    let original_equality =
        Proposition::IntegerMathEqual(integer_math_value(1), integer_math_value(4));
    let expected_equality = Proposition::IntegerMathEqual(
        integer_math_value(4),
        IntegerMathTerm::Add(
            Box::new(integer_math_value(2)),
            Box::new(integer_math_value(3)),
        ),
    );
    let exact_scalar_equation = Proposition::Equal(
        value(1),
        ScalarTerm::exact_integer_add(integer_type(), value(2), value(3)).unwrap(),
    );
    assert_eq!(
        check_value_equality_denotation(&context, &original_equality, [&exact_scalar_equation])
            .unwrap(),
        expected_equality,
    );
    let transport = |equation: &Proposition| ProofNode {
        conclusion: expected_equality.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assumption_proof(original_equality.clone(), 0)),
            equalities: vec![std::sync::Arc::new(semantic_axiom_proof(
                equation.clone(),
                0,
            ))],
        },
    };
    crate::accept_proof_evidence(
        &context,
        &expected_equality,
        std::slice::from_ref(&original_equality),
        std::slice::from_ref(&exact_scalar_equation),
        &transport(&exact_scalar_equation),
    )
    .expect("canonical equality transport retains its exact input equation");
    for changed in [
        Proposition::Equal(value(1), literal(7)),
        Proposition::Equal(
            value(1),
            ScalarTerm::wrapping_integer_add(integer_type(), value(2), value(3)).unwrap(),
        ),
    ] {
        assert!(
            crate::accept_proof_evidence(
                &context,
                &expected_equality,
                std::slice::from_ref(&original_equality),
                std::slice::from_ref(&changed),
                &transport(&changed)
            )
            .is_err()
        );
    }
    assert_ne!(
        check_value_equality_denotation(
            &context,
            &original_equality,
            [&Proposition::Equal(value(2), literal(0))]
        )
        .unwrap(),
        expected_equality
    );
}

#[test]
fn mathematical_leaf_order_expands_only_cited_exact_scalar_definitions() {
    use semantic_vocabulary::IntegerMathTerm;
    let (context, _, _) = fixture();
    let embedded = |identity| IntegerMathTerm::MathValue {
        source_type: integer_type(),
        value: ValueId::new(identity).unwrap(),
    };
    let original = Proposition::IntegerMathLessOrEqual(
        embedded(1),
        IntegerMathTerm::literal(IntegerValue::Signed(100)),
    );
    let expected = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(Box::new(embedded(2)), Box::new(embedded(3))),
        IntegerMathTerm::literal(IntegerValue::Signed(100)),
    );
    let exact = Proposition::Equal(
        value(1),
        ScalarTerm::exact_integer_add(integer_type(), value(2), value(3)).unwrap(),
    );
    assert_eq!(
        check_value_equality_denotation(&context, &original, [&exact]).unwrap(),
        expected,
    );
    let transport = |equation: &Proposition| ProofNode {
        conclusion: expected.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assumption_proof(original.clone(), 0)),
            equalities: vec![std::sync::Arc::new(semantic_axiom_proof(
                equation.clone(),
                0,
            ))],
        },
    };
    crate::accept_proof_evidence(
        &context,
        &expected,
        std::slice::from_ref(&original),
        std::slice::from_ref(&exact),
        &transport(&exact),
    )
    .expect("exact scalar definition and mathematical order share checked denotation");

    for changed in [
        Proposition::Equal(
            value(1),
            ScalarTerm::exact_integer_add(integer_type(), value(2), value(4)).unwrap(),
        ),
        Proposition::Equal(
            value(1),
            ScalarTerm::wrapping_integer_add(integer_type(), value(2), value(3)).unwrap(),
        ),
        Proposition::Equal(
            value(1),
            ScalarTerm::saturating_integer_add(integer_type(), value(2), value(3)).unwrap(),
        ),
    ] {
        assert_ne!(
            check_value_equality_denotation(&context, &original, [&changed]).unwrap(),
            expected,
        );
        assert!(
            crate::accept_proof_evidence(
                &context,
                &expected,
                std::slice::from_ref(&original),
                std::slice::from_ref(&changed),
                &transport(&changed),
            )
            .is_err()
        );
    }
    assert!(
        crate::accept_proof_evidence(
            &context,
            &expected,
            std::slice::from_ref(&original),
            &[],
            &transport(&exact),
        )
        .is_err()
    );
}

#[test]
fn literal_ieee_comparison_keeps_its_predicate_without_deciding_truth() {
    use semantic_vocabulary::{IeeeFloatComparisonKind as Kind, IeeeFloatValue};
    // Fact validity keeps a closed IEEE relation as that relation. These
    // literals are the cases a Boolean decision would erase: +0 compared
    // with -0, and a NaN compared with itself.
    let relations = [
        (
            IeeeFloatValue::Binary32(0),
            IeeeFloatValue::Binary32(0x8000_0000),
            Kind::Equal,
        ),
        (
            IeeeFloatValue::Binary64(0),
            IeeeFloatValue::Binary64(0x8000_0000_0000_0000),
            Kind::Equal,
        ),
        (
            IeeeFloatValue::Binary32(0x7fc0_0001),
            IeeeFloatValue::Binary32(0x7fc0_0001),
            Kind::Equal,
        ),
        (
            IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001),
            IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001),
            Kind::Equal,
        ),
        (
            IeeeFloatValue::Binary32(0x7fc0_0001),
            IeeeFloatValue::Binary32(0x7fc0_0001),
            Kind::NotLessThan,
        ),
        (
            IeeeFloatValue::Binary32(0x7fc0_0001),
            IeeeFloatValue::Binary32(0x7fc0_0001),
            Kind::NotEqual,
        ),
        (
            IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001),
            IeeeFloatValue::Binary64(0x7ff8_0000_0000_0001),
            Kind::NotLessOrEqual,
        ),
    ];
    let context = PropositionContext::default();
    for (left_bits, right_bits, kind) in relations {
        let format = left_bits.format();
        let mut left = ScalarTerm::IeeeFloatLiteral(left_bits);
        let mut right = ScalarTerm::IeeeFloatLiteral(right_bits);
        if kind.is_symmetric() && left > right {
            std::mem::swap(&mut left, &mut right);
        }
        let goal = Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        };
        let converted = super::check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
        assert_eq!(
            converted.goal(),
            &goal,
            "{format:?} {kind:?} keeps its exact predicate"
        );
        let negation = Proposition::Implication {
            premise: Box::new(goal.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let Proposition::ScalarIeeeFloatComparison {
            format,
            left,
            right,
            ..
        } = &goal
        else {
            unreachable!()
        };
        let complement = Proposition::ScalarIeeeFloatComparison {
            kind: kind.negated(),
            format: *format,
            left: left.clone(),
            right: right.clone(),
        };
        assert_eq!(
            super::check_predicate_denotations(&context, &negation, &[], &[])
                .unwrap()
                .goal(),
            &complement
        );
        let proof = ProofNode {
            conclusion: negation.clone(),
            rule: ProofRule::PredicateDenotation {
                premise: std::sync::Arc::new(assumption_proof(complement.clone(), 0)),
            },
        };
        crate::accept_proof_evidence(&context, &negation, &[complement], &[], &proof).unwrap();
        let truth = ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        };
        assert!(
            converted.check_proof_evidence(&context, &truth).is_err(),
            "a proof of Truth must not discharge {format:?} {kind:?}"
        );
    }
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let one = ScalarTerm::integer(integer, IntegerValue::Signed(1)).unwrap();
    let two = ScalarTerm::integer(integer, IntegerValue::Signed(2)).unwrap();
    let order = Proposition::LessThan(one, two);
    assert_eq!(
        super::check_predicate_denotations(&context, &order, &[], &[])
            .unwrap()
            .goal(),
        &Proposition::Truth,
        "a closed fixed-integer relation is still decided"
    );
}
