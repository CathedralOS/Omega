// Unit tests for value-equality substitution, budget charging, cycle rejection, and IEEE predicate preservation.

use std::slice::from_ref;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IeeeFloatComparisonKind as Kind, IeeeFloatValue,
    IntegerMathTerm, IntegerType, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralFieldId, StructuralPlaceKind,
};

use super::{
    CheckedPredicateDenotations, CheckedValueEquations, PredicateDenotationError,
    check_predicate_denotations, check_predicate_denotations_with_value_equalities,
    check_value_equality_denotation, check_value_equality_substitution,
};
use crate::proof::assumption_proof;
use crate::test_dsl::{
    axiom_arc, bool_not, bool_var, conjunction, disjunction, exact_add, implication, int_context,
    int_le_term, int_lt_term, int_var, math_add, math_embed, math_eq, math_le, math_lt,
    math_signed, math_unsigned, math_var, predicate_denotation_proof, proof_of, prop_eq, prop_le,
    prop_lt, saturating_add, signed_lit, signed_type, transport_proof, truth_proof, typed_context,
    unsigned_lit, unsigned_type, value_id, wrapping_add,
};
use crate::{PrimitiveJudgment, ProofNode, ProofRule};

fn signed32() -> IntegerType {
    signed_type(32)
}

fn value(identity: u64) -> ScalarTerm {
    int_var(identity, signed32())
}

fn literal(integer: i128) -> ScalarTerm {
    signed_lit(signed32(), integer)
}

fn sum(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    wrapping_add(signed32(), left, right)
}

fn fixture() -> (PropositionContext, Proposition, Vec<Proposition>) {
    let integer_type = signed32();
    let context = typed_context(&[
        (1, ScalarType::Integer(integer_type)),
        (2, ScalarType::Integer(integer_type)),
        (3, ScalarType::Integer(integer_type)),
        (4, ScalarType::Integer(integer_type)),
        (
            5,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);
    let condition = bool_var(5);
    let goal = prop_eq(
        ScalarTerm::Boolean(true),
        int_le_term(integer_type, value(2), sum(value(1), literal(1))),
    );
    let axioms = vec![
        prop_eq(value(3), literal(1)),
        prop_eq(value(4), sum(value(1), value(3))),
        prop_eq(
            condition.clone(),
            int_le_term(integer_type, value(2), value(4)),
        ),
        prop_le(value(2), value(4)),
        prop_eq(condition, ScalarTerm::Boolean(true)),
    ];
    (context, goal, axioms)
}

fn citation(checked: &CheckedPredicateDenotations<'_>, index: usize) -> ProofNode {
    proof_of(checked.goal().clone(), ProofRule::SemanticAxiom { index })
}

#[test]
fn projected_float_bits_fold_equally_inside_a_value_definition() {
    use IeeeFloatValue::{Binary32, Binary64};

    for float_lit in [Binary32(0x80000000), Binary64(0xfff8000000000042)] {
        let format = float_lit.format();
        let float_type = ScalarType::IeeeFloat(format);
        let bits_type = ScalarType::Integer(format.bits_type());
        let context = typed_context(&[(1, float_type), (2, bits_type)]);
        let source = ScalarTerm::value(value_id(1), float_type);
        let read = ScalarTerm::value(value_id(2), bits_type);
        let projection = ScalarTerm::ieee_float_bits(format, source.clone()).unwrap();
        let literal_term = ScalarTerm::IeeeFloatLiteral(float_lit);
        let expected = ScalarTerm::ieee_float_bits(format, literal_term.clone()).unwrap();
        let binding = prop_eq(source, literal_term);
        let definition = prop_eq(read.clone(), projection.clone());
        let goal = prop_eq(read, expected.clone());
        let direct = prop_eq(projection, expected.clone());

        assert_eq!(
            check_value_equality_substitution(&context, &goal, [&definition]).unwrap(),
            direct
        );
        let folded = check_value_equality_substitution(&context, &direct, [&binding]).unwrap();
        assert_eq!(folded, prop_eq(expected.clone(), expected));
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
    let context = typed_context(&[
        (
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);
    let first = bool_var(1);
    let definition = bool_not(bool_var(2));
    let equation = prop_eq(first.clone(), definition.clone());
    let original = prop_eq(first, ScalarTerm::Boolean(true));
    let substituted = check_value_equality_substitution(&context, &original, [&equation]).unwrap();
    assert_eq!(substituted, prop_eq(definition, ScalarTerm::Boolean(true)));
    assert_ne!(
        substituted,
        check_value_equality_denotation(&context, &original, [&equation]).unwrap()
    );
}

#[test]
fn checked_equations_retain_their_order_and_charge_the_full_roster_to_each_query() {
    let context = typed_context(&[(
        1,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    )]);
    let variable = bool_var(1);
    let true_equation = prop_eq(variable.clone(), ScalarTerm::Boolean(true));
    let false_equation = prop_eq(variable, ScalarTerm::Boolean(false));
    let true_first =
        CheckedValueEquations::check(&context, [&true_equation, &false_equation]).unwrap();
    let false_first =
        CheckedValueEquations::check(&context, [&false_equation, &true_equation]).unwrap();
    assert_eq!(
        true_first.denotation(&true_equation),
        Ok(Proposition::Truth)
    );
    assert_eq!(
        false_first.denotation(&true_equation),
        Ok(Proposition::Falsehood)
    );
    assert_eq!(
        true_first.denotation(&false_equation),
        Ok(Proposition::Falsehood)
    );

    // The equations fit by themselves. Adding even a small goal or its
    // transported form exceeds the shared limit, including on a later use.
    let equations = vec![&true_equation; 1365];
    let checked = CheckedValueEquations::check(&context, equations.iter().copied()).unwrap();
    let malformed = conjunction([Proposition::Truth]);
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
    let context = int_context(16, signed32());
    let mut equations = vec![prop_eq(value(1), literal(1))];
    for raw in 2..=15 {
        equations.push(prop_eq(
            value(raw),
            exact_add(signed32(), value(raw - 1), value(raw - 1)),
        ));
    }
    assert_eq!(
        check_value_equality_substitution(&context, &prop_eq(value(16), value(15)), &equations),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    );
}

#[test]
fn missing_definitions_or_changed_literal_policy_and_order_cannot_prove_the_guard() {
    for mutation in ["constant", "operation", "literal", "policy", "order"] {
        let (context, goal, mut axioms) = fixture();
        match mutation {
            "constant" => axioms[0] = Proposition::Truth,
            "operation" => axioms[1] = Proposition::Truth,
            "literal" => axioms[0] = prop_eq(value(3), literal(2)),
            "policy" => axioms[1] = prop_eq(value(4), exact_add(signed32(), value(1), value(3))),
            "order" => axioms[1] = prop_eq(value(4), sum(value(3), value(1))),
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
            "conjunction" => axioms[0] = conjunction([definition, Proposition::Truth]),
            "disjunction" => axioms[0] = disjunction([definition, Proposition::Truth]),
            "implication" => axioms[0] = implication(Proposition::Falsehood, definition),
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
    let goal = prop_eq(value(3), literal(1));
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &[]).unwrap();
    assert!(
        checked
            .check_proof_evidence(
                &context,
                &proof_of(
                    checked.goal().clone(),
                    ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                ),
            )
            .is_err(),
        "the goal cannot establish its own equality"
    );
}

#[test]
fn wrong_carrier_and_changed_replay_context_reject() {
    let (context, goal, mut axioms) = fixture();
    axioms[0] = prop_eq(value(3), unsigned_lit(unsigned_type(32), 1));
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms),
        Err(PredicateDenotationError::Malformed(_))
    ));
    let (context, goal, axioms) = fixture();
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms).unwrap();
    let changed = PropositionContext::from_value_types((1..=5).map(|identity| {
        (
            value_id(identity),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }))
    .unwrap();
    assert!(matches!(
        checked.check_proof_evidence(&changed, &citation(&checked, 3)),
        Err(PredicateDenotationError::Malformed(_))
    ));
}

#[test]
fn cyclic_definitions_reject_but_shared_acyclic_aliases_preserve_identity() {
    let (context, goal, mut axioms) = fixture();
    axioms[0] = prop_eq(value(3), value(4));
    axioms[1] = prop_eq(value(4), value(3));
    assert!(matches!(
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms),
        Err(PredicateDenotationError::CyclicValueEquality)
    ));
    let goal = prop_eq(value(4), sum(value(1), value(1)));
    let axioms = [
        prop_eq(value(3), value(1)),
        prop_eq(value(4), sum(value(3), value(3))),
    ];
    let checked =
        check_predicate_denotations_with_value_equalities(&context, &goal, &[], &axioms).unwrap();
    checked
        .check_proof_evidence(
            &context,
            &proof_of(
                checked.goal().clone(),
                ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
            ),
        )
        .unwrap();
}

#[test]
fn shared_budget_bounds_input_depth_and_repeated_dag_expansion() {
    let context = int_context(16, signed32());
    let goal = prop_eq(value(16), literal(1));
    let axioms: Vec<_> = (2..=16)
        .map(|identity| {
            prop_eq(
                value(identity),
                sum(value(identity - 1), value(identity - 1)),
            )
        })
        .collect();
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
            &prop_eq(value(2), deep),
            &[],
            &[]
        ),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));
}

#[test]
fn mixed_integer_predicate_denotation_keeps_exact_value_carriers() {
    let signed = signed32();
    let unsigned = unsigned_type(64);
    let context = typed_context(&[
        (1, ScalarType::Integer(signed)),
        (2, ScalarType::Integer(unsigned)),
    ]);
    let goal = prop_eq(
        int_lt_term(signed, int_var(1, signed), int_var(2, unsigned)),
        ScalarTerm::Boolean(true),
    );
    let denotation = check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
    assert_eq!(
        denotation.goal(),
        &math_lt(math_var(1, signed), math_var(2, unsigned))
    );
    let proof = assumption_proof(denotation.goal().clone(), 0);
    let denotation = check_predicate_denotations(&context, &goal, from_ref(&goal), &[]).unwrap();
    denotation.check_proof_evidence(&context, &proof).unwrap();
}

#[test]
fn mixed_math_guard_substitutes_cited_fields_without_a_common_finite_carrier() {
    let signed = signed32();
    let unsigned = unsigned_type(64);
    let context = PropositionContext::from_value_types_and_places(
        [
            (value_id(1), ScalarType::Integer(signed)),
            (value_id(2), ScalarType::Integer(unsigned)),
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
    let right = int_var(2, unsigned);
    let guard = math_lt(math_var(1, signed), math_var(2, unsigned));
    for bound in [12, u64::MAX as u128] {
        let equations = [
            prop_eq(value(1), field.clone()),
            prop_eq(right.clone(), unsigned_lit(unsigned, bound)),
        ];
        let denotation = check_value_equality_denotation(&context, &guard, &equations).unwrap();
        assert_eq!(
            denotation,
            math_lt(math_embed(field.clone()), math_unsigned(bound))
        );
        assert_ne!(
            check_value_equality_denotation(&context, &guard, &equations[..1]).unwrap(),
            denotation
        );
    }
}

#[test]
fn concatenated_live_length_sum_uses_only_cited_integer_equations() {
    let (context, _, _) = fixture();
    let embedded = |identity| math_var(identity, signed32());
    let goal = math_le(math_add(embedded(1), embedded(2)), math_signed(8));
    let equations = [prop_eq(value(1), literal(3)), prop_eq(value(2), literal(4))];
    let expected = math_le(math_add(math_signed(3), math_signed(4)), math_signed(8));
    assert_eq!(
        check_value_equality_denotation(&context, &goal, &equations).unwrap(),
        expected
    );
    assert_ne!(
        check_value_equality_denotation(&context, &goal, &equations[..1]).unwrap(),
        expected
    );

    let nested = [
        prop_eq(value(1), exact_add(signed32(), value(3), literal(1))),
        prop_eq(value(3), literal(2)),
        equations[1].clone(),
    ];
    let transported = check_value_equality_denotation(&context, &goal, &nested).unwrap();
    let expected_nested = math_le(
        math_add(math_add(math_signed(2), math_signed(1)), math_signed(4)),
        math_signed(8),
    );
    assert_eq!(transported, expected_nested);
    crate::decide_primitive(
        &context,
        &transported,
        PrimitiveJudgment::ClosedIntegerRelation,
    )
    .unwrap();

    let wrapped = [
        prop_eq(value(1), sum(value(3), literal(1))),
        equations[1].clone(),
    ];
    let transported = check_value_equality_denotation(&context, &goal, &wrapped).unwrap();
    let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Add(left, _), _) = &transported else {
        panic!("exact mathematical sum")
    };
    assert_eq!(**left, math_embed(sum(value(3), literal(1))));
}

#[test]
fn mathematical_equality_keeps_canonical_order_after_exact_value_substitution() {
    let (context, _, _) = fixture();
    let math_v = |identity| math_var(identity, signed32());
    let original = math_eq(math_v(1), math_v(4));
    let expected = math_eq(math_v(4), math_add(math_v(2), math_v(3)));
    let exact = prop_eq(value(1), exact_add(signed32(), value(2), value(3)));
    assert_eq!(
        check_value_equality_denotation(&context, &original, [&exact]).unwrap(),
        expected
    );
    let transport = |equation: &Proposition| {
        transport_proof(
            expected.clone(),
            assumption_proof(original.clone(), 0),
            vec![axiom_arc(equation.clone(), 0)],
        )
    };
    crate::accept_proof_evidence(
        &context,
        &expected,
        from_ref(&original),
        from_ref(&exact),
        &transport(&exact),
    )
    .expect("canonical equality transport retains its exact input equation");
    for changed in [
        prop_eq(value(1), literal(7)),
        prop_eq(value(1), wrapping_add(signed32(), value(2), value(3))),
    ] {
        assert!(
            crate::accept_proof_evidence(
                &context,
                &expected,
                from_ref(&original),
                from_ref(&changed),
                &transport(&changed)
            )
            .is_err()
        );
    }
    assert_ne!(
        check_value_equality_denotation(&context, &original, [&prop_eq(value(2), literal(0))])
            .unwrap(),
        expected
    );
}

#[test]
fn mathematical_leaf_order_expands_only_cited_exact_scalar_definitions() {
    let (context, _, _) = fixture();
    let math_v = |identity| math_var(identity, signed32());
    let original = math_le(math_v(1), math_signed(100));
    let expected = math_le(math_add(math_v(2), math_v(3)), math_signed(100));
    let exact = prop_eq(value(1), exact_add(signed32(), value(2), value(3)));
    assert_eq!(
        check_value_equality_denotation(&context, &original, [&exact]).unwrap(),
        expected
    );
    let transport = |equation: &Proposition| {
        transport_proof(
            expected.clone(),
            assumption_proof(original.clone(), 0),
            vec![axiom_arc(equation.clone(), 0)],
        )
    };
    crate::accept_proof_evidence(
        &context,
        &expected,
        from_ref(&original),
        from_ref(&exact),
        &transport(&exact),
    )
    .expect("exact scalar definition and mathematical order share checked denotation");
    for changed in [
        prop_eq(value(1), exact_add(signed32(), value(2), value(4))),
        prop_eq(value(1), wrapping_add(signed32(), value(2), value(3))),
        prop_eq(value(1), saturating_add(signed32(), value(2), value(3))),
    ] {
        assert_ne!(
            check_value_equality_denotation(&context, &original, [&changed]).unwrap(),
            expected
        );
        assert!(
            crate::accept_proof_evidence(
                &context,
                &expected,
                from_ref(&original),
                from_ref(&changed),
                &transport(&changed)
            )
            .is_err()
        );
    }
    assert!(
        crate::accept_proof_evidence(
            &context,
            &expected,
            from_ref(&original),
            &[],
            &transport(&exact)
        )
        .is_err()
    );
}

#[test]
fn literal_ieee_comparison_keeps_its_predicate_without_deciding_truth() {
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
            left: left.clone(),
            right: right.clone(),
        };
        let converted = check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
        assert_eq!(
            converted.goal(),
            &goal,
            "{format:?} {kind:?} keeps its exact predicate"
        );
        let negation = implication(goal.clone(), Proposition::Falsehood);
        let complement = Proposition::ScalarIeeeFloatComparison {
            kind: kind.negated(),
            format,
            left,
            right,
        };
        assert_eq!(
            check_predicate_denotations(&context, &negation, &[], &[])
                .unwrap()
                .goal(),
            &complement
        );
        let proof =
            predicate_denotation_proof(negation.clone(), assumption_proof(complement.clone(), 0));
        crate::accept_proof_evidence(&context, &negation, &[complement], &[], &proof).unwrap();
        assert!(
            converted
                .check_proof_evidence(&context, &truth_proof())
                .is_err(),
            "a proof of Truth must not discharge {format:?} {kind:?}"
        );
    }
    let order = prop_lt(literal(1), literal(2));
    assert_eq!(
        check_predicate_denotations(&context, &order, &[], &[])
            .unwrap()
            .goal(),
        &Proposition::Truth,
        "a closed fixed-integer relation is still decided"
    );
}
