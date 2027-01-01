// Integration tests for `check_predicate_denotations`, validating structural identity,
// exact IEEE bit identity, boolean truth preservation, and resource limits.

use crate::common::*;
use proof_admission::{PredicateDenotationError, ProofNode, check_predicate_denotations};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue,
    IeeeFloatComparisonKind as Kind, IeeeFloatFormat, IeeeFloatStructuralField, IeeeFloatValue,
    IntegerValue, Proposition, PropositionContext, ScalarTerm, ScalarType, StructuralCaseSubject,
    StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
};

fn boolean_context() -> PropositionContext {
    typed_context(&[
        (
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
}

fn observe(term: ScalarTerm, positive: bool) -> Proposition {
    prop_eq(term, ScalarTerm::Boolean(positive))
}

fn citation(goal: &Proposition, semantic: bool) -> ProofNode {
    if semantic {
        axiom_proof(goal.clone(), 0)
    } else {
        assumption_proof(goal.clone(), 0)
    }
}

#[test]
fn data_identity_is_reflexive_but_distinct_subjects_need_a_premise() {
    let left_root = place_id(1);
    let right_root = place_id(2);
    let context = PropositionContext::from_value_types_and_places(
        [],
        [
            (left_root, StructuralPlaceKind::Parameter { position: 0 }),
            (right_root, StructuralPlaceKind::Parameter { position: 1 }),
        ],
    )
    .unwrap();
    let carrier = ClauseCarrier::Structural(StructuralTypeId::new(1).unwrap());
    let input = |root| ClauseValue {
        carrier,
        operand: ClauseOperand::Input(StructuralCaseSubject::new(root, Vec::new())),
    };
    let identity = |values, right| {
        Proposition::DeclarationIdentity(ClauseIdentity {
            values,
            left: 0,
            right,
        })
    };

    let reflexive = identity(vec![input(left_root)], 0);
    let checked = check_predicate_denotations(&context, &reflexive, &[], &[]).unwrap();
    assert_eq!(checked.goal(), &Proposition::Truth);
    checked
        .check_proof_evidence(&context, &truth_proof())
        .unwrap();

    let distinct = identity(vec![input(left_root), input(right_root)], 1);
    let checked = check_predicate_denotations(&context, &distinct, &[], &[]).unwrap();
    assert_eq!(checked.goal(), &distinct);
    assert!(
        checked
            .check_proof_evidence(&context, &citation(&distinct, false))
            .is_err()
    );
    let checked =
        check_predicate_denotations(&context, &distinct, std::slice::from_ref(&distinct), &[])
            .unwrap();
    checked
        .check_proof_evidence(&context, &citation(&distinct, false))
        .unwrap();
}

#[test]
fn raw_float_identity_denotes_equality_of_exact_bits() {
    let identity = |left: u64, right: u64| {
        let entry = |bits| ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            operand: ClauseOperand::Scalar(ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(
                bits,
            ))),
        };
        Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![entry(left), entry(right)],
            left: 0,
            right: 1,
        })
    };
    let nan = 0x7ff8_0000_0000_0001;
    let empty = PropositionContext::default();
    for (left, right, denotation) in [
        (nan, nan, Proposition::Truth),
        (nan, 0x7ff8_0000_0000_0002, Proposition::Falsehood),
        (0, 0x8000_0000_0000_0000, Proposition::Falsehood),
    ] {
        let goal = identity(left, right);
        let checked = check_predicate_denotations(&empty, &goal, &[], &[]).unwrap();
        assert_eq!(checked.goal(), &denotation, "{left:#x} {right:#x}");
    }
}

#[test]
fn closed_ieee_order_preserves_nan_signed_zero_and_format() {
    let empty = PropositionContext::default();
    for (left_f32, right_f32, left_f64, right_f64) in [
        (0x8000_0000, 0, 0x8000_0000_0000_0000, 0),
        (0x7fc0_0001, 0, 0x7ff8_0000_0000_0001, 0),
        (
            0xff80_0000,
            0x7f80_0000,
            0xfff0_0000_0000_0000,
            0x7ff0_0000_0000_0000,
        ),
        (0xbf80_0000, 0, 0xbff0_0000_0000_0000, 0),
        (0x0000_0001, 0, 0x0000_0000_0000_0001, 0),
    ] {
        for (left, right) in [
            (
                IeeeFloatValue::Binary32(left_f32),
                IeeeFloatValue::Binary32(right_f32),
            ),
            (
                IeeeFloatValue::Binary64(left_f64),
                IeeeFloatValue::Binary64(right_f64),
            ),
        ] {
            let format = left.format();
            for kind in [
                Kind::Equal,
                Kind::NotEqual,
                Kind::LessThan,
                Kind::LessOrEqual,
                Kind::NotLessThan,
                Kind::NotLessOrEqual,
            ] {
                let mut left_term = ScalarTerm::IeeeFloatLiteral(left);
                let mut right_term = ScalarTerm::IeeeFloatLiteral(right);
                if kind.is_symmetric() && left_term > right_term {
                    std::mem::swap(&mut left_term, &mut right_term);
                }
                let goal = Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left: left_term,
                    right: right_term,
                };
                let converted = check_predicate_denotations(&empty, &goal, &[], &[]).unwrap();
                assert_eq!(
                    converted.goal(),
                    &goal,
                    "{format:?} {kind:?} must stay a scalar IEEE comparison"
                );
                assert!(
                    !matches!(
                        converted.goal(),
                        Proposition::Truth | Proposition::Falsehood
                    ),
                    "{format:?} {kind:?}"
                );
            }
        }
    }
    let subject = float_var(1, IeeeFloatFormat::Binary64);
    let goal = Proposition::ScalarIeeeFloatComparison {
        kind: Kind::Equal,
        format: IeeeFloatFormat::Binary64,
        left: subject.clone(),
        right: subject,
    };
    let context = typed_context(&[(1, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64))]);
    assert_eq!(
        check_predicate_denotations(&context, &goal, &[], &[])
            .unwrap()
            .goal(),
        &goal,
        "unknown IEEE values are not reflexive"
    );
}

#[test]
fn nonliteral_boolean_equality_never_asserts_either_operand() {
    let context = boolean_context();
    let term = bool_eq(value(1), value(2));
    let goal = observe(term.clone(), true);
    let requirements = [prop_eq(value(1), value(2))];
    let checked = check_predicate_denotations(&context, &goal, &requirements, &[]).unwrap();
    checked
        .check_proof_evidence(&context, &citation(checked.goal(), false))
        .unwrap();

    let truth_goal = observe(value(1), true);
    let equal_only = [goal];
    let checked = check_predicate_denotations(&context, &truth_goal, &equal_only, &[]).unwrap();
    assert!(
        checked
            .check_proof_evidence(&context, &citation(checked.goal(), false))
            .is_err()
    );

    let unequal = observe(term, false);
    let checked = check_predicate_denotations(&context, &unequal, &requirements, &[]).unwrap();
    assert!(matches!(checked.goal(), Proposition::Disjunction(_)));
    assert!(
        checked
            .check_proof_evidence(&context, &citation(checked.goal(), false))
            .is_err()
    );
}

#[test]
fn normalization_does_not_hide_malformed_operand_types_or_context_changes() {
    let context = boolean_context();
    let integer_type = unsigned_type(8);
    let malformed = observe(bool_not(int_var(1, integer_type)), true);
    assert!(matches!(
        check_predicate_denotations(&context, &malformed, &[], &[]),
        Err(PredicateDenotationError::Malformed(_))
    ));

    let reflexive = prop_eq(value(1), value(1));
    let checked = check_predicate_denotations(&context, &reflexive, &[], &[]).unwrap();
    let proof = truth_proof();
    checked.check_proof_evidence(&context, &proof).unwrap();
    let changed = int_context(&[1], integer_type);
    assert!(checked.check_proof_evidence(&changed, &proof).is_err());
    assert!(
        checked
            .check_proof_evidence(&PropositionContext::default(), &proof)
            .is_err()
    );
}

#[test]
fn conjunction_conversion_preserves_falsehood_and_exact_premise_order() {
    let context = boolean_context();
    let goal = conjunction([observe(value(1), false), observe(value(2), true)]);
    let requirements = [conjunction([
        observe(bool_not(value(1)), true),
        observe(value(2), true),
    ])];
    let checked = check_predicate_denotations(&context, &goal, &requirements, &[]).unwrap();
    checked
        .check_proof_evidence(&context, &citation(checked.goal(), false))
        .unwrap();

    let false_goal = conjunction([goal, Proposition::Falsehood]);
    let checked = check_predicate_denotations(&context, &false_goal, &requirements, &[]).unwrap();
    assert_eq!(checked.goal(), &Proposition::Falsehood);
    assert!(
        checked
            .check_proof_evidence(&context, &citation(checked.goal(), false))
            .is_err()
    );
}

#[test]
fn conversion_bounds_input_depth_total_premises_and_boolean_expansion() {
    let context = boolean_context();
    let mut deep = value(1);
    for _ in 0..64 {
        deep = bool_not(deep);
    }
    assert!(matches!(
        check_predicate_denotations(&context, &observe(deep, true), &[], &[]),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));

    let premises = vec![Proposition::Truth; 2500];
    assert!(matches!(
        check_predicate_denotations(&context, &Proposition::Truth, &premises, &premises),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));

    let mut expanding = value(1);
    for _ in 0..14 {
        expanding = bool_eq(expanding, value(2));
    }
    assert!(matches!(
        check_predicate_denotations(&context, &observe(expanding, true), &[], &[]),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    ));
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TestValue {
    Boolean(bool),
    Signed(i128),
    Unsigned(u128),
}

fn evaluate_term(term: &ScalarTerm, values: &[TestValue; 2]) -> TestValue {
    let as_bool = |value| match value {
        TestValue::Boolean(boolean) => boolean,
        _ => panic!("non-Boolean test operand"),
    };
    match term {
        ScalarTerm::Value { id, .. } => match id.get() {
            1 => values[0],
            2 => values[1],
            _ => panic!("unknown test value"),
        },
        ScalarTerm::Boolean(boolean) => TestValue::Boolean(*boolean),
        ScalarTerm::Integer {
            value: IntegerValue::Signed(number),
            ..
        } => TestValue::Signed(*number),
        ScalarTerm::Integer {
            value: IntegerValue::Unsigned(number),
            ..
        } => TestValue::Unsigned(*number),
        ScalarTerm::BooleanNot { operand } => {
            TestValue::Boolean(!as_bool(evaluate_term(operand, values)))
        }
        ScalarTerm::BooleanEqual { left, right } | ScalarTerm::IntegerEqual { left, right, .. } => {
            TestValue::Boolean(evaluate_term(left, values) == evaluate_term(right, values))
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => TestValue::Boolean(
            compare_test_values(evaluate_term(left, values), evaluate_term(right, values)).is_lt(),
        ),
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => TestValue::Boolean(
            !compare_test_values(evaluate_term(left, values), evaluate_term(right, values)).is_gt(),
        ),
        _ => panic!("test evaluator does not interpret unrelated terms"),
    }
}

fn compare_test_values(left: TestValue, right: TestValue) -> std::cmp::Ordering {
    match (left, right) {
        (TestValue::Signed(left), TestValue::Signed(right)) => left.cmp(&right),
        (TestValue::Unsigned(left), TestValue::Unsigned(right)) => left.cmp(&right),
        _ => panic!("test comparison requires same integer carriers"),
    }
}

fn evaluate_proposition(proposition: &Proposition, values: &[TestValue; 2]) -> bool {
    match proposition {
        Proposition::Truth => true,
        Proposition::Falsehood => false,
        Proposition::Equal(left, right) => {
            evaluate_term(left, values) == evaluate_term(right, values)
        }
        Proposition::LessThan(left, right) => {
            compare_test_values(evaluate_term(left, values), evaluate_term(right, values)).is_lt()
        }
        Proposition::LessOrEqual(left, right) => {
            !compare_test_values(evaluate_term(left, values), evaluate_term(right, values)).is_gt()
        }
        Proposition::Conjunction(children) => children
            .iter()
            .all(|child| evaluate_proposition(child, values)),
        Proposition::Disjunction(children) => children
            .iter()
            .any(|child| evaluate_proposition(child, values)),
        Proposition::Implication {
            premise,
            conclusion,
        } => !evaluate_proposition(premise, values) || evaluate_proposition(conclusion, values),
        _ => panic!("test evaluator must not assign meanings to opaque atoms"),
    }
}

#[test]
fn all_small_boolean_expressions_preserve_truth_under_every_assignment() {
    let atoms = vec![
        ScalarTerm::Boolean(false),
        ScalarTerm::Boolean(true),
        value(1),
        value(2),
    ];
    let extend = |expressions: &[ScalarTerm]| {
        let mut output = expressions.to_vec();
        for left in expressions {
            output.push(bool_not(left.clone()));
            for right in expressions {
                output.push(bool_eq(left.clone(), right.clone()));
            }
        }
        output
    };
    let expressions = extend(&extend(&atoms));
    assert_eq!(expressions.len(), 624);
    let context = boolean_context();
    for expression in expressions {
        for positive in [false, true] {
            for reversed in [false, true] {
                let goal = if reversed {
                    prop_eq(ScalarTerm::Boolean(positive), expression.clone())
                } else {
                    observe(expression.clone(), positive)
                };
                let checked = check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
                for first in [false, true] {
                    for second in [false, true] {
                        let values = [TestValue::Boolean(first), TestValue::Boolean(second)];
                        assert_eq!(
                            evaluate_proposition(&goal, &values),
                            evaluate_proposition(checked.goal(), &values),
                            "{goal:?} under {values:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn ieee_and_mathematical_integer_atoms_are_preserved_without_new_laws() {
    let root = place_id(1);
    let integer_type = signed_type(64);
    let context = PropositionContext::from_value_types_and_places(
        [(value_id(1), ScalarType::Integer(integer_type))],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let field = IeeeFloatStructuralField::new(
        root,
        vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )],
    )
    .unwrap();
    let subject = math_var(1, integer_type);
    let mut terms = [subject.clone(), math_lit(IntegerValue::Signed(0))];
    terms.sort();
    let mut atoms = vec![
        Proposition::IntegerMathEqual(terms[0].clone(), terms[1].clone()),
        Proposition::IntegerMathLessThan(subject.clone(), terms[0].clone()),
        math_le(subject, terms[1].clone()),
    ];
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        for kind in [Kind::Equal, Kind::NotEqual] {
            // Even comparing the exact same IEEE leaf must not become Truth.
            atoms.push(Proposition::IeeeFloatComparison {
                kind,
                format,
                left: field.clone(),
                right: field.clone(),
            });
        }
    }
    for goal in atoms {
        let checked = check_predicate_denotations(&context, &goal, &[], &[]).unwrap();
        assert_eq!(checked.goal(), &goal);
        assert!(
            checked
                .check_proof_evidence(
                    &context,
                    &proof_of(
                        checked.goal().clone(),
                        proof_admission::ProofRule::Primitive(
                            proof_admission::PrimitiveJudgment::Truth
                        )
                    )
                )
                .is_err()
        );
        let requirements = [goal.clone()];
        let checked = check_predicate_denotations(&context, &goal, &requirements, &[]).unwrap();
        assert_eq!(checked.requirements(), &requirements);
        checked
            .check_proof_evidence(&context, &citation(checked.goal(), false))
            .unwrap();
    }
}

#[test]
fn boolean_equality_across_distinct_boolean_carriers_stays_well_typed() {
    let unsized_id = value_id(1);
    let byte_id = value_id(2);
    let bit_id = value_id(3);
    let unsized_ty = ScalarType::UnsizedBoolean;
    let byte_ty = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let bit_ty = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::new(1).unwrap());
    let context = PropositionContext::from_value_types([
        (unsized_id, unsized_ty),
        (byte_id, byte_ty),
        (bit_id, bit_ty),
    ])
    .unwrap();
    let unsized_term = ScalarTerm::value(unsized_id, unsized_ty);
    let byte_term = ScalarTerm::value(byte_id, byte_ty);
    let bit_term = ScalarTerm::value(bit_id, bit_ty);

    for (left, right) in [
        (unsized_term.clone(), byte_term.clone()),
        (bit_term.clone(), byte_term.clone()),
        (unsized_term.clone(), bit_term.clone()),
    ] {
        let wrapped = Proposition::Equal(
            left.clone(),
            bool_eq(right.clone(), ScalarTerm::Boolean(true)),
        );
        let checked_wrapped = check_predicate_denotations(&context, &wrapped, &[], &[]).unwrap();
        context
            .validate(checked_wrapped.goal())
            .expect("wrapped cross-carrier boolean equality must normalize to a valid proposition");

        let direct = observe(bool_eq(left, right), true);
        let checked_direct = check_predicate_denotations(&context, &direct, &[], &[]).unwrap();
        context
            .validate(checked_direct.goal())
            .expect("direct cross-carrier BooleanEqual must not collapse into mismatched Equal");
        assert!(
            matches!(checked_direct.goal(), Proposition::Disjunction(_)),
            "expected biconditional disjunction, got {:?}",
            checked_direct.goal()
        );
    }
}
