// Integration tests for `PredicateDenotation` conversions across booleans, fixed/unbounded
// integers, IEEE float negations, and denotation resource limits.

use std::slice::from_ref;
use std::sync::Arc;

use crate::common::*;
use proof_admission::{
    Budget, PrimitiveJudgment, ProofNode, ProofRule, check_proof_evidence, verify_bounded_theorem,
};
use semantic_vocabulary::{
    ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, IeeeFloatComparisonKind,
    IeeeFloatFormat, IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType, ValueId,
};

fn converted(conclusion: Proposition, premise: ProofNode) -> ProofNode {
    proof_of(
        conclusion,
        ProofRule::PredicateDenotation {
            premise: Arc::new(premise),
        },
    )
}

fn replay_conversion(
    subjects: &[(ValueId, ScalarType)],
    goal: &Proposition,
    premise: &Proposition,
    assumptions: &[Proposition],
) -> Result<proof_admission::BoundedTheorem, proof_admission::BoundedTheoremError> {
    let proof = converted(goal.clone(), assumption_proof(premise.clone(), 0));
    verify_bounded_theorem(
        subjects,
        &[],
        &[],
        goal,
        assumptions,
        &[],
        &proof,
        &mut Budget::default(),
    )
}

#[test]
fn conversion_rejects_wrong_polarity_identity_type_and_unproved_child() {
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
    let original = prop_eq(value(1), ScalarTerm::boolean(false));
    for goal in [
        prop_eq(value(1), ScalarTerm::boolean(true)),
        prop_eq(value(2), ScalarTerm::boolean(false)),
        prop_eq(value(1), typed_lit(unsigned_type(8), 0)),
    ] {
        let proof = converted(goal.clone(), assumption_proof(original.clone(), 0));
        assert!(check_proof_evidence(&context, &goal, from_ref(&original), &[], &proof).is_err());
    }
    let bad = converted(
        original.clone(),
        proof_of(
            original.clone(),
            ProofRule::Primitive(PrimitiveJudgment::Truth),
        ),
    );
    assert!(check_proof_evidence(&context, &original, &[], &[], &bad).is_err());
}

#[test]
fn same_integer_comparison_and_identity_replay_in_both_directions() {
    for integer in [
        signed_type(32),
        unsigned_type(8),
        IntegerType::address(64).unwrap(),
        IntegerType::unbounded(IntegerSign::Signed),
        IntegerType::unbounded(IntegerSign::Unsigned),
    ] {
        let carrier = ScalarType::Integer(integer);
        let ids = [1, 2, 3].map(value_id);
        let other_sign = match integer.sign() {
            IntegerSign::Unsigned => IntegerSign::Signed,
            IntegerSign::Signed => IntegerSign::Unsigned,
        };
        let other_carrier = ScalarType::Integer(integer.bits().map_or_else(
            || IntegerType::unbounded(other_sign),
            |bits| int_type(other_sign, bits),
        ));
        let other_id = value_id(4);
        let subjects = [
            (ids[0], carrier),
            (ids[1], carrier),
            (ids[2], carrier),
            (other_id, other_carrier),
        ];
        let [first, second, third] = ids.map(|id| ScalarTerm::value(id, carrier));
        let identity = Proposition::DeclarationIdentity(ClauseIdentity {
            values: [first.clone(), second.clone()]
                .map(|term| ClauseValue {
                    carrier: ClauseCarrier::Scalar(carrier),
                    operand: ClauseOperand::Scalar(term),
                })
                .into(),
            left: 0,
            right: 1,
        });
        let comparison = |right, outcome| {
            prop_eq(
                ScalarTerm::integer_equal(integer, first.clone(), right).unwrap(),
                ScalarTerm::boolean(outcome),
            )
        };
        let same = comparison(second.clone(), true);
        let Proposition::Equal(predicate, truth_term) = &same else {
            unreachable!()
        };
        let reversed = prop_eq(truth_term.clone(), predicate.clone());
        for (goal, premise) in [
            (&identity, &same),
            (&same, &identity),
            (&identity, &reversed),
            (&reversed, &identity),
        ] {
            let result = replay_conversion(&subjects, goal, premise, from_ref(premise));
            if integer.is_address() {
                assert!(result.is_err());
            } else {
                result.expect("the receiving kernel must check the proof over both bound subjects");
            }
            assert!(replay_conversion(&subjects, goal, premise, &[]).is_err());
        }
        if !integer.is_address() {
            let numeric = prop_eq(first.clone(), second.clone());
            replay_conversion(&subjects, &same, &numeric, from_ref(&numeric))
                .expect("numeric equality proves comparison");
            replay_conversion(&subjects, &numeric, &same, from_ref(&same))
                .expect("comparison proves numeric equality");
            let one = typed_lit(integer, 1);
            let with_literal = comparison(one.clone(), true);
            let numeric_literal = prop_eq(first.clone(), one);
            replay_conversion(
                &subjects,
                &numeric_literal,
                &with_literal,
                from_ref(&with_literal),
            )
            .expect("comparison preserves the exact literal value");
            replay_conversion(
                &subjects,
                &with_literal,
                &numeric_literal,
                from_ref(&numeric_literal),
            )
            .expect("canonical numeric equality proves the original comparison");
            let mixed = comparison(ScalarTerm::value(other_id, other_carrier), true);
            assert!(replay_conversion(&subjects, &identity, &mixed, from_ref(&mixed)).is_err());
            assert!(replay_conversion(&subjects, &mixed, &identity, from_ref(&identity)).is_err());
        }
        for other in [comparison(third, true), comparison(second, false)] {
            assert!(replay_conversion(&subjects, &identity, &other, from_ref(&other)).is_err());
            assert!(replay_conversion(&subjects, &other, &identity, from_ref(&identity)).is_err());
        }
    }
}

#[test]
fn unbounded_identity_proof_evidence_replays_at_the_original_sign_and_magnitude() {
    let id = value_id(1);
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = IntegerType::unbounded(sign);
        let scalar = ScalarType::Integer(integer);
        let subject = ScalarTerm::value(id, scalar);
        let literal = |high| {
            ScalarTerm::integer_literal(
                integer,
                bignum::BigInt::from_canonical_words(false, vec![0, 0, high]).unwrap(),
            )
            .unwrap()
        };
        let same = |right: ScalarTerm| {
            Proposition::DeclarationIdentity(ClauseIdentity {
                values: [subject.clone(), right]
                    .map(|term| ClauseValue {
                        carrier: ClauseCarrier::Scalar(scalar),
                        operand: ClauseOperand::Scalar(term),
                    })
                    .into(),
                left: 0,
                right: 1,
            })
        };
        let equals = |right| {
            prop_eq(
                ScalarTerm::integer_equal(integer, subject.clone(), right).unwrap(),
                ScalarTerm::boolean(true),
            )
        };
        let numeric = |right| prop_eq(subject.clone(), right);
        for (given, owed, changed) in [
            (equals(literal(1)), numeric(literal(1)), numeric(literal(2))),
            (numeric(literal(1)), equals(literal(1)), equals(literal(2))),
            (equals(literal(1)), same(literal(1)), same(literal(2))),
            (same(literal(1)), equals(literal(1)), equals(literal(2))),
        ] {
            replay_conversion(&[(id, scalar)], &owed, &given, from_ref(&given))
                .expect("the verifier must abstract the original typed operand");
            assert!(
                replay_conversion(&[(id, scalar)], &changed, &given, from_ref(&given)).is_err()
            );
        }
    }
}

#[test]
fn conversion_cannot_bypass_denotation_resource_limits() {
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
    let mut term = value(1);
    for _ in 0..65 {
        term = bool_not(term);
    }
    let deep = prop_eq(term.clone(), term);
    let proof = converted(deep.clone(), assumption_proof(deep.clone(), 0));
    assert!(check_proof_evidence(&context, &deep, from_ref(&deep), &[], &proof).is_err());
}

#[test]
fn ieee_float_comparison_negation_converts_both_directions_without_rule_assumptions() {
    use IeeeFloatComparisonKind as Kind;

    let kinds = [
        Kind::Equal,
        Kind::NotEqual,
        Kind::LessThan,
        Kind::LessOrEqual,
        Kind::NotLessThan,
        Kind::NotLessOrEqual,
    ];
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let scalar = ScalarType::IeeeFloat(format);
        let subjects = [(value_id(1), scalar), (value_id(2), scalar)];
        let left = float_var(1, format);
        let right = float_var(2, format);
        let cmp =
            |kind, lhs: &ScalarTerm, rhs: &ScalarTerm| Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: lhs.clone(),
                right: rhs.clone(),
            };
        let replay = |goal: &Proposition, premise: &Proposition| {
            replay_conversion(&subjects, goal, premise, from_ref(premise))
        };
        for kind in kinds {
            let positive = cmp(kind, &left, &right);
            let complement = cmp(kind.negated(), &left, &right);
            let negation = implication(positive.clone(), Proposition::Falsehood);
            replay(&negation, &complement)
                .expect("complement proves negated IEEE comparison without rule assumptions");
            replay(&complement, &negation)
                .expect("negated IEEE comparison proves complement without rule assumptions");
            assert!(
                replay(&complement, &positive).is_err(),
                "positive comparison must not prove its complement"
            );
            assert!(
                replay(&negation, &positive).is_err(),
                "positive comparison must not prove its own negation"
            );
            let unrelated_kind = match kind {
                Kind::Equal | Kind::NotEqual => Kind::LessThan,
                _ => Kind::Equal,
            };
            let unrelated_negation =
                implication(cmp(unrelated_kind, &left, &right), Proposition::Falsehood);
            assert!(
                replay(&unrelated_negation, &complement).is_err(),
                "complement must not prove negation of a different comparison kind"
            );
        }
        let lt_swapped_neg =
            implication(cmp(Kind::LessThan, &right, &left), Proposition::Falsehood);
        assert!(
            replay(&cmp(Kind::NotLessThan, &left, &right), &lt_swapped_neg).is_err(),
            "swapped operands must not prove non-symmetric complement"
        );
    }
}
