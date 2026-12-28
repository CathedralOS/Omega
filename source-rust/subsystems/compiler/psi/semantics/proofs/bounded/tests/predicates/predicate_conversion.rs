// Integration tests for `PredicateDenotation` conversions across booleans, fixed/unbounded
// integers, IEEE float negations, and denotation resource limits.

use crate::common::*;
use proof_admission::{PrimitiveJudgment, ProofNode, ProofRule, check_proof_evidence};
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId};
use std::slice::from_ref;

fn context() -> PropositionContext {
    PropositionContext::from_value_types(
        (1..=2).map(|identity| (ValueId::new(identity).unwrap(), ScalarType::Boolean)),
    )
    .unwrap()
}

fn converted(conclusion: Proposition, premise: ProofNode) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::PredicateDenotation {
            premise: std::sync::Arc::new(premise),
        },
    }
}

#[test]
fn conversion_rejects_wrong_polarity_identity_type_and_unproved_child() {
    let original = Proposition::Equal(value(1), ScalarTerm::boolean(false));
    for goal in [
        Proposition::Equal(value(1), ScalarTerm::boolean(true)),
        Proposition::Equal(value(2), ScalarTerm::boolean(false)),
        Proposition::Equal(
            value(1),
            ScalarTerm::integer(
                IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap(),
                semantic_vocabulary::IntegerValue::Unsigned(0),
            )
            .unwrap(),
        ),
    ] {
        let proof = converted(
            goal.clone(),
            ProofNode {
                conclusion: original.clone(),
                rule: ProofRule::Assumption { index: 0 },
            },
        );
        assert!(check_proof_evidence(&context(), &goal, from_ref(&original), &[], &proof).is_err());
    }
    let proof = converted(
        original.clone(),
        ProofNode {
            conclusion: original.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        },
    );
    assert!(check_proof_evidence(&context(), &original, &[], &[], &proof).is_err());
}

#[test]
fn same_integer_comparison_and_identity_replay_in_both_directions() {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, IntegerSign,
    };

    for integer in [
        IntegerType::new(IntegerSign::Signed, 32).unwrap(),
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
        IntegerType::address(64).unwrap(),
        IntegerType::unbounded(IntegerSign::Signed),
        IntegerType::unbounded(IntegerSign::Unsigned),
    ] {
        let carrier = ScalarType::Integer(integer);
        let ids = [1, 2, 3].map(|id| ValueId::new(id).unwrap());
        let other_sign = match integer.sign() {
            IntegerSign::Unsigned => IntegerSign::Signed,
            IntegerSign::Signed => IntegerSign::Unsigned,
        };
        let other_carrier = ScalarType::Integer(integer.bits().map_or_else(
            || IntegerType::unbounded(other_sign),
            |bits| IntegerType::new(other_sign, bits).unwrap(),
        ));
        let other_id = ValueId::new(4).unwrap();
        let subjects = [
            (ids[0], carrier),
            (ids[1], carrier),
            (ids[2], carrier),
            (other_id, other_carrier),
        ];
        let [x, y, z] = ids.map(|id| ScalarTerm::value(id, carrier));
        let identity = Proposition::DeclarationIdentity(ClauseIdentity {
            values: [x.clone(), y.clone()]
                .map(|term| ClauseValue {
                    carrier: ClauseCarrier::Scalar(carrier),
                    operand: ClauseOperand::Scalar(term),
                })
                .into(),
            left: 0,
            right: 1,
        });
        let comparison = |right, outcome| {
            Proposition::Equal(
                ScalarTerm::integer_equal(integer, x.clone(), right).unwrap(),
                ScalarTerm::boolean(outcome),
            )
        };
        let replay = |goal: &Proposition, premise: &Proposition, assumptions: &[Proposition]| {
            let proof = converted(
                goal.clone(),
                ProofNode {
                    conclusion: premise.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            );
            proof_admission::verify_bounded_theorem(
                &subjects,
                &[],
                &[],
                goal,
                assumptions,
                &[],
                &proof,
                &mut proof_admission::Budget::default(),
            )
        };
        let same = comparison(y.clone(), true);
        let Proposition::Equal(predicate, truth) = &same else {
            unreachable!()
        };
        let reversed = Proposition::Equal(truth.clone(), predicate.clone());
        for (goal, premise) in [
            (&identity, &same),
            (&same, &identity),
            (&identity, &reversed),
            (&reversed, &identity),
        ] {
            let result = replay(goal, premise, from_ref(premise));
            if integer.is_address() {
                assert!(result.is_err());
            } else {
                result.expect("the receiving kernel must check the proof over both bound subjects");
            }
            assert!(replay(goal, premise, &[]).is_err());
        }
        if !integer.is_address() {
            // Source contracts also express a true comparison as the numeric
            // equality of its operands. Its conversion must bind those same
            // operands when the receiver closes a theorem over them.
            let numeric = Proposition::Equal(x.clone(), y.clone());
            replay(&same, &numeric, from_ref(&numeric))
                .expect("numeric equality proves comparison");
            replay(&numeric, &same, from_ref(&same)).expect("comparison proves numeric equality");
            let one = ScalarTerm::integer(
                integer,
                match integer.sign() {
                    IntegerSign::Unsigned => semantic_vocabulary::IntegerValue::Unsigned(1),
                    IntegerSign::Signed => semantic_vocabulary::IntegerValue::Signed(1),
                },
            )
            .unwrap();
            let with_literal = comparison(one.clone(), true);
            let numeric_literal = Proposition::Equal(x.clone(), one);
            replay(&numeric_literal, &with_literal, from_ref(&with_literal))
                .expect("comparison preserves the exact literal value");
            replay(&with_literal, &numeric_literal, from_ref(&numeric_literal))
                .expect("canonical numeric equality proves the original comparison");
            let mixed = comparison(ScalarTerm::value(other_id, other_carrier), true);
            assert!(replay(&identity, &mixed, from_ref(&mixed)).is_err());
            assert!(replay(&mixed, &identity, from_ref(&identity)).is_err());
        }
        for other in [comparison(z, true), comparison(y, false)] {
            assert!(replay(&identity, &other, from_ref(&other)).is_err());
            assert!(replay(&other, &identity, from_ref(&identity)).is_err());
        }
    }
}

#[test]
fn unbounded_identity_proof_evidence_replays_at_the_original_sign_and_magnitude() {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, IntegerSign,
    };

    let id = ValueId::new(1).unwrap();
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = IntegerType::unbounded(sign);
        let scalar = ScalarType::Integer(integer);
        let predicate_term = ScalarTerm::value(id, scalar);
        let literal = |high| {
            ScalarTerm::integer_literal(
                integer,
                bignum::BigInt::from_canonical_words(false, vec![0, 0, high]).unwrap(),
            )
            .unwrap()
        };
        let same = |right: ScalarTerm| {
            Proposition::DeclarationIdentity(ClauseIdentity {
                values: [predicate_term.clone(), right]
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
            Proposition::Equal(
                ScalarTerm::integer_equal(integer, predicate_term.clone(), right).unwrap(),
                ScalarTerm::boolean(true),
            )
        };
        let replay = |owed: &Proposition, given: &Proposition| {
            let proof = converted(
                owed.clone(),
                ProofNode {
                    conclusion: given.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            );
            proof_admission::verify_bounded_theorem(
                &[(id, scalar)],
                &[],
                &[],
                owed,
                from_ref(given),
                &[],
                &proof,
                &mut proof_admission::Budget::default(),
            )
        };
        let numeric = |right| Proposition::Equal(predicate_term.clone(), right);
        for (given, owed, changed) in [
            (equals(literal(1)), numeric(literal(1)), numeric(literal(2))),
            (numeric(literal(1)), equals(literal(1)), equals(literal(2))),
            (equals(literal(1)), same(literal(1)), same(literal(2))),
            (same(literal(1)), equals(literal(1)), equals(literal(2))),
        ] {
            replay(&owed, &given).expect("the verifier must abstract the original typed operand");
            assert!(replay(&changed, &given).is_err());
        }
    }
}

#[test]
fn conversion_cannot_bypass_denotation_resource_limits() {
    let mut term = value(1);
    for _ in 0..65 {
        term = ScalarTerm::BooleanNot {
            operand: Box::new(term),
        };
    }
    let deep = Proposition::Equal(term.clone(), term);
    let proof = converted(
        deep.clone(),
        ProofNode {
            conclusion: deep.clone(),
            rule: ProofRule::Assumption { index: 0 },
        },
    );
    assert!(check_proof_evidence(&context(), &deep, from_ref(&deep), &[], &proof).is_err());
}

#[test]
fn ieee_float_comparison_negation_converts_both_directions_without_rule_assumptions() {
    use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat};

    let kinds = [
        IeeeFloatComparisonKind::Equal,
        IeeeFloatComparisonKind::NotEqual,
        IeeeFloatComparisonKind::LessThan,
        IeeeFloatComparisonKind::LessOrEqual,
        IeeeFloatComparisonKind::NotLessThan,
        IeeeFloatComparisonKind::NotLessOrEqual,
    ];
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let scalar = ScalarType::IeeeFloat(format);
        let id1 = ValueId::new(1).unwrap();
        let id2 = ValueId::new(2).unwrap();
        let subjects = [(id1, scalar), (id2, scalar)];
        let left = ScalarTerm::value(id1, scalar);
        let right = ScalarTerm::value(id2, scalar);
        let replay = |goal: &Proposition, premise: &Proposition| {
            let proof = converted(
                goal.clone(),
                ProofNode {
                    conclusion: premise.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                },
            );
            proof_admission::verify_bounded_theorem(
                &subjects,
                &[],
                &[],
                goal,
                from_ref(premise),
                &[],
                &proof,
                &mut proof_admission::Budget::default(),
            )
        };
        for kind in kinds {
            let positive = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: left.clone(),
                right: right.clone(),
            };
            let complement = Proposition::ScalarIeeeFloatComparison {
                kind: kind.negated(),
                format,
                left: left.clone(),
                right: right.clone(),
            };
            let negation = Proposition::Implication {
                premise: Box::new(positive.clone()),
                conclusion: Box::new(Proposition::Falsehood),
            };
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
            let unrelated = Proposition::ScalarIeeeFloatComparison {
                kind: match kind {
                    IeeeFloatComparisonKind::Equal | IeeeFloatComparisonKind::NotEqual => {
                        IeeeFloatComparisonKind::LessThan
                    }
                    _ => IeeeFloatComparisonKind::Equal,
                },
                format,
                left: left.clone(),
                right: right.clone(),
            };
            let unrelated_negation = Proposition::Implication {
                premise: Box::new(unrelated),
                conclusion: Box::new(Proposition::Falsehood),
            };
            assert!(
                replay(&unrelated_negation, &complement).is_err(),
                "complement must not prove negation of a different comparison kind"
            );
        }
        let lt_swapped_neg = Proposition::Implication {
            premise: Box::new(Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessThan,
                format,
                left: right.clone(),
                right: left.clone(),
            }),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let not_lt = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::NotLessThan,
            format,
            left: left.clone(),
            right: right.clone(),
        };
        assert!(
            replay(&not_lt, &lt_swapped_neg).is_err(),
            "swapped operands must not prove non-symmetric complement"
        );
    }
}
