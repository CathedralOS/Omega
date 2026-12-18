// Tests the pointwise bitwise relation decider against exhaustive 3-bit signed/unsigned tables, opaque atom identity, complement identities, and budget limits.

use super::*;
use crate::bounded_denotation::test_utilities::{assert_refused, verify_and_assert_forged};
use crate::{PrimitiveJudgment, ProofNode, ProofRule, decide_primitive};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarType, ValueId,
};

fn variable(ty: IntegerType, index: u64) -> ScalarTerm {
    ScalarTerm::value(ValueId::new(index).unwrap(), ScalarType::Integer(ty))
}

#[test]
fn bitwise_decision_agrees_with_every_three_bit_pair() {
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        check_three_bit_relations(sign);
    }
}

fn check_three_bit_relations(sign: IntegerSign) {
    let ty = IntegerType::new(sign, 3).unwrap();
    let literal = |bits: i128| {
        let value = if sign == IntegerSign::Signed && bits >= 4 {
            bits - 8
        } else {
            bits
        };
        ScalarTerm::integer(ty, IntegerValue::for_sign(sign, value).unwrap()).unwrap()
    };
    let context = PropositionContext::from_value_types(
        (1..=2).map(|n| (ValueId::new(n).unwrap(), ScalarType::Integer(ty))),
    )
    .unwrap();
    let expressions = |x: ScalarTerm, y: ScalarTerm| {
        let lit = literal;
        let and = |a, b| ScalarTerm::integer_bitwise_and(ty, a, b).unwrap();
        let or = |a, b| ScalarTerm::integer_bitwise_or(ty, a, b).unwrap();
        let xor = |a, b| ScalarTerm::integer_bitwise_xor(ty, a, b).unwrap();
        let not = |a| ScalarTerm::integer_bitwise_not(ty, a).unwrap();
        vec![
            x.clone(),
            y.clone(),
            lit(0),
            lit(7),
            lit(4),
            or(and(x.clone(), lit(3)), lit(4)),
            and(x.clone(), y.clone()),
            and(y.clone(), x.clone()),
            or(x.clone(), y.clone()),
            xor(x.clone(), y.clone()),
            xor(x.clone(), x.clone()),
            and(x.clone(), not(x.clone())),
            or(x.clone(), not(x.clone())),
            not(not(x.clone())),
            and(x.clone(), lit(5)),
            and(x.clone(), lit(3)),
            or(and(x.clone(), lit(5)), and(x, lit(2))),
        ]
    };
    let symbolic = expressions(variable(ty, 1), variable(ty, 2));
    let mut truth = vec![Vec::new(); symbolic.len()];
    for x in 0..8 {
        for y in 0..8 {
            for (column, expr) in truth.iter_mut().zip(expressions(literal(x), literal(y))) {
                column.push(expr.integer_value().unwrap());
            }
        }
    }
    for (i, left) in symbolic.iter().enumerate() {
        for (j, right) in symbolic.iter().enumerate() {
            if !pointwise(left) && !pointwise(right) {
                continue;
            }
            let pairs = || truth[i].iter().zip(&truth[j]);
            for (goal, expected) in [
                (
                    Proposition::Equal(left.clone(), right.clone()),
                    truth[i] == truth[j],
                ),
                (
                    Proposition::LessThan(left.clone(), right.clone()),
                    pairs().all(|(a, b)| a < b),
                ),
                (
                    Proposition::LessOrEqual(left.clone(), right.clone()),
                    pairs().all(|(a, b)| a <= b),
                ),
            ] {
                assert_eq!(
                    decide_primitive(&context, &goal, PrimitiveJudgment::ClosedIntegerRelation)
                        .is_ok(),
                    expected,
                    "{sign:?} {goal:?}"
                );
            }
        }
    }
}

#[test]
fn saved_bitwise_decision_preserves_atom_identity_and_word_type() {
    for (sign, bits) in [
        (IntegerSign::Signed, 1),
        (IntegerSign::Signed, 8),
        (IntegerSign::Unsigned, 128),
    ] {
        let ty = IntegerType::new(sign, bits).unwrap();
        let x = variable(ty, 1);
        let y = variable(ty, 2);
        let context = PropositionContext::from_value_types([
            (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
        ])
        .unwrap();
        // A wrapping sum is one arbitrary atom, shared only by identical occurrences.
        let sum = ScalarTerm::wrapping_integer_add(ty, x.clone(), y.clone()).unwrap();
        let make = |a, b| {
            Proposition::Equal(
                ScalarTerm::integer_bitwise_xor(ty, a, b).unwrap(),
                ScalarTerm::integer(ty, ty.zero()).unwrap(),
            )
        };
        let good = make(sum.clone(), sum.clone());
        let proof = |g: &Proposition| ProofNode {
            conclusion: g.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        };
        verify_and_assert_forged(&context, &good, &[], &[], &proof(&good));
        let subjects = [
            (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
            (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
        ];
        let masked = ScalarTerm::integer_bitwise_and(ty, x.clone(), y.clone()).unwrap();
        let bound = Proposition::LessOrEqual(masked, x.clone());
        let mut goals = vec![good];
        if sign == IntegerSign::Unsigned {
            goals.push(bound);
        } else {
            assert_refused(&context, &bound, &[], &[], &proof(&bound));
        }
        for goal in goals {
            let mut published = crate::verify_bounded_theorem(
                &subjects,
                &[],
                &[],
                &goal,
                &[],
                &[],
                &proof(&goal),
                &mut mathematical_kernel::Budget::default(),
            )
            .expect("replay the exact primitive after binding both arbitrary words")
            .denotation;
            assert!(published.proof_evidence.context.is_empty());
            mathematical_kernel::verify_mathematical_proof_evidence(
                &mut published.arena,
                &published.proof_evidence,
                &mut mathematical_kernel::Budget::default(),
            )
            .unwrap();
        }
        let bad = make(sum, x);
        assert_refused(&context, &bad, &[], &[], &proof(&bad));
        let other = IntegerType::new(
            if sign == IntegerSign::Signed {
                IntegerSign::Unsigned
            } else {
                IntegerSign::Signed
            },
            bits,
        )
        .unwrap();
        let malformed = Proposition::Equal(
            ScalarTerm::IntegerBitwiseXor {
                scalar_type: ty,
                left: Box::new(y),
                right: Box::new(variable(other, 1)),
            },
            ScalarTerm::integer(ty, ty.zero()).unwrap(),
        );
        assert!(
            decide_primitive(
                &context,
                &malformed,
                PrimitiveJudgment::ClosedIntegerRelation
            )
            .is_err()
        );
    }
}

#[test]
fn complement_is_minus_one_minus_the_operand_at_its_own_width() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let ty = IntegerType::new(sign, 3).unwrap();
        let zero = ScalarTerm::integer(ty, ty.zero()).unwrap();
        let one = ScalarTerm::integer(ty, IntegerValue::for_sign(sign, 1).unwrap()).unwrap();
        let sub = |x, y| ScalarTerm::wrapping_integer_subtract(ty, x, y).unwrap();
        let check = |x: ScalarTerm| {
            let complement = ScalarTerm::integer_bitwise_not(ty, x.clone()).unwrap();
            let negated = sub(zero.clone(), x);
            let correct = sub(negated.clone(), one.clone());
            (complement, correct, negated)
        };
        let range = match sign {
            IntegerSign::Signed => -4..4,
            IntegerSign::Unsigned => 0..8,
        };
        for literal in range {
            let value =
                ScalarTerm::integer(ty, IntegerValue::for_sign(sign, literal).unwrap()).unwrap();
            let (complement, correct, wrong) = check(value);
            assert_eq!(complement.integer_value(), correct.integer_value());
            assert_ne!(complement.integer_value(), wrong.integer_value());
        }
        let context = PropositionContext::from_value_types([(
            ValueId::new(1).unwrap(),
            ScalarType::Integer(ty),
        )])
        .unwrap();
        let (complement, correct, wrong) = check(variable(ty, 1));
        let verified = |rhs| {
            decide_primitive(
                &context,
                &Proposition::Equal(complement.clone(), rhs),
                PrimitiveJudgment::ClosedIntegerRelation,
            )
            .is_ok()
        };
        assert!(verified(correct));
        assert!(!verified(wrong));
    }
}

#[test]
fn expensive_bitwise_tables_establish_nothing() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let mut word = variable(ty, 1);
    for n in 2..=20 {
        word = ScalarTerm::integer_bitwise_xor(ty, word, variable(ty, n)).unwrap();
    }
    assert_eq!(
        establishes(&Proposition::Equal(word, variable(ty, 1))),
        Err(ResourceLimitExceeded)
    );
}
