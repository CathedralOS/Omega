// Tests modular wrapping polynomial equality, zero-difference implications, non-unit cancellation refusals, and budget limits.

use crate::bounded_denotation::test_utilities::{assert_refused, verify_and_assert_forged};
use crate::{PrimitiveJudgment, ProofNode, ProofRule, check_proof_evidence};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

fn carrier(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).unwrap()
}
fn value(carrier: IntegerType, identity: u64) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(identity).unwrap(),
        ScalarType::Integer(carrier),
    )
}
fn literal(carrier: IntegerType, number: u64) -> ScalarTerm {
    let number = IntegerValue::for_sign(carrier.sign(), i128::from(number)).unwrap();
    ScalarTerm::integer(carrier, number).unwrap()
}
fn add(carrier: IntegerType, left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::WrappingIntegerAdd {
        scalar_type: carrier,
        left: Box::new(left),
        right: Box::new(right),
    }
}
fn subtract(carrier: IntegerType, left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::WrappingIntegerSubtract {
        scalar_type: carrier,
        left: Box::new(left),
        right: Box::new(right),
    }
}
fn multiply(carrier: IntegerType, left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::WrappingIntegerMultiply {
        scalar_type: carrier,
        left: Box::new(left),
        right: Box::new(right),
    }
}
fn context(carrier: IntegerType, count: u64) -> PropositionContext {
    PropositionContext::from_value_types((1..=count).map(|identity| {
        (
            ValueId::new(identity).unwrap(),
            ScalarType::Integer(carrier),
        )
    }))
    .unwrap()
}
fn proof_evidence(conclusion: Proposition) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
    }
}
#[test]
fn wrapping_equality_implications_preserve_modular_zero_without_division() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let word = carrier(sign, 3);
        let x = value(word, 1);
        let y = value(word, 2);
        let z = value(word, 3);
        let equation = Proposition::Equal(x.clone(), y.clone());
        let sum = Proposition::Equal(add(word, x.clone(), z.clone()), add(word, y.clone(), z));
        let opposite = Proposition::Equal(y.clone(), x.clone());
        assert_eq!(super::implies(&sum, &equation), Ok(true));
        assert_eq!(super::implies(&sum, &opposite), Ok(true));
        let doubled = Proposition::Equal(
            multiply(word, literal(word, 2), x),
            multiply(word, literal(word, 2), y),
        );
        assert_eq!(super::implies(&doubled, &equation), Ok(false));
        let integer_type = ScalarType::Integer(word);
        let subjects = (1..=3)
            .map(|n| (ValueId::new(n).unwrap(), integer_type))
            .collect::<Vec<_>>();
        let theorem = Proposition::Implication {
            premise: Box::new(sum),
            conclusion: Box::new(equation),
        };
        let node = ProofNode {
            conclusion: theorem.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        };
        let mut proof = crate::verify_bounded_theorem(
            &subjects,
            &[],
            &[],
            &theorem,
            &[],
            &[],
            &node,
            &mut mathematical_kernel::Budget::default(),
        )
        .unwrap()
        .denotation;
        mathematical_kernel::verify_mathematical_proof_evidence(
            &mut proof.arena,
            &proof.proof_evidence,
            &mut mathematical_kernel::Budget::default(),
        )
        .unwrap();
    }
}

fn gauss(carrier: IntegerType, wrong_step: bool) -> Proposition {
    let count = value(carrier, 1);
    let accumulated = value(carrier, 2);
    let next_accumulated = if wrong_step {
        accumulated.clone()
    } else {
        add(carrier, accumulated.clone(), count.clone())
    };
    let next_count = subtract(carrier, count.clone(), literal(carrier, 1));
    Proposition::Equal(
        add(
            carrier,
            multiply(carrier, next_accumulated, literal(carrier, 2)),
            multiply(
                carrier,
                next_count.clone(),
                add(carrier, next_count, literal(carrier, 1)),
            ),
        ),
        add(
            carrier,
            multiply(carrier, accumulated, literal(carrier, 2)),
            multiply(
                carrier,
                count.clone(),
                add(carrier, count, literal(carrier, 1)),
            ),
        ),
    )
}

#[test]
fn wrapping_polynomial_gauss_preservation_is_independently_certified() {
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        for bits in [8, 64, 128] {
            let carrier = carrier(sign, bits);
            let proof = proof_evidence(gauss(carrier, false));
            let context = context(carrier, 2);
            check_proof_evidence(&context, &proof.conclusion, &[], &[], &proof).unwrap();
            let wrong = proof_evidence(gauss(carrier, true));
            assert!(check_proof_evidence(&context, &wrong.conclusion, &[], &[], &wrong).is_err());
        }
    }
}

#[test]
fn wrapping_polynomial_reduces_coefficients_without_cancelling_nonunits() {
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        let carrier = carrier(sign, 8);
        let subject = value(carrier, 1);
        let zero_multiple = multiply(
            carrier,
            multiply(carrier, subject.clone(), literal(carrier, 16)),
            literal(carrier, 16),
        );
        let proof = proof_evidence(Proposition::Equal(
            add(carrier, subject.clone(), zero_multiple),
            subject.clone(),
        ));
        check_proof_evidence(&context(carrier, 2), &proof.conclusion, &[], &[], &proof).unwrap();
        let other = value(carrier, 2);
        let doubled = Proposition::Equal(
            multiply(carrier, subject.clone(), literal(carrier, 2)),
            multiply(carrier, other.clone(), literal(carrier, 2)),
        );
        let cancelled = proof_evidence(Proposition::Equal(subject, other));
        assert!(
            check_proof_evidence(
                &context(carrier, 2),
                &cancelled.conclusion,
                &[doubled],
                &[],
                &cancelled
            )
            .is_err()
        );
    }
}

#[test]
fn wrapping_polynomial_does_not_supply_order_or_disequality() {
    let carrier = carrier(IntegerSign::Unsigned, 8);
    let subject = value(carrier, 1);
    let overflowed = add(carrier, subject.clone(), literal(carrier, 1));
    let restored = add(
        carrier,
        add(carrier, subject.clone(), literal(carrier, 128)),
        literal(carrier, 128),
    );
    for goal in [
        Proposition::LessThan(subject.clone(), overflowed.clone()),
        Proposition::LessOrEqual(subject.clone(), overflowed),
        Proposition::LessThan(subject.clone(), restored.clone()),
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(subject, restored)),
            conclusion: Box::new(Proposition::Falsehood),
        },
    ] {
        let proof = proof_evidence(goal);
        assert!(
            check_proof_evidence(&context(carrier, 1), &proof.conclusion, &[], &[], &proof)
                .is_err()
        );
    }
}

#[test]
fn wrapping_polynomial_retains_policy_carrier_and_subject_identity() {
    let carrier = carrier(IntegerSign::Unsigned, 64);
    let subject = value(carrier, 1);
    let wrapped = add(carrier, subject.clone(), literal(carrier, 1));
    for changed in [
        ScalarTerm::SaturatingIntegerAdd {
            scalar_type: carrier,
            left: Box::new(subject.clone()),
            right: Box::new(literal(carrier, 1)),
        },
        ScalarTerm::ExactIntegerAdd {
            scalar_type: carrier,
            left: Box::new(subject.clone()),
            right: Box::new(literal(carrier, 1)),
        },
        add(carrier, value(carrier, 99), literal(carrier, 1)),
        add(
            carrier,
            value(IntegerType::new(IntegerSign::Unsigned, 32).unwrap(), 1),
            literal(carrier, 1),
        ),
        add(
            carrier,
            value(IntegerType::new(IntegerSign::Signed, 64).unwrap(), 1),
            literal(carrier, 1),
        ),
    ] {
        let proof = proof_evidence(Proposition::Equal(wrapped.clone(), changed));
        assert!(
            check_proof_evidence(&context(carrier, 1), &proof.conclusion, &[], &[], &proof)
                .is_err()
        );
    }
    let address = IntegerType::address(64).unwrap();
    let proof = proof_evidence(Proposition::Equal(
        add(address, value(address, 1), literal(address, 0)),
        value(address, 1),
    ));
    assert!(
        check_proof_evidence(&context(address, 1), &proof.conclusion, &[], &[], &proof).is_err()
    );
}

#[test]
fn wrapping_polynomial_core_rechecks_the_primitive_and_rejects_forged_evidence() {
    let carrier = carrier(IntegerSign::Unsigned, 64);
    let context = context(carrier, 2);
    let proof = proof_evidence(gauss(carrier, false));
    verify_and_assert_forged(&context, &proof.conclusion, &[], &[], &proof);
    let wrong = proof_evidence(gauss(carrier, true));
    assert_refused(&context, &wrong.conclusion, &[], &[], &wrong);
}

#[test]
fn wrapping_polynomial_expansion_and_depth_exhaustion_establish_nothing() {
    let carrier = carrier(IntegerSign::Unsigned, 64);
    let mut expanded = literal(carrier, 1);
    for identity in 1..=13 {
        expanded = multiply(
            carrier,
            expanded,
            add(carrier, value(carrier, identity), literal(carrier, 1)),
        );
    }
    assert_eq!(
        super::equal(&expanded, &expanded),
        Err(super::ClosedIntegerEvaluationError::ResourceLimitExceeded)
    );
    let mut deep = value(carrier, 1);
    for _ in 0..128 {
        deep = add(carrier, deep, literal(carrier, 1));
    }
    assert_eq!(
        super::equal(&deep, &value(carrier, 1)),
        Err(super::ClosedIntegerEvaluationError::ResourceLimitExceeded)
    );
}

#[test]
fn accepts_exact_inner_under_wrapping_outer_and_refuses_exact_outer() {
    let carrier = carrier(IntegerSign::Unsigned, 8);
    let left = value(carrier, 1);
    let right = value(carrier, 2);
    let exact_add = ScalarTerm::ExactIntegerAdd {
        scalar_type: carrier,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let wrapping_sub_exact_add = subtract(carrier, exact_add.clone(), right.clone());
    assert_eq!(super::equal(&wrapping_sub_exact_add, &left), Ok(true));

    let proof = proof_evidence(Proposition::Equal(wrapping_sub_exact_add, left.clone()));
    check_proof_evidence(&context(carrier, 2), &proof.conclusion, &[], &[], &proof).unwrap();

    // Unsound exact-outer or exact-vs-wrapping equalities must be refused.
    let exact_sub_wrapping_add = ScalarTerm::ExactIntegerSubtract {
        scalar_type: carrier,
        left: Box::new(add(carrier, left.clone(), right.clone())),
        right: Box::new(right.clone()),
    };
    assert_eq!(super::equal(&exact_sub_wrapping_add, &left), Ok(false));

    let wrapping_add = add(carrier, left, right);
    assert_eq!(super::equal(&exact_add, &wrapping_add), Ok(false));
}
