// Unit tests for `IntegerPowerOfTwoOrder`, parameterized width carrier bounds, and open-term discreteness.

use super::power;
use crate::proof::assumption_proof;
use crate::{PrimitiveJudgment, ProofNode, ProofRule, accept_proof_evidence};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, MachineId, Proposition,
    PropositionContext, ScalarTerm, ScalarType, ValueId, WidthParameter,
};

fn width() -> ValueId {
    ValueId::new(1).unwrap()
}

fn binder() -> IntegerMathTerm {
    IntegerMathTerm::MathValue {
        source_type: IntegerType::width_binder(),
        value: width(),
    }
}

fn number(value: i128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Signed(value))
}

fn order(low: IntegerMathTerm, high: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessOrEqual(low, high)
}

fn context() -> PropositionContext {
    PropositionContext::from_value_types([(
        width(),
        ScalarType::Integer(IntegerType::width_binder()),
    )])
    .unwrap()
}

fn rule(premise: Proposition, conclusion: Proposition) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::IntegerPowerOfTwoOrder {
            order: std::sync::Arc::new(assumption_proof(premise, 0)),
        },
    }
}

/// From `1 <= N`, `2^1 <= 2^N`; the scalar `1 <= N` is the same
/// premise. The rule elaborates directly to the checked kernel theorem.
#[test]
fn a_lower_exponent_orders_its_powers() {
    let context = context();
    let premise = order(number(1), binder());
    let goal = order(power(number(1)), power(binder()));
    accept_proof_evidence(
        &context,
        &goal,
        std::slice::from_ref(&premise),
        &[],
        &rule(premise.clone(), goal.clone()),
    )
    .unwrap();
    let one = ScalarTerm::integer(IntegerType::width_binder(), IntegerValue::Unsigned(1)).unwrap();
    let scalar = Proposition::LessOrEqual(
        one,
        ScalarTerm::value(width(), ScalarType::Integer(IntegerType::width_binder())),
    );
    accept_proof_evidence(
        &context,
        &goal,
        std::slice::from_ref(&scalar),
        &[],
        &rule(scalar.clone(), goal.clone()),
    )
    .unwrap();
}

/// Higher literal exponents (`2^8`, `2^16`, `2^32`, `2^63`) must verify within
/// `DEFAULT_CONVERSION_STEPS` without unfolding `int_pow2` to unary `Nat`.
#[test]
fn higher_literal_exponents_order_open_powers_within_default_budget() {
    let context = context();
    for low in [8_i128, 16, 32, 63] {
        let premise = order(number(low), binder());
        let goal = order(power(number(low)), power(binder()));
        let proof = rule(premise.clone(), goal.clone());
        accept_proof_evidence(&context, &goal, std::slice::from_ref(&premise), &[], &proof)
            .unwrap_or_else(|error| panic!("2^{low} <= 2^N failed: {error:?}"));
    }
    // Negative twins for a higher exponent: reversed order and off-by-one target refuse.
    let premise = order(number(16), binder());
    for bad_goal in [
        order(power(binder()), power(number(16))),
        order(power(number(17)), power(binder())),
    ] {
        assert!(
            accept_proof_evidence(
                &context,
                &bad_goal,
                std::slice::from_ref(&premise),
                &[],
                &rule(premise.clone(), bad_goal.clone()),
            )
            .is_err(),
            "{premise:?} |- {bad_goal:?}"
        );
    }
}

/// The twins: a reversed conclusion, an exponent the premise does
/// not bound, a negative or open low exponent, and a strict premise
/// are each refused.
#[test]
fn no_other_order_of_powers_follows() {
    let context = context();
    let premise = order(number(1), binder());
    for (premise, conclusion) in [
        (premise.clone(), order(power(binder()), power(number(1)))),
        (premise.clone(), order(power(number(2)), power(binder()))),
        (
            order(number(-1), binder()),
            order(power(number(-1)), power(binder())),
        ),
        (
            order(binder(), binder()),
            order(power(binder()), power(binder())),
        ),
        (
            Proposition::IntegerMathLessThan(number(1), binder()),
            order(power(number(1)), power(binder())),
        ),
    ] {
        assert!(
            accept_proof_evidence(
                &context,
                &conclusion,
                std::slice::from_ref(&premise),
                &[],
                &rule(premise.clone(), conclusion.clone()),
            )
            .is_err(),
            "{premise:?} |- {conclusion:?}"
        );
    }
}

/// The rule's statement against computed arithmetic: for every pair
/// of exponents below 128, `2^m <= 2^n` holds exactly when `m <= n`.
/// The checker accepts a decided literal premise `m <= n` and its
/// powers; for each near miss `m > n` it refuses the premise.
#[test]
fn every_small_exponent_pair_agrees_with_computed_powers() {
    let context = context();
    for low in 0..128_i128 {
        for high in 0..128_i128 {
            let ordered = low <= high;
            assert_eq!((1_u128 << low) <= (1_u128 << high), ordered);
            let premise = ProofNode {
                conclusion: order(number(low), number(high)),
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            };
            let goal = order(power(number(low)), power(number(high)));
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::IntegerPowerOfTwoOrder {
                    order: std::sync::Arc::new(premise),
                },
            };
            let accepted = accept_proof_evidence(&context, &goal, &[], &[], &proof).is_ok();
            assert_eq!(accepted, ordered, "2^{low} <= 2^{high}");
        }
    }
}

/// A value of `u<N>` lies in `0..=2^N - 1` and one of `i<N>` in
/// `-2^(N-1)..=2^(N-1) - 1`, by its type alone; no other endpoint is
/// a carrier bound.
#[test]
fn a_parameter_width_bounds_its_values_by_powers_of_two() {
    let parameter = WidthParameter {
        owner: MachineId::new(1).unwrap(),
        value: width(),
    };
    for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
        let carrier = IntegerType::parameterized(sign, parameter);
        let value_id = ValueId::new(2).unwrap();
        let context = PropositionContext::from_value_types([
            (width(), ScalarType::Integer(IntegerType::width_binder())),
            (value_id, ScalarType::Integer(carrier)),
        ])
        .unwrap();
        let value = IntegerMathTerm::MathValue {
            source_type: carrier,
            value: value_id,
        };
        let bound = |proposition: &Proposition| {
            crate::decide_primitive(
                &context,
                proposition,
                PrimitiveJudgment::IntegerCarrierBound,
            )
        };
        bound(&order(
            value.clone(),
            IntegerMathTerm::carrier_maximum(carrier).unwrap(),
        ))
        .unwrap();
        bound(&order(
            IntegerMathTerm::carrier_minimum(carrier).unwrap(),
            value.clone(),
        ))
        .unwrap();
        for wrong in [
            order(value.clone(), power(binder())),
            order(value.clone(), number(1)),
            order(
                IntegerMathTerm::carrier_maximum(carrier).unwrap(),
                value.clone(),
            ),
        ] {
            assert!(bound(&wrong).is_err(), "{wrong:?}");
        }
    }
}

/// `a < b |- a + 1 <= b` over open terms; not `a + 2`.
#[test]
fn a_strict_order_of_open_terms_gains_one() {
    let context = context();
    let premise = Proposition::IntegerMathLessThan(number(3), binder());
    let step = |addend| {
        let conclusion = order(
            IntegerMathTerm::Add(Box::new(number(3)), Box::new(number(addend))),
            binder(),
        );
        ProofNode {
            conclusion,
            rule: ProofRule::IntegerOrderDiscreteness {
                relation: std::sync::Arc::new(assumption_proof(premise.clone(), 0)),
            },
        }
    };
    let good = step(1);
    accept_proof_evidence(
        &context,
        &good.conclusion,
        std::slice::from_ref(&premise),
        &[],
        &good,
    )
    .unwrap();
    let bad = step(2);
    assert!(
        accept_proof_evidence(
            &context,
            &bad.conclusion,
            std::slice::from_ref(&premise),
            &[],
            &bad,
        )
        .is_err()
    );
}
