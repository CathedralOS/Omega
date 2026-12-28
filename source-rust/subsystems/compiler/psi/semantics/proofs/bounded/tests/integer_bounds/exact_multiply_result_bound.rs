// Integration tests verifying exact-multiply result bounds composed from
// `IntegerAffineBound`, `ValueEqualityTransport`, and `IntegerOrderSubstitution`
// through `verify_obligation`.

use std::sync::Arc;

use crate::common::*;
use proof_admission::{
    AcceptedFactRoute, EvidenceError, EvidenceRoute, MathematicalCoreDecision, Obligation,
    ObligationClass, PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    EvidenceIdentity, IntegerMathTerm, IntegerType, IntegerValue, ObligationId, Proposition,
    PropositionContext, ScalarTerm,
};

const LEFT: u64 = 1;
const RIGHT: u64 = 2;
const PRODUCT: u64 = 3;
const OTHER: u64 = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Side {
    Lower,
    Upper,
}

fn multiply_context(integer: IntegerType) -> PropositionContext {
    int_context(&[LEFT, RIGHT, PRODUCT, OTHER], integer)
}

fn bound(integer: IntegerType, id: u64, side: Side, endpoint: IntegerValue) -> Proposition {
    match side {
        Side::Lower => prop_le(int_lit(integer, endpoint), int_var(id, integer)),
        Side::Upper => prop_le(int_var(id, integer), int_lit(integer, endpoint)),
    }
}

/// `[left >= .0, left <= .1, right >= .0, right <= .1]`, assumptions 0 to 3.
fn intervals(
    integer: IntegerType,
    left: (IntegerValue, IntegerValue),
    right: (IntegerValue, IntegerValue),
) -> Vec<Proposition> {
    vec![
        bound(integer, LEFT, Side::Lower, left.0),
        bound(integer, LEFT, Side::Upper, left.1),
        bound(integer, RIGHT, Side::Lower, right.0),
        bound(integer, RIGHT, Side::Upper, right.1),
    ]
}

fn multiply(integer: IntegerType, left: u64, right: u64) -> ScalarTerm {
    exact_mul(integer, int_var(left, integer), int_var(right, integer))
}

fn result_equation(integer: IntegerType) -> Proposition {
    prop_eq(int_var(PRODUCT, integer), multiply(integer, LEFT, RIGHT))
}

/// The four operand bounds in the order the multiply image reads them: for
/// each operand the bound on the goal's own side first, then the other.
fn operand_bounds(assumptions: &[Proposition], side: Side) -> Vec<ProofNode> {
    let order = match side {
        Side::Lower => [0, 1, 2, 3],
        Side::Upper => [1, 0, 3, 2],
    };
    order
        .map(|index| assumption_proof(assumptions[index].clone(), index))
        .to_vec()
}

fn math_order(term: IntegerMathTerm, side: Side, endpoint: IntegerValue) -> Proposition {
    let endpoint = math_lit(endpoint);
    match side {
        Side::Lower => math_le(endpoint, term),
        Side::Upper => math_le(term, endpoint),
    }
}

/// Step 1: `left * right` over mathematical integers is bounded by
/// `endpoint`, from the conjunction of `parts`.
fn product_term_bound(
    integer: IntegerType,
    parts: Vec<ProofNode>,
    side: Side,
    endpoint: IntegerValue,
) -> ProofNode {
    let product = math_mul(math_var(LEFT, integer), math_var(RIGHT, integer));
    affine_bound_proof(
        math_order(product, side, endpoint),
        conj_intro_proof(parts),
        direct_affine_witness(int_var(LEFT, integer), multiply(integer, LEFT, RIGHT)),
    )
}

/// Steps 2 and 3: carry a bound on the product term onto value `subject`
/// through semantic axiom 0, stated in the carrier.
fn onto_value(
    integer: IntegerType,
    term_bound: ProofNode,
    equation: &Proposition,
    subject: u64,
    side: Side,
    endpoint: IntegerValue,
) -> ProofNode {
    let subject_term = math_var(subject, integer);
    let transported = transport_proof(
        math_order(subject_term.clone(), side, endpoint),
        term_bound,
        vec![axiom_arc(equation.clone(), 0)],
    );
    proof_of(
        bound(integer, subject, side, endpoint),
        ProofRule::IntegerOrderSubstitution {
            relation: Arc::new(transported),
            equality: Arc::new(proof_of(
                Proposition::IntegerMathEqual(subject_term.clone(), subject_term),
                ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
            )),
            endpoint: match side {
                Side::Lower => 1,
                Side::Upper => 0,
            },
        },
    )
}

/// The whole proof evidence for `product >= endpoint` or `product <= endpoint`.
fn result_bound(
    integer: IntegerType,
    assumptions: &[Proposition],
    side: Side,
    endpoint: IntegerValue,
) -> ProofNode {
    onto_value(
        integer,
        product_term_bound(integer, operand_bounds(assumptions, side), side, endpoint),
        &result_equation(integer),
        PRODUCT,
        side,
        endpoint,
    )
}

fn verdict(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> Result<MathematicalCoreDecision, EvidenceError> {
    let fact = verify_obligation(
        context,
        &Obligation {
            id: ObligationId::new(1).expect("obligation"),
            proposition: proof.conclusion.clone(),
            class: ObligationClass::Derivable,
        },
        assumptions,
        axioms,
        EvidenceRoute::ProofEvidenceDerived(ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).expect("identity"),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof,
        }),
    )?;
    let AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = fact.route else {
        panic!("a proof evidence record is accepted on the proof evidence route");
    };
    Ok(acceptance.mathematical_core)
}

/// Accepted by the rule checker and judged again by the mathematical core.
fn assert_proved(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) {
    let decision = verdict(context, assumptions, axioms, proof);
    assert!(
        matches!(decision, Ok(MathematicalCoreDecision::Judged(_))),
        "{:?} must be proved, got {decision:?}",
        proof.conclusion
    );
}

fn assert_refused(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
    case: &str,
) {
    assert!(
        verdict(context, assumptions, axioms, proof).is_err(),
        "{case}: {:?} must be refused",
        proof.conclusion
    );
}

#[test]
fn every_sign_combination_gets_the_tight_bound_and_nothing_tighter() {
    // The true extremes come from every point of the box, not from its
    // corners, so the oracle does not share the rule's argument.
    let integer = signed_type(16);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let shapes = [(-7_i128, -2_i128), (-3, 4), (2, 5)];
    for left in shapes {
        for right in shapes {
            let products: Vec<_> = (left.0..=left.1)
                .flat_map(|left_val| (right.0..=right.1).map(move |right_val| left_val * right_val))
                .collect();
            let least = *products.iter().min().expect("box");
            let greatest = *products.iter().max().expect("box");
            let assumptions = intervals(
                integer,
                (IntegerValue::Signed(left.0), IntegerValue::Signed(left.1)),
                (IntegerValue::Signed(right.0), IntegerValue::Signed(right.1)),
            );
            let claim = |side, endpoint| {
                result_bound(integer, &assumptions, side, IntegerValue::Signed(endpoint))
            };
            assert_proved(&context, &assumptions, &axioms, &claim(Side::Lower, least));
            assert_proved(
                &context,
                &assumptions,
                &axioms,
                &claim(Side::Upper, greatest),
            );
            let case = format!("{left:?} * {right:?}");
            for (side, tighter) in [(Side::Lower, least + 1), (Side::Upper, greatest - 1)] {
                assert_refused(
                    &context,
                    &assumptions,
                    &axioms,
                    &claim(side, tighter),
                    &case,
                );
            }
            // The corner on the wrong side is not the bound either.
            if least != greatest {
                for (side, swapped) in [(Side::Lower, greatest), (Side::Upper, least)] {
                    assert_refused(
                        &context,
                        &assumptions,
                        &axioms,
                        &claim(side, swapped),
                        &case,
                    );
                }
            }
        }
    }
}

#[test]
fn a_missing_operand_bound_is_refused_or_read_as_the_carrier_bound() {
    let integer = signed_type(16);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let signed = IntegerValue::Signed;
    let assumptions = intervals(integer, (signed(2), signed(5)), (signed(3), signed(10)));
    let greatest = signed(50);

    // Fewer than four parts is not an operand box.
    for dropped in 0..4 {
        let mut parts = operand_bounds(&assumptions, Side::Upper);
        parts.remove(dropped);
        let proof = onto_value(
            integer,
            product_term_bound(integer, parts, Side::Upper, greatest),
            &axioms[0],
            PRODUCT,
            Side::Upper,
            greatest,
        );
        assert_refused(&context, &assumptions, &axioms, &proof, "three parts");
    }

    // `Truth` in a slot stands for that operand's carrier endpoint.
    for slot in 0..4 {
        let mut parts = operand_bounds(&assumptions, Side::Upper);
        parts[slot] = truth_proof();
        let proof = onto_value(
            integer,
            product_term_bound(integer, parts, Side::Upper, greatest),
            &axioms[0],
            PRODUCT,
            Side::Upper,
            greatest,
        );
        if slot % 2 == 0 {
            assert_refused(&context, &assumptions, &axioms, &proof, "no upper bound");
        } else {
            assert_proved(&context, &assumptions, &axioms, &proof);
        }
    }

    // With the left operand's upper bound unknown the image uses the carrier maximum: 32767 * 10.
    let mut parts = operand_bounds(&assumptions, Side::Upper);
    parts[0] = truth_proof();
    assert_proved(
        &context,
        &assumptions,
        &axioms,
        &product_term_bound(integer, parts, Side::Upper, signed(327_670)),
    );

    // Without the result equation nothing reaches the result value.
    assert_refused(
        &context,
        &assumptions,
        &[],
        &result_bound(integer, &assumptions, Side::Upper, greatest),
        "no result equation",
    );
}

#[test]
fn bounds_about_another_value_are_refused() {
    let integer = signed_type(16);
    let context = multiply_context(integer);
    let signed = IntegerValue::Signed;
    let greatest = signed(50);
    let assumptions = intervals(integer, (signed(2), signed(5)), (signed(3), signed(10)));
    let axioms = [result_equation(integer)];

    let mut elsewhere = assumptions.clone();
    elsewhere[0] = bound(integer, OTHER, Side::Lower, signed(2));
    elsewhere[1] = bound(integer, OTHER, Side::Upper, signed(5));
    assert_refused(
        &context,
        &elsewhere,
        &axioms,
        &result_bound(integer, &elsewhere, Side::Upper, greatest),
        "foreign operand",
    );

    let term_bound = || {
        product_term_bound(
            integer,
            operand_bounds(&assumptions, Side::Upper),
            Side::Upper,
            greatest,
        )
    };
    let foreign_result = onto_value(
        integer,
        term_bound(),
        &axioms[0],
        OTHER,
        Side::Upper,
        greatest,
    );
    assert_refused(
        &context,
        &assumptions,
        &axioms,
        &foreign_result,
        "foreign result",
    );

    let other_product = [prop_eq(
        int_var(PRODUCT, integer),
        multiply(integer, LEFT, OTHER),
    )];
    assert_refused(
        &context,
        &assumptions,
        &other_product,
        &onto_value(
            integer,
            term_bound(),
            &other_product[0],
            PRODUCT,
            Side::Upper,
            greatest,
        ),
        "foreign multiply",
    );

    let sum = [prop_eq(
        int_var(PRODUCT, integer),
        exact_add(integer, int_var(LEFT, integer), int_var(RIGHT, integer)),
    )];
    assert_refused(
        &context,
        &assumptions,
        &sum,
        &onto_value(
            integer,
            term_bound(),
            &sum[0],
            PRODUCT,
            Side::Upper,
            greatest,
        ),
        "an add equation",
    );
}

#[test]
fn an_operand_needs_one_bound_on_each_side() {
    let integer = signed_type(16);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let signed = IntegerValue::Signed;
    let assumptions = intervals(integer, (signed(2), signed(5)), (signed(3), signed(10)));
    for order in [[0, 0, 3, 2], [1, 1, 3, 2], [1, 0, 2, 2], [0, 1, 3, 2]] {
        let parts = order
            .map(|index| assumption_proof(assumptions[index].clone(), index))
            .to_vec();
        for endpoint in [6, 15, 20, 50] {
            let proof = onto_value(
                integer,
                product_term_bound(integer, parts.clone(), Side::Upper, signed(endpoint)),
                &axioms[0],
                PRODUCT,
                Side::Upper,
                signed(endpoint),
            );
            assert_refused(&context, &assumptions, &axioms, &proof, "slot sides");
        }
    }
}

#[test]
fn an_inverted_interval_proves_only_what_its_contradictory_hypotheses_entail() {
    let integer = signed_type(16);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let signed = IntegerValue::Signed;
    let assumptions = intervals(integer, (signed(5), signed(2)), (signed(3), signed(10)));
    assert_proved(
        &context,
        &assumptions,
        &axioms,
        &result_bound(integer, &assumptions, Side::Upper, signed(50)),
    );
    assert_proved(
        &context,
        &assumptions,
        &axioms,
        &result_bound(integer, &assumptions, Side::Lower, signed(6)),
    );
    for (side, endpoint) in [(Side::Upper, 49), (Side::Upper, 20), (Side::Lower, 7)] {
        assert_refused(
            &context,
            &assumptions,
            &axioms,
            &result_bound(integer, &assumptions, side, signed(endpoint)),
            "inverted interval",
        );
    }
}

#[test]
fn products_crossing_128_bits_keep_their_mathematical_endpoints() {
    let integer = unsigned_type(128);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let unsigned = IntegerValue::Unsigned;
    let two_64 = 1_u128 << 64;

    let fits = intervals(
        integer,
        (unsigned(0), unsigned(two_64 - 1)),
        (unsigned(0), unsigned(two_64)),
    );
    assert_proved(
        &context,
        &fits,
        &axioms,
        &result_bound(
            integer,
            &fits,
            Side::Upper,
            unsigned(u128::MAX - two_64 + 1),
        ),
    );

    let beyond = intervals(
        integer,
        (unsigned(0), unsigned(two_64)),
        (unsigned(0), unsigned(two_64)),
    );
    for endpoint in [0, u128::MAX, two_64] {
        assert_refused(
            &context,
            &beyond,
            &axioms,
            &result_bound(integer, &beyond, Side::Upper, unsigned(endpoint)),
            "product may reach 2^128",
        );
    }
    assert_proved(
        &context,
        &beyond,
        &axioms,
        &product_term_bound(
            integer,
            operand_bounds(&beyond, Side::Lower),
            Side::Lower,
            unsigned(0),
        ),
    );
    let mut upper = product_term_bound(
        integer,
        operand_bounds(&beyond, Side::Upper),
        Side::Upper,
        unsigned(0),
    );
    let Proposition::IntegerMathLessOrEqual(_, endpoint) = &mut upper.conclusion else {
        unreachable!()
    };
    *endpoint = IntegerMathTerm::big_literal(&bignum::BigInt::from_u64(1).shl_bits(128));
    assert_proved(&context, &beyond, &axioms, &upper);

    // The same for a negative corner of the widest signed carrier.
    let integer = signed_type(128);
    let context = multiply_context(integer);
    let axioms = [result_equation(integer)];
    let signed = IntegerValue::Signed;
    let wide = intervals(
        integer,
        (signed(i128::MIN), signed(0)),
        (signed(0), signed(i128::MAX)),
    );
    assert_proved(
        &context,
        &wide,
        &axioms,
        &product_term_bound(
            integer,
            operand_bounds(&wide, Side::Upper),
            Side::Upper,
            signed(0),
        ),
    );
    assert_refused(
        &context,
        &wide,
        &axioms,
        &product_term_bound(
            integer,
            operand_bounds(&wide, Side::Lower),
            Side::Lower,
            signed(i128::MIN),
        ),
        "product can fall below i128::MIN",
    );
}

#[test]
fn a_bound_beyond_the_carrier_leaves_the_overflow_obligation_unproved() {
    // In `u8`, operands up to 20 give products up to 400. That is a fact about
    // the unbounded product, while `left * right <= 255` stays unproved.
    let integer = unsigned_type(8);
    let context = multiply_context(integer);
    let unsigned = IntegerValue::Unsigned;
    let assumptions = intervals(
        integer,
        (unsigned(0), unsigned(20)),
        (unsigned(0), unsigned(20)),
    );
    let parts = || operand_bounds(&assumptions, Side::Upper);

    let unbounded_fact = product_term_bound(integer, parts(), Side::Upper, unsigned(400));
    assert_proved(&context, &assumptions, &[], &unbounded_fact);
    assert_refused(
        &context,
        &assumptions,
        &[],
        &product_term_bound(integer, parts(), Side::Upper, unsigned(255)),
        "overflow goal",
    );

    // Nor does it follow by weakening 400 to 255.
    let Proposition::IntegerMathLessOrEqual(product, four_hundred) = &unbounded_fact.conclusion
    else {
        unreachable!()
    };
    let carrier_maximum = math_lit(unsigned(255));
    let weakened = proof_of(
        math_le(product.clone(), carrier_maximum.clone()),
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: Arc::new(unbounded_fact.clone()),
            middle_less_or_equal_right: Arc::new(closed_int_proof(math_le(
                four_hundred.clone(),
                carrier_maximum,
            ))),
        },
    );
    assert_refused(&context, &assumptions, &[], &weakened, "400 <= 255");

    // 400 is not a `u8`, so no carrier-typed bound on the result can even state it.
    assert!(ScalarTerm::integer(integer, unsigned(400)).is_err());
    let axioms = [result_equation(integer)];
    assert_refused(
        &context,
        &assumptions,
        &axioms,
        &result_bound(integer, &assumptions, Side::Upper, unsigned(255)),
        "result at 255",
    );

    // Operands that do fit prove both: 15 * 17 = 255.
    let fitting = intervals(
        integer,
        (unsigned(0), unsigned(15)),
        (unsigned(0), unsigned(17)),
    );
    assert_proved(
        &context,
        &fitting,
        &[],
        &product_term_bound(
            integer,
            operand_bounds(&fitting, Side::Upper),
            Side::Upper,
            unsigned(255),
        ),
    );
    assert_proved(
        &context,
        &fitting,
        &axioms,
        &result_bound(integer, &fitting, Side::Upper, unsigned(255)),
    );
}
