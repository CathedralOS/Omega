//! The bitwise-within-prefix form of `IntegerAffineBound`, derived in the
//! checked mathematical kernel via power-of-two bitwise block splitting.
//!
//! For `result = operand & literal` or `result = operand | literal` with a
//! nonnegative literal, the kernel bounds the result from both bounds of the
//! operand, `L <= operand` and `operand <= U` with `0 <= L <= U`. The first
//! test checks every conclusion against computed arithmetic for every range
//! and literal of `i8` and of `u8`, including the ranges the side conditions
//! exclude. The rest check whole proof evidence records and remove one condition at a
//! time.

use proof_admission::{
    AcceptedProofRule, IntegerAffineWitness, ProofNode, ProofRule, accept_proof_evidence,
    check_integer_affine_bound_conversion, check_integer_affine_witness, check_proof_evidence,
    map_integer_affine_bound,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

const OPERAND: u64 = 1;
const RESULT: u64 = 2;
const OTHER: u64 = 3;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Operation {
    And,
    Or,
}

fn carrier(sign: IntegerSign) -> IntegerType {
    IntegerType::new(sign, 8).unwrap()
}

fn value(identity: u64, integer: IntegerType) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(identity).unwrap(),
        ScalarType::Integer(integer),
    )
}

fn literal(integer: IntegerType, number: i128) -> ScalarTerm {
    ScalarTerm::integer(
        integer,
        IntegerValue::for_sign(integer.sign(), number).unwrap(),
    )
    .unwrap()
}

fn context(integer: IntegerType) -> PropositionContext {
    PropositionContext::from_value_types([OPERAND, RESULT, OTHER].map(|identity| {
        (
            ValueId::new(identity).unwrap(),
            ScalarType::Integer(integer),
        )
    }))
    .unwrap()
}

/// `result == operand & number` or `result == operand | number`.
fn definition(integer: IntegerType, operation: Operation, number: i128) -> Proposition {
    let (operand, number) = (value(OPERAND, integer), literal(integer, number));
    let expression = match operation {
        Operation::And => ScalarTerm::integer_bitwise_and(integer, operand, number),
        Operation::Or => ScalarTerm::integer_bitwise_or(integer, operand, number),
    }
    .unwrap();
    Proposition::Equal(value(RESULT, integer), expression)
}

fn witness(integer: IntegerType) -> IntegerAffineWitness {
    IntegerAffineWitness {
        root: value(OPERAND, integer),
        target: value(RESULT, integer),
        definition_axioms: vec![0],
        literal_axioms: vec![None],
    }
}

fn at_least(integer: IntegerType, identity: u64, lower: i128) -> Proposition {
    Proposition::LessOrEqual(literal(integer, lower), value(identity, integer))
}

fn at_most(integer: IntegerType, identity: u64, upper: i128) -> Proposition {
    Proposition::LessOrEqual(value(identity, integer), literal(integer, upper))
}

fn assumption(conclusion: Proposition, index: usize) -> ProofNode {
    ProofNode {
        conclusion,
        rule: ProofRule::Assumption { index },
    }
}

/// `conclusion` by the form, from proofs of the mapped bound and the other.
fn bounded(
    integer: IntegerType,
    conclusion: Proposition,
    mapped: ProofNode,
    other: ProofNode,
) -> ProofNode {
    let parts = vec![mapped, other];
    ProofNode {
        conclusion,
        rule: ProofRule::IntegerAffineBound {
            root_bound: std::sync::Arc::new(ProofNode {
                conclusion: Proposition::Conjunction(
                    parts.iter().map(|part| part.conclusion.clone()).collect(),
                ),
                rule: ProofRule::ConjunctionIntroduction(
                    parts.into_iter().map(std::sync::Arc::new).collect(),
                ),
            }),
            witness: Box::new(witness(integer)),
        },
    }
}

fn range(sign: IntegerSign) -> (i128, i128) {
    match sign {
        IntegerSign::Signed => (i128::from(i8::MIN), i128::from(i8::MAX)),
        IntegerSign::Unsigned => (0, i128::from(u8::MAX)),
    }
}

fn compute(operation: Operation, operand: i128, number: i128) -> i128 {
    match operation {
        Operation::And => operand & number,
        Operation::Or => operand | number,
    }
}

/// The literal a `literal <= result` or `result <= literal` conclusion names.
fn endpoint(integer: IntegerType, conclusion: &Proposition, lower: bool) -> i128 {
    let Proposition::LessOrEqual(left, right) = conclusion else {
        panic!("not a nonstrict bound: {conclusion:?}");
    };
    let (bound, target) = if lower { (left, right) } else { (right, left) };
    assert_eq!(target, &value(RESULT, integer));
    match bound.integer_value().unwrap().1 {
        IntegerValue::Signed(number) => number,
        IntegerValue::Unsigned(number) => i128::try_from(number).unwrap(),
    }
}

#[test]
fn both_images_agree_with_computed_arithmetic_on_every_small_range_and_literal() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = carrier(sign);
        let context = context(integer);
        let (minimum, maximum) = range(sign);
        for operation in [Operation::And, Operation::Or] {
            let (mut proved, mut refused) = (0u32, 0u32);
            for number in 0..=maximum {
                let axioms = [definition(integer, operation, number)];
                let form =
                    check_integer_affine_witness(&context, &axioms, &witness(integer)).unwrap();
                for low in minimum..=maximum {
                    // The results over `low..=high`, extended one operand at
                    // a time.
                    let (mut least, mut greatest) = (i128::MAX, i128::MIN);
                    for high in low..=maximum {
                        let result = compute(operation, high, number);
                        least = least.min(result);
                        greatest = greatest.max(result);
                        let (lower, upper) = (
                            at_least(integer, OPERAND, low),
                            at_most(integer, OPERAND, high),
                        );
                        let lower_image = map_integer_affine_bound(
                            &form,
                            &Proposition::Conjunction(vec![lower.clone(), upper.clone()]),
                        );
                        let upper_image = map_integer_affine_bound(
                            &form,
                            &Proposition::Conjunction(vec![upper, lower]),
                        );
                        assert_eq!(lower_image.is_ok(), low >= 0, "{sign:?} {low}..={high}");
                        assert_eq!(upper_image.is_ok(), low >= 0, "{sign:?} {low}..={high}");
                        if low < 0 {
                            refused += 1;
                            continue;
                        }
                        proved += 1;
                        let image_low = endpoint(integer, &lower_image.unwrap(), true);
                        let image_high = endpoint(integer, &upper_image.unwrap(), false);
                        assert!(
                            image_low <= least && greatest <= image_high,
                            "{sign:?} {operation:?} {number} over {low}..={high}: results \
                             {least}..={greatest}, image {image_low}..={image_high}"
                        );
                    }
                }
            }
            match sign {
                // 128 literals by the 128 * 129 / 2 nonnegative ranges.
                IntegerSign::Signed => {
                    assert_eq!(proved, 128 * (128 * 129 / 2));
                    assert!(refused > 0);
                }
                IntegerSign::Unsigned => {
                    assert_eq!(proved, 256 * (256 * 257 / 2));
                    assert_eq!(refused, 0);
                }
            }
        }
    }
}

#[test]
fn a_negative_lower_bound_is_refused() {
    // A negative operand has every high bit set, and the shared prefix of
    // two nonnegative literals says nothing about it: the form declines and
    // leaves such a range to the one-endpoint steps.
    let integer = carrier(IntegerSign::Signed);
    let axioms = [definition(integer, Operation::Or, 0)];
    let form = check_integer_affine_witness(&context(integer), &axioms, &witness(integer)).unwrap();
    for (mapped, other) in [
        (at_least(integer, OPERAND, -1), at_most(integer, OPERAND, 0)),
        (at_most(integer, OPERAND, 0), at_least(integer, OPERAND, -1)),
        (
            at_most(integer, OPERAND, -1),
            at_least(integer, OPERAND, -2),
        ),
    ] {
        let child = Proposition::Conjunction(vec![mapped, other]);
        assert!(map_integer_affine_bound(&form, &child).is_err());
    }
}

/// `112 <= operand`, `operand <= 127`, and the proof evidence of
/// `48 <= operand & 63`, which the one-endpoint step bounds only at zero.
fn mask_case(integer: IntegerType) -> ([Proposition; 2], [Proposition; 1], ProofNode) {
    let facts = [
        at_least(integer, OPERAND, 112),
        at_most(integer, OPERAND, 127),
    ];
    let proof = bounded(
        integer,
        at_least(integer, RESULT, 48),
        assumption(facts[0].clone(), 0),
        assumption(facts[1].clone(), 1),
    );
    (facts, [definition(integer, Operation::And, 63)], proof)
}

#[test]
fn whole_proof_evidence_prove_the_sample_bounds_and_refuse_their_near_misses() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = carrier(sign);
        let context = context(integer);
        let (facts, axioms, proof) = mask_case(integer);
        check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).unwrap();
        // One above the image's lower end.
        let mut near = proof.clone();
        near.conclusion = at_least(integer, RESULT, 49);
        assert!(check_proof_evidence(&context, &near.conclusion, &facts, &axioms, &near).is_err());

        // `16 <= operand <= 31` gives `48 <= operand | 32 <= 63`.
        let facts = [
            at_least(integer, OPERAND, 16),
            at_most(integer, OPERAND, 31),
        ];
        let axioms = [definition(integer, Operation::Or, 32)];
        let upper = bounded(
            integer,
            at_most(integer, RESULT, 63),
            assumption(facts[1].clone(), 1),
            assumption(facts[0].clone(), 0),
        );
        check_proof_evidence(&context, &upper.conclusion, &facts, &axioms, &upper).unwrap();
        let lower = bounded(
            integer,
            at_least(integer, RESULT, 48),
            assumption(facts[0].clone(), 0),
            assumption(facts[1].clone(), 1),
        );
        check_proof_evidence(&context, &lower.conclusion, &facts, &axioms, &lower).unwrap();
        for (near, mapped, other) in [
            (at_most(integer, RESULT, 62), 1, 0),
            (at_least(integer, RESULT, 49), 0, 1),
            // The order of the child selects the end: the upper bound first
            // does not conclude a lower bound.
            (at_least(integer, RESULT, 48), 1, 0),
        ] {
            let proof = bounded(
                integer,
                near,
                assumption(facts[mapped].clone(), mapped),
                assumption(facts[other].clone(), other),
            );
            assert!(
                check_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).is_err()
            );
        }
    }
}

#[test]
fn each_side_condition_is_needed() {
    let integer = carrier(IntegerSign::Unsigned);
    let context = context(integer);
    let axioms = [definition(integer, Operation::And, 63)];
    let form = check_integer_affine_witness(&context, &axioms, &witness(integer)).unwrap();
    let lower = at_least(integer, OPERAND, 112);
    let upper = at_most(integer, OPERAND, 127);
    let refused = |mapped: Proposition, other: Proposition| {
        map_integer_affine_bound(&form, &Proposition::Conjunction(vec![mapped, other])).is_err()
    };
    assert!(!refused(lower.clone(), upper.clone()));
    // A strict bound on either side.
    assert!(refused(
        Proposition::LessThan(literal(integer, 111), value(OPERAND, integer)),
        upper.clone()
    ));
    assert!(refused(
        lower.clone(),
        Proposition::LessThan(value(OPERAND, integer), literal(integer, 128))
    ));
    // The second bound on another value, or on the same side as the first.
    assert!(refused(lower.clone(), at_most(integer, OTHER, 127)));
    assert!(refused(lower.clone(), at_least(integer, OPERAND, 113)));
    assert!(refused(upper.clone(), at_most(integer, OPERAND, 120)));
    // An empty range.
    assert!(refused(lower.clone(), at_most(integer, OPERAND, 111)));
    // A third member, and a bound that is not a literal.
    assert!(
        map_integer_affine_bound(
            &form,
            &Proposition::Conjunction(vec![lower.clone(), upper.clone(), upper.clone()])
        )
        .is_err()
    );
    assert!(refused(
        lower.clone(),
        Proposition::LessOrEqual(value(OPERAND, integer), value(OTHER, integer))
    ));
    // Nothing stronger than the image, and not the other end.
    let child = Proposition::Conjunction(vec![lower, upper]);
    for stronger in [
        at_least(integer, RESULT, 49),
        at_most(integer, RESULT, 63),
        Proposition::LessThan(literal(integer, 47), value(RESULT, integer)),
    ] {
        assert!(check_integer_affine_bound_conversion(&form, &child, &stronger).is_err());
    }
}

#[test]
fn one_bound_alone_still_takes_the_one_endpoint_step() {
    // The older proof evidence records are unchanged: a single bound maps as before
    // and is recorded as `IntegerAffineBound`.
    let integer = carrier(IntegerSign::Unsigned);
    let context = context(integer);
    let axioms = [definition(integer, Operation::And, 63)];
    let facts = [at_most(integer, OPERAND, 127)];
    let proof = ProofNode {
        conclusion: at_most(integer, RESULT, 63),
        rule: ProofRule::IntegerAffineBound {
            root_bound: std::sync::Arc::new(assumption(facts[0].clone(), 0)),
            witness: Box::new(witness(integer)),
        },
    };
    let accepted =
        accept_proof_evidence(&context, &proof.conclusion, &facts, &axioms, &proof).unwrap();
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::IntegerAffineBound)
    );
    assert!(
        !accepted
            .rules
            .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
    );
}

#[test]
fn an_acceptance_records_the_checked_row_and_its_definition() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = carrier(sign);
        let (facts, axioms, proof) = mask_case(integer);
        let accepted = accept_proof_evidence(
            &context(integer),
            &proof.conclusion,
            &facts,
            &axioms,
            &proof,
        )
        .unwrap();
        assert!(
            accepted
                .rules
                .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
        );
        assert!(
            !accepted
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound)
        );
        assert!(!AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix.is_provisional());
        let cited: Vec<usize> = accepted
            .semantic_axioms
            .iter()
            .map(|axiom| axiom.index)
            .collect();
        assert_eq!(cited, [0], "the result equation stays a dependency");
    }
}

#[test]
fn the_operation_itself_can_be_the_target_with_no_definition() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = carrier(sign);
        let context = context(integer);
        let operand = value(OPERAND, integer);
        let facts = [
            at_least(integer, OPERAND, 16),
            at_most(integer, OPERAND, 31),
        ];
        let direct = |target: ScalarTerm| IntegerAffineWitness {
            root: operand.clone(),
            target,
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        // Either operand order, and both ends: `48 <= 16..=31 | 32 <= 63`.
        for target in [
            ScalarTerm::integer_bitwise_or(integer, operand.clone(), literal(integer, 32)).unwrap(),
            ScalarTerm::integer_bitwise_or(integer, literal(integer, 32), operand.clone()).unwrap(),
        ] {
            for (conclusion, mapped, other) in [
                (
                    Proposition::LessOrEqual(literal(integer, 48), target.clone()),
                    0,
                    1,
                ),
                (
                    Proposition::LessOrEqual(target.clone(), literal(integer, 63)),
                    1,
                    0,
                ),
            ] {
                let parts = vec![
                    assumption(facts[mapped].clone(), mapped),
                    assumption(facts[other].clone(), other),
                ];
                let proof = ProofNode {
                    conclusion,
                    rule: ProofRule::IntegerAffineBound {
                        root_bound: std::sync::Arc::new(ProofNode {
                            conclusion: Proposition::Conjunction(
                                parts.iter().map(|part| part.conclusion.clone()).collect(),
                            ),
                            rule: ProofRule::ConjunctionIntroduction(
                                parts.into_iter().map(std::sync::Arc::new).collect(),
                            ),
                        }),
                        witness: Box::new(direct(target.clone())),
                    },
                };
                let accepted =
                    accept_proof_evidence(&context, &proof.conclusion, &facts, &[], &proof)
                        .unwrap();
                assert!(
                    accepted
                        .rules
                        .contains(&AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix)
                );
                assert!(accepted.semantic_axioms.is_empty());
            }
        }
        // The second operand must be a literal written in the term, and a
        // nonnegative one.
        let other = value(OTHER, integer);
        let by_value = ScalarTerm::integer_bitwise_or(integer, operand.clone(), other).unwrap();
        assert!(check_integer_affine_witness(&context, &[], &direct(by_value)).is_err());
        if sign == IntegerSign::Signed {
            let negative =
                ScalarTerm::integer_bitwise_and(integer, operand.clone(), literal(integer, -1))
                    .unwrap();
            assert!(check_integer_affine_witness(&context, &[], &direct(negative)).is_err());
        }
        // A root that is not an operand of the target.
        let elsewhere = IntegerAffineWitness {
            root: value(OTHER, integer),
            target: ScalarTerm::integer_bitwise_and(integer, operand.clone(), literal(integer, 63))
                .unwrap(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        assert!(check_integer_affine_witness(&context, &[], &elsewhere).is_err());
    }
}
