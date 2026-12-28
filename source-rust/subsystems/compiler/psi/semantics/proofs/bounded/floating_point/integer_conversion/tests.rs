// Exhaustive miniature-model, literal-boundary, and proof-evidence tests for integer/float exactness and conversion rules.

use std::slice::from_ref;
use std::sync::Arc;

use super::*;
use crate::test_dsl::{
    assume_arc, axiom_arc, exact_add, exact_mul, float_var, int_var, proof_of, prop_eq, signed_lit,
    signed_type, transport_proof, typed_context, unsigned_lit, unsigned_type,
};
use crate::{
    AcceptedProofRule, MathematicalCoreDecision, PrimitiveJudgment, ProofNode, ProofRule,
    accept_proof_evidence, decide_primitive,
};
use numerics::float_semantics::{
    FloatSemanticOperation, FloatSemanticValueKind, FloatToIntegerError,
};
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::{
    FloatIntegerConversion, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};

fn integer(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).unwrap()
}

fn exact(source: ScalarTerm, target: IntegerType) -> Proposition {
    Proposition::IeeeFloatIntegerExact { source, target }
}

fn int_exact(source: ScalarTerm, target: IeeeFloatFormat) -> Proposition {
    Proposition::IntegerIeeeFloatExact { source, target }
}

fn equal(mut left: ScalarTerm, literal: IeeeFloatValue) -> Proposition {
    let mut right = ScalarTerm::IeeeFloatLiteral(literal);
    if left > right {
        std::mem::swap(&mut left, &mut right);
    }
    Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format: literal.format(),
        left,
        right,
    }
}

fn primitive(goal: Proposition) -> ProofNode {
    proof_of(
        goal,
        ProofRule::Primitive(PrimitiveJudgment::ClosedFloatIntegerRelation),
    )
}

fn proof_evidence(
    context: &PropositionContext,
    goal: &Proposition,
    equation: &Proposition,
) -> ProofNode {
    proof_of(
        goal.clone(),
        ProofRule::FloatIntegerConversion {
            premise: axiom_arc(equation.clone(), 0),
            computed: Some(Arc::new(primitive(
                float_integer_conversion_substitution(context, goal, equation).unwrap(),
            ))),
        },
    )
}

#[test]
fn conversion_rule_checks_both_children_and_keeps_only_the_cited_equation() {
    let source = float_var(1, IeeeFloatFormat::Binary64);
    let context = typed_context(&[(1, source.scalar_type())]);
    let goal = exact(source.clone(), signed_type(32));
    let equation = equal(
        source.clone(),
        IeeeFloatValue::Binary64(0x4045_0000_0000_0000),
    ); // 42
    let axioms = [equation.clone(), Proposition::Truth];
    let proof = proof_evidence(&context, &goal, &equation);
    let accepted = accept_proof_evidence(&context, &goal, &[], &axioms, &proof).unwrap();
    assert_eq!(accepted.semantic_axioms.len(), 1);
    assert_eq!(accepted.semantic_axioms[0].index, 0);
    assert!(accepted.assumptions.is_empty());
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::FloatIntegerConversion)
    );
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    for child in [0, 1] {
        let mut forged = proof.clone();
        let ProofRule::FloatIntegerConversion { premise, computed } = &mut forged.rule else {
            unreachable!()
        };
        if child == 0 {
            Arc::make_mut(premise).rule = ProofRule::SemanticAxiom { index: 1 };
        } else {
            Arc::make_mut(computed.as_mut().unwrap()).rule =
                ProofRule::Primitive(PrimitiveJudgment::Truth);
        }
        assert!(accept_proof_evidence(&context, &goal, &[], &axioms, &forged).is_err());
    }
    for bits in [
        0,
        0x8000_0000_0000_0000,
        0x7ff0_0000_0000_0000,
        0x7ff8_0000_0000_0001,
    ] {
        assert!(
            float_integer_conversion_substitution(
                &context,
                &goal,
                &equal(source.clone(), IeeeFloatValue::Binary64(bits)),
            )
            .is_err()
        );
    }
    let raw = prop_eq(
        source,
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x4045_0000_0000_0000)),
    );
    assert!(float_integer_conversion_substitution(&context, &goal, &raw).is_err());

    let mut changed = proof;
    let ProofRule::FloatIntegerConversion { computed, .. } = &mut changed.rule else {
        unreachable!()
    };
    Arc::make_mut(computed.as_mut().unwrap()).conclusion = exact(
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x4045_0000_0000_0000)),
        signed_type(16),
    );
    assert!(accept_proof_evidence(&context, &goal, &[], &axioms, &changed).is_err());
}

fn graph(value: IeeeFloatValue, result: i128, saturating: bool) -> Proposition {
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        if saturating {
            "to_i32_saturating"
        } else {
            "to_i32"
        },
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::signed(32)),
    )
    .unwrap();
    Proposition::FloatIntegerConversion(Box::new(
        FloatIntegerConversion::new(
            ScalarTerm::IeeeFloatLiteral(value),
            signed_lit(signed_type(32), result),
            operation.contract_identity(),
        )
        .unwrap(),
    ))
}

#[test]
fn boundary_guards_check_the_observed_float_conversion_result() {
    use closed_predicates::{ClosedIntegerEvaluator, closed_guard_with_float_meanings};

    let input = IeeeFloatValue::Binary64(68.75_f64.to_bits());
    let evaluate = |clause: &Proposition| {
        closed_guard_with_float_meanings(clause, &mut ClosedIntegerEvaluator::default(), &|_| None)
            .unwrap()
    };
    assert_eq!(evaluate(&graph(input, 68, true)), Some(true));
    assert_eq!(evaluate(&graph(input, 69, true)), Some(false));

    let mut clause = graph(input, 0, true);
    let Proposition::FloatIntegerConversion(conversion) = &mut clause else {
        unreachable!()
    };
    conversion.source = float_var(1, IeeeFloatFormat::Binary64);
    assert_eq!(evaluate(&clause), None);
    assert_eq!(
        closed_guard_with_float_meanings(&clause, &mut ClosedIntegerEvaluator::default(), &|_| {
            Some(FloatMeaning::NaN)
        })
        .unwrap(),
        Some(true)
    );
}

#[test]
fn exactness_is_stronger_than_the_named_graph_and_resources_never_mean_false() {
    let target = signed_type(32);
    for (bits, result, eligible) in [
        (0x3ff8_0000_0000_0000, 1, false), // 1.5 truncates
        (0x8000_0000_0000_0000, 0, false), // negative zero loses meaning
        (0, 0, true),
        (0xc1e0_0000_0000_0000, -2147483648, true),
        (0x41df_ffff_ffc0_0000, 2147483647, true),
    ] {
        let value = IeeeFloatValue::Binary64(bits);
        assert_eq!(
            closed_float_integer_relation(&exact(ScalarTerm::IeeeFloatLiteral(value), target))
                .unwrap(),
            Some(eligible)
        );
        assert_eq!(
            closed_float_integer_relation(&graph(value, result, false)).unwrap(),
            Some(true)
        );
    }
    for bits in [
        0x7ff8_0000_0000_0001,
        0x7ff0_0000_0000_0000,
        0x41e0_0000_0000_0000,
    ] {
        let value = IeeeFloatValue::Binary64(bits);
        assert_eq!(
            closed_float_integer_relation(&graph(value, 0, false)).unwrap(),
            Some(false)
        );
        assert_eq!(
            closed_float_integer_relation(&exact(ScalarTerm::IeeeFloatLiteral(value), target))
                .unwrap(),
            Some(false)
        );
    }
    assert!(matches!(
        closed_with_endpoint_budget(
            &graph(IeeeFloatValue::Binary64(0x7ff0_0000_0000_0000), 0, true),
            0
        ),
        Err(FloatIntegerError::Semantic(
            FloatSemanticEvaluationError::IntegerConversion(
                FloatToIntegerError::MaterializationLimit { .. }
            )
        ))
    ));
    assert_eq!(
        closed_float_integer_relation(&exact(float_var(1, IeeeFloatFormat::Binary64), target))
            .unwrap(),
        None
    );
}

// Independent complete miniature IEEE model: sign1/exponent2/fraction2, bias1.
// Integer quarters encode finite values. Neither the oracle nor the exact
// embedding below calls Omega conversion kernels or host floating arithmetic.
#[derive(Clone, Copy, Debug)]
enum Mini {
    Finite(i32),
    Zero(bool),
    Infinity,
    NaN,
}

fn mini(bits: u32) -> Mini {
    let negative = bits & 16 != 0;
    let exponent = bits >> 2 & 3;
    let fraction = bits & 3;
    if exponent == 3 {
        return if fraction == 0 {
            Mini::Infinity
        } else {
            Mini::NaN
        };
    }
    if exponent == 0 && fraction == 0 {
        return Mini::Zero(negative);
    }
    let quarters = if exponent == 0 {
        fraction
    } else {
        (4 + fraction) << (exponent - 1)
    } as i32;
    Mini::Finite(if negative { -quarters } else { quarters })
}

fn embedded(bits: u32, format: IeeeFloatFormat) -> IeeeFloatValue {
    let (fraction_bits, exponent_bits, bias) = match format {
        IeeeFloatFormat::Binary32 => (23, 8, 127),
        IeeeFloatFormat::Binary64 => (52, 11, 1023),
    };
    let sign = if bits & 16 != 0 {
        1_u64 << (fraction_bits + exponent_bits)
    } else {
        0
    };
    let infinity = ((1_u64 << exponent_bits) - 1) << fraction_bits;
    let value = match mini(bits) {
        Mini::Zero(_) => sign,
        Mini::Infinity => sign | infinity,
        Mini::NaN => sign | infinity | (u64::from(bits & 3) << (fraction_bits - 2)),
        Mini::Finite(quarters) => {
            let magnitude = u64::from(quarters.unsigned_abs());
            let leading = 63 - magnitude.leading_zeros();
            let exponent = leading as i32 - 2;
            let significand = magnitude << (fraction_bits - leading);
            sign | (((exponent + bias) as u64) << fraction_bits)
                | (significand & ((1_u64 << fraction_bits) - 1))
        }
    };
    match format {
        IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(value as u32),
        IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(value),
    }
}

#[test]
fn conversion_proof_evidence_match_all_independent_miniature_encodings() {
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        for (sign, lower, upper) in [(IntegerSign::Signed, -2, 1), (IntegerSign::Unsigned, 0, 3)] {
            let target = integer(sign, 2);
            let source = float_var(1, format);
            let context = typed_context(&[(1, source.scalar_type())]);
            let mut successes = 0;
            for bits in 0..32 {
                let expected = match mini(bits) {
                    Mini::Zero(negative) => !negative,
                    Mini::Finite(quarters) => {
                        quarters % 4 == 0 && (lower..=upper).contains(&(quarters / 4))
                    }
                    Mini::Infinity | Mini::NaN => false,
                };
                let float_lit = embedded(bits, format);
                let closed = exact(ScalarTerm::IeeeFloatLiteral(float_lit), target);
                assert_eq!(
                    decide_primitive(
                        &context,
                        &closed,
                        PrimitiveJudgment::ClosedFloatIntegerRelation
                    )
                    .is_ok(),
                    expected,
                    "{format:?} {sign:?} bits{bits}"
                );
                if let Mini::Finite(_) = mini(bits) {
                    let goal = exact(source.clone(), target);
                    let equation = equal(source.clone(), float_lit);
                    let proof = proof_evidence(&context, &goal, &equation);
                    assert_eq!(
                        accept_proof_evidence(&context, &goal, &[], &[equation], &proof).is_ok(),
                        expected
                    );
                }
                // Exact eligibility must independently justify every original
                // converter precondition, including its IEEE NaN exclusion.
                for goal in semantic_vocabulary::float_integer_preconditions(
                    ScalarTerm::IeeeFloatLiteral(float_lit),
                    semantic_vocabulary::fixed_integer_type(target).unwrap(),
                )
                .unwrap()
                {
                    let proof = proof_of(
                        goal.clone(),
                        ProofRule::FloatIntegerConversion {
                            premise: Arc::new(primitive(closed.clone())),
                            computed: None,
                        },
                    );
                    assert_eq!(
                        accept_proof_evidence(&context, &goal, &[], &[], &proof).is_ok(),
                        expected
                    );
                    if expected {
                        decide_primitive(
                            &context,
                            &goal,
                            PrimitiveJudgment::ClosedIeeeFloatRelation,
                        )
                        .unwrap();
                    }
                }
                successes += usize::from(expected);
            }
            assert_eq!(
                successes, 4,
                "all32 encodings; mini carriers test arithmetic, not sealed named declarations"
            );
        }
    }
}

#[test]
fn converter_preconditions_need_the_checked_exact_source_and_destination() {
    let source = float_var(1, IeeeFloatFormat::Binary64);
    let target = signed_type(32);
    let context = typed_context(&[(1, source.scalar_type()), (2, source.scalar_type())]);
    let eligibility = exact(source.clone(), target);
    let goal = semantic_vocabulary::float_integer_preconditions(
        source.clone(),
        semantic_vocabulary::fixed_integer_type(target).unwrap(),
    )
    .unwrap()
    .remove(1);
    let make = |premise: &Proposition| {
        proof_of(
            goal.clone(),
            ProofRule::FloatIntegerConversion {
                premise: assume_arc(premise.clone(), 0),
                computed: None,
            },
        )
    };
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            from_ref(&eligibility),
            &[],
            &make(&eligibility)
        )
        .is_ok()
    );
    for wrong in [
        exact(float_var(2, IeeeFloatFormat::Binary64), target),
        exact(source.clone(), unsigned_type(32)),
        equal(source, IeeeFloatValue::Binary64(0)),
    ] {
        assert!(
            accept_proof_evidence(&context, &goal, from_ref(&wrong), &[], &make(&wrong)).is_err()
        );
    }
}

#[test]
fn converter_lower_bound_switches_only_when_minimum_minus_one_rounds_to_minimum() {
    for (format, bits, source, inclusive) in [
        (
            IeeeFloatFormat::Binary32,
            32,
            IeeeFloatValue::Binary32(0xcf00_0000),
            true,
        ),
        (
            IeeeFloatFormat::Binary64,
            32,
            IeeeFloatValue::Binary64(0xc1e0_0000_0000_0000),
            false,
        ),
        (
            IeeeFloatFormat::Binary64,
            64,
            IeeeFloatValue::Binary64(0xc3e0_0000_0000_0000),
            true,
        ),
    ] {
        let term = ScalarTerm::IeeeFloatLiteral(source);
        assert_eq!(term.scalar_type(), ScalarType::IeeeFloat(format));
        let conditions = semantic_vocabulary::float_integer_preconditions(
            term,
            semantic_vocabulary::fixed_integer_type(signed_type(bits)).unwrap(),
        )
        .unwrap();
        let Proposition::ScalarIeeeFloatComparison { kind, .. } = conditions[2] else {
            unreachable!()
        };
        assert_eq!(kind == IeeeFloatComparisonKind::LessOrEqual, inclusive);
        let empty = PropositionContext::default();
        for condition in conditions {
            decide_primitive(
                &empty,
                &condition,
                PrimitiveJudgment::ClosedIeeeFloatRelation,
            )
            .unwrap();
        }
    }
}

// This miniature oracle enumerates representable integer magnitudes from
// significands and exponents. It does not use the production bit test or
// FloatSemantics, and visits the complete signed eight-bit integer carrier.
#[test]
fn integer_float_exact_matches_an_independent_small_integer_model() {
    let mut represented = std::collections::BTreeSet::from([0_u128, 1, 2, 3]);
    for significand in 4_u128..8 {
        for exponent in 0..=4 {
            represented.insert(significand << exponent);
        }
    }
    for value in -128_i128..128 {
        assert_eq!(
            integer_magnitude_exact(value.unsigned_abs(), 3, 6),
            represented.contains(&value.unsigned_abs()),
            "{value}"
        );
    }
}

#[test]
fn integer_float_exact_checks_complete_carriers_and_literal_proof_evidence() {
    for (format, precision) in [
        (IeeeFloatFormat::Binary32, 24_u16),
        (IeeeFloatFormat::Binary64, 53),
    ] {
        for (sign, width, expected) in [
            (IntegerSign::Signed, precision + 1, true),
            (IntegerSign::Signed, precision + 2, false),
            (IntegerSign::Unsigned, precision, true),
            (IntegerSign::Unsigned, precision + 1, false),
        ] {
            let carrier = integer(sign, width);
            let source = int_var(1, carrier);
            let context = typed_context(&[(1, source.scalar_type())]);
            let goal = int_exact(source, format);
            let result = accept_proof_evidence(
                &context,
                &goal,
                &[],
                &[],
                &proof_of(goal.clone(), ProofRule::IntegerFloatExact),
            );
            assert_eq!(result.is_ok(), expected, "{sign:?}/{width}/{format:?}");
            if let Ok(accepted) = result {
                assert!(
                    accepted
                        .rules
                        .contains(&AcceptedProofRule::IntegerFloatExact)
                );
                // The core derives the exactness witness from the source carrier
                // bounds without a trusted rule_instance assumption.
                let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
                assert!(receipt.assumption_closure >= 1);
            }
        }
    }
    // Expected eligibility was computed with an independent integer nearest-
    // even oracle and Fraction decoding, including sign and zero categories.
    let carrier = signed_type(128);
    let empty = PropositionContext::default();
    for (format, value, expected) in [
        (IeeeFloatFormat::Binary32, 0_i128, true),
        (IeeeFloatFormat::Binary32, 1, true),
        (IeeeFloatFormat::Binary32, -1, true),
        (IeeeFloatFormat::Binary32, 16777215, true),
        (IeeeFloatFormat::Binary32, 16777216, true),
        (IeeeFloatFormat::Binary32, 16777217, false),
        (IeeeFloatFormat::Binary32, 16777218, true),
        (IeeeFloatFormat::Binary32, 16777219, false),
        (IeeeFloatFormat::Binary32, -16777217, false),
        (IeeeFloatFormat::Binary32, 9223372036854775808, true),
        (IeeeFloatFormat::Binary32, 18446744073709551615, false),
        (IeeeFloatFormat::Binary32, -9223372036854775808, true),
        (IeeeFloatFormat::Binary64, 0, true),
        (IeeeFloatFormat::Binary64, 1, true),
        (IeeeFloatFormat::Binary64, -1, true),
        (IeeeFloatFormat::Binary64, 9007199254740991, true),
        (IeeeFloatFormat::Binary64, 9007199254740992, true),
        (IeeeFloatFormat::Binary64, 9007199254740993, false),
        (IeeeFloatFormat::Binary64, 9007199254740994, true),
        (IeeeFloatFormat::Binary64, 9007199254740995, false),
        (IeeeFloatFormat::Binary64, -9007199254740993, false),
        (IeeeFloatFormat::Binary64, 9223372036854775808, true),
        (IeeeFloatFormat::Binary64, 18446744073709551615, false),
        (IeeeFloatFormat::Binary64, -9223372036854775808, true),
    ] {
        let goal = int_exact(signed_lit(carrier, value), format);
        let result = accept_proof_evidence(
            &empty,
            &goal,
            &[],
            &[],
            &proof_of(goal.clone(), ProofRule::IntegerFloatExact),
        );
        assert_eq!(result.is_ok(), expected, "{value}/{format:?}");
        if let Ok(accepted) = result {
            let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
            assert_eq!(
                receipt.assumption_closure, 0,
                "closed integer literal exactness must derive with zero assumptions for {value}/{format:?}"
            );
        }
    }
}

#[test]
fn integer_float_exact_uses_checked_integer_equality_and_refuses_wrong_sources() {
    let carrier = unsigned_type(64);
    let source = int_var(1, carrier);
    let literal = unsigned_lit(carrier, 1_u128 << 63);
    let goal = int_exact(source.clone(), IeeeFloatFormat::Binary64);
    let computed = int_exact(literal.clone(), IeeeFloatFormat::Binary64);
    let equation = prop_eq(source.clone(), literal);
    let context = typed_context(&[(1, source.scalar_type())]);
    let proof = transport_proof(
        goal.clone(),
        proof_of(computed, ProofRule::IntegerFloatExact),
        vec![axiom_arc(equation.clone(), 0)],
    );
    let accepted = accept_proof_evidence(&context, &goal, &[], &[equation], &proof).unwrap();
    assert_eq!(accepted.semantic_axioms.len(), 1);
    assert!(accept_proof_evidence(&context, &goal, &[], &[Proposition::Truth], &proof).is_err());
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &[],
            &[],
            &proof_of(goal.clone(), ProofRule::IntegerFloatExact),
        )
        .is_err()
    );
    assert!(
        int_exact(
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0)),
            IeeeFloatFormat::Binary64
        )
        .validate()
        .is_err()
    );
}

#[test]
fn integer_float_exact_refuses_unguarded_exact_arithmetic_on_narrow_carriers() {
    let u16_type = unsigned_type(16);
    let fifty_k = unsigned_lit(u16_type, 50_000);
    // `50_000 * 50_000 + 1 = 2_500_000_001` has `scalar_type() == u16`, but is
    // outside `u16` and NOT exact in `Binary32` (requires 32 significand bits).
    let product = exact_mul(u16_type, fifty_k.clone(), fifty_k);
    let unsound = int_exact(
        exact_add(u16_type, product, unsigned_lit(u16_type, 1)),
        IeeeFloatFormat::Binary32,
    );
    let empty = PropositionContext::default();
    assert!(check_integer_float_exact(&empty, &unsound).is_err());
    assert!(
        accept_proof_evidence(
            &empty,
            &unsound,
            &[],
            &[],
            &proof_of(unsound.clone(), ProofRule::IntegerFloatExact)
        )
        .is_err()
    );

    // Positive twins: declared `u16` values and closed `u16` literals remain accepted.
    let declared = int_var(1, u16_type);
    let context = typed_context(&[(1, declared.scalar_type())]);
    let sound_val = int_exact(declared, IeeeFloatFormat::Binary32);
    accept_proof_evidence(
        &context,
        &sound_val,
        &[],
        &[],
        &proof_of(sound_val.clone(), ProofRule::IntegerFloatExact),
    )
    .expect("declared u16 value embeds exactly in Binary32");

    let sound_lit = int_exact(unsigned_lit(u16_type, 50_000), IeeeFloatFormat::Binary32);
    let accepted = accept_proof_evidence(
        &empty,
        &sound_lit,
        &[],
        &[],
        &proof_of(sound_lit.clone(), ProofRule::IntegerFloatExact),
    )
    .expect("closed u16 literal embeds exactly in Binary32");
    let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
    assert_eq!(receipt.assumption_closure, 0);
}
