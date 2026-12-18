// Unit tests for exact integer lifting/lowering across casts, address arithmetic, widenings, shifts, and closed literal restatements.

use super::*;
use crate::check_proof_evidence;
use semantic_vocabulary::{
    IntegerSign, IntegerValue, PlaceId, PropositionContext, ScalarType, StructuralFieldId,
    StructuralPlaceKind, ValueId,
};
use std::slice::from_ref;
use terminal_psi::{ProofNode, ProofRule};

/// An exact cast between a count and an address changes the carrier and keeps
/// the integer (counts_and_addresses.md: an exact conversion needs "positive
/// evidence that the value fits", which the operation owes separately). Its
/// lift is its operand's, so a cast that adds one is refused.
#[test]
fn an_exact_cast_between_a_count_and_an_address_keeps_its_mathematical_value() {
    let address = IntegerType::supported_address_representation();
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let wide = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    let a = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(address));
    let n = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(count));
    let w = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(wide));
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(address)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(count)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(wide)),
    ])
    .unwrap();
    let math = |term: &ScalarTerm| IntegerMathTerm::embed(term.clone()).unwrap();
    let round_trip = ScalarTerm::integer_exact_cast(
        address,
        count,
        ScalarTerm::integer_exact_cast(count, address, n.clone()).unwrap(),
    )
    .unwrap();
    let cases = [
        (
            ScalarTerm::integer_exact_cast(count, address, n.clone()).unwrap(),
            math(&n),
        ),
        (
            ScalarTerm::integer_exact_cast(address, count, a.clone()).unwrap(),
            math(&a),
        ),
        (
            ScalarTerm::integer_exact_cast(wide, address, w.clone()).unwrap(),
            math(&w),
        ),
        (
            ScalarTerm::integer_exact_cast(address, wide, a.clone()).unwrap(),
            math(&a),
        ),
        (round_trip, math(&n)),
    ];
    for (cast, expected) in cases {
        assert_eq!(lift_exact_integer_term(&cast), Some(expected.clone()));
        let embedded = math(&cast);
        let equality = |mut left, mut right| {
            if left > right {
                std::mem::swap(&mut left, &mut right);
            }
            Proposition::IntegerMathEqual(left, right)
        };
        let rule = ProofRule::Primitive(terminal_psi::PrimitiveJudgment::ClosedIntegerRelation);
        let goal = equality(embedded.clone(), expected.clone());
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: rule.clone(),
        };
        check_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
        let wrong = equality(
            embedded,
            IntegerMathTerm::Add(
                Box::new(expected),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            ),
        );
        let forged = ProofNode {
            conclusion: wrong.clone(),
            rule,
        };
        assert!(check_proof_evidence(&context, &wrong, &[], &[], &forged).is_err());
    }
    // No exact conversion relates an address to an unbounded integer, so a
    // term spelled that way has no lift.
    let unbounded = IntegerType::unbounded(IntegerSign::Unsigned);
    assert!(
        lift_exact_integer_term(&ScalarTerm::IntegerExactCast {
            source_type: address,
            target_type: unbounded,
            operand: Box::new(a),
        })
        .is_none()
    );
}

#[test]
fn exact_address_arithmetic_preserves_its_typed_mathematical_value() {
    let address = IntegerType::supported_address_representation();
    let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let a = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(address));
    let b = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(address));
    let n = ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Integer(count));
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(address)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(address)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(count)),
    ])
    .unwrap();
    let math = |term: &ScalarTerm| IntegerMathTerm::embed(term.clone()).unwrap();
    let cases = [
        (
            ScalarTerm::exact_integer_add(address, a.clone(), n.clone()).unwrap(),
            IntegerMathTerm::Add(Box::new(math(&a)), Box::new(math(&n))),
        ),
        (
            ScalarTerm::exact_integer_add(address, n.clone(), a.clone()).unwrap(),
            IntegerMathTerm::Add(Box::new(math(&n)), Box::new(math(&a))),
        ),
        (
            ScalarTerm::exact_integer_subtract(address, a.clone(), n.clone()).unwrap(),
            IntegerMathTerm::Subtract(Box::new(math(&a)), Box::new(math(&n))),
        ),
        (
            ScalarTerm::exact_integer_subtract(count, a.clone(), b.clone()).unwrap(),
            IntegerMathTerm::Subtract(Box::new(math(&a)), Box::new(math(&b))),
        ),
    ];
    for (operation, expected) in cases {
        assert_eq!(lift_exact_integer_term(&operation), Some(expected.clone()));
        let embedded = math(&operation);
        let equality = |mut left, mut right| {
            if left > right {
                std::mem::swap(&mut left, &mut right);
            }
            Proposition::IntegerMathEqual(left, right)
        };
        let goal = equality(embedded.clone(), expected.clone());
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::ClosedIntegerRelation),
        };
        check_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
        crate::verify_bounded_proof_evidence(
            &context,
            &goal,
            &[],
            &[],
            &proof,
            &mut crate::Budget::default(),
        )
        .unwrap();
        let wrong = equality(
            embedded,
            IntegerMathTerm::Add(
                Box::new(expected),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            ),
        );
        let forged = ProofNode {
            conclusion: wrong.clone(),
            rule: proof.rule.clone(),
        };
        assert!(check_proof_evidence(&context, &wrong, &[], &[], &forged).is_err());
        assert!(
            crate::verify_bounded_proof_evidence(
                &context,
                &wrong,
                &[],
                &[],
                &forged,
                &mut crate::Budget::default()
            )
            .is_err()
        );
    }
    for invalid in [
        ScalarTerm::ExactIntegerAdd {
            scalar_type: address,
            left: Box::new(a.clone()),
            right: Box::new(b),
        },
        ScalarTerm::ExactIntegerMultiply {
            scalar_type: address,
            left: Box::new(a.clone()),
            right: Box::new(n.clone()),
        },
        ScalarTerm::WrappingIntegerAdd {
            scalar_type: address,
            left: Box::new(a),
            right: Box::new(n),
        },
    ] {
        assert!(lift_exact_integer_term(&invalid).is_none());
    }
}

#[test]
fn total_widening_preserves_the_mathematical_integer() {
    let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i32_type = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let id = ValueId::new(1).unwrap();
    let equality = |left: IntegerMathTerm, right: IntegerMathTerm| {
        if left <= right {
            Proposition::IntegerMathEqual(left, right)
        } else {
            Proposition::IntegerMathEqual(right, left)
        }
    };
    for (source_type, target_type) in [
        (u32_type, u64_type),
        (u32_type, i64_type),
        (i32_type, i64_type),
    ] {
        let source = ScalarTerm::value(id, ScalarType::Integer(source_type));
        let widened = ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand: Box::new(source.clone()),
        };
        let mathematical = IntegerMathTerm::embed(source).unwrap();
        assert_eq!(
            lift_exact_integer_term(&widened),
            Some(mathematical.clone())
        );
        let context = PropositionContext::from_value_types_and_places(
            [(id, ScalarType::Integer(source_type))],
            [],
        )
        .unwrap();
        let embedded = IntegerMathTerm::embed(widened).unwrap();
        let goal = equality(embedded.clone(), mathematical.clone());
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::Primitive(terminal_psi::PrimitiveJudgment::ClosedIntegerRelation),
        };
        check_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
        crate::verify_bounded_proof_evidence(
            &context,
            &goal,
            &[],
            &[],
            &proof,
            &mut crate::Budget::default(),
        )
        .unwrap();
        let wrong = equality(
            embedded,
            IntegerMathTerm::Add(
                Box::new(mathematical),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            ),
        );
        assert!(
            crate::decide_primitive(
                &context,
                &wrong,
                terminal_psi::PrimitiveJudgment::ClosedIntegerRelation,
            )
            .is_err()
        );
    }
    for (source_type, target_type) in [(u64_type, u32_type), (i32_type, u64_type)] {
        let invalid = ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand: Box::new(ScalarTerm::value(id, ScalarType::Integer(source_type))),
        };
        assert_eq!(lift_exact_integer_term(&invalid), None);
    }
}

#[test]
fn an_exact_left_shift_means_its_mathematical_shift_and_a_wrapping_one_does_not() {
    let value_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let count_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let value = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(value_type));
    let count = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(count_type));
    let exact = ScalarTerm::ExactIntegerShiftLeft {
        value_type,
        count_type,
        value: Box::new(value.clone()),
        count: Box::new(count.clone()),
    };
    assert_eq!(
        lift_exact_integer_term(&exact),
        Some(IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::embed(value.clone()).unwrap()),
            count: Box::new(IntegerMathTerm::embed(count.clone()).unwrap()),
        })
    );
    let wrapping = ScalarTerm::WrappingIntegerShiftLeft {
        value_type,
        count_type,
        value: Box::new(value),
        count: Box::new(count),
    };
    assert_eq!(lift_exact_integer_term(&wrapping), None);
}

#[test]
fn embedded_endpoints_preserve_projection_and_operation_meaning() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let root = PlaceId::new(1).unwrap();
    let value = ValueId::new(1).unwrap();
    let context = PropositionContext::from_value_types_and_places(
        [(value, ScalarType::Integer(integer))],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let field = ScalarTerm::integer_field_path(
        root,
        vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )],
        integer,
    );
    let literal = ScalarTerm::integer(integer, IntegerValue::Unsigned(10)).unwrap();
    let scalar = ScalarTerm::value(value, ScalarType::Integer(integer));
    let wrapping = ScalarTerm::WrappingIntegerAdd {
        scalar_type: integer,
        left: Box::new(scalar.clone()),
        right: Box::new(literal.clone()),
    };
    for endpoint in [field, wrapping] {
        let finite = Proposition::LessThan(endpoint.clone(), literal.clone());
        let mathematical = lift_fixed_integer_relation(&finite).unwrap();
        assert_eq!(
            lower_integer_math_relation(&mathematical),
            Some(finite.clone())
        );
        for (requirement, goal) in [
            (finite.clone(), mathematical.clone()),
            (mathematical.clone(), finite),
        ] {
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::Assumption { index: 0 },
            };
            check_proof_evidence(&context, &goal, from_ref(&requirement), &[], &proof).unwrap();
            crate::verify_bounded_proof_evidence(
                &context,
                &goal,
                &[requirement],
                &[],
                &proof,
                &mut crate::Budget::default(),
            )
            .unwrap();
        }
        let wrong = Proposition::IntegerMathLessThan(
            IntegerMathTerm::embed(scalar.clone()).unwrap(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(10)),
        );
        let proof = ProofNode {
            conclusion: wrong.clone(),
            rule: ProofRule::Assumption { index: 0 },
        };
        assert!(check_proof_evidence(&context, &wrong, &[mathematical], &[], &proof).is_err());
    }
    let other = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let mixed = Proposition::IntegerMathLessThan(
        IntegerMathTerm::embed(scalar).unwrap(),
        IntegerMathTerm::MathValue {
            source_type: other,
            value,
        },
    );
    assert!(lower_integer_math_relation(&mixed).is_none());
    let outside = Proposition::IntegerMathLessThan(
        IntegerMathTerm::MathValue {
            source_type: integer,
            value,
        },
        IntegerMathTerm::literal(IntegerValue::Unsigned(256)),
    );
    assert!(lower_integer_math_relation(&outside).is_none());

    let mut deep = literal.clone();
    for _ in 0..65 {
        deep = ScalarTerm::WrappingIntegerAdd {
            scalar_type: integer,
            left: Box::new(deep),
            right: Box::new(literal.clone()),
        };
    }
    let oversized = Proposition::LessThan(deep, literal);
    assert!(lift_fixed_integer_relation(&oversized).is_none());
    assert!(lift_exact_integer_relation(&oversized).is_none());
    assert!(
        crate::decide_primitive(
            &context,
            &oversized,
            terminal_psi::PrimitiveJudgment::ClosedIntegerRelation
        )
        .is_err()
    );
}

/// Under the impossible case `224 == 0`, the prover derives the math relation
/// `160 <= 0` from `160 <= 224` and the case, then restates it as the `u8`
/// relation the goal asks for (the UTF-8 check of zeroed `[u8; N] in Utf8`
/// storage). Two bare literals name no carrier, so the kernel compares the
/// restatement by lifting the claimed `u8` relation. A restatement that
/// changes a literal is still refused.
#[test]
fn a_closed_math_relation_restates_as_the_fixed_relation_it_lifts_from() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let u8_literal = |value| ScalarTerm::integer(byte, IntegerValue::Unsigned(value)).unwrap();
    let math = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
    let node = |conclusion, rule| ProofNode { conclusion, rule };
    let closed = || ProofRule::Primitive(terminal_psi::PrimitiveJudgment::ClosedIntegerRelation);
    let impossible = Proposition::Equal(u8_literal(224), u8_literal(0));
    let derived = node(
        Proposition::IntegerMathLessOrEqual(math(160), math(0)),
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: std::sync::Arc::new(node(
                Proposition::IntegerMathLessOrEqual(math(160), math(224)),
                closed(),
            )),
            middle_less_or_equal_right: std::sync::Arc::new(node(
                Proposition::IntegerMathLessOrEqual(math(224), math(0)),
                ProofRule::IntegerOrderSubstitution {
                    relation: std::sync::Arc::new(node(
                        Proposition::IntegerMathLessOrEqual(math(224), math(224)),
                        closed(),
                    )),
                    equality: std::sync::Arc::new(node(
                        Proposition::IntegerMathEqual(math(0), math(224)),
                        ProofRule::Assumption { index: 0 },
                    )),
                    endpoint: 1,
                },
            )),
        },
    );
    let context = PropositionContext::default();
    let under_case = |claimed: Proposition| {
        let goal = Proposition::Implication {
            premise: Box::new(impossible.clone()),
            conclusion: Box::new(claimed.clone()),
        };
        let proof = node(
            goal.clone(),
            ProofRule::ImplicationIntroduction {
                body: std::sync::Arc::new(crate::restate_integer_relation(
                    claimed,
                    derived.clone(),
                    1,
                )),
            },
        );
        check_proof_evidence(&context, &goal, &[], &[], &proof)
    };
    under_case(Proposition::LessOrEqual(u8_literal(160), u8_literal(0))).unwrap();
    assert!(matches!(
        under_case(Proposition::LessOrEqual(u8_literal(161), u8_literal(0))),
        Err(crate::ProofError::AssumptionConclusionMismatch(1, _))
    ));
    assert!(matches!(
        under_case(Proposition::LessOrEqual(u8_literal(0), u8_literal(160))),
        Err(crate::ProofError::AssumptionConclusionMismatch(1, _))
    ));
}
