// Unit tests for exact integer lifting/lowering across casts, address arithmetic, widenings, shifts, and closed literal restatements.

use std::slice::from_ref;
use std::sync::Arc;

use super::*;
use crate::check_proof_evidence;
use crate::proof::assumption_proof;
use crate::test_dsl::{
    closed_int_proof, exact_add, exact_cast, exact_mul, exact_shl, exact_sub, implication, int_var,
    math_add, math_embed, math_eq, math_le, math_lt, math_shl, math_sub, math_unsigned, math_var,
    order_subst_proof, proof_of, prop_eq, prop_le, prop_lt, signed_type, typed_context,
    unsigned_lit, unsigned_type, value_id, widen, wrapping_add, wrapping_shl,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, PlaceId, PropositionContext, ScalarType,
    StructuralFieldId, StructuralPlaceKind,
};
use terminal_psi::{PrimitiveJudgment, ProofRule};

fn canonical_math_eq(mut left: IntegerMathTerm, mut right: IntegerMathTerm) -> Proposition {
    if left > right {
        std::mem::swap(&mut left, &mut right);
    }
    math_eq(left, right)
}

fn assert_lift_checks_and_rejects_plus_one(
    context: &PropositionContext,
    term: &ScalarTerm,
    expected: &IntegerMathTerm,
    verify_kernel: bool,
) {
    assert_eq!(lift_exact_integer_term(term), Some(expected.clone()));
    let embedded = math_embed(term.clone());
    let goal = canonical_math_eq(embedded.clone(), expected.clone());
    let proof = closed_int_proof(goal.clone());
    check_proof_evidence(context, &goal, &[], &[], &proof).unwrap();
    if verify_kernel {
        crate::verify_bounded_proof_evidence(
            context,
            &goal,
            &[],
            &[],
            &proof,
            &mut crate::Budget::default(),
        )
        .unwrap();
    }
    let wrong = canonical_math_eq(embedded, math_add(expected.clone(), math_unsigned(1)));
    let forged = closed_int_proof(wrong.clone());
    assert!(check_proof_evidence(context, &wrong, &[], &[], &forged).is_err());
    if verify_kernel {
        assert!(
            crate::verify_bounded_proof_evidence(
                context,
                &wrong,
                &[],
                &[],
                &forged,
                &mut crate::Budget::default()
            )
            .is_err()
        );
    }
}

/// An exact cast between a count and an address changes the carrier and keeps
/// the integer (counts_and_addresses.md: an exact conversion needs "positive
/// evidence that the value fits", which the operation owes separately). Its
/// lift is its operand's, so a cast that adds one is refused.
#[test]
fn an_exact_cast_between_a_count_and_an_address_keeps_its_mathematical_value() {
    let address = IntegerType::supported_address_representation();
    let count = unsigned_type(64);
    let wide = signed_type(128);
    let address_val = int_var(1, address);
    let count_val = int_var(2, count);
    let wide_val = int_var(3, wide);
    let context = typed_context(&[
        (1, ScalarType::Integer(address)),
        (2, ScalarType::Integer(count)),
        (3, ScalarType::Integer(wide)),
    ]);
    let round_trip = exact_cast(
        address,
        count,
        exact_cast(count, address, count_val.clone()),
    );
    for (cast, expected) in [
        (
            exact_cast(count, address, count_val.clone()),
            math_embed(count_val.clone()),
        ),
        (
            exact_cast(address, count, address_val.clone()),
            math_embed(address_val.clone()),
        ),
        (
            exact_cast(wide, address, wide_val.clone()),
            math_embed(wide_val),
        ),
        (
            exact_cast(address, wide, address_val.clone()),
            math_embed(address_val.clone()),
        ),
        (round_trip, math_embed(count_val)),
    ] {
        assert_lift_checks_and_rejects_plus_one(&context, &cast, &expected, false);
    }
    // No exact conversion relates an address to an unbounded integer, so a
    // term spelled that way has no lift.
    let unbounded = IntegerType::unbounded(IntegerSign::Unsigned);
    assert!(lift_exact_integer_term(&exact_cast(address, unbounded, address_val)).is_none());
}

#[test]
fn exact_address_arithmetic_preserves_its_typed_mathematical_value() {
    let address = IntegerType::supported_address_representation();
    let count = unsigned_type(64);
    let first = int_var(1, address);
    let second = int_var(2, address);
    let offset = int_var(3, count);
    let context = typed_context(&[
        (1, ScalarType::Integer(address)),
        (2, ScalarType::Integer(address)),
        (3, ScalarType::Integer(count)),
    ]);
    for (operation, expected) in [
        (
            exact_add(address, first.clone(), offset.clone()),
            math_add(math_embed(first.clone()), math_embed(offset.clone())),
        ),
        (
            exact_add(address, offset.clone(), first.clone()),
            math_add(math_embed(offset.clone()), math_embed(first.clone())),
        ),
        (
            exact_sub(address, first.clone(), offset.clone()),
            math_sub(math_embed(first.clone()), math_embed(offset.clone())),
        ),
        (
            exact_sub(count, first.clone(), second.clone()),
            math_sub(math_embed(first.clone()), math_embed(second.clone())),
        ),
    ] {
        assert_lift_checks_and_rejects_plus_one(&context, &operation, &expected, true);
    }
    for invalid in [
        exact_add(address, first.clone(), second),
        exact_mul(address, first.clone(), offset.clone()),
        wrapping_add(address, first, offset),
    ] {
        assert!(lift_exact_integer_term(&invalid).is_none());
    }
}

#[test]
fn total_widening_preserves_the_mathematical_integer() {
    let u32_type = unsigned_type(32);
    let u64_type = unsigned_type(64);
    let i32_type = signed_type(32);
    let i64_type = signed_type(64);
    for (source_type, target_type) in [
        (u32_type, u64_type),
        (u32_type, i64_type),
        (i32_type, i64_type),
    ] {
        let source = int_var(1, source_type);
        let widened = widen(source_type, target_type, source.clone());
        let mathematical = math_embed(source);
        let context = typed_context(&[(1, ScalarType::Integer(source_type))]);
        assert_lift_checks_and_rejects_plus_one(&context, &widened, &mathematical, true);
        let wrong = canonical_math_eq(
            math_embed(widened),
            math_add(mathematical, math_unsigned(1)),
        );
        assert!(
            crate::decide_primitive(&context, &wrong, PrimitiveJudgment::ClosedIntegerRelation)
                .is_err()
        );
    }
    for (source_type, target_type) in [(u64_type, u32_type), (i32_type, u64_type)] {
        assert_eq!(
            lift_exact_integer_term(&widen(source_type, target_type, int_var(1, source_type))),
            None
        );
    }
}

#[test]
fn an_exact_left_shift_means_its_mathematical_shift_and_a_wrapping_one_does_not() {
    let value_type = unsigned_type(64);
    let count_type = unsigned_type(32);
    let value = int_var(1, value_type);
    let count = int_var(2, count_type);
    assert_eq!(
        lift_exact_integer_term(&exact_shl(
            value_type,
            count_type,
            value.clone(),
            count.clone()
        )),
        Some(math_shl(
            math_embed(value.clone()),
            math_embed(count.clone())
        ))
    );
    assert_eq!(
        lift_exact_integer_term(&wrapping_shl(value_type, count_type, value, count)),
        None
    );
}

#[test]
fn embedded_endpoints_preserve_projection_and_operation_meaning() {
    let integer_type = unsigned_type(8);
    let root = PlaceId::new(1).unwrap();
    let context = PropositionContext::from_value_types_and_places(
        [(value_id(1), ScalarType::Integer(integer_type))],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let field = ScalarTerm::integer_field_path(
        root,
        vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )],
        integer_type,
    );
    let literal = unsigned_lit(integer_type, 10);
    let scalar = int_var(1, integer_type);
    let wrapping = wrapping_add(integer_type, scalar.clone(), literal.clone());
    // Only the enclosing exact arithmetic cancels. A read from a
    // different index must remain a different mathematical atom.
    let read = |position| {
        ScalarTerm::structural_read(
            root,
            vec![semantic_vocabulary::ScalarReadProjection::Index(Box::new(
                unsigned_lit(unsigned_type(64), position),
            ))],
            ScalarType::Integer(integer_type),
        )
        .unwrap()
    };
    let difference = math_embed(exact_sub(integer_type, scalar.clone(), read(0)));
    for (offset, expected) in [(read(0), true), (read(1), false)] {
        let goal = canonical_math_eq(
            math_add(difference.clone(), math_embed(offset)),
            math_embed(scalar.clone()),
        );
        let proof = closed_int_proof(goal.clone());
        assert_eq!(
            check_proof_evidence(&context, &goal, &[], &[], &proof).is_ok(),
            expected
        );
        assert_eq!(
            crate::verify_bounded_proof_evidence(
                &context,
                &goal,
                &[],
                &[],
                &proof,
                &mut crate::Budget::default(),
            )
            .is_ok(),
            expected
        );
    }
    for endpoint in [field, wrapping] {
        let finite = prop_lt(endpoint, literal.clone());
        let mathematical = lift_fixed_integer_relation(&finite).unwrap();
        assert_eq!(
            lower_integer_math_relation(&mathematical),
            Some(finite.clone())
        );
        for (requirement, goal) in [
            (finite.clone(), mathematical.clone()),
            (mathematical.clone(), finite),
        ] {
            let proof = assumption_proof(goal.clone(), 0);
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
        let wrong = math_lt(math_embed(scalar.clone()), math_unsigned(10));
        assert!(
            check_proof_evidence(
                &context,
                &wrong,
                &[mathematical],
                &[],
                &assumption_proof(wrong.clone(), 0)
            )
            .is_err()
        );
    }
    assert!(
        lower_integer_math_relation(&math_lt(math_embed(scalar), math_var(1, unsigned_type(16))))
            .is_none()
    );
    assert!(
        lower_integer_math_relation(&math_lt(math_var(1, integer_type), math_unsigned(256)))
            .is_none()
    );

    let mut deep = literal.clone();
    for _ in 0..65 {
        deep = wrapping_add(integer_type, deep, literal.clone());
    }
    let oversized = prop_lt(deep, literal);
    assert!(lift_fixed_integer_relation(&oversized).is_none());
    assert!(lift_exact_integer_relation(&oversized).is_none());
    assert!(
        crate::decide_primitive(
            &context,
            &oversized,
            PrimitiveJudgment::ClosedIntegerRelation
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
    let byte = unsigned_type(8);
    let u8_lit = |value| unsigned_lit(byte, value);
    let impossible = prop_eq(u8_lit(224), u8_lit(0));
    let derived = proof_of(
        math_le(math_unsigned(160), math_unsigned(0)),
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: Arc::new(closed_int_proof(math_le(
                math_unsigned(160),
                math_unsigned(224),
            ))),
            middle_less_or_equal_right: Arc::new(order_subst_proof(
                math_le(math_unsigned(224), math_unsigned(0)),
                closed_int_proof(math_le(math_unsigned(224), math_unsigned(224))),
                assumption_proof(math_eq(math_unsigned(0), math_unsigned(224)), 0),
                1,
            )),
        },
    );
    let context = PropositionContext::default();
    let under_case = |claimed: Proposition| {
        let goal = implication(impossible.clone(), claimed.clone());
        let proof = proof_of(
            goal.clone(),
            ProofRule::ImplicationIntroduction {
                body: Arc::new(crate::restate_integer_relation(claimed, derived.clone(), 1)),
            },
        );
        check_proof_evidence(&context, &goal, &[], &[], &proof)
    };
    under_case(prop_le(u8_lit(160), u8_lit(0))).unwrap();
    assert!(matches!(
        under_case(prop_le(u8_lit(161), u8_lit(0))),
        Err(crate::ProofError::AssumptionConclusionMismatch(1, _))
    ));
    assert!(matches!(
        under_case(prop_le(u8_lit(0), u8_lit(160))),
        Err(crate::ProofError::AssumptionConclusionMismatch(1, _))
    ));
}
