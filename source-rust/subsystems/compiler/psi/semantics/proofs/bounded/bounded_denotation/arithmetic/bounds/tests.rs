// End-to-end tests verifying that quotient/remainder, correlated add/sub/mul, direct
// saturating/wrapping/shift/div, and wide-carrier NAF integer bounds derive without rule axioms.

use bignum::BigInt;
use semantic_vocabulary::{
    IntegerMathTerm, Proposition, PropositionContext, ScalarTerm, ScalarType,
};
use terminal_psi::IntegerAffineWitness;

use crate::bounded_denotation::denote_bounded_proof_evidence;
use crate::proof::assumption_proof;
use crate::test_dsl::*;
use crate::{AcceptedProofRule, affine_witness};

fn two_interval_premise(
    left: &ScalarTerm,
    left_lower: ScalarTerm,
    left_upper: ScalarTerm,
    right: &ScalarTerm,
    right_lower: ScalarTerm,
    right_upper: ScalarTerm,
    lower_first: bool,
) -> Proposition {
    let left_low = prop_le(left_lower, left.clone());
    let left_high = prop_le(left.clone(), left_upper);
    let right_low = prop_le(right_lower, right.clone());
    let right_high = prop_le(right.clone(), right_upper);
    conjunction(if lower_first {
        [left_low, left_high, right_low, right_high]
    } else {
        [left_high, left_low, right_high, right_low]
    })
}

fn verify_direct_closure(
    context: &PropositionContext,
    target: ScalarTerm,
    root: ScalarTerm,
    premise: Proposition,
    goal: Proposition,
    expected_closure: usize,
    label: &str,
) {
    let checked = verify_affine_from_premise(
        context,
        Some(&premise),
        &[],
        direct_affine_witness(root, target),
        &goal,
    )
    .unwrap_or_else(|error| panic!("{label} failed: {error:?}"));
    assert_eq!(
        closure_len(&checked),
        expected_closure,
        "{label}: unexpected assumption closure size"
    );
}

fn verify_no_pi(
    label: &str,
    context: &PropositionContext,
    premise: Option<&Proposition>,
    axioms: &[Proposition],
    witness: IntegerAffineWitness,
    goal: &Proposition,
) {
    let checked = verify_affine_from_premise(context, premise, axioms, witness, goal)
        .unwrap_or_else(|error| panic!("{label} failed: {error:?}"));
    assert_closure_has_no_pi(label, &checked);
}

#[test]
fn quotient_and_remainder_dividend_bounds_derive_without_rule_axioms() {
    let i16_type = signed_type(16);
    let (dividend, divisor, result) = (
        int_var(1, i16_type),
        int_var(2, i16_type),
        int_var(3, i16_type),
    );
    let literal = |value: i128| signed_lit(i16_type, value);
    let context = int_context(3, i16_type);

    let quotient_definition = prop_eq(
        result.clone(),
        exact_div(i16_type, dividend.clone(), divisor.clone()),
    );
    let witness = affine_witness(dividend.clone(), result.clone(), vec![0], vec![None]);

    // 1. Quotient <= dividend (with L = 2 >= 0 and 0 < divisor): only {dividend, divisor, result} in closure.
    let nonstrict_premise = conjunction([
        prop_le(literal(2), dividend.clone()),
        prop_lt(literal(0), divisor.clone()),
    ]);
    let nonstrict_goal = prop_le(result.clone(), dividend.clone());
    let denoted_nonstrict = denote_bounded_proof_evidence(
        &context,
        &nonstrict_goal,
        std::slice::from_ref(&nonstrict_premise),
        std::slice::from_ref(&quotient_definition),
        &affine_bound_proof(
            &nonstrict_goal,
            assumption_proof(nonstrict_premise.clone(), 0),
            witness.clone(),
        ),
    )
    .expect("non-strict quotient bound derives cleanly");
    assert!(
        denoted_nonstrict
            .rules
            .contains(&AcceptedProofRule::IntegerQuotientAtMostDividend)
    );
    assert_eq!(closure_len(&denoted_nonstrict), 3);

    // 2. Quotient < dividend (0 < dividend and 1 < divisor): zero rule_instance or law axioms.
    let strict_premise = conjunction([
        prop_lt(literal(0), dividend.clone()),
        prop_lt(literal(1), divisor.clone()),
    ]);
    let strict_goal = prop_lt(result.clone(), dividend.clone());
    let denoted_strict = denote_bounded_proof_evidence(
        &context,
        &strict_goal,
        std::slice::from_ref(&strict_premise),
        std::slice::from_ref(&quotient_definition),
        &affine_bound_proof(
            &strict_goal,
            assumption_proof(strict_premise.clone(), 0),
            witness.clone(),
        ),
    )
    .expect("strict quotient bound derives cleanly");
    assert_eq!(closure_len(&denoted_strict), 3);

    // 3. Negative twin: strict quotient decrease must fail when divisor is only > 0.
    let forged_strict = affine_bound_proof(
        &strict_goal,
        assumption_proof(nonstrict_premise.clone(), 0),
        witness.clone(),
    );
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &strict_goal,
            std::slice::from_ref(&nonstrict_premise),
            std::slice::from_ref(&quotient_definition),
            &forged_strict,
        )
        .is_err()
    );

    // 4. Remainder within dividend (both upper clamping negative U -> 0 and lower clamping positive L -> 0).
    let remainder_definition = prop_eq(
        result.clone(),
        exact_rem(i16_type, dividend.clone(), divisor.clone()),
    );
    for (dividend_bound, goal) in [
        (
            prop_le(dividend.clone(), literal(-5)),
            prop_le(result.clone(), literal(0)),
        ),
        (
            prop_le(literal(5), dividend.clone()),
            prop_le(literal(0), result.clone()),
        ),
        (
            prop_le(literal(-9), dividend.clone()),
            prop_le(literal(-9), result.clone()),
        ),
    ] {
        let premise = conjunction([dividend_bound, prop_lt(divisor.clone(), literal(-1))]);
        let denoted = denote_bounded_proof_evidence(
            &context,
            &goal,
            std::slice::from_ref(&premise),
            std::slice::from_ref(&remainder_definition),
            &affine_bound_proof(&goal, assumption_proof(premise.clone(), 0), witness.clone()),
        )
        .expect("remainder dividend bound derives cleanly");
        assert!(
            denoted
                .rules
                .contains(&AcceptedProofRule::IntegerRemainderWithinDividend)
        );
        assert_eq!(closure_len(&denoted), 3);
    }
}

#[test]
fn correlated_add_arbitrary_and_open_endpoints_derive_without_rule_axioms() {
    let u64_type = unsigned_type(64);
    let (position, start, capacity, remaining) = (
        int_var(1, u64_type),
        int_var(2, u64_type),
        int_var(3, u64_type),
        int_var(4, u64_type),
    );
    let literal = |value: u128| unsigned_lit(u64_type, value);
    let context = int_context(4, u64_type);

    let add_target = exact_add(u64_type, position.clone(), start.clone());
    let math_sum = math_add(math_var(1, u64_type), math_var(2, u64_type));

    // 1. Non-carrier literal endpoint (`8184`, as in windows_filesystem_reparse_data.omg):
    //    `position <= remaining` with `remaining == 8184 - start` proves `position + start <= 8184`.
    let literal_complement = prop_eq(
        remaining.clone(),
        exact_sub(u64_type, literal(8184), start.clone()),
    );
    let upper_premise = prop_le(position, remaining.clone());
    let goal_8184 = math_le(math_sum.clone(), math_unsigned(8184));
    let checked = verify_affine_from_premise(
        &context,
        Some(&upper_premise),
        std::slice::from_ref(&literal_complement),
        affine_witness(remaining.clone(), add_target.clone(), vec![0], vec![None]),
        &goal_8184,
    )
    .expect("correlated add with non-carrier literal endpoint 8184 derives cleanly");
    assert_eq!(closure_len(&checked), 3);

    // 2. Open variable endpoint (`capacity`): `position <= remaining` with `remaining == capacity - start`
    //    proves `position + start <= capacity`.
    let symbolic_complement = prop_eq(
        remaining.clone(),
        exact_sub(u64_type, capacity.clone(), start),
    );
    let goal_capacity = math_le(math_sum.clone(), math_var(3, u64_type));
    verify_affine_from_premise(
        &context,
        Some(&upper_premise),
        std::slice::from_ref(&symbolic_complement),
        affine_witness(remaining.clone(), add_target.clone(), vec![0], vec![None]),
        &goal_capacity,
    )
    .expect("correlated add with open variable endpoint derives cleanly");

    // 3. Landed non-carrier variable endpoint: `capacity == 8184`, `remaining == capacity - start`,
    //    `position <= remaining` proves `position + start <= 8184`.
    let landed_axioms = [prop_eq(capacity, literal(8184)), symbolic_complement];
    verify_affine_from_premise(
        &context,
        Some(&upper_premise),
        &landed_axioms,
        affine_witness(
            remaining.clone(),
            add_target.clone(),
            vec![1],
            vec![Some(0)],
        ),
        &goal_8184,
    )
    .expect("correlated add with landed non-carrier endpoint derives cleanly");

    // Negative twin: `position <= 8184 - start` cannot prove `position + start <= 8183`.
    let tighter_goal = math_le(math_sum, math_unsigned(8183));
    assert!(
        verify_affine_from_premise(
            &context,
            Some(&upper_premise),
            std::slice::from_ref(&literal_complement),
            affine_witness(remaining, add_target, vec![0], vec![None]),
            &tighter_goal,
        )
        .is_err()
    );
}

#[test]
fn correlated_and_direct_remainder_bounds_derive_without_rule_axioms() {
    let u32_type = unsigned_type(32);
    let i32_type = signed_type(32);

    // 1. CorrelatedUnsignedRemainder: direct `a % b < b` from `0 < b` and defined `r = a % b` from `1 <= b`.
    let (unsigned_left, unsigned_right, unsigned_result) = (
        int_var(1, u32_type),
        int_var(2, u32_type),
        int_var(3, u32_type),
    );
    let unsigned_context = int_context(3, u32_type);
    let unsigned_rem = exact_rem(u32_type, unsigned_left, unsigned_right.clone());
    let positive_divisor = prop_lt(unsigned_lit(u32_type, 0), unsigned_right.clone());
    let direct_goal = prop_lt(unsigned_rem.clone(), unsigned_right.clone());
    let direct_checked = verify_affine_from_premise(
        &unsigned_context,
        Some(&positive_divisor),
        &[],
        direct_affine_witness(unsigned_right.clone(), unsigned_rem.clone()),
        &direct_goal,
    )
    .expect("direct unsigned correlated remainder derives cleanly");
    assert!(
        direct_checked
            .rules
            .contains(&AcceptedProofRule::IntegerAffineBound)
    );
    assert_eq!(closure_len(&direct_checked), 2);

    let unsigned_def = prop_eq(unsigned_result.clone(), unsigned_rem);
    let at_least_one = prop_le(unsigned_lit(u32_type, 1), unsigned_right.clone());
    let defined_goal = prop_lt(unsigned_result.clone(), unsigned_right.clone());
    let defined_checked = verify_affine_from_premise(
        &unsigned_context,
        Some(&at_least_one),
        std::slice::from_ref(&unsigned_def),
        affine_witness(unsigned_right, unsigned_result, vec![0], vec![None]),
        &defined_goal,
    )
    .expect("defined unsigned correlated remainder derives cleanly");
    assert_eq!(closure_len(&defined_checked), 3);

    // 2. CorrelatedSignedRemainder: `r = a % b`, `0 <= a && 1 <= b` => `r < b`.
    let (signed_left, signed_right, signed_result) = (
        int_var(1, i32_type),
        int_var(2, i32_type),
        int_var(3, i32_type),
    );
    let literal = |value: i128| signed_lit(i32_type, value);
    let signed_context = int_context(3, i32_type);
    let signed_rem = exact_rem(i32_type, signed_left.clone(), signed_right.clone());
    let signed_def = prop_eq(signed_result.clone(), signed_rem.clone());
    let signed_premise = conjunction([
        prop_le(literal(0), signed_left.clone()),
        prop_le(literal(1), signed_right.clone()),
    ]);
    let signed_goal = prop_lt(signed_result.clone(), signed_right.clone());
    let signed_checked = verify_affine_from_premise(
        &signed_context,
        Some(&signed_premise),
        std::slice::from_ref(&signed_def),
        affine_witness(signed_right.clone(), signed_result, vec![0], vec![None]),
        &signed_goal,
    )
    .expect("signed correlated remainder derives cleanly");
    assert_eq!(closure_len(&signed_checked), 3);

    // 3. DirectDivision (ExactIntegerRemainder): all 9 positive/negative divisor corners + negative twin.
    for (left_lo, left_hi, right_lo, right_hi, lower, expected) in [
        (0i128, 100, 3, 7, true, 0i128),
        (-4, 100, 3, 7, true, -4),
        (-20, 100, 3, 7, true, -6),
        (-20, 100, 1, 1, true, 0),
        (-20, 0, 3, 7, false, 0),
        (-20, 4, 3, 7, false, 4),
        (-20, 100, 3, 7, false, 6),
        (-20, 100, -7, -3, true, -6),
        (-20, 100, -7, -3, false, 6),
    ] {
        let premise = two_interval_premise(
            &signed_left,
            literal(left_lo),
            literal(left_hi),
            &signed_right,
            literal(right_lo),
            literal(right_hi),
            lower,
        );
        let goal = if lower {
            prop_le(literal(expected), signed_rem.clone())
        } else {
            prop_le(signed_rem.clone(), literal(expected))
        };
        verify_direct_closure(
            &signed_context,
            signed_rem.clone(),
            signed_left.clone(),
            premise,
            goal,
            2,
            &format!(
                "direct remainder ({left_lo}..={left_hi}) % ({right_lo}..={right_hi}) lower={lower}"
            ),
        );
    }

    // Negative twin: tighter than `right_hi - 1` (`a % b <= 5` for `b in 3..=7`) is refused.
    let bad_premise = two_interval_premise(
        &signed_left,
        literal(-20),
        literal(100),
        &signed_right,
        literal(3),
        literal(7),
        false,
    );
    let bad_goal = prop_le(signed_rem.clone(), literal(5));
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&bad_premise),
            &[],
            direct_affine_witness(signed_left, signed_rem),
            &bad_goal,
        )
        .is_err()
    );
}

#[test]
fn direct_multiply_and_quotient_bounds_derive_without_rule_axioms() {
    let i32_type = signed_type(32);
    let (left, right) = (int_var(1, i32_type), int_var(2, i32_type));
    let literal = |value: i128| signed_lit(i32_type, value);
    let context = int_context(2, i32_type);

    // 1. DirectMultiply (ExactIntegerMultiply): all sign combinations (lower + upper).
    let mul_target = exact_mul(i32_type, left.clone(), right.clone());
    let mul_math = math_mul(math_var(1, i32_type), math_var(2, i32_type));
    for (left_lo, left_hi, right_lo, right_hi, lower, expected) in [
        (2, 5, 3, 7, true, 6i64),
        (2, 5, 3, 7, false, 35),
        (-5, 4, -3, 7, true, -35),
        (-5, 4, -3, 7, false, 28),
        (-8, -2, -6, -1, true, 2),
        (-8, -2, -6, -1, false, 48),
        (-4, -1, 3, 9, true, -36),
        (-4, -1, 3, 9, false, -3),
        (0, 0, -5, 5, true, 0),
        (0, 0, -5, 5, false, 0),
    ] {
        let premise = two_interval_premise(
            &left,
            literal(left_lo),
            literal(left_hi),
            &right,
            literal(right_lo),
            literal(right_hi),
            lower,
        );
        let bound_literal = IntegerMathTerm::big_literal(&BigInt::from_i64(expected));
        let goal = if lower {
            math_le(bound_literal, mul_math.clone())
        } else {
            math_le(mul_math.clone(), bound_literal)
        };
        verify_direct_closure(
            &context,
            mul_target.clone(),
            left.clone(),
            premise,
            goal,
            2,
            &format!(
                "direct multiply ({left_lo}..={left_hi}) * ({right_lo}..={right_hi}) lower={lower}"
            ),
        );
    }

    // 2. DirectDivision (ExactIntegerDivide): all 16 sign/direction quadrants including non-divisible corners.
    let quot_target = exact_div(i32_type, left.clone(), right.clone());
    for (left_lo, left_hi, right_lo, right_hi, lower, expected) in [
        (7, 20, 3, 5, true, 1i128),
        (7, 20, 3, 5, false, 6),
        (-20, -7, 3, 5, true, -6),
        (-20, -7, 3, 5, false, -1),
        (-8, 8, 3, 5, true, -2),
        (-8, 8, 3, 5, false, 2),
        (-2, 2, 3, 5, true, 0),
        (-2, 2, 3, 5, false, 0),
        (-20, -7, -5, -3, true, 1),
        (-20, -7, -5, -3, false, 6),
        (7, 20, -5, -3, true, -6),
        (7, 20, -5, -3, false, -1),
        (-8, 8, -5, -3, true, -2),
        (-8, 8, -5, -3, false, 2),
        (-2, 2, -5, -3, true, 0),
        (-2, 2, -5, -3, false, 0),
    ] {
        let premise = two_interval_premise(
            &left,
            literal(left_lo),
            literal(left_hi),
            &right,
            literal(right_lo),
            literal(right_hi),
            lower,
        );
        let goal = if lower {
            prop_le(literal(expected), quot_target.clone())
        } else {
            prop_le(quot_target.clone(), literal(expected))
        };
        verify_direct_closure(
            &context,
            quot_target.clone(),
            left.clone(),
            premise,
            goal,
            2,
            &format!(
                "direct quotient ({left_lo}..={left_hi}) / ({right_lo}..={right_hi}) lower={lower}"
            ),
        );
    }

    // Negative twin: `a / b <= 5` when `a in 7..=20, b in 3..=5` (20 / 3 = 6 > 5) is refused.
    let bad_premise = two_interval_premise(
        &left,
        literal(7),
        literal(20),
        &right,
        literal(3),
        literal(5),
        false,
    );
    let bad_goal = prop_le(quot_target.clone(), literal(5));
    assert!(
        verify_affine_from_premise(
            &context,
            Some(&bad_premise),
            &[],
            direct_affine_witness(left, quot_target),
            &bad_goal,
        )
        .is_err()
    );
}

#[test]
fn chain_exact_arithmetic_bitwise_and_relative_translation_derive_without_rule_axioms() {
    let i32_type = signed_type(32);
    let u32_type = unsigned_type(32);
    let (root, step1, step2, step3, landed_lit) = (
        int_var(1, i32_type),
        int_var(2, i32_type),
        int_var(3, i32_type),
        int_var(4, i32_type),
        int_var(5, i32_type),
    );
    let signed = |value: i128| signed_lit(i32_type, value);
    let signed_context = int_context(5, i32_type);

    let (unsigned_root, unsigned_step1) = (int_var(1, u32_type), int_var(2, u32_type));
    let unsigned = |value: u128| unsigned_lit(u32_type, value);
    let unsigned_context = int_context(2, u32_type);

    // 1. Multi-step exact chain with landed literal + negative multiply + divide:
    //    root <= 10, lit = 3, step1 = root + lit (<= 13), step2 = step1 * -2 (>= -26), step3 = step2 / 5 (>= -5).
    let chain_axioms = [
        prop_eq(landed_lit.clone(), signed(3)),
        prop_eq(step1.clone(), exact_add(i32_type, root.clone(), landed_lit)),
        prop_eq(
            step2.clone(),
            exact_mul(i32_type, step1.clone(), signed(-2)),
        ),
        prop_eq(step3.clone(), exact_div(i32_type, step2.clone(), signed(5))),
    ];
    let chain_checked = verify_affine_from_premise(
        &signed_context,
        Some(&prop_le(root.clone(), signed(10))),
        &chain_axioms,
        affine_witness(
            root.clone(),
            step3,
            vec![1, 2, 3],
            vec![Some(0), None, None],
        ),
        &prop_le(signed(-5), int_var(4, i32_type)),
    )
    .expect("multi-step exact arithmetic chain derives cleanly");
    assert_eq!(closure_len(&chain_checked), 5);

    // 2. Strict translation + inverse exact add: `root < 10`, `root = step1 + 3` => `step1 < 7`.
    let inverse_axioms = [prop_eq(
        root.clone(),
        exact_add(i32_type, step1.clone(), signed(3)),
    )];
    let inverse_checked = verify_affine_from_premise(
        &signed_context,
        Some(&prop_lt(root.clone(), signed(10))),
        &inverse_axioms,
        affine_witness(root.clone(), step1.clone(), vec![0], vec![None]),
        &prop_lt(step1.clone(), signed(7)),
    )
    .expect("strict inverse add chain derives cleanly");
    assert_eq!(closure_len(&inverse_checked), 2);

    // 3. Relative translation: `root <= root`, `step1 = root + 5`, `step2 = step1 - 2` => `root < step2`.
    let relative_axioms = [
        prop_eq(step1.clone(), exact_add(i32_type, root.clone(), signed(5))),
        prop_eq(step2.clone(), exact_sub(i32_type, step1.clone(), signed(2))),
    ];
    let relative_checked = verify_affine_from_premise(
        &signed_context,
        Some(&prop_le(root.clone(), root.clone())),
        &relative_axioms,
        affine_witness(root.clone(), step2.clone(), vec![0, 1], vec![None, None]),
        &prop_lt(root.clone(), step2),
    )
    .expect("positive relative translation derives cleanly");
    assert_eq!(closure_len(&relative_checked), 3);

    // 4. Bitwise AND mask (signed Truth-rooted upper & lower) and Bitwise OR image (3 cases).
    let and_axioms = [prop_eq(
        step1.clone(),
        bit_and(i32_type, root.clone(), signed(0x3f)),
    )];
    for goal in [
        prop_le(signed(0), step1.clone()),
        prop_le(step1.clone(), signed(0x3f)),
    ] {
        let checked = verify_affine_from_premise(
            &signed_context,
            None,
            &and_axioms,
            affine_witness(root.clone(), step1.clone(), vec![0], vec![None]),
            &goal,
        )
        .expect("signed bitwise AND mask bound derives cleanly");
        assert_eq!(closure_len(&checked), 2);
    }

    let or_axioms = [prop_eq(
        step1.clone(),
        bit_or(i32_type, root.clone(), signed(5)),
    )];
    for (premise, goal) in [
        (
            prop_le(signed(-10), root.clone()),
            prop_le(signed(-10), step1.clone()),
        ),
        (
            prop_le(root.clone(), signed(-2)),
            prop_le(step1.clone(), signed(-1)),
        ),
        (
            prop_le(root.clone(), signed(6)),
            prop_le(step1.clone(), signed(7)),
        ),
    ] {
        let checked = verify_affine_from_premise(
            &signed_context,
            Some(&premise),
            &or_axioms,
            affine_witness(root.clone(), step1.clone(), vec![0], vec![None]),
            &goal,
        )
        .expect("signed bitwise OR image bound derives cleanly");
        assert_eq!(closure_len(&checked), 2);
    }

    // 5. Unsigned remainder chain: intersected upper bound from `x <= 4`,
    //    unconditional image `9` from `Truth`, and rejection of `9` from `x <= 4`.
    let rem_axioms = [prop_eq(
        unsigned_step1.clone(),
        exact_rem(u32_type, unsigned_root.clone(), unsigned(10)),
    )];
    let unsigned_premise = prop_le(unsigned_root.clone(), unsigned(4));
    let intersected = verify_affine_from_premise(
        &unsigned_context,
        Some(&unsigned_premise),
        &rem_axioms,
        affine_witness(
            unsigned_root.clone(),
            unsigned_step1.clone(),
            vec![0],
            vec![None],
        ),
        &prop_le(unsigned_step1.clone(), unsigned(4)),
    )
    .expect("unsigned remainder dividend-intersection bound derives cleanly");
    assert_eq!(closure_len(&intersected), 2);

    let truth_remainder_goal = prop_le(unsigned_step1.clone(), unsigned(9));
    let truth_derivation = verify_affine_from_premise(
        &unsigned_context,
        None,
        &rem_axioms,
        affine_witness(
            unsigned_root.clone(),
            unsigned_step1.clone(),
            vec![0],
            vec![None],
        ),
        &truth_remainder_goal,
    )
    .expect("unsigned remainder unconditional Truth-rooted image derives cleanly");
    assert_eq!(closure_len(&truth_derivation), 2);

    let rejected_total_image = verify_affine_from_premise(
        &unsigned_context,
        Some(&unsigned_premise),
        &rem_axioms,
        affine_witness(unsigned_root, unsigned_step1, vec![0], vec![None]),
        &truth_remainder_goal,
    );
    assert!(matches!(
        rejected_total_image,
        Err(crate::BoundedDenotationError::ProofEvidence(
            crate::ProofError::IntegerAffineBoundConversion(
                crate::IntegerAffineBoundConversionError::ConclusionMismatch
            )
        ))
    ));

    // Negative twin: tighter than `0x3f` for `x & 0x3f` is refused.
    assert!(
        verify_affine_from_premise(
            &signed_context,
            None,
            &and_axioms,
            affine_witness(root, step1.clone(), vec![0], vec![None]),
            &prop_le(step1, signed(0x3e)),
        )
        .is_err()
    );
}

#[test]
fn direct_saturating_add_sub_and_multiply_derive_without_rule_axioms() {
    let u8_type = unsigned_type(8);
    let i8_type = signed_type(8);
    let (unsigned_left, unsigned_right) = (int_var(1, u8_type), int_var(2, u8_type));
    let (signed_left, signed_right) = (int_var(1, i8_type), int_var(2, i8_type));
    let unsigned = |value: u128| unsigned_lit(u8_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);
    let unsigned_context = int_context(2, u8_type);
    let signed_context = int_context(2, i8_type);

    // 1. Unsigned saturating add.
    let u_add = saturating_add(u8_type, unsigned_left.clone(), unsigned_right.clone());
    verify_direct_closure(
        &unsigned_context,
        u_add.clone(),
        unsigned_left.clone(),
        conjunction([
            prop_le(unsigned_left.clone(), unsigned(200)),
            prop_le(unsigned_right.clone(), unsigned(100)),
        ]),
        prop_le(u_add.clone(), unsigned(255)),
        2,
        "u8 sat_add upper",
    );
    verify_direct_closure(
        &unsigned_context,
        u_add.clone(),
        unsigned_left.clone(),
        conjunction([
            prop_le(unsigned(150), unsigned_left.clone()),
            prop_le(unsigned(150), unsigned_right.clone()),
        ]),
        prop_le(unsigned(255), u_add),
        2,
        "u8 sat_add lower",
    );

    // 2. Signed saturating add.
    let i_add = saturating_add(i8_type, signed_left.clone(), signed_right.clone());
    verify_direct_closure(
        &signed_context,
        i_add.clone(),
        signed_left.clone(),
        conjunction([
            prop_le(signed_left.clone(), signed(-80)),
            prop_le(signed_right.clone(), signed(-80)),
        ]),
        prop_le(i_add, signed(-128)),
        2,
        "i8 sat_add upper",
    );

    // 3. Unsigned saturating sub.
    let u_sub = saturating_sub(u8_type, unsigned_left.clone(), unsigned_right.clone());
    verify_direct_closure(
        &unsigned_context,
        u_sub.clone(),
        unsigned_left.clone(),
        conjunction([
            prop_le(unsigned_left.clone(), unsigned(10)),
            prop_le(unsigned(20), unsigned_right.clone()),
        ]),
        prop_le(u_sub.clone(), unsigned(0)),
        2,
        "u8 sat_sub upper",
    );
    verify_direct_closure(
        &unsigned_context,
        u_sub.clone(),
        unsigned_left.clone(),
        conjunction([
            prop_le(unsigned(50), unsigned_left),
            prop_le(unsigned_right, unsigned(20)),
        ]),
        prop_le(unsigned(30), u_sub),
        2,
        "u8 sat_sub lower",
    );

    // 4. Signed saturating sub.
    let i_sub = saturating_sub(i8_type, signed_left.clone(), signed_right.clone());
    verify_direct_closure(
        &signed_context,
        i_sub.clone(),
        signed_left.clone(),
        conjunction([
            prop_le(signed(100), signed_left.clone()),
            prop_le(signed_right.clone(), signed(-50)),
        ]),
        prop_le(signed(127), i_sub),
        2,
        "i8 sat_sub lower",
    );

    // 5. Signed saturating multiply (lower + upper).
    let i_mul = saturating_mul(i8_type, signed_left.clone(), signed_right.clone());
    for (lower, expected) in [(true, -128), (false, 127)] {
        let premise = two_interval_premise(
            &signed_left,
            signed(-20),
            signed(10),
            &signed_right,
            signed(-10),
            signed(20),
            lower,
        );
        let goal = if lower {
            prop_le(signed(expected), i_mul.clone())
        } else {
            prop_le(i_mul.clone(), signed(expected))
        };
        verify_direct_closure(
            &signed_context,
            i_mul.clone(),
            signed_left.clone(),
            premise,
            goal,
            2,
            "i8 sat_mul",
        );
    }

    // 6. Negative twin: claiming tighter upper bound 126 when product reaches 200 -> 127 fails.
    let bad_premise = two_interval_premise(
        &signed_left,
        signed(-20),
        signed(10),
        &signed_right,
        signed(-10),
        signed(20),
        false,
    );
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&bad_premise),
            &[],
            direct_affine_witness(signed_left, i_mul.clone()),
            &prop_le(i_mul, signed(126)),
        )
        .is_err()
    );
}

#[test]
fn direct_wrapping_add_sub_and_multiply_derive_without_rule_axioms() {
    let u8_type = unsigned_type(8);
    let i8_type = signed_type(8);
    let (unsigned_left, unsigned_right) = (int_var(1, u8_type), int_var(2, u8_type));
    let (signed_left, signed_right) = (int_var(1, i8_type), int_var(2, i8_type));
    let unsigned = |value: u128| unsigned_lit(u8_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);
    let unsigned_context = int_context(2, u8_type);
    let signed_context = int_context(2, i8_type);

    // 1. Unsigned wrapping add: 10..=100 + 20..=150 in 30..=250.
    let u_add = wrapping_add(u8_type, unsigned_left.clone(), unsigned_right.clone());
    for (lower, expected) in [(true, 30u128), (false, 250)] {
        let premise = two_interval_premise(
            &unsigned_left,
            unsigned(10),
            unsigned(100),
            &unsigned_right,
            unsigned(20),
            unsigned(150),
            lower,
        );
        let goal = if lower {
            prop_le(unsigned(expected), u_add.clone())
        } else {
            prop_le(u_add.clone(), unsigned(expected))
        };
        verify_direct_closure(
            &unsigned_context,
            u_add.clone(),
            unsigned_left.clone(),
            premise,
            goal,
            2,
            "u8 wrap_add",
        );
    }

    // 2. Signed wrapping subtract: -50..=50 - -40..=60 in -110..=90.
    let i_sub = wrapping_sub(i8_type, signed_left.clone(), signed_right.clone());
    for (lower, expected) in [(true, -110i128), (false, 90)] {
        let premise = two_interval_premise(
            &signed_left,
            signed(-50),
            signed(50),
            &signed_right,
            signed(-40),
            signed(60),
            lower,
        );
        let goal = if lower {
            prop_le(signed(expected), i_sub.clone())
        } else {
            prop_le(i_sub.clone(), signed(expected))
        };
        verify_direct_closure(
            &signed_context,
            i_sub.clone(),
            signed_left.clone(),
            premise,
            goal,
            2,
            "i8 wrap_sub",
        );
    }

    // 3. Signed wrapping multiply: -10..=10 * -12..=12 in -120..=120.
    let i_mul = wrapping_mul(i8_type, signed_left.clone(), signed_right.clone());
    for (lower, expected) in [(true, -120i128), (false, 120)] {
        let premise = two_interval_premise(
            &signed_left,
            signed(-10),
            signed(10),
            &signed_right,
            signed(-12),
            signed(12),
            lower,
        );
        let goal = if lower {
            prop_le(signed(expected), i_mul.clone())
        } else {
            prop_le(i_mul.clone(), signed(expected))
        };
        verify_direct_closure(
            &signed_context,
            i_mul.clone(),
            signed_left.clone(),
            premise,
            goal,
            2,
            "i8 wrap_mul",
        );
    }

    // 4. Negative twin: interval that wraps (-20 * 10 = -200 < -128) is refused.
    let bad_premise = two_interval_premise(
        &signed_left,
        signed(-20),
        signed(10),
        &signed_right,
        signed(-10),
        signed(10),
        false,
    );
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&bad_premise),
            &[],
            direct_affine_witness(signed_left, i_mul.clone()),
            &prop_le(i_mul, signed(120)),
        )
        .is_err()
    );
}

#[test]
fn chain_saturating_and_wrapping_bounds_derive_without_rule_axioms() {
    let u8_type = unsigned_type(8);
    let i8_type = signed_type(8);
    let (ux, uy) = (int_var(1, u8_type), int_var(2, u8_type));
    let (ix, iy) = (int_var(1, i8_type), int_var(2, i8_type));
    let unsigned_context = int_context(2, u8_type);
    let signed_context = int_context(2, i8_type);
    let unsigned = |value: u128| unsigned_lit(u8_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);

    let assert_chain_clean = |label: &str,
                              context: &PropositionContext,
                              root: &ScalarTerm,
                              target: &ScalarTerm,
                              definition: Proposition,
                              premise: Proposition,
                              goal: Proposition,
                              expected_carrier_bounds: usize| {
        let checked = verify_affine_from_premise(
            context,
            Some(&premise),
            std::slice::from_ref(&definition),
            affine_witness(root.clone(), target.clone(), vec![0], vec![None]),
            &goal,
        )
        .unwrap_or_else(|error| panic!("{label} failed: {error:?}"));
        assert!(
            checked
                .rules
                .contains(&AcceptedProofRule::IntegerAffineBound),
            "{label}: expected IntegerAffineBound in rules"
        );
        assert_eq!(
            closure_len(&checked),
            2 + expected_carrier_bounds,
            "{label}: expected 2 variables + {expected_carrier_bounds} carrier bound(s)"
        );
        assert_closure_has_no_pi(label, &checked);
    };

    // 1. Unsigned SaturatingIntegerAdd chain.
    let u_sat_add_def = prop_eq(
        uy.clone(),
        saturating_add(u8_type, ux.clone(), unsigned(50)),
    );
    assert_chain_clean(
        "u8 sat_add clamped upper",
        &unsigned_context,
        &ux,
        &uy,
        u_sat_add_def.clone(),
        prop_le(ux.clone(), unsigned(220)),
        prop_le(uy.clone(), unsigned(255)),
        0,
    );
    assert_chain_clean(
        "u8 sat_add unclamped lower",
        &unsigned_context,
        &ux,
        &uy,
        u_sat_add_def,
        prop_le(unsigned(10), ux.clone()),
        prop_le(unsigned(60), uy.clone()),
        0,
    );

    // 2. Unsigned SaturatingIntegerSubtract chain.
    let u_sat_sub_def = prop_eq(
        uy.clone(),
        saturating_sub(u8_type, ux.clone(), unsigned(20)),
    );
    assert_chain_clean(
        "u8 sat_sub clamped lower",
        &unsigned_context,
        &ux,
        &uy,
        u_sat_sub_def.clone(),
        prop_le(unsigned(10), ux.clone()),
        prop_le(unsigned(0), uy.clone()),
        0,
    );
    assert_chain_clean(
        "u8 sat_sub unclamped upper",
        &unsigned_context,
        &ux,
        &uy,
        u_sat_sub_def,
        prop_le(ux.clone(), unsigned(100)),
        prop_le(uy.clone(), unsigned(80)),
        0,
    );

    // 3. Signed SaturatingIntegerSubtract chain.
    let i_sat_sub_def = prop_eq(iy.clone(), saturating_sub(i8_type, ix.clone(), signed(50)));
    assert_chain_clean(
        "i8 sat_sub clamped lower",
        &signed_context,
        &ix,
        &iy,
        i_sat_sub_def,
        prop_le(signed(-100), ix.clone()),
        prop_le(signed(-128), iy.clone()),
        0,
    );

    // 4. Forward WrappingIntegerAdd chain.
    let u_wrap_add_def = prop_eq(uy.clone(), wrapping_add(u8_type, ux.clone(), unsigned(10)));
    assert_chain_clean(
        "u8 wrap_add safe upper",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_add_def.clone(),
        prop_le(ux.clone(), unsigned(200)),
        prop_le(uy.clone(), unsigned(210)),
        1,
    );
    assert_chain_clean(
        "u8 wrap_add lower with headroom",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_add_def.clone(),
        conjunction([
            prop_le(unsigned(10), ux.clone()),
            prop_le(ux.clone(), unsigned(245)),
        ]),
        prop_le(unsigned(20), uy.clone()),
        1,
    );

    // 5. Forward WrappingIntegerSubtract chain.
    let u_wrap_sub_def = prop_eq(uy.clone(), wrapping_sub(u8_type, ux.clone(), unsigned(10)));
    assert_chain_clean(
        "u8 wrap_sub safe lower",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_sub_def.clone(),
        prop_le(unsigned(20), ux.clone()),
        prop_le(unsigned(10), uy.clone()),
        1,
    );
    assert_chain_clean(
        "u8 wrap_sub upper with headroom",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_sub_def,
        conjunction([
            prop_le(ux.clone(), unsigned(200)),
            prop_le(unsigned(10), ux.clone()),
        ]),
        prop_le(uy.clone(), unsigned(190)),
        1,
    );

    // 6. Backward WrappingAddBackward chain: `ux = uy.wrapping_add(10)`.
    let u_wrap_back_def = prop_eq(ux.clone(), wrapping_add(u8_type, uy.clone(), unsigned(10)));
    assert_chain_clean(
        "u8 wrap_add_backward safe lower via case split",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_back_def.clone(),
        prop_le(unsigned(30), ux.clone()),
        prop_le(unsigned(20), uy.clone()),
        1,
    );
    assert_chain_clean(
        "u8 wrap_add_backward upper with headroom",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_back_def,
        conjunction([
            prop_le(ux.clone(), unsigned(200)),
            prop_le(uy.clone(), unsigned(245)),
        ]),
        prop_le(uy.clone(), unsigned(190)),
        1,
    );

    // 7. Relative translation (`Branch R`) with WrappingIntegerAdd + headroom.
    assert_chain_clean(
        "u8 wrap_add relative translation",
        &unsigned_context,
        &ux,
        &uy,
        u_wrap_add_def,
        conjunction([
            prop_le(ux.clone(), ux.clone()),
            prop_le(ux.clone(), unsigned(245)),
        ]),
        prop_lt(ux.clone(), uy.clone()),
        1,
    );
}

#[test]
fn shift_bounds_derive_without_rule_axioms() {
    let u8_type = unsigned_type(8);
    let i8_type = signed_type(8);
    let unsigned = |value: u128| unsigned_lit(u8_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);
    let (ux, uy) = (int_var(1, u8_type), int_var(3, u8_type));
    let (ix, count, iy) = (
        int_var(1, i8_type),
        int_var(2, u8_type),
        int_var(3, i8_type),
    );
    let unsigned_context = int_context(3, u8_type);
    let signed_context = typed_context(&[
        (1, ScalarType::Integer(i8_type)),
        (2, ScalarType::Integer(u8_type)),
        (3, ScalarType::Integer(i8_type)),
    ]);

    // 1. Direct left shift (signed negative lower & positive upper with bounded count).
    let ishl = exact_shl(i8_type, u8_type, ix.clone(), count.clone());
    let math_ishl = math_shl(math_var(1, i8_type), math_var(2, u8_type));
    verify_no_pi(
        "i8 direct shl negative lower",
        &signed_context,
        Some(&conjunction([
            prop_le(signed(-5), ix.clone()),
            prop_le(unsigned(1), count.clone()),
            prop_le(count.clone(), unsigned(3)),
        ])),
        &[],
        direct_affine_witness(ix.clone(), ishl.clone()),
        &math_le(
            IntegerMathTerm::big_literal(&BigInt::from_i64(-40)),
            math_ishl.clone(),
        ),
    );
    verify_no_pi(
        "i8 direct shl positive upper",
        &signed_context,
        Some(&conjunction([
            prop_le(ix.clone(), signed(7)),
            prop_le(unsigned(1), count.clone()),
            prop_le(count.clone(), unsigned(3)),
        ])),
        &[],
        direct_affine_witness(ix.clone(), ishl),
        &math_le(
            math_ishl,
            IntegerMathTerm::big_literal(&BigInt::from_i64(56)),
        ),
    );

    // 2. Direct right shift (signed negative floor division & unsigned bounded count).
    let ishr = exact_shr(i8_type, u8_type, ix.clone(), count.clone());
    verify_no_pi(
        "i8 direct shr negative lower (-3 >> 1 == -2)",
        &signed_context,
        Some(&conjunction([
            prop_le(signed(-3), ix.clone()),
            prop_le(unsigned(1), count.clone()),
            prop_le(count.clone(), unsigned(3)),
        ])),
        &[],
        direct_affine_witness(ix.clone(), ishr.clone()),
        &prop_le(signed(-2), ishr.clone()),
    );
    verify_no_pi(
        "i8 direct shr negative upper (-9 >> 2 == -3)",
        &signed_context,
        Some(&conjunction([
            prop_le(ix.clone(), signed(-9)),
            prop_le(unsigned(1), count.clone()),
            prop_le(count, unsigned(2)),
        ])),
        &[],
        direct_affine_witness(ix.clone(), ishr.clone()),
        &prop_le(ishr, signed(-3)),
    );

    // 3. Chain ShiftLeft and ShiftRight (unsigned & signed).
    let u_shl_def = prop_eq(
        uy.clone(),
        exact_shl(u8_type, u8_type, ux.clone(), unsigned(2)),
    );
    verify_no_pi(
        "u8 chain shl upper",
        &unsigned_context,
        Some(&prop_le(ux.clone(), unsigned(30))),
        std::slice::from_ref(&u_shl_def),
        affine_witness(ux, uy.clone(), vec![0], vec![None]),
        &prop_le(uy, unsigned(120)),
    );
    let i_shr_def = prop_eq(
        iy.clone(),
        exact_shr(i8_type, u8_type, ix.clone(), unsigned(1)),
    );
    verify_no_pi(
        "i8 chain shr negative upper (-3 >> 1 == -2)",
        &signed_context,
        Some(&prop_le(ix.clone(), signed(-3))),
        std::slice::from_ref(&i_shr_def),
        affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
        &prop_le(iy.clone(), signed(-2)),
    );

    // 4. Negative twin: tighter shift bound (-3 >> 1 <= -3) is refused.
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&prop_le(ix.clone(), signed(-3))),
            std::slice::from_ref(&i_shr_def),
            affine_witness(ix, iy.clone(), vec![0], vec![None]),
            &prop_le(iy, signed(-3)),
        )
        .is_err()
    );
}

#[test]
fn wrapping_and_saturating_division_bounds_derive_without_rule_axioms() {
    let u8_type = unsigned_type(8);
    let i8_type = signed_type(8);
    let unsigned = |value: u128| unsigned_lit(u8_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);
    let (ux, ud) = (int_var(1, u8_type), int_var(2, u8_type));
    let (ix, id, iy) = (
        int_var(1, i8_type),
        int_var(2, i8_type),
        int_var(3, i8_type),
    );
    let unsigned_context = int_context(3, u8_type);
    let signed_context = int_context(3, i8_type);

    // 1. Direct 4-corner unsigned WrappingIntegerDivide.
    let u_wrap_div = wrapping_div(u8_type, ux.clone(), ud.clone());
    verify_no_pi(
        "u8 direct wrapping div lower",
        &unsigned_context,
        Some(&two_interval_premise(
            &ux,
            unsigned(20),
            unsigned(200),
            &ud,
            unsigned(2),
            unsigned(5),
            true,
        )),
        &[],
        direct_affine_witness(ux, u_wrap_div.clone()),
        &prop_le(unsigned(4), u_wrap_div),
    );

    // 2. Direct 4-corner signed WrappingIntegerDivide (positive and negative divisors).
    let i_wrap_div = wrapping_div(i8_type, ix.clone(), id.clone());
    verify_no_pi(
        "i8 direct wrapping div positive divisor",
        &signed_context,
        Some(&two_interval_premise(
            &ix,
            signed(10),
            signed(127),
            &id,
            signed(2),
            signed(5),
            true,
        )),
        &[],
        direct_affine_witness(ix.clone(), i_wrap_div.clone()),
        &prop_le(signed(2), i_wrap_div.clone()),
    );
    verify_no_pi(
        "i8 direct wrapping div negative divisor (avoiding MIN / -1)",
        &signed_context,
        Some(&two_interval_premise(
            &ix,
            signed(-100),
            signed(-20),
            &id,
            signed(-5),
            signed(-2),
            true,
        )),
        &[],
        direct_affine_witness(ix.clone(), i_wrap_div.clone()),
        &prop_le(signed(4), i_wrap_div.clone()),
    );

    // 3. Chained signed SaturatingIntegerDivide with negative divisor.
    let i_sat_neg_def = prop_eq(iy.clone(), saturating_div(i8_type, ix.clone(), signed(-2)));
    verify_no_pi(
        "i8 chain saturating div negative divisor",
        &signed_context,
        Some(&prop_le(ix.clone(), signed(-20))),
        std::slice::from_ref(&i_sat_neg_def),
        affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
        &prop_le(signed(10), iy.clone()),
    );

    // 4. Chained signed WrappingIntegerDivide (positive + negative divisor).
    let i_wrap_def = prop_eq(iy.clone(), wrapping_div(i8_type, ix.clone(), signed(10)));
    verify_no_pi(
        "i8 chain wrapping div positive divisor",
        &signed_context,
        Some(&prop_le(signed(20), ix.clone())),
        std::slice::from_ref(&i_wrap_def),
        affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
        &prop_le(signed(2), iy.clone()),
    );
    let i_wrap_neg_def = prop_eq(iy.clone(), wrapping_div(i8_type, ix.clone(), signed(-2)));
    verify_no_pi(
        "i8 chain wrapping div negative divisor",
        &signed_context,
        Some(&prop_le(signed(20), ix.clone())),
        std::slice::from_ref(&i_wrap_neg_def),
        affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
        &prop_le(iy.clone(), signed(-10)),
    );

    // 5. Chained signed SaturatingIntegerDivide with Truth-rooted upper bound.
    let i_sat_def = prop_eq(iy.clone(), saturating_div(i8_type, ix.clone(), signed(10)));
    verify_no_pi(
        "i8 chain saturating div truth-rooted strict upper",
        &signed_context,
        None,
        std::slice::from_ref(&i_sat_def),
        affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
        &prop_le(iy.clone(), signed(12)),
    );

    // 6. Negative twins: tighter bound and signed wrapping MIN / -1 overflow are refused.
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&prop_le(signed(20), ix.clone())),
            std::slice::from_ref(&i_wrap_def),
            affine_witness(ix.clone(), iy.clone(), vec![0], vec![None]),
            &prop_le(signed(3), iy),
        )
        .is_err()
    );
    let overflow_premise = two_interval_premise(
        &ix,
        signed(-128),
        signed(-20),
        &id,
        signed(-4),
        signed(-1),
        true,
    );
    assert!(
        verify_affine_from_premise(
            &signed_context,
            Some(&overflow_premise),
            &[],
            direct_affine_witness(ix, i_wrap_div.clone()),
            &prop_le(signed(5), i_wrap_div),
        )
        .is_err()
    );
}

#[test]
fn direct_wrapping_wide_carriers_stay_within_default_budget() {
    for bits in [16, 32, 64] {
        let integer_type = signed_type(bits);
        let literal = |value: i128| signed_lit(integer_type, value);
        let context = int_context(2, integer_type);
        let (left_operand, right_operand) = (int_var(1, integer_type), int_var(2, integer_type));
        let add = wrapping_add(integer_type, left_operand.clone(), right_operand.clone());
        let premise = two_interval_premise(
            &left_operand,
            literal(-10),
            literal(10),
            &right_operand,
            literal(1),
            literal(1),
            false,
        );
        verify_affine_from_premise(
            &context,
            Some(&premise),
            &[],
            direct_affine_witness(left_operand.clone(), add.clone()),
            &prop_le(add.clone(), literal(11)),
        )
        .expect("wide wrapping add bound verifies within default conversion budget");

        assert!(
            verify_affine_from_premise(
                &context,
                Some(&premise),
                &[],
                direct_affine_witness(left_operand, add.clone()),
                &prop_le(add, literal(10)),
            )
            .is_err()
        );
    }
}

#[test]
fn wide_carrier_multiply_bounds_verify_with_naf_reduction() {
    let i64_type = signed_type(64);
    let literal = |value: i128| signed_lit(i64_type, value);
    let context = int_context(2, i64_type);
    let (left, right) = (int_var(1, i64_type), int_var(2, i64_type));
    let check = |target: ScalarTerm, premise: &Proposition, goal: Proposition| {
        verify_affine_from_premise(
            &context,
            Some(premise),
            &[],
            direct_affine_witness(left.clone(), target),
            &goal,
        )
    };

    // Saturating i64::MIN..=i64::MAX * i64::MIN..=i64::MAX exercises
    // `(2^63 - 1) * (2^63 - 1)` through the NAF trailing-ones collapse.
    let sat_mul = saturating_mul(i64_type, left.clone(), right.clone());
    let full_premise = two_interval_premise(
        &left,
        literal(i64::MIN as i128),
        literal(i64::MAX as i128),
        &right,
        literal(i64::MIN as i128),
        literal(i64::MAX as i128),
        false,
    );
    check(
        sat_mul.clone(),
        &full_premise,
        prop_le(sat_mul.clone(), literal(i64::MAX as i128)),
    )
    .expect("full-range saturating i64 multiply upper bound must verify");
    assert!(
        check(
            sat_mul.clone(),
            &full_premise,
            prop_le(sat_mul, literal((i64::MAX - 1) as i128)),
        )
        .is_err(),
        "tighter saturating upper bound must be refused"
    );

    // Wrapping multiply with a non-trivial run-of-ones bound fits in i64
    // when paired with a small constant factor; out-of-range wrapping is refused.
    let wrap_mul = wrapping_mul(i64_type, left.clone(), right.clone());
    let mixed_premise = two_interval_premise(
        &left,
        literal(-7),
        literal(0x7fff_0000_ffff),
        &right,
        literal(15),
        literal(15),
        false,
    );
    check(
        wrap_mul.clone(),
        &mixed_premise,
        prop_le(wrap_mul.clone(), literal(0x7fff_0000_ffff_i128 * 15)),
    )
    .expect("in-range wrapping multiply with repeated constant corners must verify");
    assert!(
        check(
            wrap_mul.clone(),
            &mixed_premise,
            prop_le(wrap_mul.clone(), literal(0x7fff_0000_ffff_i128 * 15 - 1)),
        )
        .is_err(),
        "tighter wrapping multiply upper bound must be refused"
    );
    assert!(
        check(
            wrap_mul.clone(),
            &full_premise,
            prop_le(wrap_mul, literal(i64::MAX as i128)),
        )
        .is_err(),
        "out-of-range wrapping multiply over full i64 carrier must be refused"
    );
}
