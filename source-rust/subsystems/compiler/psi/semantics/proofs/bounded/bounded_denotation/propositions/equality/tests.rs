// Unit tests for `ValueEqualityTransport` across integer comparison/conjunction bridges,
// closed quot/rem/bitwise/wrapping-shift folding, raw float bits, and hardware-write predicates.

use std::sync::Arc;

use mathematical_kernel::Budget;
use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm, ScalarType};
use terminal_psi::{ProofNode, ProofRule};

use crate::bounded_denotation::{denote_bounded_proof_evidence, verify_bounded_proof_evidence};
use crate::proof::assumption_proof;
use crate::test_dsl::*;

#[test]
fn value_equality_transport_bridges_integer_comparisons_and_reflexive_contradictions() {
    let u64_type = unsigned_type(64);
    let (left, right, flag) = (int_var(1, u64_type), int_var(2, u64_type), bool_var(3));
    let context = typed_context(&[
        (1, ScalarType::Integer(u64_type)),
        (2, ScalarType::Integer(u64_type)),
        (
            3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);

    // 1. `flag == true` with `flag == (left < right)` proves `left < right` with zero arithmetic law assumptions.
    let less_than_definition = prop_eq(
        flag.clone(),
        int_lt_term(u64_type, left.clone(), right.clone()),
    );
    let premise_true = prop_eq(flag.clone(), ScalarTerm::boolean(true));
    let goal_less_than = prop_lt(left.clone(), right.clone());
    let checked = denote_transport_ok(
        &context,
        Some(&premise_true),
        std::slice::from_ref(&less_than_definition),
        &goal_less_than,
        assumption_proof(premise_true.clone(), 0),
        axiom_arcs(std::slice::from_ref(&less_than_definition)),
        "flag == true with flag == (left < right) proves left < right",
    );
    assert_eq!(closure_len(&checked), 3);

    // 2. `flag == false` with `flag == (left == right)` proves `(left < right) || (right < left)`.
    let equal_definition = prop_eq(
        flag.clone(),
        int_eq_term(u64_type, left.clone(), right.clone()),
    );
    let premise_false = prop_eq(flag.clone(), ScalarTerm::boolean(false));
    let goal_not_equal = disjunction([
        prop_lt(left.clone(), right.clone()),
        prop_lt(right.clone(), left.clone()),
    ]);
    let checked_not_equal = denote_transport_ok(
        &context,
        Some(&premise_false),
        std::slice::from_ref(&equal_definition),
        &goal_not_equal,
        assumption_proof(premise_false.clone(), 0),
        axiom_arcs(std::slice::from_ref(&equal_definition)),
        "flag == false with flag == (left == right) proves left < right || right < left",
    );
    assert_eq!(closure_len(&checked_not_equal), 3);

    // 3. `left < left` refutes an arbitrary impossible equality `flag == false` with `flag == (left == left)`.
    let reflexive_less = prop_lt(left.clone(), left.clone());
    let reflexive_equal_def = prop_eq(flag, int_eq_term(u64_type, left.clone(), left));
    let checked_contradiction = denote_transport_ok(
        &context,
        Some(&reflexive_less),
        std::slice::from_ref(&reflexive_equal_def),
        &premise_false,
        assumption_proof(reflexive_less.clone(), 0),
        axiom_arcs(std::slice::from_ref(&reflexive_equal_def)),
        "open irreflexive left < left refutes impossible goal",
    );
    assert_eq!(closure_len(&checked_contradiction), 2);

    // 4. Negative twin: `flag == false` with `flag == (left < right)` cannot prove `left < right`.
    let forged = transport_proof(
        goal_less_than.clone(),
        assumption_proof(premise_false.clone(), 0),
        axiom_arcs(std::slice::from_ref(&less_than_definition)),
    );
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &goal_less_than,
            std::slice::from_ref(&premise_false),
            std::slice::from_ref(&less_than_definition),
            &forged,
        )
        .is_err()
    );
}

#[test]
fn value_equality_transport_refutes_inhabited_negation() {
    let u64_type = unsigned_type(64);
    let subject = int_var(1, u64_type);
    let zero = unsigned_lit(u64_type, 0);
    let one = unsigned_lit(u64_type, 1);
    let context = int_context(1, u64_type);

    let not_zero = implication(
        prop_eq(subject.clone(), zero.clone()),
        Proposition::Falsehood,
    );
    let refuted = implication(Proposition::Truth, Proposition::Falsehood);
    let equals_zero = prop_eq(subject.clone(), zero);
    let checked = denote_transport_ok(
        &context,
        Some(&not_zero),
        std::slice::from_ref(&equals_zero),
        &refuted,
        assumption_proof(not_zero.clone(), 0),
        axiom_arcs(std::slice::from_ref(&equals_zero)),
        "!(subject == 0) with subject == 0 transports to Truth -> Falsehood",
    );
    assert_eq!(closure_len(&checked), 1);

    // Negative twin: `subject == 1` does not inhabit `subject == 0`.
    let equals_one = prop_eq(subject, one);
    let forged = transport_proof(
        refuted.clone(),
        assumption_proof(not_zero.clone(), 0),
        axiom_arcs(std::slice::from_ref(&equals_one)),
    );
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &refuted,
            std::slice::from_ref(&not_zero),
            std::slice::from_ref(&equals_one),
            &forged,
        )
        .is_err()
    );
}

#[test]
fn value_equality_transport_folds_closed_quot_rem_and_bitwise_bounds() {
    let i32_type = signed_type(32);
    let u32_type = unsigned_type(32);
    let (state0, state1, unsigned_value) = (
        int_var(1, i32_type),
        int_var(2, i32_type),
        int_var(3, u32_type),
    );
    let context = typed_context(&[
        (1, ScalarType::Integer(i32_type)),
        (2, ScalarType::Integer(i32_type)),
        (3, ScalarType::Integer(u32_type)),
    ]);

    let signed = |value: i128| signed_lit(i32_type, value);
    let unsigned = |value: u128| unsigned_lit(u32_type, value);

    // 1. Closed `int_rem`: `state0 = 42`, `state1 = (state0 * 1103 + 12345) % 65536` proves `state1 == 58671`.
    let lcg_remainder = |seed: ScalarTerm| {
        exact_rem(
            i32_type,
            exact_add(
                i32_type,
                exact_mul(i32_type, seed, signed(1103)),
                signed(12345),
            ),
            signed(65536),
        )
    };
    let axioms = [
        prop_eq(state0.clone(), signed(42)),
        prop_eq(state1.clone(), lcg_remainder(state0.clone())),
    ];
    let goal_rem = prop_eq(state1.clone(), signed(58671));
    denote_transport_ok(
        &context,
        None,
        &axioms,
        &goal_rem,
        closed_int_proof(prop_eq(lcg_remainder(signed(42)), signed(58671))),
        axiom_arcs(&axioms),
        "closed LCG remainder folds to 58671",
    );

    // Negative twin for closed remainder.
    let wrong_rem = prop_eq(state1.clone(), signed(58670));
    let wrong_proof = transport_proof(
        wrong_rem.clone(),
        closed_int_proof(prop_eq(lcg_remainder(signed(42)), signed(58670))),
        axiom_arcs(&axioms),
    );
    assert!(
        denote_bounded_proof_evidence(&context, &wrong_rem, &[], &axioms, &wrong_proof).is_err()
    );

    // 2. Signed negative dividend & negative divisor remainder: `(-17) % (-5) == -2`.
    let neg_rem = |seed: ScalarTerm| exact_rem(i32_type, seed, signed(-5));
    let neg_axioms = [
        prop_eq(state0.clone(), signed(-17)),
        prop_eq(state1.clone(), neg_rem(state0)),
    ];
    let goal_neg = prop_eq(state1, signed(-2));
    denote_transport_ok(
        &context,
        None,
        &neg_axioms,
        &goal_neg,
        closed_int_proof(prop_eq(neg_rem(signed(-17)), signed(-2))),
        axiom_arcs(&neg_axioms),
        "closed signed (-17) % (-5) folds to -2",
    );

    // 3. Open-left bitwise AND mask bound: `(x ^ (x << 13)) & 255 <= 2147483647`.
    let seed_u32 = unsigned(2463534242);
    let masked = bit_and(
        u32_type,
        bit_xor(
            u32_type,
            seed_u32.clone(),
            wrapping_shl(u32_type, u32_type, seed_u32, unsigned(13)),
        ),
        unsigned(255),
    );
    let eq_mask = prop_eq(unsigned_value.clone(), masked.clone());
    let goal_mask = prop_le(unsigned_value.clone(), unsigned(2147483647));
    denote_transport_ok(
        &context,
        None,
        std::slice::from_ref(&eq_mask),
        &goal_mask,
        closed_int_proof(prop_le(masked, unsigned(2147483647))),
        axiom_arcs(std::slice::from_ref(&eq_mask)),
        "(closed xor & 255) <= 2147483647 checks via int_and_le_right_any_left",
    );

    // 4. Closed nonnegative bitwise AND/OR folding (`12 & 10 == 8`, `12 | 10 == 14`).
    for (term, expected, label) in [
        (
            bit_and(u32_type, unsigned(12), unsigned(10)),
            8u128,
            "closed 12 & 10 folds to 8",
        ),
        (
            bit_or(u32_type, unsigned(12), unsigned(10)),
            14u128,
            "closed 12 | 10 folds to 14",
        ),
    ] {
        let eq_axiom = prop_eq(unsigned_value.clone(), term.clone());
        let goal = prop_eq(unsigned_value.clone(), unsigned(expected));
        denote_transport_ok(
            &context,
            None,
            std::slice::from_ref(&eq_axiom),
            &goal,
            closed_int_proof(prop_eq(term, unsigned(expected))),
            axiom_arcs(std::slice::from_ref(&eq_axiom)),
            label,
        );
    }
}

#[test]
fn value_equality_transport_bridges_conjunction_and_negated_boolean_inequality() {
    let i32_type = signed_type(32);
    let (left, right, level, flag) = (
        int_var(1, i32_type),
        int_var(2, i32_type),
        int_var(3, i32_type),
        bool_var(4),
    );
    let context = typed_context(&[
        (1, ScalarType::Integer(i32_type)),
        (2, ScalarType::Integer(i32_type)),
        (3, ScalarType::Integer(i32_type)),
        (
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);

    let flag_definition = prop_eq(
        flag.clone(),
        bool_not(bool_eq(
            int_lt_term(i32_type, level.clone(), left.clone()),
            int_lt_term(i32_type, level.clone(), right.clone()),
        )),
    );
    // `((level < left /\ level < right) \/ (left <= level /\ right <= level))` proves `flag == false`.
    let premise = disjunction([
        conjunction([
            prop_lt(level.clone(), left.clone()),
            prop_lt(level.clone(), right.clone()),
        ]),
        conjunction([prop_le(left.clone(), level.clone()), prop_le(right, level)]),
    ]);
    let goal = prop_eq(flag.clone(), ScalarTerm::boolean(false));
    let checked = denote_transport_ok(
        &context,
        Some(&premise),
        std::slice::from_ref(&flag_definition),
        &goal,
        assumption_proof(premise.clone(), 0),
        axiom_arcs(std::slice::from_ref(&flag_definition)),
        "same-side comparison disjunction proves ((left > level) != (right > level)) == false",
    );
    assert_eq!(closure_len(&checked), 4);

    // Negative twin: same premise cannot prove `flag == true`.
    let wrong_goal = prop_eq(flag.clone(), ScalarTerm::boolean(true));
    let wrong_proof = transport_proof(
        wrong_goal.clone(),
        assumption_proof(premise.clone(), 0),
        axiom_arcs(std::slice::from_ref(&flag_definition)),
    );
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &wrong_goal,
            std::slice::from_ref(&premise),
            std::slice::from_ref(&flag_definition),
            &wrong_proof,
        )
        .is_err()
    );

    // Boolean-value + integer-equality/disequality conjunction (logic_hazard_timing pattern):
    let boolean_input = bool_var(5);
    let hazard_context = typed_context(&[
        (1, ScalarType::Integer(i32_type)),
        (
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            5,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);
    let two_literal = signed_lit(i32_type, 2);
    let hazard_definition = prop_eq(
        flag.clone(),
        bool_not(bool_eq(
            boolean_input.clone(),
            int_eq_term(i32_type, left.clone(), two_literal.clone()),
        )),
    );
    let hazard_premise = disjunction([
        conjunction([
            prop_eq(boolean_input.clone(), ScalarTerm::boolean(true)),
            prop_eq(left.clone(), two_literal.clone()),
        ]),
        conjunction([
            prop_eq(boolean_input, ScalarTerm::boolean(false)),
            disjunction([
                prop_lt(left.clone(), two_literal.clone()),
                prop_lt(two_literal, left),
            ]),
        ]),
    ]);
    let hazard_goal = prop_eq(flag, ScalarTerm::boolean(false));
    let hazard_checked = denote_transport_ok(
        &hazard_context,
        Some(&hazard_premise),
        std::slice::from_ref(&hazard_definition),
        &hazard_goal,
        assumption_proof(hazard_premise.clone(), 0),
        axiom_arcs(std::slice::from_ref(&hazard_definition)),
        "mixed boolean/equality/disequality disjunction proves (boolean_input != (left == 2)) == false",
    );
    assert_eq!(closure_len(&hazard_checked), 3);
}

#[test]
fn value_equality_transport_derives_wrapping_shifts_without_decisions() {
    let u32_type = unsigned_type(32);
    let i8_type = signed_type(8);
    let unsigned = |value: u128| unsigned_lit(u32_type, value);
    let signed = |value: i128| signed_lit(i8_type, value);
    let (s0, t1, s1, t2, s2, t3, s3, out) = (
        int_var(1, u32_type),
        int_var(2, u32_type),
        int_var(3, u32_type),
        int_var(4, u32_type),
        int_var(5, u32_type),
        int_var(6, u32_type),
        int_var(7, u32_type),
        int_var(8, u32_type),
    );
    let context = int_context(8, u32_type);
    let shl =
        |value: ScalarTerm, count: u128| wrapping_shl(u32_type, u32_type, value, unsigned(count));
    let shr =
        |value: ScalarTerm, count: u128| wrapping_shr(u32_type, u32_type, value, unsigned(count));

    // 1. Full 3-round xorshift32: only the 8 variables and BitXor (9 total) in assumption closure.
    let equations = [
        prop_eq(s0.clone(), unsigned(2463534242)),
        prop_eq(t1.clone(), shl(s0.clone(), 13)),
        prop_eq(s1.clone(), bit_xor(u32_type, s0.clone(), t1.clone())),
        prop_eq(t2.clone(), shr(s1.clone(), 17)),
        prop_eq(s2.clone(), bit_xor(u32_type, s1, t2)),
        prop_eq(t3.clone(), shl(s2.clone(), 5)),
        prop_eq(s3.clone(), bit_xor(u32_type, s2, t3)),
        prop_eq(out.clone(), bit_and(u32_type, s3, unsigned(255))),
    ];
    let closed_s1 = bit_xor(
        u32_type,
        unsigned(2463534242),
        shl(unsigned(2463534242), 13),
    );
    let closed_s2 = bit_xor(u32_type, closed_s1.clone(), shr(closed_s1, 17));
    let closed_s3 = bit_xor(u32_type, closed_s2.clone(), shl(closed_s2, 5));
    let closed_out = bit_and(u32_type, closed_s3, unsigned(255));
    let equality_nodes = axiom_arcs(&equations);
    let goal = prop_le(out.clone(), unsigned(2147483647));
    let checked = verify_bounded_proof_evidence(
        &context,
        &goal,
        &[],
        &equations,
        &transport_proof(
            goal.clone(),
            closed_int_proof(prop_le(closed_out.clone(), unsigned(2147483647))),
            equality_nodes.clone(),
        ),
        &mut Budget::default(),
    )
    .expect("chained wrapping shifts and xor verify cleanly within default budget");
    assert_eq!(closure_len(&checked), 9);

    // 2. Direct closed wrapping left shift (`2463534242u32 << 13 == 3516153856u32`).
    let shl_equations = [
        prop_eq(s0.clone(), unsigned(2463534242)),
        prop_eq(t1.clone(), shl(s0, 13)),
    ];
    let shl_goal = prop_eq(t1, unsigned(3516153856));
    let checked_shl = verify_bounded_proof_evidence(
        &int_context(2, u32_type),
        &shl_goal,
        &[],
        &shl_equations,
        &transport_proof(
            shl_goal.clone(),
            closed_int_proof(prop_eq(shl(unsigned(2463534242), 13), unsigned(3516153856))),
            axiom_arcs(&shl_equations),
        ),
        &mut Budget::default(),
    )
    .expect("u32 wrapping shift left verifies cleanly without decisions");
    assert_eq!(closure_len(&checked_shl), 2);

    // 3. Signed wrapping shifts with wrapped counts (`-65i8 << 9 == 126i8`, `-3i8 >> 9 == -2i8`).
    let (signed_input, signed_output) = (int_var(1, i8_type), int_var(2, i8_type));
    let signed_context = int_context(2, i8_type);
    for (input_value, expected_value, shift_builder, label) in [
        (
            -65i128,
            126i128,
            wrapping_shl as fn(_, _, _, _) -> _,
            "signed i8 wrapping shl with wrapped count",
        ),
        (
            -3i128,
            -2i128,
            wrapping_shr as fn(_, _, _, _) -> _,
            "signed i8 wrapping shr with wrapped count",
        ),
    ] {
        let shift_equations = [
            prop_eq(signed_input.clone(), signed(input_value)),
            prop_eq(
                signed_output.clone(),
                shift_builder(i8_type, i8_type, signed_input.clone(), signed(9)),
            ),
        ];
        let shift_goal = prop_eq(signed_output.clone(), signed(expected_value));
        let shift_premise = prop_eq(
            shift_builder(i8_type, i8_type, signed(input_value), signed(9)),
            signed(expected_value),
        );
        let checked_shift = verify_bounded_proof_evidence(
            &signed_context,
            &shift_goal,
            &[],
            &shift_equations,
            &transport_proof(
                shift_goal.clone(),
                closed_int_proof(shift_premise),
                axiom_arcs(&shift_equations),
            ),
            &mut Budget::default(),
        )
        .unwrap_or_else(|error| panic!("{label}: {error:?}"));
        assert_eq!(closure_len(&checked_shift), 2);
    }

    // 4. Negative twin: masked value is 99, so claiming `out <= 98` must be refused.
    let bad_goal = prop_le(out, unsigned(98));
    let bad_proof = transport_proof(
        bad_goal.clone(),
        closed_int_proof(prop_le(closed_out, unsigned(98))),
        equality_nodes,
    );
    assert!(
        verify_bounded_proof_evidence(
            &context,
            &bad_goal,
            &[],
            &equations,
            &bad_proof,
            &mut Budget::default(),
        )
        .is_err()
    );
}

#[test]
fn shift_left_with_opaque_unit_value_preserves_compositional_transport() {
    let u32_type = unsigned_type(32);
    let unsigned = |value: u128| unsigned_lit(u32_type, value);
    let (left, right, bit, count) = (
        int_var(1, u32_type),
        int_var(2, u32_type),
        int_var(3, u32_type),
        int_var(4, u32_type),
    );
    let context = int_context(4, u32_type);

    // `bit = left ^ right` where `left = 3`, `right = 2` evaluates to `1` yet contains an opaque
    // `IntegerBitwiseXor`. `ShiftLeft` must keep its compositional form so transport meets it cleanly.
    let equations = [
        prop_eq(left.clone(), unsigned(3)),
        prop_eq(right.clone(), unsigned(2)),
        prop_eq(bit, bit_xor(u32_type, left, right)),
        prop_eq(count, unsigned(2)),
    ];
    let equality_nodes = axiom_arcs(&equations);
    let closed_shift = math_shl(
        IntegerMathTerm::Embed(Box::new(bit_xor(u32_type, unsigned(3), unsigned(2)))),
        math_unsigned(2),
    );
    let open_shift = math_shl(math_var(3, u32_type), math_var(4, u32_type));

    let ok_goal = math_le(open_shift.clone(), math_unsigned(4));
    verify_bounded_proof_evidence(
        &context,
        &ok_goal,
        &[],
        &equations,
        &transport_proof(
            ok_goal.clone(),
            closed_int_proof(math_le(closed_shift.clone(), math_unsigned(4))),
            equality_nodes.clone(),
        ),
        &mut Budget::default(),
    )
    .expect("ShiftLeft over opaque closed expression evaluating to 1 must transport");

    // Negative twin: `(3 ^ 2) << 2 = 4`, so `<= 3` must be refused.
    let bad_goal = math_le(open_shift, math_unsigned(3));
    assert!(
        verify_bounded_proof_evidence(
            &context,
            &bad_goal,
            &[],
            &equations,
            &transport_proof(
                bad_goal.clone(),
                closed_int_proof(math_le(closed_shift, math_unsigned(3))),
                equality_nodes,
            ),
            &mut Budget::default(),
        )
        .is_err()
    );
}

#[test]
fn wrapping_shift_boolean_match_exhaustiveness_step_budget() {
    let i64_type = signed_type(64);
    let u64_type = unsigned_type(64);
    let signed = |value: i128| signed_lit(i64_type, value);
    let unsigned = |value: u128| unsigned_lit(u64_type, value);
    let context = typed_context(&[
        (1, ScalarType::Integer(i64_type)),
        (2, ScalarType::Integer(u64_type)),
        (4, ScalarType::Integer(u64_type)),
        (5, ScalarType::Integer(u64_type)),
        (6, ScalarType::Integer(i64_type)),
        (7, ScalarType::Integer(i64_type)),
        (8, ScalarType::Integer(i64_type)),
        (9, ScalarType::Integer(i64_type)),
        (10, ScalarType::Integer(i64_type)),
        (11, ScalarType::Integer(i64_type)),
        (12, ScalarType::Integer(i64_type)),
        (
            14,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            15,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            16,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            18,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            19,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);

    let (extra, v4, v5) = (
        int_var(2, u64_type),
        int_var(4, u64_type),
        int_var(5, u64_type),
    );
    let (sum, shift, v7, v8, v9, v10, v11, v12) = (
        int_var(1, i64_type),
        int_var(6, i64_type),
        int_var(7, i64_type),
        int_var(8, i64_type),
        int_var(9, i64_type),
        int_var(10, i64_type),
        int_var(11, i64_type),
        int_var(12, i64_type),
    );
    let (v14, v15, v16, v18, v19) = (
        bool_var(14),
        bool_var(15),
        bool_var(16),
        bool_var(18),
        bool_var(19),
    );

    let expanded_shift = exact_cast(
        u64_type,
        i64_type,
        exact_add(u64_type, unsigned(20), extra.clone()),
    );
    let expanded_rounded = wrapping_shr(
        i64_type,
        i64_type,
        wrapping_add(
            i64_type,
            sum.clone(),
            wrapping_shl(
                i64_type,
                i64_type,
                signed(1),
                wrapping_sub(i64_type, expanded_shift.clone(), signed(1)),
            ),
        ),
        expanded_shift,
    );
    let axioms = [
        prop_eq(v4.clone(), unsigned(20)),
        prop_eq(v5.clone(), exact_add(u64_type, v4, extra)),
        prop_eq(shift.clone(), exact_cast(u64_type, i64_type, v5)),
        prop_eq(v7.clone(), signed(1)),
        prop_eq(
            v8.clone(),
            wrapping_sub(i64_type, shift.clone(), v7.clone()),
        ),
        prop_eq(v9.clone(), wrapping_shl(i64_type, i64_type, v7, v8)),
        prop_eq(v10.clone(), wrapping_add(i64_type, sum, v9)),
        prop_eq(v11.clone(), wrapping_shr(i64_type, i64_type, v10, shift)),
        prop_eq(v12.clone(), signed(0)),
        prop_eq(v14.clone(), int_le_term(i64_type, v11, v12)),
        prop_eq(v15.clone(), ScalarTerm::Boolean(true)),
        prop_eq(v16.clone(), bool_eq(v14.clone(), v15)),
        prop_eq(v18.clone(), ScalarTerm::Boolean(false)),
        prop_eq(v19.clone(), bool_eq(v14, v18)),
    ];
    let equality_nodes = axiom_arcs(&axioms);
    let assumptions = [prop_eq(v16, ScalarTerm::Boolean(false))];
    let middle = prop_lt(signed(0), expanded_rounded.clone());
    let first_conjunct = prop_eq(v19.clone(), ScalarTerm::Boolean(true));
    let second_conjunct = prop_eq(
        v19,
        bool_eq(
            int_le_term(i64_type, expanded_rounded, signed(0)),
            ScalarTerm::Boolean(false),
        ),
    );
    let goal = conjunction([first_conjunct.clone(), second_conjunct.clone()]);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ConjunctionIntroduction(vec![
            Arc::new(transport_proof(
                first_conjunct,
                transport_proof(
                    middle,
                    assumption_proof(assumptions[0].clone(), 0),
                    equality_nodes.clone(),
                ),
                equality_nodes.clone(),
            )),
            Arc::new(transport_proof(
                second_conjunct,
                truth_proof(),
                equality_nodes,
            )),
        ]),
    };
    verify_bounded_proof_evidence(
        &context,
        &goal,
        &assumptions,
        &axioms,
        &proof,
        &mut Budget::default(),
    )
    .expect(
        "boolean equality over wrapping-shift comparison must verify within default step budget",
    );
}

#[test]
fn value_equality_transport_preserves_raw_float_bits() {
    use semantic_vocabulary::IeeeFloatValue::{Binary32, Binary64};

    for (literal, different) in [
        (Binary32(0x80000000), Binary32(0)),
        (Binary32(0x7f800001), Binary32(0x7f800002)),
        (Binary64(0xfff8000000000001), Binary64(0x7ff8000000000001)),
        (Binary64(0x8000000000000000), Binary64(0)),
    ] {
        let format = literal.format();
        let context = typed_context(&[(1, ScalarType::IeeeFloat(format))]);
        let source = float_var(1, format);
        let binding = prop_eq(source.clone(), ScalarTerm::IeeeFloatLiteral(literal));
        for expected in [literal, different] {
            let goal = prop_eq(
                ScalarTerm::ieee_float_bits(format, source.clone()).unwrap(),
                ScalarTerm::ieee_float_bits(format, ScalarTerm::IeeeFloatLiteral(expected))
                    .unwrap(),
            );
            let proof = transport_proof(
                goal.clone(),
                truth_proof(),
                axiom_arcs(std::slice::from_ref(&binding)),
            );
            let result = denote_bounded_proof_evidence(
                &context,
                &goal,
                &[],
                std::slice::from_ref(&binding),
                &proof,
            );
            if expected == literal {
                result.expect("a raw float identity determines all bits");
            } else {
                assert!(result.is_err(), "{literal:?} cannot establish {expected:?}");
            }
        }
    }
}

#[test]
fn value_equality_transport_rewrites_float_integer_conversion_and_rejects_mismatch() {
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{FloatIntegerConversion, IeeeFloatFormat};

    let unsigned64 = unsigned_type(64);
    let float64 = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let integer64 = ScalarType::Integer(unsigned64);
    let (source_first, source_second, result_first, result_second) = (
        float_var(1, IeeeFloatFormat::Binary64),
        float_var(2, IeeeFloatFormat::Binary64),
        int_var(3, unsigned64),
        int_var(4, unsigned64),
    );
    let context = typed_context(&[(1, float64), (2, float64), (3, integer64), (4, integer64)]);

    let make_operation = |name| {
        FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            name,
            &[FloatSemanticValueKind::Meaning],
            FloatSemanticValueKind::Integer(FixedInteger::unsigned(64)),
        )
        .unwrap()
        .contract_identity()
    };
    let saturating_operation = make_operation("to_u64_saturating");
    let exact_operation = make_operation("to_u64");
    let make_conversion = |source, result, operation| {
        Proposition::FloatIntegerConversion(Box::new(
            FloatIntegerConversion::new(source, result, operation).unwrap(),
        ))
    };

    let conversion_first = make_conversion(
        source_first.clone(),
        result_first.clone(),
        saturating_operation,
    );
    let conversion_second_result = make_conversion(
        source_first.clone(),
        result_second.clone(),
        saturating_operation,
    );
    let conversion_second_source = make_conversion(
        source_second.clone(),
        result_first.clone(),
        saturating_operation,
    );
    let conversion_exact_result =
        make_conversion(source_first.clone(), result_second.clone(), exact_operation);

    let result_equality = prop_eq(result_first, result_second.clone());
    let source_equality = prop_eq(source_first, source_second);

    // 1. Rewriting an unflattened conjunction containing `FloatIntegerConversion`.
    let premise_conjunction = conjunction([result_equality.clone(), conversion_first.clone()]);
    let reflexive_goal = prop_eq(result_second.clone(), result_second);
    let transported_conjunction =
        conjunction([reflexive_goal.clone(), conversion_second_result.clone()]);
    let conjunction_assumptions = [premise_conjunction.clone(), result_equality.clone()];
    let conjunction_proof = ProofNode {
        conclusion: reflexive_goal.clone(),
        rule: ProofRule::ConjunctionElimination {
            conjunction: Arc::new(transport_proof(
                transported_conjunction,
                assumption_proof(premise_conjunction, 0),
                vec![Arc::new(assumption_proof(result_equality.clone(), 1))],
            )),
            conjunct: 0,
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &reflexive_goal,
        &conjunction_assumptions,
        &[],
        &conjunction_proof,
    )
    .expect("conjunction transport over FloatIntegerConversion result must verify");

    // 2. Rewriting the floating-point source operand across a raw float equality.
    let source_assumptions = [conversion_first.clone(), source_equality.clone()];
    denote_bounded_proof_evidence(
        &context,
        &conversion_second_source,
        &source_assumptions,
        &[],
        &transport_proof(
            conversion_second_source.clone(),
            assumption_proof(conversion_first.clone(), 0),
            vec![Arc::new(assumption_proof(source_equality, 1))],
        ),
    )
    .expect("transport over FloatIntegerConversion source via float equality must verify");

    // 3. Negative twin: distinct conversion operations must not unify under equality transport.
    let mismatched_assumptions = [conversion_first.clone(), result_equality.clone()];
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &conversion_exact_result,
            &mismatched_assumptions,
            &[],
            &transport_proof(
                conversion_exact_result.clone(),
                assumption_proof(conversion_first.clone(), 0),
                vec![Arc::new(assumption_proof(result_equality, 1))],
            ),
        )
        .is_err(),
        "transport across mismatched FloatIntegerConversion operations must be rejected"
    );

    // 4. Negative twin: changing the result without an equality must be rejected.
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &conversion_second_result,
            std::slice::from_ref(&conversion_first),
            &[],
            &transport_proof(
                conversion_second_result.clone(),
                assumption_proof(conversion_first.clone(), 0),
                Vec::new(),
            ),
        )
        .is_err(),
        "transport of FloatIntegerConversion result without equality must be rejected"
    );
}

#[test]
fn value_equality_transport_rewrites_port_and_model_specific_written_and_rejects_kind_confusion() {
    let (u16_type, u8_type, u32_type, u64_type) = (
        unsigned_type(16),
        unsigned_type(8),
        unsigned_type(32),
        unsigned_type(64),
    );
    let (port_first, port_second) = (int_var(1, u16_type), int_var(2, u16_type));
    let (byte_first, byte_second) = (int_var(3, u8_type), int_var(4, u8_type));
    let (index_first, index_second) = (int_var(5, u32_type), int_var(6, u32_type));
    let (value_first, value_second) = (int_var(7, u64_type), int_var(8, u64_type));
    let context = typed_context(&[
        (1, ScalarType::Integer(u16_type)),
        (2, ScalarType::Integer(u16_type)),
        (3, ScalarType::Integer(u8_type)),
        (4, ScalarType::Integer(u8_type)),
        (5, ScalarType::Integer(u32_type)),
        (6, ScalarType::Integer(u32_type)),
        (7, ScalarType::Integer(u64_type)),
        (8, ScalarType::Integer(u64_type)),
    ]);

    let port_written_first = Proposition::PortWritten {
        port: port_first.clone(),
        byte: byte_first.clone(),
    };
    let port_written_second = Proposition::PortWritten {
        port: port_second.clone(),
        byte: byte_second.clone(),
    };
    let port_assumptions = [
        port_written_first.clone(),
        prop_eq(port_first, port_second),
        prop_eq(byte_first, byte_second),
    ];
    denote_bounded_proof_evidence(
        &context,
        &port_written_second,
        &port_assumptions,
        &[],
        &transport_proof(
            port_written_second.clone(),
            assumption_proof(port_written_first, 0),
            vec![
                Arc::new(assumption_proof(port_assumptions[1].clone(), 1)),
                Arc::new(assumption_proof(port_assumptions[2].clone(), 2)),
            ],
        ),
    )
    .expect("transport over PortWritten operands must verify");

    let msr_written_first = Proposition::ModelSpecificWritten {
        index: index_first.clone(),
        value: value_first.clone(),
    };
    let msr_written_second = Proposition::ModelSpecificWritten {
        index: index_second.clone(),
        value: value_second.clone(),
    };
    let msr_assumptions = [
        msr_written_first.clone(),
        prop_eq(index_first.clone(), index_second),
        prop_eq(value_first.clone(), value_second),
    ];
    denote_bounded_proof_evidence(
        &context,
        &msr_written_second,
        &msr_assumptions,
        &[],
        &transport_proof(
            msr_written_second.clone(),
            assumption_proof(msr_written_first.clone(), 0),
            vec![
                Arc::new(assumption_proof(msr_assumptions[1].clone(), 1)),
                Arc::new(assumption_proof(msr_assumptions[2].clone(), 2)),
            ],
        ),
    )
    .expect("transport over ModelSpecificWritten operands must verify");

    // Negative twin: PortWritten and ModelSpecificWritten denote distinct predicates.
    let same_carrier_port = Proposition::PortWritten {
        port: index_first,
        byte: value_first,
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &msr_written_first,
            std::slice::from_ref(&same_carrier_port),
            &[],
            &transport_proof(
                msr_written_first.clone(),
                assumption_proof(same_carrier_port.clone(), 0),
                Vec::new(),
            ),
        )
        .is_err(),
        "PortWritten must not transport into ModelSpecificWritten"
    );
}

#[test]
fn transport_chaining_and_non_chaining_equations_verify_and_refuse_wrong_twin() {
    use crate::accept_proof_evidence;
    use semantic_vocabulary::{IntegerValue, PropositionContext, ValueId};
    let unsigned_u64 = unsigned_type(64);
    let first_id = ValueId::new(1).unwrap();
    let second_id = ValueId::new(2).unwrap();
    let third_id = ValueId::new(3).unwrap();
    let fourth_id = ValueId::new(4).unwrap();
    let first = ScalarTerm::value(first_id, ScalarType::Integer(unsigned_u64));
    let second = ScalarTerm::value(second_id, ScalarType::Integer(unsigned_u64));
    let third = ScalarTerm::value(third_id, ScalarType::Integer(unsigned_u64));
    let fourth = ScalarTerm::value(fourth_id, ScalarType::Integer(unsigned_u64));
    let integer_literal =
        |value: u128| ScalarTerm::integer(unsigned_u64, IntegerValue::Unsigned(value)).unwrap();
    let context = PropositionContext::from_value_types([
        (first_id, ScalarType::Integer(unsigned_u64)),
        (second_id, ScalarType::Integer(unsigned_u64)),
        (third_id, ScalarType::Integer(unsigned_u64)),
        (fourth_id, ScalarType::Integer(unsigned_u64)),
    ])
    .unwrap();

    // Positive twin (multi-hop chaining equations: first == second == third == 7, fourth == first).
    let eq_first_second = Proposition::Equal(first.clone(), second.clone());
    let eq_second_third = Proposition::Equal(second.clone(), third.clone());
    let eq_third_seven = Proposition::Equal(third.clone(), integer_literal(7));
    let eq_fourth_first = Proposition::Equal(fourth.clone(), first.clone());
    let goal = Proposition::LessOrEqual(fourth.clone(), integer_literal(10));
    let premise = Proposition::LessOrEqual(integer_literal(7), integer_literal(10));
    let assumptions = vec![
        eq_first_second.clone(),
        eq_second_third.clone(),
        eq_third_seven.clone(),
        eq_fourth_first.clone(),
        premise.clone(),
    ];
    let proof = transport_proof(
        goal.clone(),
        assumption_proof(premise.clone(), 4),
        vec![
            Arc::new(assumption_proof(eq_first_second.clone(), 0)),
            Arc::new(assumption_proof(eq_second_third.clone(), 1)),
            Arc::new(assumption_proof(eq_third_seven.clone(), 2)),
            Arc::new(assumption_proof(eq_fourth_first.clone(), 3)),
        ],
    );
    accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
        .expect("chaining multi-hop transport must verify");

    // Negative twin: tighter bound `fourth <= 6` with premise `7 <= 10` must fail closed.
    let wrong_goal = Proposition::LessOrEqual(fourth.clone(), integer_literal(6));
    let wrong_proof = transport_proof(
        wrong_goal.clone(),
        assumption_proof(premise, 4),
        vec![
            Arc::new(assumption_proof(eq_first_second, 0)),
            Arc::new(assumption_proof(eq_second_third, 1)),
            Arc::new(assumption_proof(eq_third_seven, 2)),
            Arc::new(assumption_proof(eq_fourth_first, 3)),
        ],
    );
    assert!(
        accept_proof_evidence(&context, &wrong_goal, &assumptions, &[], &wrong_proof).is_err(),
        "wrong transported goal must be rejected"
    );
}
