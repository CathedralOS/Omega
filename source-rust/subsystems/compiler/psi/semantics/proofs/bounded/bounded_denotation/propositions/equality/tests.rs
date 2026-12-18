// Unit tests for `ValueEqualityTransport` across integer comparison/conjunction bridges,
// closed quot/rem/bitwise/wrapping-shift folding, raw float bits, and hardware-write predicates.

use crate::bounded_denotation::denote_bounded_proof_evidence;
use mathematical_kernel::proof_evidence_assumption_closure;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use std::sync::Arc;
use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

#[test]
fn value_equality_transport_bridges_integer_comparisons_and_reflexive_contradictions() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let v3 = ValueId::new(3).unwrap();
    let x = ScalarTerm::value(v1, ScalarType::Integer(u64_ty));
    let y = ScalarTerm::value(v2, ScalarType::Integer(u64_ty));
    let b = ScalarTerm::value(v3, ScalarType::Boolean);
    let context = PropositionContext::from_value_types([
        (v1, ScalarType::Integer(u64_ty)),
        (v2, ScalarType::Integer(u64_ty)),
        (v3, ScalarType::Boolean),
    ])
    .unwrap();

    // 1. `v3 == true` with `v3 == (v1 < v2)` proves `v1 < v2` with zero arithmetic law assumptions.
    let lt_eq = Proposition::Equal(
        b.clone(),
        ScalarTerm::integer_less_than(u64_ty, x.clone(), y.clone()).unwrap(),
    );
    let prem_true = Proposition::Equal(b.clone(), ScalarTerm::boolean(true));
    let goal_lt = Proposition::LessThan(x.clone(), y.clone());
    let proof_lt = ProofNode {
        conclusion: goal_lt.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem_true.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: lt_eq.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let checked = denote_bounded_proof_evidence(
        &context,
        &goal_lt,
        std::slice::from_ref(&prem_true),
        std::slice::from_ref(&lt_eq),
        &proof_lt,
    )
    .expect("v3 == true with v3 == (v1 < v2) proves v1 < v2");
    assert_eq!(
        proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence).len(),
        3,
        "only the two integer inputs and boolean input belong in the assumption closure"
    );

    // 2. `v3 == false` with `v3 == (v1 == v2)` proves `(v1 < v2) || (v2 < v1)`.
    let eq_def = Proposition::Equal(
        b.clone(),
        ScalarTerm::integer_equal(u64_ty, x.clone(), y.clone()).unwrap(),
    );
    let prem_false = Proposition::Equal(b.clone(), ScalarTerm::boolean(false));
    let goal_ne = Proposition::Disjunction(vec![
        Proposition::LessThan(x.clone(), y.clone()),
        Proposition::LessThan(y.clone(), x.clone()),
    ]);
    let proof_ne = ProofNode {
        conclusion: goal_ne.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem_false.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_def.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let checked_ne = denote_bounded_proof_evidence(
        &context,
        &goal_ne,
        std::slice::from_ref(&prem_false),
        std::slice::from_ref(&eq_def),
        &proof_ne,
    )
    .expect("v3 == false with v3 == (v1 == v2) proves v1 < v2 || v2 < v1");
    assert_eq!(
        proof_evidence_assumption_closure(&checked_ne.arena, &checked_ne.proof_evidence).len(),
        3,
        "disjunctive inequality transport uses zero extra assumptions"
    );

    // 3. `v1 < v1` refutes an arbitrary impossible equality `v3 == true` with `v3 == (v1 == v1 == false)`.
    let refl_lt = Proposition::LessThan(x.clone(), x.clone());
    let eq_refl_def = Proposition::Equal(
        b.clone(),
        ScalarTerm::integer_equal(u64_ty, x.clone(), x.clone()).unwrap(),
    );
    let proof_contra = ProofNode {
        conclusion: prem_false.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: refl_lt.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_refl_def.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let checked_contra = denote_bounded_proof_evidence(
        &context,
        &prem_false,
        std::slice::from_ref(&refl_lt),
        std::slice::from_ref(&eq_refl_def),
        &proof_contra,
    )
    .expect("open irreflexive v1 < v1 refutes impossible goal");
    assert_eq!(
        proof_evidence_assumption_closure(&checked_contra.arena, &checked_contra.proof_evidence)
            .len(),
        2,
        "irreflexive contradiction uses only v1 and v3"
    );

    // 4. Negative twin: `v3 == false` with `v3 == (v1 < v2)` cannot prove `v1 < v2`.
    let bad = ProofNode {
        conclusion: goal_lt.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem_false.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: lt_eq.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &goal_lt,
            std::slice::from_ref(&prem_false),
            std::slice::from_ref(&lt_eq),
            &bad,
        )
        .is_err()
    );
    let _ = IntegerValue::Unsigned(0);
}

#[test]
fn value_equality_transport_refutes_inhabited_negation() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let x = ScalarTerm::value(v1, ScalarType::Integer(u64_ty));
    let zero = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(0)).unwrap();
    let one = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(1)).unwrap();
    let context =
        PropositionContext::from_value_types([(v1, ScalarType::Integer(u64_ty))]).unwrap();

    let not_x_zero = Proposition::Implication {
        premise: Box::new(Proposition::Equal(x.clone(), zero.clone())),
        conclusion: Box::new(Proposition::Falsehood),
    };
    let refuted = Proposition::Implication {
        premise: Box::new(Proposition::Truth),
        conclusion: Box::new(Proposition::Falsehood),
    };
    let x_eq_zero = Proposition::Equal(x.clone(), zero);
    let proof = ProofNode {
        conclusion: refuted.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: not_x_zero.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: x_eq_zero.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let checked = denote_bounded_proof_evidence(
        &context,
        &refuted,
        std::slice::from_ref(&not_x_zero),
        std::slice::from_ref(&x_eq_zero),
        &proof,
    )
    .expect("!(x == 0) with x == 0 transports to Truth -> Falsehood");
    assert_eq!(
        proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence).len(),
        1,
        "only the single integer input belongs in the assumption closure"
    );

    // Negative twin: `x == 1` does not inhabit `x == 0`, so `!(x == 0)` cannot become `Truth -> Falsehood`.
    let x_eq_one = Proposition::Equal(x, one);
    let bad = ProofNode {
        conclusion: refuted.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: not_x_zero.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: x_eq_one.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &refuted,
            std::slice::from_ref(&not_x_zero),
            std::slice::from_ref(&x_eq_one),
            &bad,
        )
        .is_err()
    );
}

#[test]
fn value_equality_transport_folds_closed_quot_rem_and_bitwise_bounds() {
    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let v3 = ValueId::new(3).unwrap();
    let s0 = ScalarTerm::value(v1, ScalarType::Integer(i32_ty));
    let s1 = ScalarTerm::value(v2, ScalarType::Integer(i32_ty));
    let x_u32 = ScalarTerm::value(v3, ScalarType::Integer(u32_ty));
    let context = PropositionContext::from_value_types([
        (v1, ScalarType::Integer(i32_ty)),
        (v2, ScalarType::Integer(i32_ty)),
        (v3, ScalarType::Integer(u32_ty)),
    ])
    .unwrap();

    // 1. Closed `int_rem` (and `int_quot` inside it): `s0 = 42`, `s1 = (s0 * 1103 + 12345) % 65536`
    //    proves `s1 == 58671` (and refuses `s1 == 58670`).
    let lit_i32 = |n: i128| ScalarTerm::integer(i32_ty, IntegerValue::Signed(n)).unwrap();
    let eq_s0 = Proposition::Equal(s0.clone(), lit_i32(42));
    let lcg_rem = |seed: ScalarTerm| ScalarTerm::ExactIntegerRemainder {
        scalar_type: i32_ty,
        left: Box::new(ScalarTerm::ExactIntegerAdd {
            scalar_type: i32_ty,
            left: Box::new(ScalarTerm::ExactIntegerMultiply {
                scalar_type: i32_ty,
                left: Box::new(seed),
                right: Box::new(lit_i32(1103)),
            }),
            right: Box::new(lit_i32(12345)),
        }),
        right: Box::new(lit_i32(65536)),
    };
    let eq_s1 = Proposition::Equal(s1.clone(), lcg_rem(s0.clone()));
    let closed_rem_prop = Proposition::Equal(lcg_rem(lit_i32(42)), lit_i32(58671));
    let goal_rem = Proposition::Equal(s1.clone(), lit_i32(58671));
    let axioms = vec![eq_s0.clone(), eq_s1.clone()];
    let proof_rem = ProofNode {
        conclusion: goal_rem.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: closed_rem_prop,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: eq_s0.clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_s1.clone(),
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    denote_bounded_proof_evidence(&context, &goal_rem, &[], &axioms, &proof_rem)
        .expect("closed LCG remainder folds to 58671");

    // Negative twin for closed remainder.
    let bad_rem = Proposition::Equal(s1.clone(), lit_i32(58670));
    let bad_closed_prop = Proposition::Equal(lcg_rem(lit_i32(42)), lit_i32(58670));
    let bad_proof_rem = ProofNode {
        conclusion: bad_rem.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: bad_closed_prop,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: eq_s0,
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_s1,
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    assert!(
        denote_bounded_proof_evidence(&context, &bad_rem, &[], &axioms, &bad_proof_rem).is_err()
    );

    // 2. Signed negative dividend & negative divisor quotient/remainder: `(-17) % (-5) == -2`.
    let eq_neg_s0 = Proposition::Equal(s0.clone(), lit_i32(-17));
    let neg_rem = |seed: ScalarTerm| ScalarTerm::ExactIntegerRemainder {
        scalar_type: i32_ty,
        left: Box::new(seed),
        right: Box::new(lit_i32(-5)),
    };
    let eq_neg_s1 = Proposition::Equal(s1.clone(), neg_rem(s0));
    let closed_neg_prop = Proposition::Equal(neg_rem(lit_i32(-17)), lit_i32(-2));
    let goal_neg = Proposition::Equal(s1, lit_i32(-2));
    let neg_axioms = vec![eq_neg_s0.clone(), eq_neg_s1.clone()];
    let proof_neg = ProofNode {
        conclusion: goal_neg.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: closed_neg_prop,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: eq_neg_s0,
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_neg_s1,
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    denote_bounded_proof_evidence(&context, &goal_neg, &[], &neg_axioms, &proof_neg)
        .expect("closed signed (-17) % (-5) folds to -2");

    // 3. Open-left bitwise AND mask bound: `(x ^ (x << 13)) & 255 <= 2147483647` with zero extra axioms.
    let lit_u32 = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
    let shifted = ScalarTerm::WrappingIntegerShiftLeft {
        value_type: u32_ty,
        count_type: u32_ty,
        value: Box::new(lit_u32(2463534242)),
        count: Box::new(lit_u32(13)),
    };
    let xored = ScalarTerm::IntegerBitwiseXor {
        scalar_type: u32_ty,
        left: Box::new(lit_u32(2463534242)),
        right: Box::new(shifted),
    };
    let masked = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: u32_ty,
        left: Box::new(xored),
        right: Box::new(lit_u32(255)),
    };
    let eq_mask = Proposition::Equal(x_u32.clone(), masked.clone());
    let closed_mask_le = Proposition::LessOrEqual(masked, lit_u32(2147483647));
    let goal_le = Proposition::LessOrEqual(x_u32.clone(), lit_u32(2147483647));
    let proof_mask = ProofNode {
        conclusion: goal_le.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: closed_mask_le,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_mask.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &goal_le,
        &[],
        std::slice::from_ref(&eq_mask),
        &proof_mask,
    )
    .expect("(closed xor & 255) <= 2147483647 checks via int_and_le_right_any_left");

    // 4. Closed nonnegative bitwise AND/OR folding (`12 & 10 == 8`, `12 | 10 == 14`).
    let and_term = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: u32_ty,
        left: Box::new(lit_u32(12)),
        right: Box::new(lit_u32(10)),
    };
    let eq_and = Proposition::Equal(x_u32.clone(), and_term.clone());
    let closed_and = Proposition::Equal(and_term, lit_u32(8));
    let goal_and = Proposition::Equal(x_u32.clone(), lit_u32(8));
    let proof_and = ProofNode {
        conclusion: goal_and.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: closed_and,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_and.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &goal_and,
        &[],
        std::slice::from_ref(&eq_and),
        &proof_and,
    )
    .expect("closed 12 & 10 folds to 8");

    let or_term = ScalarTerm::IntegerBitwiseOr {
        scalar_type: u32_ty,
        left: Box::new(lit_u32(12)),
        right: Box::new(lit_u32(10)),
    };
    let eq_or = Proposition::Equal(x_u32.clone(), or_term.clone());
    let closed_or = Proposition::Equal(or_term, lit_u32(14));
    let goal_or = Proposition::Equal(x_u32, lit_u32(14));
    let proof_or = ProofNode {
        conclusion: goal_or.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: closed_or,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_or.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &goal_or,
        &[],
        std::slice::from_ref(&eq_or),
        &proof_or,
    )
    .expect("closed 12 | 10 folds to 14");
}

#[test]
fn value_equality_transport_bridges_conjunction_and_negated_boolean_inequality() {
    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let v3 = ValueId::new(3).unwrap();
    let v4 = ValueId::new(4).unwrap();
    let a = ScalarTerm::value(v1, ScalarType::Integer(i32_ty));
    let b = ScalarTerm::value(v2, ScalarType::Integer(i32_ty));
    let level = ScalarTerm::value(v3, ScalarType::Integer(i32_ty));
    let flag = ScalarTerm::value(v4, ScalarType::Boolean);
    let context = PropositionContext::from_value_types([
        (v1, ScalarType::Integer(i32_ty)),
        (v2, ScalarType::Integer(i32_ty)),
        (v3, ScalarType::Integer(i32_ty)),
        (v4, ScalarType::Boolean),
    ])
    .unwrap();

    let cmp_a = ScalarTerm::integer_less_than(i32_ty, level.clone(), a.clone()).unwrap();
    let cmp_b = ScalarTerm::integer_less_than(i32_ty, level.clone(), b.clone()).unwrap();
    let neq_bool = ScalarTerm::BooleanNot {
        operand: Box::new(ScalarTerm::BooleanEqual {
            left: Box::new(cmp_a.clone()),
            right: Box::new(cmp_b.clone()),
        }),
    };
    let flag_def = Proposition::Equal(flag.clone(), neq_bool);

    // `((level < a /\ level < b) \/ (a <= level /\ b <= level))` proves `flag == false`.
    let prem = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::LessThan(level.clone(), a.clone()),
            Proposition::LessThan(level.clone(), b.clone()),
        ]),
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(a.clone(), level.clone()),
            Proposition::LessOrEqual(b.clone(), level.clone()),
        ]),
    ]);
    let goal = Proposition::Equal(flag.clone(), ScalarTerm::boolean(false));
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: flag_def.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let checked = denote_bounded_proof_evidence(
        &context,
        &goal,
        std::slice::from_ref(&prem),
        std::slice::from_ref(&flag_def),
        &proof,
    )
    .expect("same-side comparison disjunction proves ((a > level) != (b > level)) == false");
    assert_eq!(
        proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence).len(),
        4,
        "conjunction-to-Two transport uses zero extra assumptions"
    );

    // Negative twin: same premise cannot prove `flag == true`.
    let bad_goal = Proposition::Equal(flag.clone(), ScalarTerm::boolean(true));
    let bad_proof = ProofNode {
        conclusion: bad_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: flag_def.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &bad_goal,
            std::slice::from_ref(&prem),
            std::slice::from_ref(&flag_def),
            &bad_proof,
        )
        .is_err()
    );

    // Boolean-value + integer-equality/disequality conjunction (logic_hazard_timing pattern):
    // `((boolean_input == true /\ a == 2) \/ (boolean_input == false /\ (a < 2 \/ 2 < a)))` proves
    // `flag == false` when `flag == !(boolean_input == (a == 2))`.
    let v5 = ValueId::new(5).unwrap();
    let boolean_input = ScalarTerm::value(v5, ScalarType::Boolean);
    let ctx2 = PropositionContext::from_value_types([
        (v1, ScalarType::Integer(i32_ty)),
        (v4, ScalarType::Boolean),
        (v5, ScalarType::Boolean),
    ])
    .unwrap();
    let two_lit = ScalarTerm::integer(i32_ty, IntegerValue::Signed(2)).unwrap();
    let a_eq_2 = ScalarTerm::integer_equal(i32_ty, a.clone(), two_lit.clone()).unwrap();
    let hazard_def = Proposition::Equal(
        flag.clone(),
        ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::BooleanEqual {
                left: Box::new(boolean_input.clone()),
                right: Box::new(a_eq_2),
            }),
        },
    );
    let hazard_prem = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(boolean_input.clone(), ScalarTerm::boolean(true)),
            Proposition::Equal(a.clone(), two_lit.clone()),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(boolean_input, ScalarTerm::boolean(false)),
            Proposition::Disjunction(vec![
                Proposition::LessThan(a.clone(), two_lit.clone()),
                Proposition::LessThan(two_lit, a),
            ]),
        ]),
    ]);
    let hazard_goal = Proposition::Equal(flag, ScalarTerm::boolean(false));
    let hazard_proof = ProofNode {
        conclusion: hazard_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: hazard_prem.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: hazard_def.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    let hazard_checked = denote_bounded_proof_evidence(
        &ctx2,
        &hazard_goal,
        std::slice::from_ref(&hazard_prem),
        std::slice::from_ref(&hazard_def),
        &hazard_proof,
    )
    .expect("mixed boolean/equality/disequality disjunction proves (boolean_input != (a == 2)) == false");
    assert_eq!(
        proof_evidence_assumption_closure(&hazard_checked.arena, &hazard_checked.proof_evidence)
            .len(),
        3,
        "mixed conjunction-to-Two transport uses zero extra assumptions"
    );
}

#[test]
fn value_equality_transport_derives_wrapping_shifts_without_decisions() {
    use crate::{Budget, proof_evidence_assumption_closure, verify_bounded_proof_evidence};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let lit = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
    let ilit = |n: i128| ScalarTerm::integer(i8_ty, IntegerValue::Signed(n)).unwrap();
    let var = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty));
    let (s0, t1, s1, t2, s2, t3, s3, out) = (
        var(1),
        var(2),
        var(3),
        var(4),
        var(5),
        var(6),
        var(7),
        var(8),
    );
    let ctx = PropositionContext::from_value_types(
        (1..=8).map(|id| (ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty))),
    )
    .unwrap();

    let shl = |v: ScalarTerm, c: u128| ScalarTerm::WrappingIntegerShiftLeft {
        value_type: u32_ty,
        count_type: u32_ty,
        value: Box::new(v),
        count: Box::new(lit(c)),
    };
    let shr = |v: ScalarTerm, c: u128| ScalarTerm::WrappingIntegerShiftRight {
        value_type: u32_ty,
        count_type: u32_ty,
        value: Box::new(v),
        count: Box::new(lit(c)),
    };
    let xor = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseXor {
        scalar_type: u32_ty,
        left: Box::new(l),
        right: Box::new(r),
    };
    let and = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseAnd {
        scalar_type: u32_ty,
        left: Box::new(l),
        right: Box::new(r),
    };

    // 1. Full 3-round xorshift32: wrapping shifts denote directly via kernel
    //    int_wrap_range / int_mul / int_pow2 / int_floor_div, leaving only
    //    the 8 variables and BitXor (9 total) in the assumption closure.
    let eqs = vec![
        Proposition::Equal(s0.clone(), lit(2463534242)),
        Proposition::Equal(t1.clone(), shl(s0.clone(), 13)),
        Proposition::Equal(s1.clone(), xor(s0.clone(), t1.clone())),
        Proposition::Equal(t2.clone(), shr(s1.clone(), 17)),
        Proposition::Equal(s2.clone(), xor(s1.clone(), t2.clone())),
        Proposition::Equal(t3.clone(), shl(s2.clone(), 5)),
        Proposition::Equal(s3.clone(), xor(s2.clone(), t3.clone())),
        Proposition::Equal(out.clone(), and(s3.clone(), lit(255))),
    ];
    let closed_s1 = xor(lit(2463534242), shl(lit(2463534242), 13));
    let closed_s2 = xor(closed_s1.clone(), shr(closed_s1, 17));
    let closed_s3 = xor(closed_s2.clone(), shl(closed_s2, 5));
    let closed_out = and(closed_s3, lit(255));
    let premise = Proposition::LessOrEqual(closed_out.clone(), lit(2147483647));
    let goal = Proposition::LessOrEqual(out.clone(), lit(2147483647));
    let eq_nodes: Vec<Arc<ProofNode>> = eqs
        .iter()
        .enumerate()
        .map(|(index, eq)| {
            Arc::new(ProofNode {
                conclusion: eq.clone(),
                rule: ProofRule::SemanticAxiom { index },
            })
        })
        .collect();
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: premise,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: eq_nodes.clone(),
        },
    };
    let checked =
        verify_bounded_proof_evidence(&ctx, &goal, &[], &eqs, &proof, &mut Budget::default())
            .expect("chained wrapping shifts and xor verify cleanly within default budget");
    let closure = proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence);
    assert_eq!(
        closure.len(),
        9,
        "chained wrapping-shift/xor transport must depend only on its 8 variables and BitXor"
    );

    // 2. Direct closed wrapping left shift (`2463534242u32 << 13 == 3516153856u32`)
    //    derives purely in the kernel with zero decision or operator axioms.
    let shl_eqs = vec![
        Proposition::Equal(s0.clone(), lit(2463534242)),
        Proposition::Equal(t1.clone(), shl(s0.clone(), 13)),
    ];
    let shl_goal = Proposition::Equal(t1.clone(), lit(3516153856));
    let shl_prem = Proposition::Equal(shl(lit(2463534242), 13), lit(3516153856));
    let shl_proof = ProofNode {
        conclusion: shl_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: shl_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: shl_eqs[0].clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: shl_eqs[1].clone(),
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    let shl_ctx = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(u32_ty)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u32_ty)),
    ])
    .unwrap();
    let checked_shl = verify_bounded_proof_evidence(
        &shl_ctx,
        &shl_goal,
        &[],
        &shl_eqs,
        &shl_proof,
        &mut Budget::default(),
    )
    .expect("u32 wrapping shift left verifies cleanly without decisions");
    assert_eq!(
        proof_evidence_assumption_closure(&checked_shl.arena, &checked_shl.proof_evidence).len(),
        2,
        "closed wrapping shift left must depend only on its 2 variables"
    );

    // 3. Signed wrapping shifts with wrapped counts (`-65i8 << 9 == 126i8`,
    //    `-3i8 >> 9 == -2i8`) also derive purely in the kernel.
    let ix = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty));
    let iy = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty));
    let ictx = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i8_ty)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i8_ty)),
    ])
    .unwrap();
    let ishl_eqs = vec![
        Proposition::Equal(ix.clone(), ilit(-65)),
        Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerShiftLeft {
                value_type: i8_ty,
                count_type: i8_ty,
                value: Box::new(ix.clone()),
                count: Box::new(ilit(9)),
            },
        ),
    ];
    let ishl_goal = Proposition::Equal(iy.clone(), ilit(126));
    let ishl_prem = Proposition::Equal(
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type: i8_ty,
            count_type: i8_ty,
            value: Box::new(ilit(-65)),
            count: Box::new(ilit(9)),
        },
        ilit(126),
    );
    let ishl_proof = ProofNode {
        conclusion: ishl_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: ishl_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: ishl_eqs[0].clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: ishl_eqs[1].clone(),
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    let checked_ishl = verify_bounded_proof_evidence(
        &ictx,
        &ishl_goal,
        &[],
        &ishl_eqs,
        &ishl_proof,
        &mut Budget::default(),
    )
    .expect("signed i8 wrapping shl with wrapped count verifies cleanly");
    assert_eq!(
        proof_evidence_assumption_closure(&checked_ishl.arena, &checked_ishl.proof_evidence).len(),
        2
    );

    let ishr_eqs = vec![
        Proposition::Equal(ix.clone(), ilit(-3)),
        Proposition::Equal(
            iy.clone(),
            ScalarTerm::WrappingIntegerShiftRight {
                value_type: i8_ty,
                count_type: i8_ty,
                value: Box::new(ix),
                count: Box::new(ilit(9)),
            },
        ),
    ];
    let ishr_goal = Proposition::Equal(iy, ilit(-2));
    let ishr_prem = Proposition::Equal(
        ScalarTerm::WrappingIntegerShiftRight {
            value_type: i8_ty,
            count_type: i8_ty,
            value: Box::new(ilit(-3)),
            count: Box::new(ilit(9)),
        },
        ilit(-2),
    );
    let ishr_proof = ProofNode {
        conclusion: ishr_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: ishr_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: ishr_eqs[0].clone(),
                    rule: ProofRule::SemanticAxiom { index: 0 },
                }),
                Arc::new(ProofNode {
                    conclusion: ishr_eqs[1].clone(),
                    rule: ProofRule::SemanticAxiom { index: 1 },
                }),
            ],
        },
    };
    let checked_ishr = verify_bounded_proof_evidence(
        &ictx,
        &ishr_goal,
        &[],
        &ishr_eqs,
        &ishr_proof,
        &mut Budget::default(),
    )
    .expect("signed i8 wrapping shr with wrapped count verifies cleanly");
    assert_eq!(
        proof_evidence_assumption_closure(&checked_ishr.arena, &checked_ishr.proof_evidence).len(),
        2
    );

    // 4. Negative twin: after three xorshift32 rounds, the masked value is 99, so
    //    claiming `out <= 98` is false and must be refused.
    let bad_prem = Proposition::LessOrEqual(closed_out, lit(98));
    let bad_goal = Proposition::LessOrEqual(out, lit(98));
    let bad_proof = ProofNode {
        conclusion: bad_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: bad_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: eq_nodes,
        },
    };
    assert!(
        verify_bounded_proof_evidence(
            &ctx,
            &bad_goal,
            &[],
            &eqs,
            &bad_proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn shift_left_with_opaque_unit_value_preserves_compositional_transport() {
    use crate::Budget;
    use crate::bounded_denotation::verify_bounded_proof_evidence;
    use semantic_vocabulary::IntegerMathTerm;

    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v_a = ValueId::new(1).unwrap();
    let v_b = ValueId::new(2).unwrap();
    let v_bit = ValueId::new(3).unwrap();
    let v_cnt = ValueId::new(4).unwrap();
    let integer_term_for = |id| ScalarTerm::value(id, ScalarType::Integer(u32_ty));
    let lit = |n: u128| ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(n)).unwrap();
    let mlit = |n: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(n));
    let a = integer_term_for(v_a);
    let b = integer_term_for(v_b);
    let bit = integer_term_for(v_bit);
    let cnt = integer_term_for(v_cnt);
    let ctx = PropositionContext::from_value_types([
        (v_a, ScalarType::Integer(u32_ty)),
        (v_b, ScalarType::Integer(u32_ty)),
        (v_bit, ScalarType::Integer(u32_ty)),
        (v_cnt, ScalarType::Integer(u32_ty)),
    ])
    .unwrap();

    // `bit = a ^ b` where `a = 3`, `b = 2` so `bit` evaluates to `1`, yet
    // contains an opaque `IntegerBitwiseXor`. `ShiftLeft { value: Embed(3 ^ 2), count: 2 }`
    // must keep the compositional `int_mul(3 ^ 2, pow2(2))` form instead of
    // collapsing to `pow2(2)` so transport from `bit << cnt` meets it cleanly.
    let xor = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::IntegerBitwiseXor {
        scalar_type: u32_ty,
        left: Box::new(l),
        right: Box::new(r),
    };
    let eqs = vec![
        Proposition::Equal(a.clone(), lit(3)),
        Proposition::Equal(b.clone(), lit(2)),
        Proposition::Equal(bit.clone(), xor(a, b)),
        Proposition::Equal(cnt.clone(), lit(2)),
    ];
    let eq_nodes: Vec<Arc<ProofNode>> = eqs
        .iter()
        .enumerate()
        .map(|(index, eq)| {
            Arc::new(ProofNode {
                conclusion: eq.clone(),
                rule: ProofRule::SemanticAxiom { index },
            })
        })
        .collect();

    let closed_shift = IntegerMathTerm::ShiftLeft {
        value: Box::new(IntegerMathTerm::Embed(Box::new(xor(lit(3), lit(2))))),
        count: Box::new(mlit(2)),
    };
    let open_shift = IntegerMathTerm::ShiftLeft {
        value: Box::new(IntegerMathTerm::MathValue {
            source_type: u32_ty,
            value: v_bit,
        }),
        count: Box::new(IntegerMathTerm::MathValue {
            source_type: u32_ty,
            value: v_cnt,
        }),
    };
    let ok_bound = mlit(4);
    let ok_prem = Proposition::IntegerMathLessOrEqual(closed_shift.clone(), ok_bound.clone());
    let ok_goal = Proposition::IntegerMathLessOrEqual(open_shift.clone(), ok_bound);
    let ok_proof = ProofNode {
        conclusion: ok_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: ok_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: eq_nodes.clone(),
        },
    };
    verify_bounded_proof_evidence(&ctx, &ok_goal, &[], &eqs, &ok_proof, &mut Budget::default())
        .expect("ShiftLeft over opaque closed expression evaluating to 1 must transport");

    // Negative twin: `(3 ^ 2) << 2 = 4`, so `<= 3` must be refused.
    let bad_bound = mlit(3);
    let bad_prem = Proposition::IntegerMathLessOrEqual(closed_shift, bad_bound.clone());
    let bad_goal = Proposition::IntegerMathLessOrEqual(open_shift, bad_bound);
    let bad_proof = ProofNode {
        conclusion: bad_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: bad_prem,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            }),
            equalities: eq_nodes,
        },
    };
    assert!(
        verify_bounded_proof_evidence(
            &ctx,
            &bad_goal,
            &[],
            &eqs,
            &bad_proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn wrapping_shift_boolean_match_exhaustiveness_step_budget() {
    use crate::{Budget, verify_bounded_proof_evidence};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

    let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let lit = |n: i128| ScalarTerm::integer(i64_ty, IntegerValue::Signed(n)).unwrap();
    let ulit = |n: u128| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(n)).unwrap();
    let ivar = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(i64_ty));
    let uvar = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u64_ty));
    let bvar = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Boolean);
    let ctx = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i64_ty)), // sum
        (ValueId::new(2).unwrap(), ScalarType::Integer(u64_ty)), // extra
        (ValueId::new(4).unwrap(), ScalarType::Integer(u64_ty)), // 20u64
        (ValueId::new(5).unwrap(), ScalarType::Integer(u64_ty)), // 20 + extra
        (ValueId::new(6).unwrap(), ScalarType::Integer(i64_ty)), // shift
        (ValueId::new(7).unwrap(), ScalarType::Integer(i64_ty)), // 1
        (ValueId::new(8).unwrap(), ScalarType::Integer(i64_ty)), // shift -% 1
        (ValueId::new(9).unwrap(), ScalarType::Integer(i64_ty)), // 1 <<% (shift -% 1)
        (ValueId::new(10).unwrap(), ScalarType::Integer(i64_ty)), // sum +% half
        (ValueId::new(11).unwrap(), ScalarType::Integer(i64_ty)), // rounded
        (ValueId::new(12).unwrap(), ScalarType::Integer(i64_ty)), // 0
        (ValueId::new(14).unwrap(), ScalarType::Boolean),        // rounded <= 0
        (ValueId::new(15).unwrap(), ScalarType::Boolean),        // true
        (ValueId::new(16).unwrap(), ScalarType::Boolean),        // (rounded <= 0) == true
        (ValueId::new(18).unwrap(), ScalarType::Boolean),        // false
        (ValueId::new(19).unwrap(), ScalarType::Boolean),        // (rounded <= 0) == false
    ])
    .unwrap();

    let (extra, v4, v5) = (uvar(2), uvar(4), uvar(5));
    let (sum, shift, v7, v8, v9, v10, v11, v12) = (
        ivar(1),
        ivar(6),
        ivar(7),
        ivar(8),
        ivar(9),
        ivar(10),
        ivar(11),
        ivar(12),
    );
    let (v14, v15, v16, v18, v19) = (bvar(14), bvar(15), bvar(16), bvar(18), bvar(19));

    let wsub = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::WrappingIntegerSubtract {
        scalar_type: i64_ty,
        left: Box::new(l),
        right: Box::new(r),
    };
    let wadd = |l: ScalarTerm, r: ScalarTerm| ScalarTerm::WrappingIntegerAdd {
        scalar_type: i64_ty,
        left: Box::new(l),
        right: Box::new(r),
    };
    let wshl = |v: ScalarTerm, c: ScalarTerm| ScalarTerm::WrappingIntegerShiftLeft {
        value_type: i64_ty,
        count_type: i64_ty,
        value: Box::new(v),
        count: Box::new(c),
    };
    let wshr = |v: ScalarTerm, c: ScalarTerm| ScalarTerm::WrappingIntegerShiftRight {
        value_type: i64_ty,
        count_type: i64_ty,
        value: Box::new(v),
        count: Box::new(c),
    };

    let expanded_shift = ScalarTerm::IntegerExactCast {
        source_type: u64_ty,
        target_type: i64_ty,
        operand: Box::new(ScalarTerm::ExactIntegerAdd {
            scalar_type: u64_ty,
            left: Box::new(ulit(20)),
            right: Box::new(extra.clone()),
        }),
    };
    let expanded_rounded = wshr(
        wadd(
            sum.clone(),
            wshl(lit(1), wsub(expanded_shift.clone(), lit(1))),
        ),
        expanded_shift,
    );
    let axioms = vec![
        Proposition::Equal(v4.clone(), ulit(20)),
        Proposition::Equal(
            v5.clone(),
            ScalarTerm::ExactIntegerAdd {
                scalar_type: u64_ty,
                left: Box::new(v4.clone()),
                right: Box::new(extra.clone()),
            },
        ),
        Proposition::Equal(
            shift.clone(),
            ScalarTerm::IntegerExactCast {
                source_type: u64_ty,
                target_type: i64_ty,
                operand: Box::new(v5.clone()),
            },
        ),
        Proposition::Equal(v7.clone(), lit(1)),
        Proposition::Equal(v8.clone(), wsub(shift.clone(), v7.clone())),
        Proposition::Equal(v9.clone(), wshl(v7.clone(), v8.clone())),
        Proposition::Equal(v10.clone(), wadd(sum.clone(), v9.clone())),
        Proposition::Equal(v11.clone(), wshr(v10.clone(), shift.clone())),
        Proposition::Equal(v12.clone(), lit(0)),
        Proposition::Equal(
            v14.clone(),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type: i64_ty,
                left: Box::new(v11.clone()),
                right: Box::new(v12.clone()),
            },
        ),
        Proposition::Equal(v15.clone(), ScalarTerm::Boolean(true)),
        Proposition::Equal(
            v16.clone(),
            ScalarTerm::BooleanEqual {
                left: Box::new(v14.clone()),
                right: Box::new(v15.clone()),
            },
        ),
        Proposition::Equal(v18.clone(), ScalarTerm::Boolean(false)),
        Proposition::Equal(
            v19.clone(),
            ScalarTerm::BooleanEqual {
                left: Box::new(v14.clone()),
                right: Box::new(v18.clone()),
            },
        ),
    ];
    let eq_nodes: Vec<_> = axioms
        .iter()
        .enumerate()
        .map(|(i, ax)| {
            Arc::new(ProofNode {
                conclusion: ax.clone(),
                rule: ProofRule::SemanticAxiom { index: i },
            })
        })
        .collect();
    let assms = vec![Proposition::Equal(v16.clone(), ScalarTerm::Boolean(false))];
    let mid = Proposition::LessThan(lit(0), expanded_rounded.clone());
    let conj1 = Proposition::Equal(v19.clone(), ScalarTerm::Boolean(true));
    let conj2 = Proposition::Equal(
        v19.clone(),
        ScalarTerm::BooleanEqual {
            left: Box::new(ScalarTerm::IntegerLessOrEqual {
                scalar_type: i64_ty,
                left: Box::new(expanded_rounded.clone()),
                right: Box::new(lit(0)),
            }),
            right: Box::new(ScalarTerm::Boolean(false)),
        },
    );
    let goal = Proposition::Conjunction(vec![conj1.clone(), conj2.clone()]);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ConjunctionIntroduction(vec![
            Arc::new(ProofNode {
                conclusion: conj1,
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: mid,
                        rule: ProofRule::ValueEqualityTransport {
                            premise: Arc::new(ProofNode {
                                conclusion: assms[0].clone(),
                                rule: ProofRule::Assumption { index: 0 },
                            }),
                            equalities: eq_nodes.clone(),
                        },
                    }),
                    equalities: eq_nodes.clone(),
                },
            }),
            Arc::new(ProofNode {
                conclusion: conj2,
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    }),
                    equalities: eq_nodes,
                },
            }),
        ]),
    };
    verify_bounded_proof_evidence(&ctx, &goal, &assms, &axioms, &proof, &mut Budget::default())
            .expect("boolean equality over wrapping-shift comparison must verify within default step budget");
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
        let id = ValueId::new(1).unwrap();
        let format = literal.format();
        let ty = ScalarType::IeeeFloat(format);
        let context = PropositionContext::from_value_types([(id, ty)]).unwrap();
        let source = ScalarTerm::value(id, ty);
        let binding = Proposition::Equal(source.clone(), ScalarTerm::IeeeFloatLiteral(literal));
        for expected in [literal, different] {
            let goal = Proposition::Equal(
                ScalarTerm::ieee_float_bits(format, source.clone()).unwrap(),
                ScalarTerm::ieee_float_bits(format, ScalarTerm::IeeeFloatLiteral(expected))
                    .unwrap(),
            );
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: binding.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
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

    let unsigned64 = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let float64 = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let integer64 = ScalarType::Integer(unsigned64);

    let source_first_id = ValueId::new(1).unwrap();
    let source_second_id = ValueId::new(2).unwrap();
    let result_first_id = ValueId::new(3).unwrap();
    let result_second_id = ValueId::new(4).unwrap();

    let source_first = ScalarTerm::value(source_first_id, float64);
    let source_second = ScalarTerm::value(source_second_id, float64);
    let result_first = ScalarTerm::value(result_first_id, integer64);
    let result_second = ScalarTerm::value(result_second_id, integer64);

    let context = PropositionContext::from_value_types([
        (source_first_id, float64),
        (source_second_id, float64),
        (result_first_id, integer64),
        (result_second_id, integer64),
    ])
    .unwrap();

    let saturating_operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "to_u64_saturating",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::unsigned(64)),
    )
    .unwrap()
    .contract_identity();
    let exact_operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "to_u64",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::unsigned(64)),
    )
    .unwrap()
    .contract_identity();

    let conversion_first = Proposition::FloatIntegerConversion(Box::new(
        FloatIntegerConversion::new(
            source_first.clone(),
            result_first.clone(),
            saturating_operation,
        )
        .unwrap(),
    ));
    let conversion_second_result = Proposition::FloatIntegerConversion(Box::new(
        FloatIntegerConversion::new(
            source_first.clone(),
            result_second.clone(),
            saturating_operation,
        )
        .unwrap(),
    ));
    let conversion_second_source = Proposition::FloatIntegerConversion(Box::new(
        FloatIntegerConversion::new(
            source_second.clone(),
            result_first.clone(),
            saturating_operation,
        )
        .unwrap(),
    ));
    let conversion_exact_result = Proposition::FloatIntegerConversion(Box::new(
        FloatIntegerConversion::new(source_first.clone(), result_second.clone(), exact_operation)
            .unwrap(),
    ));

    let result_equality = Proposition::Equal(result_first.clone(), result_second.clone());
    let source_equality = Proposition::Equal(source_first.clone(), source_second.clone());

    // 1. Rewriting an unflattened conjunction containing `FloatIntegerConversion`
    //    across `result_first == result_second` and projecting the rewritten
    //    reflexive equality must verify without extra assumptions.
    let premise_conjunction =
        Proposition::Conjunction(vec![result_equality.clone(), conversion_first.clone()]);
    let transported_conjunction = Proposition::Conjunction(vec![
        Proposition::Equal(result_second.clone(), result_second.clone()),
        conversion_second_result.clone(),
    ]);
    let reflexive_goal = Proposition::Equal(result_second.clone(), result_second.clone());
    let conjunction_assumptions = [premise_conjunction.clone(), result_equality.clone()];
    let conjunction_proof = ProofNode {
        conclusion: reflexive_goal.clone(),
        rule: ProofRule::ConjunctionElimination {
            conjunction: Arc::new(ProofNode {
                conclusion: transported_conjunction,
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: premise_conjunction,
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: result_equality.clone(),
                        rule: ProofRule::Assumption { index: 1 },
                    })],
                },
            }),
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
    let source_proof = ProofNode {
        conclusion: conversion_second_source.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: conversion_first.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: source_equality,
                rule: ProofRule::Assumption { index: 1 },
            })],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &conversion_second_source,
        &source_assumptions,
        &[],
        &source_proof,
    )
    .expect("transport over FloatIntegerConversion source via float equality must verify");

    // 3. Negative twin: distinct conversion operations (`to_u64_saturating` vs `to_u64`)
    //    must not unify under equality transport.
    let mismatched_operation_assumptions = [conversion_first.clone(), result_equality.clone()];
    let mismatched_operation_proof = ProofNode {
        conclusion: conversion_exact_result.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: conversion_first.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: result_equality,
                rule: ProofRule::Assumption { index: 1 },
            })],
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &conversion_exact_result,
            &mismatched_operation_assumptions,
            &[],
            &mismatched_operation_proof,
        )
        .is_err(),
        "transport across mismatched FloatIntegerConversion operations must be rejected"
    );

    // 4. Negative twin: changing the result without an equality must be rejected.
    let missing_equality_proof = ProofNode {
        conclusion: conversion_second_result.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: conversion_first.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: Vec::new(),
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &conversion_second_result,
            std::slice::from_ref(&conversion_first),
            &[],
            &missing_equality_proof,
        )
        .is_err(),
        "transport of FloatIntegerConversion result without equality must be rejected"
    );
}

#[test]
fn value_equality_transport_rewrites_port_and_model_specific_written_and_rejects_kind_confusion() {
    let unsigned16 = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let unsigned8 = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let unsigned32 = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let unsigned64 = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();

    let port_first_id = ValueId::new(1).unwrap();
    let port_second_id = ValueId::new(2).unwrap();
    let byte_first_id = ValueId::new(3).unwrap();
    let byte_second_id = ValueId::new(4).unwrap();
    let index_first_id = ValueId::new(5).unwrap();
    let index_second_id = ValueId::new(6).unwrap();
    let value_first_id = ValueId::new(7).unwrap();
    let value_second_id = ValueId::new(8).unwrap();

    let port_first = ScalarTerm::value(port_first_id, ScalarType::Integer(unsigned16));
    let port_second = ScalarTerm::value(port_second_id, ScalarType::Integer(unsigned16));
    let byte_first = ScalarTerm::value(byte_first_id, ScalarType::Integer(unsigned8));
    let byte_second = ScalarTerm::value(byte_second_id, ScalarType::Integer(unsigned8));
    let index_first = ScalarTerm::value(index_first_id, ScalarType::Integer(unsigned32));
    let index_second = ScalarTerm::value(index_second_id, ScalarType::Integer(unsigned32));
    let value_first = ScalarTerm::value(value_first_id, ScalarType::Integer(unsigned64));
    let value_second = ScalarTerm::value(value_second_id, ScalarType::Integer(unsigned64));

    let context = PropositionContext::from_value_types([
        (port_first_id, ScalarType::Integer(unsigned16)),
        (port_second_id, ScalarType::Integer(unsigned16)),
        (byte_first_id, ScalarType::Integer(unsigned8)),
        (byte_second_id, ScalarType::Integer(unsigned8)),
        (index_first_id, ScalarType::Integer(unsigned32)),
        (index_second_id, ScalarType::Integer(unsigned32)),
        (value_first_id, ScalarType::Integer(unsigned64)),
        (value_second_id, ScalarType::Integer(unsigned64)),
    ])
    .unwrap();

    let port_written_first = Proposition::PortWritten {
        port: port_first.clone(),
        byte: byte_first.clone(),
    };
    let port_written_second = Proposition::PortWritten {
        port: port_second.clone(),
        byte: byte_second.clone(),
    };
    let port_equality = Proposition::Equal(port_first.clone(), port_second);
    let byte_equality = Proposition::Equal(byte_first.clone(), byte_second);
    let port_assumptions = [
        port_written_first.clone(),
        port_equality.clone(),
        byte_equality.clone(),
    ];
    let port_proof = ProofNode {
        conclusion: port_written_second.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: port_written_first,
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: port_equality,
                    rule: ProofRule::Assumption { index: 1 },
                }),
                Arc::new(ProofNode {
                    conclusion: byte_equality,
                    rule: ProofRule::Assumption { index: 2 },
                }),
            ],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &port_written_second,
        &port_assumptions,
        &[],
        &port_proof,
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
    let index_equality = Proposition::Equal(index_first.clone(), index_second);
    let value_equality = Proposition::Equal(value_first.clone(), value_second);
    let msr_assumptions = [
        msr_written_first.clone(),
        index_equality.clone(),
        value_equality.clone(),
    ];
    let msr_proof = ProofNode {
        conclusion: msr_written_second.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: msr_written_first.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: index_equality,
                    rule: ProofRule::Assumption { index: 1 },
                }),
                Arc::new(ProofNode {
                    conclusion: value_equality,
                    rule: ProofRule::Assumption { index: 2 },
                }),
            ],
        },
    };
    denote_bounded_proof_evidence(
        &context,
        &msr_written_second,
        &msr_assumptions,
        &[],
        &msr_proof,
    )
    .expect("transport over ModelSpecificWritten operands must verify");

    // Negative twin: even with identical operand terms, PortWritten and ModelSpecificWritten
    // denote distinct predicates and must not substitute for each other.
    let same_carrier_port = Proposition::PortWritten {
        port: index_first,
        byte: value_first,
    };
    let confused_proof = ProofNode {
        conclusion: msr_written_first.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: same_carrier_port.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: Vec::new(),
        },
    };
    assert!(
        denote_bounded_proof_evidence(
            &context,
            &msr_written_first,
            std::slice::from_ref(&same_carrier_port),
            &[],
            &confused_proof,
        )
        .is_err(),
        "PortWritten must not transport into ModelSpecificWritten"
    );
}
