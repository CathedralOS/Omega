// End-to-end kernel verification and forgery-rejection tests for bounded denotation rules and source theories.

use std::sync::Arc;

use super::*;
use crate::test_dsl::*;
use crate::{
    CorrelatedAffineBranchWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
    correlated_step, forge_term_and_assert_rejected,
};
use mathematical_kernel::{Term, proof_evidence_assumption_closure};
use semantic_vocabulary::{
    ContentConservation, ContentDomainId, ContentPlaceSegment, ContentPlaceVersion,
    ContentProjectionIdentity, ContentStructuralPlace, PlaceId, StructuralPlaceKind,
};
use terminal_psi::PrimitiveJudgment;

fn budget() -> Budget {
    Budget::new(DEFAULT_CONVERSION_STEPS)
}

fn slot_id(slot: u32) -> ValueId {
    value_id(u64::from(slot) + 1)
}

fn slot_int(slot: u32, integer_type: IntegerType) -> ScalarTerm {
    int_var(u64::from(slot) + 1, integer_type)
}

fn slot_bool(slot: u32) -> ScalarTerm {
    bool_var(u64::from(slot) + 1)
}

fn slot_math(slot: u32, integer_type: IntegerType) -> IntegerMathTerm {
    math_var(u64::from(slot) + 1, integer_type)
}

fn slot_context(entries: &[(u32, ScalarType)]) -> PropositionContext {
    PropositionContext::from_value_types(
        entries
            .iter()
            .map(|&(slot, scalar_type)| (slot_id(slot), scalar_type)),
    )
    .unwrap()
}

fn slot_int_context(slots: &[u32], integer_type: IntegerType) -> PropositionContext {
    PropositionContext::from_value_types(
        slots
            .iter()
            .map(|&slot| (slot_id(slot), ScalarType::Integer(integer_type))),
    )
    .unwrap()
}

fn slot_bool_context(slots: &[u32]) -> PropositionContext {
    PropositionContext::from_value_types(slots.iter().map(|&slot| {
        (
            slot_id(slot),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }))
    .unwrap()
}

fn assume(index: usize, proposition: Proposition) -> ProofNode {
    proof_of(proposition, ProofRule::Assumption { index })
}

fn semantic_axiom(index: usize, proposition: Proposition) -> ProofNode {
    proof_of(proposition, ProofRule::SemanticAxiom { index })
}

fn primitive(judgment: PrimitiveJudgment, proposition: Proposition) -> ProofNode {
    proof_of(proposition, ProofRule::Primitive(judgment))
}

fn verify_ok(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> BoundedDenotation {
    verify_bounded_proof_evidence(context, goal, assumptions, axioms, proof, &mut budget())
        .expect("valid proof evidence")
}

fn verify_and_forge(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> BoundedDenotation {
    let denoted =
        test_utilities::verify_and_assert_forged(context, goal, assumptions, axioms, proof);
    let mut copy = BoundedDenotation {
        arena: denoted.arena.clone(),
        proof_evidence: denoted.proof_evidence.clone(),
        rules: denoted.rules.clone(),
        assumptions: denoted.assumptions.clone(),
        semantic_axioms: denoted.semantic_axioms.clone(),
    };
    let _ = forge_term_and_assert_rejected(&mut copy);
    denoted
}

fn expect_err(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) {
    test_utilities::assert_refused(context, goal, assumptions, axioms, proof);
}

fn assert_rechecks_and_rejects_forge(denotation: &BoundedDenotation) {
    let mut evidence = denotation.proof_evidence.clone();
    let mut arena = denotation.arena.clone();
    verify_mathematical_proof_evidence(&mut arena, &evidence, &mut budget()).expect("re-verifies");
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    evidence.expected = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: one,
    });
    assert!(verify_mathematical_proof_evidence(&mut arena, &evidence, &mut budget()).is_err());
}

// ------------------------------------------------------------------------
// 1. Core closures, contracts, equality/order/disjunction/semantic axioms
// ------------------------------------------------------------------------

fn assert_order_theorem_application(checked: &BoundedDenotation, mut term: TermHandle) {
    while let Term::Apply { function, .. } = checked.arena.get(term) {
        term = function;
    }
    let Term::Constant { declaration, .. } = checked.arena.get(term) else {
        panic!("expected a checked integer order theorem");
    };
    assert!(!checked.proof_evidence.signature[declaration as usize].is_assumption());
}

#[test]
fn order_substitution_applies_a_checked_theorem_on_the_selected_endpoint() {
    for carrier in [
        unsigned_type(8),
        IntegerType::unbounded(IntegerSign::Signed),
        IntegerType::address(64).unwrap(),
    ] {
        let context = slot_int_context(&[0, 1, 2], carrier);
        let (first, second, third) = (
            slot_int(0, carrier),
            slot_int(1, carrier),
            slot_int(2, carrier),
        );
        // first <= first also checks that a repeated endpoint changes only on the selected side.
        for (comparison, fixed) in [
            (prop_lt as fn(_, _) -> _, &third),
            (prop_le, &third),
            (prop_le, &first),
        ] {
            for (endpoint, relation, goal) in [
                (
                    0,
                    comparison(first.clone(), fixed.clone()),
                    comparison(second.clone(), fixed.clone()),
                ),
                (
                    1,
                    comparison(fixed.clone(), first.clone()),
                    comparison(fixed.clone(), second.clone()),
                ),
            ] {
                let equality = prop_eq(second.clone(), first.clone());
                let assumptions = [relation.clone(), equality.clone()];
                let proof = order_subst_proof(
                    goal.clone(),
                    assume(0, relation),
                    assume(1, equality),
                    endpoint,
                );
                let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
                assert_order_theorem_application(&checked, checked.proof_evidence.term);
                let both_changed = comparison(second.clone(), second.clone());
                expect_err(
                    &context,
                    &both_changed,
                    &assumptions,
                    &[],
                    &proof_of(both_changed.clone(), proof.rule),
                );
            }
        }
    }
}

#[test]
fn address_order_substitution_restates_the_bound_on_its_numeric_embedding() {
    let address = IntegerType::address(64).unwrap();
    let context = slot_int_context(&[1], address);
    let zero = unsigned_lit(address, 0);
    let relation = prop_le(zero.clone(), slot_int(1, address));
    let equality = prop_eq(zero.clone(), zero);
    let assumptions = [relation.clone(), equality.clone()];
    let goal = math_le(math_unsigned(0), slot_math(1, address));
    let proof = order_subst_proof(goal.clone(), assume(0, relation), assume(1, equality), 0);
    let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
    assert_order_theorem_application(&checked, checked.proof_evidence.term);
    let wrong_bound = math_le(math_unsigned(1), slot_math(1, address));
    expect_err(
        &context,
        &wrong_bound,
        &assumptions,
        &[],
        &proof_of(wrong_bound.clone(), proof.rule),
    );
}

#[test]
fn exact_source_order_projection_uses_checked_correspondence() {
    let small = unsigned_type(8);
    let wide = unsigned_type(16);
    let context = slot_int_context(&[1, 2], small);
    let operand = || slot_int(2, small);
    let one = || unsigned_lit(small, 1);
    let two = || unsigned_lit(small, 2);
    for expression in [
        widen(small, wide, operand()),
        exact_cast(small, wide, operand()),
        exact_div(small, operand(), two()),
        wrapping_div(small, operand(), two()),
        saturating_div(small, operand(), two()),
        exact_rem(small, operand(), two()),
        wrapping_rem(small, operand(), two()),
        saturating_rem(small, operand(), two()),
        exact_shl(small, small, operand(), two()),
        exact_shl(small, small, one(), operand()),
        widen(small, wide, exact_div(small, operand(), two())),
    ] {
        let carrier = expression.scalar_type().as_integer().unwrap();
        let goal = prop_le(unsigned_lit(carrier, 0), expression.clone());
        let Proposition::IntegerMathLessOrEqual(_, right) =
            &crate::lift_exact_integer_order(&goal).unwrap()
        else {
            unreachable!()
        };
        let order = math_le(slot_math(1, small), right.clone());
        let equality = math_eq(math_unsigned(0), slot_math(1, small));
        let assumptions = [order.clone(), equality.clone()];
        let proof = order_subst_proof(goal.clone(), assume(0, order), assume(1, equality), 0);
        let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
        assert_order_theorem_application(&checked, checked.proof_evidence.term);
        let wrong = prop_le(unsigned_lit(carrier, 1), expression);
        expect_err(
            &context,
            &wrong,
            &assumptions,
            &[],
            &proof_of(wrong.clone(), proof.rule),
        );
    }

    // Negative control: signed wrapping division must be refused.
    let signed = signed_type(8);
    let signed_ctx = slot_int_context(&[1, 2], signed);
    let signed_goal = prop_le(
        signed_lit(signed, 0),
        wrapping_div(signed, slot_int(2, signed), signed_lit(signed, 2)),
    );
    let signed_order = math_le(
        slot_math(1, signed),
        math_quot(slot_math(2, signed), math_unsigned(2)),
    );
    let signed_eq = math_eq(math_unsigned(0), slot_math(1, signed));
    expect_err(
        &signed_ctx,
        &signed_goal,
        &[signed_order.clone(), signed_eq.clone()],
        &[],
        &order_subst_proof(
            signed_goal.clone(),
            assume(0, signed_order),
            assume(1, signed_eq),
            0,
        ),
    );
}

#[test]
fn product_substitution_changes_only_the_factor_with_evidence() {
    let u64_type = unsigned_type(64);
    let context = slot_int_context(&[1, 2, 3], u64_type);
    let (first, second, third) = (
        slot_math(1, u64_type),
        slot_math(2, u64_type),
        slot_math(3, u64_type),
    );
    let original = math_mul(first.clone(), third.clone());
    let relation = math_le(original.clone(), original.clone());
    let equality = math_eq(first, second.clone());
    let assumptions = [equality.clone()];
    let prove = |product| {
        order_subst_proof(
            math_le(original.clone(), product),
            closed_int_proof(relation.clone()),
            assume(0, equality.clone()),
            1,
        )
    };
    let changed = prove(math_mul(second.clone(), third));
    verify_and_forge(&context, &changed.conclusion, &assumptions, &[], &changed);
    let wrong = prove(math_mul(second.clone(), second));
    expect_err(&context, &wrong.conclusion, &assumptions, &[], &wrong);
}

#[test]
fn exact_closures_contracts_equality_order_and_primitive_decisions() {
    let u8_type = unsigned_type(8);
    let u64_type = unsigned_type(64);
    let context = slot_int_context(&[0, 1], u8_type);
    let (left, right) = (slot_int(0, u8_type), slot_int(1, u8_type));
    let relation = prop_le(left.clone(), right.clone());
    let denoted = verify_and_forge(
        &context,
        &relation,
        std::slice::from_ref(&relation),
        &[],
        &assume(0, relation.clone()),
    );
    assert!(denoted.proof_evidence.signature.len() > 2);
    assert_eq!(denoted.proof_evidence.context.len(), 1);
    assert_eq!(closure_len(&denoted), 2);
    assert_eq!(denoted.rules, vec![AcceptedProofRule::Assumption]);

    // Discharged hypotheses stay inside the evidence term (ImplicationIntroduction).
    let imp_goal = implication(relation.clone(), relation.clone());
    let imp_proof = proof_of(
        imp_goal.clone(),
        ProofRule::ImplicationIntroduction {
            body: Arc::new(assume(0, relation.clone())),
        },
    );
    let denoted_imp = verify_and_forge(&context, &imp_goal, &[], &[], &imp_proof);
    assert!(denoted_imp.proof_evidence.context.is_empty());
    assert!(denoted_imp.assumptions.is_empty());

    // Order weakening uses checked int_lt_to_le: only left and right are assumptions.
    let strict = prop_lt(left, right);
    let weakening = proof_of(
        relation.clone(),
        ProofRule::IntegerOrderWeakening {
            relation: Arc::new(assume(0, strict.clone())),
        },
    );
    let denoted_wk = verify_and_forge(
        &context,
        &relation,
        std::slice::from_ref(&strict),
        &[],
        &weakening,
    );
    assert_eq!(closure_len(&denoted_wk), 2);

    // Closed equality is Refl in the kernel with zero assumptions.
    let eq_sum = prop_eq(
        wrapping_add(
            u64_type,
            unsigned_lit(u64_type, 2),
            unsigned_lit(u64_type, 0),
        ),
        unsigned_lit(u64_type, 2),
    );
    let denoted_eq = verify_and_forge(
        &PropositionContext::default(),
        &eq_sum,
        &[],
        &[],
        &closed_int_proof(eq_sum.clone()),
    );
    assert!(denoted_eq.proof_evidence.context.is_empty());
    assert!(matches!(
        denoted_eq.arena.get(denoted_eq.proof_evidence.term),
        Term::Refl { .. }
    ));
    assert_eq!(closure_len(&denoted_eq), 0);

    // Closed order checks completely inside the inductive integer theory with zero assumptions.
    let lt_1_2 = prop_lt(unsigned_lit(u8_type, 1), unsigned_lit(u8_type, 2));
    let mut denoted_ord = verify_and_forge(
        &PropositionContext::default(),
        &lt_1_2,
        &[],
        &[],
        &closed_int_proof(lt_1_2.clone()),
    );
    assert_eq!(closure_len(&denoted_ord), 0);

    // Tampering with numeral prefix definition `1` causes the kernel to reject.
    let Term::Apply { function, .. } = denoted_ord.arena.get(denoted_ord.proof_evidence.expected)
    else {
        panic!("expected order application");
    };
    let Term::Apply {
        argument: one_term, ..
    } = denoted_ord.arena.get(function)
    else {
        panic!("expected left operand of order");
    };
    let Term::Constant {
        declaration: one_decl,
        ..
    } = denoted_ord.arena.get(one_term)
    else {
        panic!("expected numeral prefix constant for 1");
    };
    let mut missing_def = denoted_ord.proof_evidence.clone();
    missing_def.signature[one_decl as usize].body = None;
    assert!(
        verify_mathematical_proof_evidence(&mut denoted_ord.arena, &missing_def, &mut budget())
            .is_err()
    );
    let mut tampered = denoted_ord.proof_evidence.clone();
    let zero_pos = denoted_ord
        .proof_evidence
        .signature
        .iter()
        .position(|decl| {
            decl.body.is_some_and(|body| {
                matches!(denoted_ord.arena.get(body), Term::Apply { argument, .. } if matches!(denoted_ord.arena.get(argument), Term::Constant { declaration: 1, .. }))
            })
        })
        .expect("int_zero definition");
    let zero = denoted_ord.arena.insert(Term::Constant {
        declaration: u32::try_from(zero_pos).unwrap(),
        levels: Vec::new(),
    });
    tampered.signature[one_decl as usize].body = Some(zero);
    assert!(
        verify_mathematical_proof_evidence(&mut denoted_ord.arena, &tampered, &mut budget())
            .is_err()
    );

    // Truth has empty signature and empty closure.
    let denoted_truth = verify_ok(
        &PropositionContext::default(),
        &Proposition::Truth,
        &[],
        &[],
        &truth_proof(),
    );
    assert!(denoted_truth.proof_evidence.signature.is_empty());
    assert_eq!(closure_len(&denoted_truth), 0);

    // Closed primitive false order rejected before derivation.
    let false_lt = prop_lt(unsigned_lit(u8_type, 5), unsigned_lit(u8_type, 2));
    expect_err(
        &PropositionContext::default(),
        &false_lt,
        &[],
        &[],
        &closed_int_proof(false_lt.clone()),
    );
}

#[test]
fn equality_symmetry_transitivity_order_substitution_and_semantic_axioms() {
    let u8_type = unsigned_type(8);
    let context = slot_int_context(&[0, 1, 2], u8_type);
    let (first, second, third) = (
        slot_int(0, u8_type),
        slot_int(1, u8_type),
        slot_int(2, u8_type),
    );
    let (eq_12, eq_23, eq_13, eq_21) = (
        prop_eq(first.clone(), second.clone()),
        prop_eq(second.clone(), third.clone()),
        prop_eq(first.clone(), third.clone()),
        prop_eq(second.clone(), first.clone()),
    );
    let symmetry = proof_of(
        eq_21.clone(),
        ProofRule::EqualitySymmetry {
            equality: Arc::new(assume(0, eq_12.clone())),
        },
    );
    let denoted_sym = verify_and_forge(
        &context,
        &eq_21,
        std::slice::from_ref(&eq_12),
        &[],
        &symmetry,
    );
    assert_eq!(
        denoted_sym.arena.get(denoted_sym.proof_evidence.term),
        Term::Variable(0)
    );
    assert_eq!(closure_len(&denoted_sym), 2);

    // Non-canonicalized Boolean equality symmetry becomes IdEliminate.
    let bool_context = slot_bool_context(&[0, 1]);
    let (eq_b01, eq_b10) = (
        prop_eq(slot_bool(0), slot_bool(1)),
        prop_eq(slot_bool(1), slot_bool(0)),
    );
    let denoted_bsym = verify_and_forge(
        &bool_context,
        &eq_b10,
        std::slice::from_ref(&eq_b01),
        &[],
        &proof_of(
            eq_b10.clone(),
            ProofRule::EqualitySymmetry {
                equality: Arc::new(assume(0, eq_b01.clone())),
            },
        ),
    );
    assert!(matches!(
        denoted_bsym.arena.get(denoted_bsym.proof_evidence.term),
        Term::IdEliminate { .. }
    ));

    let denoted_trans = verify_and_forge(
        &context,
        &eq_13,
        &[eq_12.clone(), eq_23.clone()],
        &[],
        &eq_trans_proof(
            eq_13.clone(),
            assume(0, eq_12.clone()),
            assume(1, eq_23.clone()),
        ),
    );
    assert_order_theorem_application(&denoted_trans, denoted_trans.proof_evidence.term);

    // Integer math transitivity uses a checked definition.
    let (meq_12, meq_23, meq_13) = (
        math_eq(slot_math(0, u8_type), slot_math(1, u8_type)),
        math_eq(slot_math(1, u8_type), slot_math(2, u8_type)),
        math_eq(slot_math(0, u8_type), slot_math(2, u8_type)),
    );
    let denoted_mtrans = verify_and_forge(
        &context,
        &meq_13,
        &[meq_12.clone(), meq_23.clone()],
        &[],
        &eq_trans_proof(
            meq_13.clone(),
            assume(0, meq_12.clone()),
            assume(1, meq_23.clone()),
        ),
    );
    assert_order_theorem_application(&denoted_mtrans, denoted_mtrans.proof_evidence.term);

    // Fixed <-> math equality crossing in both directions.
    for (premise, goal) in [(&eq_12, &meq_12), (&meq_12, &eq_12)] {
        let denoted_cross = verify_and_forge(
            &context,
            goal,
            std::slice::from_ref(premise),
            &[],
            &assume(0, goal.clone()),
        );
        assert_eq!(
            denoted_cross.arena.get(denoted_cross.proof_evidence.term),
            Term::Variable(0)
        );
    }

    // Order substitution citation + mismatch rejection.
    let (lt_13, lt_23) = (prop_lt(first, third), prop_lt(second, slot_int(2, u8_type)));
    let subst = order_subst_proof(
        lt_23.clone(),
        assume(0, lt_13.clone()),
        assume(1, eq_12.clone()),
        0,
    );
    let denoted_sub = verify_and_forge(
        &context,
        &lt_23,
        &[lt_13.clone(), eq_12.clone()],
        &[],
        &subst,
    );
    assert_rechecks_and_rejects_forge(&denoted_sub);
    expect_err(
        &context,
        &lt_23,
        &[lt_13.clone(), eq_12.clone()],
        &[],
        &order_subst_proof(lt_23.clone(), assume(0, lt_13), assume(1, eq_12.clone()), 1),
    );

    // Semantic axioms bind after assumption roster.
    let denoted_axiom = verify_and_forge(
        &context,
        &eq_23,
        std::slice::from_ref(&eq_12),
        std::slice::from_ref(&eq_23),
        &semantic_axiom(0, eq_23.clone()),
    );
    assert_eq!(denoted_axiom.proof_evidence.context.len(), 2);
    assert_eq!(denoted_axiom.semantic_axioms.len(), 1);
    assert!(denoted_axiom.assumptions.is_empty());

    // Wrong goal rejected.
    expect_err(
        &context,
        &eq_13,
        std::slice::from_ref(&eq_12),
        &[],
        &assume(0, eq_12.clone()),
    );
}

// ------------------------------------------------------------------------
// 2. Binary numerals & carry/signed-zero closures
// ------------------------------------------------------------------------

#[test]
fn equality_composition_keeps_both_directions_free_of_rule_assumptions() {
    let carrier = unsigned_type(8);
    let context = slot_int_context(&[0, 1, 2], carrier);
    let (first, second, third) = (
        slot_int(0, carrier),
        slot_int(1, carrier),
        slot_int(2, carrier),
    );
    for (start, middle) in [(&first, &second), (&second, &first)] {
        let eq_ab = prop_eq(start.clone(), middle.clone());
        let eq_ba = prop_eq(middle.clone(), start.clone());
        let assumptions = [eq_ab.clone(), eq_ba.clone()];
        let goal = prop_eq(start.clone(), start.clone());
        let proof = eq_trans_proof(goal.clone(), assume(0, eq_ab), assume(1, eq_ba));
        let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
        assert_order_theorem_application(&checked, checked.proof_evidence.term);
        assert_eq!(closure_len(&checked), 2);
        let wrong = prop_eq(start.clone(), third.clone());
        expect_err(
            &context,
            &wrong,
            &assumptions,
            &[],
            &proof_of(wrong.clone(), proof.rule),
        );
    }
}

#[test]
fn binary_carry_signed_zero_closures_and_large_opaque_values() {
    let i8_type = signed_type(8);
    for (low, high) in [(0i128, 1i128), (2, 3), (7, 8), (-2, -1), (-1, 0)] {
        for upper_closed in [false, true] {
            let context = slot_int_context(&[0], i8_type);
            let value = slot_int(0, i8_type);
            let (premise, goal) = if upper_closed {
                (
                    prop_le(value.clone(), signed_lit(i8_type, low)),
                    prop_lt(value, signed_lit(i8_type, high)),
                )
            } else {
                (
                    prop_le(signed_lit(i8_type, high), value.clone()),
                    prop_lt(signed_lit(i8_type, low), value),
                )
            };
            let proof = proof_of(
                goal.clone(),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(assume(0, premise.clone())),
                },
            );
            let denoted =
                verify_and_forge(&context, &goal, std::slice::from_ref(&premise), &[], &proof);
            assert_rechecks_and_rejects_forge(&denoted);
        }
    }
    // Large closed values (>128-bit) stay exact opaque identity without new capacity limit.
    let mut large_terms = [
        math_shl(math_unsigned(1), math_unsigned(65535)),
        math_shl(math_unsigned(2), math_unsigned(65534)),
    ];
    large_terms.sort();
    let goal = math_eq(large_terms[0].clone(), large_terms[1].clone());
    let denoted = verify_and_forge(
        &PropositionContext::default(),
        &goal,
        &[],
        &[],
        &closed_int_proof(goal.clone()),
    );
    assert_eq!(closure_len(&denoted), 1);
    assert!(matches!(
        denoted.arena.get(denoted.proof_evidence.term),
        Term::Refl { .. }
    ));
}

// ------------------------------------------------------------------------
// 3. Booleans: truth tables, case analysis, linear size, non-boolean skip
// ------------------------------------------------------------------------

#[test]
fn boolean_case_exhaustion_uses_only_the_scrutinee() {
    let context = slot_bool_context(&[0, 1]);
    for literal in [false, true] {
        let cases = |other| {
            disjunction([
                prop_eq(slot_bool(0), ScalarTerm::Boolean(literal)),
                prop_eq(ScalarTerm::Boolean(!literal), other),
            ])
        };
        let goal = cases(slot_bool(0));
        let checked = verify_and_forge(
            &context,
            &goal,
            &[],
            &[],
            &proof_of(goal.clone(), ProofRule::StructuralCaseExhaustion),
        );
        assert_eq!(
            proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence),
            vec![0]
        );
        let wrong = cases(slot_bool(1));
        expect_err(
            &context,
            &wrong,
            &[],
            &[],
            &proof_of(wrong.clone(), ProofRule::StructuralCaseExhaustion),
        );
    }
}

#[test]
fn boolean_case_exhaustion_preserves_the_declared_width() {
    for width in [1, 13, 4096] {
        let scalar =
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::new(width).unwrap());
        let context = slot_context(&[(0, scalar)]);
        let subject = ScalarTerm::value(slot_id(0), scalar);
        let goal = disjunction([
            prop_eq(subject.clone(), ScalarTerm::Boolean(false)),
            prop_eq(subject, ScalarTerm::Boolean(true)),
        ]);
        let proof = proof_of(goal.clone(), ProofRule::StructuralCaseExhaustion);
        verify_and_forge(&context, &goal, &[], &[], &proof);

        // The same value ID declared as bool8 cannot justify this evidence.
        expect_err(&slot_bool_context(&[0]), &goal, &[], &[], &proof);
    }
}

#[test]
fn boolean_cases_cover_a_computed_integer_comparison() {
    let u8_type = unsigned_type(8);
    let context = slot_int_context(&[0, 1], u8_type);
    let comparison = int_lt_term(u8_type, slot_int(0, u8_type), slot_int(1, u8_type));
    let cases = disjunction([
        prop_eq(comparison.clone(), ScalarTerm::Boolean(false)),
        prop_eq(comparison, ScalarTerm::Boolean(true)),
    ]);
    verify_and_forge(
        &context,
        &cases,
        &[],
        &[],
        &proof_of(cases.clone(), ProofRule::StructuralCaseExhaustion),
    );
}

#[test]
fn boolean_truth_tables_case_analysis_transport_and_linear_growth() {
    let u8_type = unsigned_type(8);
    let empty_ctx = PropositionContext::default();
    // Closed truth tables: empty signature + wrong-value rejection.
    for left in [false, true] {
        let not_left = prop_eq(
            bool_not(ScalarTerm::Boolean(left)),
            ScalarTerm::Boolean(!left),
        );
        let denoted = verify_and_forge(
            &empty_ctx,
            &not_left,
            &[],
            &[],
            &predicate_denotation_proof(not_left.clone(), truth_proof()),
        );
        assert!(denoted.proof_evidence.signature.is_empty());
        let wrong = prop_eq(
            bool_not(ScalarTerm::Boolean(left)),
            ScalarTerm::Boolean(left),
        );
        expect_err(
            &empty_ctx,
            &wrong,
            &[],
            &[],
            &predicate_denotation_proof(wrong.clone(), truth_proof()),
        );
        for right in [false, true] {
            let eq_lr = prop_eq(
                bool_eq(ScalarTerm::Boolean(left), ScalarTerm::Boolean(right)),
                ScalarTerm::Boolean(left == right),
            );
            let denoted_eq = verify_ok(
                &empty_ctx,
                &eq_lr,
                &[],
                &[],
                &predicate_denotation_proof(eq_lr.clone(), truth_proof()),
            );
            assert_eq!(closure_len(&denoted_eq), 0);
        }
    }

    // Symbolic boolean distinctness & closure {0, 1}.
    let context = slot_bool_context(&[0, 1]);
    let (first, second) = (slot_bool(0), slot_bool(1));
    let eq_fs = prop_eq(first.clone(), second.clone());
    let denoted_sym = verify_and_forge(
        &context,
        &eq_fs,
        std::slice::from_ref(&eq_fs),
        &[],
        &assume(0, eq_fs.clone()),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&denoted_sym.arena, &denoted_sym.proof_evidence),
        vec![0, 1]
    );

    // Nested boolean equality keeps linear arena size <= 6*d + 32.
    for depth in [8usize, 32] {
        let mut term = first.clone();
        for _ in 0..depth {
            term = bool_eq(term, ScalarTerm::Boolean(true));
        }
        let mut denotation = Denotation::new();
        denotation.scalar_term(&term).unwrap();
        assert!(denotation.arena.len() <= 6 * depth + 32);
    }

    // Double negation, (b==c) => (b==c)==true, crossed negations, nested in implication domain.
    for (premise, goal) in [
        (
            prop_eq(bool_not(bool_not(first.clone())), ScalarTerm::Boolean(true)),
            prop_eq(first.clone(), ScalarTerm::Boolean(true)),
        ),
        (
            eq_fs.clone(),
            prop_eq(
                bool_eq(first.clone(), second.clone()),
                ScalarTerm::Boolean(true),
            ),
        ),
        (
            prop_eq(bool_not(first.clone()), second.clone()),
            prop_eq(first.clone(), bool_not(second.clone())),
        ),
        (
            implication(
                prop_eq(bool_not(bool_not(first.clone())), ScalarTerm::Boolean(true)),
                prop_eq(second.clone(), ScalarTerm::Boolean(true)),
            ),
            implication(
                prop_eq(first.clone(), ScalarTerm::Boolean(true)),
                prop_eq(second.clone(), ScalarTerm::Boolean(true)),
            ),
        ),
    ] {
        let denoted = verify_and_forge(
            &context,
            &goal,
            std::slice::from_ref(&premise),
            &[],
            &predicate_denotation_proof(goal.clone(), assume(0, premise.clone())),
        );
        assert_rechecks_and_rejects_forge(&denoted);
    }

    // Value equality transport through boolean endpoints.
    let first_true = prop_eq(first, ScalarTerm::Boolean(true));
    let second_true = prop_eq(second, ScalarTerm::Boolean(true));
    verify_and_forge(
        &context,
        &second_true,
        &[first_true.clone(), eq_fs.clone()],
        &[],
        &transport_proof(
            second_true.clone(),
            assume(0, first_true.clone()),
            vec![Arc::new(assume(1, eq_fs))],
        ),
    );

    // Boolean transport declines uncovered open leaf and skips non-boolean neutrals.
    let mut denotation = Denotation::new();
    let (first_term, second_term, evidence) = (
        denotation.denote(&first_true).unwrap(),
        denotation.denote(&second_true).unwrap(),
        denotation.var(0),
    );
    assert!(
        denotation
            .boolean_goal_transport(first_term, second_term, evidence, true)
            .unwrap()
            .is_none()
    );
    let int_lt_true = prop_eq(
        int_lt_term(u8_type, slot_int(0, u8_type), slot_int(1, u8_type)),
        ScalarTerm::Boolean(true),
    );
    let int_lt_term_h = denotation.denote(&int_lt_true).unwrap();
    assert!(
        denotation
            .boolean_goal_transport(int_lt_term_h, int_lt_term_h, evidence, false)
            .unwrap()
            .is_some()
    );
}

// ------------------------------------------------------------------------
// 4. Casts, policy/carrier distinctions, order translation & antisymmetry
// ------------------------------------------------------------------------

#[test]
fn casts_policy_distinctions_order_translation_and_antisymmetry() {
    let (u8_t, u16_t, u32_t, u64_t, i8_t, i16_t, i32_t) = (
        unsigned_type(8),
        unsigned_type(16),
        unsigned_type(32),
        unsigned_type(64),
        signed_type(8),
        signed_type(16),
        signed_type(32),
    );
    let cast_bound =
        |goal: Proposition, root_bound: ProofNode, witness: IntegerCastChainWitness| {
            proof_of(
                goal,
                ProofRule::IntegerCastBound {
                    root_bound: Arc::new(root_bound),
                    witness: Arc::new(witness),
                },
            )
        };

    // Single exact cast edge i16 -> i8.
    let ctx_cast = slot_context(&[
        (0, ScalarType::Integer(i16_t)),
        (1, ScalarType::Integer(i8_t)),
    ]);
    let (x16, x8) = (slot_int(0, i16_t), slot_int(1, i8_t));
    let def_cast = prop_eq(x8.clone(), exact_cast(i16_t, i8_t, x16.clone()));
    let (prem, goal) = (
        prop_le(signed_lit(i16_t, -5), x16.clone()),
        prop_le(signed_lit(i8_t, -5), x8.clone()),
    );
    let proof = cast_bound(
        goal.clone(),
        assume(0, prem.clone()),
        IntegerCastChainWitness {
            root: x16,
            target: x8,
            definition_axioms: vec![0],
        },
    );
    let denoted = verify_and_forge(
        &ctx_cast,
        &goal,
        std::slice::from_ref(&prem),
        std::slice::from_ref(&def_cast),
        &proof,
    );
    assert_rechecks_and_rejects_forge(&denoted);
    expect_err(&ctx_cast, &goal, std::slice::from_ref(&prem), &[], &proof);

    // Multi-edge chain i16 -> u16 -> i8 and Truth-root u8 -> u64 carrier membership.
    let ctx_multi = slot_context(&[
        (0, ScalarType::Integer(i16_t)),
        (1, ScalarType::Integer(u16_t)),
        (2, ScalarType::Integer(i8_t)),
    ]);
    let (a, b, c) = (slot_int(0, i16_t), slot_int(1, u16_t), slot_int(2, i8_t));
    let multi_axioms = [
        prop_eq(b.clone(), exact_cast(i16_t, u16_t, a.clone())),
        prop_eq(c.clone(), exact_cast(u16_t, i8_t, b)),
    ];
    let (prem_hi, goal_hi) = (
        prop_le(a.clone(), signed_lit(i16_t, 40)),
        prop_le(c.clone(), signed_lit(i8_t, 40)),
    );
    verify_and_forge(
        &ctx_multi,
        &goal_hi,
        std::slice::from_ref(&prem_hi),
        &multi_axioms,
        &cast_bound(
            goal_hi.clone(),
            assume(0, prem_hi.clone()),
            IntegerCastChainWitness {
                root: a,
                target: c,
                definition_axioms: vec![0, 1],
            },
        ),
    );

    let ctx_widen = slot_context(&[
        (0, ScalarType::Integer(u8_t)),
        (1, ScalarType::Integer(u64_t)),
    ]);
    let (w8, w64) = (slot_int(0, u8_t), slot_int(1, u64_t));
    let ax_widen = prop_eq(w64.clone(), widen(u8_t, u64_t, w8.clone()));
    for widen_goal in [
        prop_le(unsigned_lit(u64_t, 0), w64.clone()),
        prop_le(w64.clone(), unsigned_lit(u64_t, 255)),
    ] {
        let proof_widen = cast_bound(
            widen_goal.clone(),
            truth_proof(),
            IntegerCastChainWitness {
                root: w8.clone(),
                target: w64.clone(),
                definition_axioms: vec![0],
            },
        );
        verify_and_forge(
            &ctx_widen,
            &widen_goal,
            &[],
            std::slice::from_ref(&ax_widen),
            &proof_widen,
        );
    }

    // Fixed scalar policy/carrier distinctions are not definitional equalities.
    let mut denotation = Denotation::new();
    let (v0, v1) = (slot_int(0, u8_t), slot_int(1, u8_t));
    let distinct_pairs = [
        (
            wrapping_add(u8_t, v0.clone(), v1.clone()),
            saturating_add(u8_t, v0.clone(), v1.clone()),
        ),
        (
            widen(u8_t, u16_t, v0.clone()),
            widen(u8_t, u32_t, v0.clone()),
        ),
        (
            exact_shl(u8_t, u8_t, v0.clone(), v1),
            exact_shl(u8_t, u16_t, v0, slot_int(2, u16_t)),
        ),
    ];
    for (left_term, right_term) in distinct_pairs {
        let left_h = denotation.fixed_scalar_term(&left_term).unwrap();
        let right_h = denotation.fixed_scalar_term(&right_term).unwrap();
        assert!(!denotation.arena.structurally_equal(left_h, right_h));
    }

    // Order translation: open + closed numeral + rejections + 16384-deep addend rejection.
    let ctx_math = slot_int_context(&[0, 1, 2], i32_t);
    let (ma, mb, mc) = (
        slot_math(0, i32_t),
        slot_math(1, i32_t),
        slot_math(2, i32_t),
    );
    let translate = |goal: Proposition, relation: Proposition, addend: IntegerMathTerm| {
        proof_of(
            goal,
            ProofRule::IntegerMathOrderTranslation {
                relation: Arc::new(assume(0, relation)),
                addend: Arc::new(addend),
            },
        )
    };
    let prem_t = math_le(ma.clone(), mb.clone());
    let goal_t = math_le(
        math_add(ma.clone(), mc.clone()),
        math_add(mb.clone(), mc.clone()),
    );
    let denoted_tr = verify_and_forge(
        &ctx_math,
        &goal_t,
        std::slice::from_ref(&prem_t),
        &[],
        &translate(goal_t.clone(), prem_t.clone(), mc.clone()),
    );
    assert_rechecks_and_rejects_forge(&denoted_tr);

    let closed_p = math_le(math_signed(-4), math_signed(2));
    let closed_g = math_le(
        math_add(math_signed(-4), math_signed(-3)),
        math_add(math_signed(2), math_signed(-3)),
    );
    verify_and_forge(
        &ctx_math,
        &closed_g,
        std::slice::from_ref(&closed_p),
        &[],
        &translate(closed_g.clone(), closed_p.clone(), math_signed(-3)),
    );
    let bad_strict = math_lt(
        math_add(math_signed(-4), math_signed(-3)),
        math_add(math_signed(2), math_signed(-3)),
    );
    expect_err(
        &ctx_math,
        &bad_strict,
        std::slice::from_ref(&closed_p),
        &[],
        &translate(bad_strict.clone(), closed_p.clone(), math_signed(-3)),
    );
    let mut deep_add = math_signed(1);
    for _ in 0..16_384 {
        deep_add = math_add(deep_add, math_signed(1));
    }
    expect_err(
        &ctx_math,
        &goal_t,
        std::slice::from_ref(&prem_t),
        &[],
        &translate(goal_t.clone(), prem_t.clone(), deep_add),
    );

    // Multiply order: left/right forms + 7 rejection cases.
    let nonneg_a = math_le(math_signed(0), ma.clone());
    let rel_bc = math_le(mb.clone(), mc.clone());
    let mul_left_goal = math_le(
        math_mul(ma.clone(), mb.clone()),
        math_mul(ma.clone(), mc.clone()),
    );
    let mul_right_goal = math_le(
        math_mul(mb.clone(), ma.clone()),
        math_mul(mc.clone(), ma.clone()),
    );
    for goal_mul in [&mul_left_goal, &mul_right_goal] {
        let denoted_mul = verify_and_forge(
            &ctx_math,
            goal_mul,
            &[nonneg_a.clone(), rel_bc.clone()],
            &[],
            &mul_order_proof(
                goal_mul.clone(),
                assume(0, nonneg_a.clone()),
                assume(1, rel_bc.clone()),
            ),
        );
        assert_rechecks_and_rejects_forge(&denoted_mul);
    }
    let mixed_goal = math_le(
        math_mul(ma.clone(), mb.clone()),
        math_mul(mc.clone(), ma.clone()),
    );
    for (goal_bad, assumptions, left_idx, left_prop, right_idx, right_prop) in [
        (
            mul_left_goal.clone(),
            vec![rel_bc.clone()],
            0,
            nonneg_a.clone(),
            0,
            rel_bc.clone(),
        ),
        (
            mul_left_goal.clone(),
            vec![math_lt(math_signed(0), ma.clone()), rel_bc.clone()],
            0,
            math_lt(math_signed(0), ma.clone()),
            1,
            rel_bc.clone(),
        ),
        (
            mul_left_goal.clone(),
            vec![nonneg_a.clone(), math_lt(mb.clone(), mc.clone())],
            0,
            nonneg_a.clone(),
            1,
            math_lt(mb.clone(), mc.clone()),
        ),
        (
            mul_left_goal.clone(),
            vec![math_le(ma.clone(), math_signed(0)), rel_bc.clone()],
            0,
            math_le(ma, math_signed(0)),
            1,
            rel_bc.clone(),
        ),
        (
            mul_left_goal.clone(),
            vec![nonneg_a.clone(), math_le(mc.clone(), mb.clone())],
            0,
            nonneg_a.clone(),
            1,
            math_le(mc, mb),
        ),
        (
            mixed_goal,
            vec![nonneg_a.clone(), rel_bc.clone()],
            0,
            nonneg_a.clone(),
            1,
            rel_bc.clone(),
        ),
        (
            mul_left_goal,
            vec![nonneg_a.clone()],
            0,
            nonneg_a,
            1,
            rel_bc,
        ),
    ] {
        expect_err(
            &ctx_math,
            &goal_bad,
            &assumptions,
            &[],
            &mul_order_proof(
                goal_bad.clone(),
                assume(left_idx, left_prop),
                assume(right_idx, right_prop),
            ),
        );
    }

    // Order antisymmetry (signed + unsigned + reversed + rejections).
    for carrier in [u8_t, i32_t] {
        let ctx_carrier = slot_int_context(&[0, 1], carrier);
        let (p0, p1) = (slot_int(0, carrier), slot_int(1, carrier));
        let (fwd, bwd, eq_fwd, eq_rev) = (
            prop_le(p0.clone(), p1.clone()),
            prop_le(p1.clone(), p0.clone()),
            prop_eq(p0.clone(), p1.clone()),
            prop_eq(p1.clone(), p0.clone()),
        );
        verify_and_forge(
            &ctx_carrier,
            &eq_fwd,
            &[fwd.clone(), bwd.clone()],
            &[],
            &order_antisym_proof(
                eq_fwd.clone(),
                assume(0, fwd.clone()),
                assume(1, bwd.clone()),
            ),
        );
        verify_and_forge(
            &ctx_carrier,
            &eq_rev,
            &[fwd.clone(), bwd.clone()],
            &[],
            &order_antisym_proof(
                eq_rev.clone(),
                assume(1, bwd.clone()),
                assume(0, fwd.clone()),
            ),
        );
        expect_err(
            &ctx_carrier,
            &eq_rev,
            &[fwd.clone(), bwd.clone()],
            &[],
            &order_antisym_proof(eq_rev.clone(), assume(0, fwd), assume(1, bwd.clone())),
        );
        let strict_fwd = prop_lt(p0, p1);
        expect_err(
            &ctx_carrier,
            &eq_fwd,
            &[strict_fwd.clone(), bwd.clone()],
            &[],
            &order_antisym_proof(eq_fwd.clone(), assume(0, strict_fwd), assume(1, bwd)),
        );
    }
}

#[test]
fn two_mathematical_orders_certify_equality_of_their_exact_endpoints() {
    let carrier = unsigned_type(64);
    let at = |slot| IntegerMathTerm::embed(slot_int(slot, carrier)).unwrap();
    let (first, second) = (at(2), math_add(at(0), at(1)));
    let (first, second) = if first <= second {
        (first, second)
    } else {
        (second, first)
    };
    let premises = [
        math_le(first.clone(), second.clone()),
        math_le(second.clone(), first.clone()),
    ];
    let goal = math_eq(first, second);
    let proof = order_antisym_proof(
        goal.clone(),
        assume(0, premises[0].clone()),
        assume(1, premises[1].clone()),
    );
    let context = slot_int_context(&[0, 1, 2], carrier);
    verify_and_forge(&context, &goal, &premises, &[], &proof);
    expect_err(&context, &goal, &premises[..1], &[], &proof);
    let wrong = math_eq(at(0), at(2));
    expect_err(
        &context,
        &wrong,
        &premises,
        &[],
        &proof_of(wrong.clone(), proof.rule),
    );
}

// ------------------------------------------------------------------------
// 5. Addition, Subtraction, Multiplication & Correlated Forbidden Roots
// ------------------------------------------------------------------------

#[test]
fn addition_subtraction_and_multiplication_bounds() {
    let (u8_t, u64_t, i1_t, i2_t, i32_t, i128_t) = (
        unsigned_type(8),
        unsigned_type(64),
        signed_type(1),
        signed_type(2),
        signed_type(32),
        signed_type(128),
    );
    // Exact add & subtract definition bounds across u8/u64/i32/i128 + rejections.
    for carrier in [u8_t, u64_t, i32_t, i128_t] {
        let context = slot_int_context(&[0, 1, 2], carrier);
        let (x, y, out) = (
            slot_int(0, carrier),
            slot_int(1, carrier),
            slot_int(2, carrier),
        );
        let (a_lo, b_lo, a_hi, b_hi, sum_lo, sum_hi, diff_lo, diff_hi) =
            if carrier.sign() == IntegerSign::Unsigned {
                (
                    unsigned_lit(carrier, 2),
                    unsigned_lit(carrier, 3),
                    unsigned_lit(carrier, 10),
                    unsigned_lit(carrier, 20),
                    unsigned_lit(carrier, 5),
                    unsigned_lit(carrier, 30),
                    unsigned_lit(carrier, 0),
                    unsigned_lit(carrier, 7),
                )
            } else {
                (
                    signed_lit(carrier, -5),
                    signed_lit(carrier, -3),
                    signed_lit(carrier, 10),
                    signed_lit(carrier, 20),
                    signed_lit(carrier, -8),
                    signed_lit(carrier, 30),
                    signed_lit(carrier, -25),
                    signed_lit(carrier, 13),
                )
            };
        for reversed in [false, true] {
            let add_def = if reversed {
                prop_eq(exact_add(carrier, x.clone(), y.clone()), out.clone())
            } else {
                prop_eq(out.clone(), exact_add(carrier, x.clone(), y.clone()))
            };
            for (left_b, right_b, goal_b) in [
                (
                    prop_le(a_lo.clone(), x.clone()),
                    prop_le(b_lo.clone(), y.clone()),
                    prop_le(sum_lo.clone(), out.clone()),
                ),
                (
                    prop_le(x.clone(), a_hi.clone()),
                    prop_le(y.clone(), b_hi.clone()),
                    prop_le(out.clone(), sum_hi.clone()),
                ),
            ] {
                verify_and_forge(
                    &context,
                    &goal_b,
                    &[left_b.clone(), right_b.clone()],
                    std::slice::from_ref(&add_def),
                    &proof_of(
                        goal_b.clone(),
                        ProofRule::IntegerExactAddDefinitionBound {
                            left_bound: Arc::new(assume(0, left_b)),
                            right_bound: Arc::new(assume(1, right_b)),
                            definition_axiom: 0,
                        },
                    ),
                );
            }
            if carrier.sign() == IntegerSign::Signed {
                let sub_def = if reversed {
                    prop_eq(exact_sub(carrier, x.clone(), y.clone()), out.clone())
                } else {
                    prop_eq(out.clone(), exact_sub(carrier, x.clone(), y.clone()))
                };
                for (left_b, right_b, goal_b) in [
                    (
                        prop_le(a_lo.clone(), x.clone()),
                        prop_le(y.clone(), b_hi.clone()),
                        prop_le(diff_lo.clone(), out.clone()),
                    ),
                    (
                        prop_le(x.clone(), a_hi.clone()),
                        prop_le(b_lo.clone(), y.clone()),
                        prop_le(out.clone(), diff_hi.clone()),
                    ),
                ] {
                    verify_and_forge(
                        &context,
                        &goal_b,
                        &[left_b.clone(), right_b.clone()],
                        std::slice::from_ref(&sub_def),
                        &proof_of(
                            goal_b.clone(),
                            ProofRule::IntegerExactSubtractDefinitionBound {
                                left_bound: Arc::new(assume(0, left_b)),
                                right_bound: Arc::new(assume(1, right_b)),
                                definition_axiom: 0,
                            },
                        ),
                    );
                }
            }
        }
        let bad_def = prop_eq(out.clone(), exact_add(carrier, x.clone(), y.clone()));
        let (pl, pr, bad_goal) = (prop_le(a_lo, x), prop_le(b_lo, y), prop_le(sum_hi, out));
        expect_err(
            &context,
            &bad_goal,
            &[pl.clone(), pr.clone()],
            std::slice::from_ref(&bad_def),
            &proof_of(
                bad_goal.clone(),
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound: Arc::new(assume(0, pl)),
                    right_bound: Arc::new(assume(1, pr)),
                    definition_axiom: 0,
                },
            ),
        );
    }

    // Unsigned subtraction conditional domain (open + rejection).
    let cu = slot_int_context(&[0, 1], u8_t);
    let (x, y) = (slot_int(0, u8_t), slot_int(1, u8_t));
    let prem = prop_le(y.clone(), x.clone());
    let goal = math_le(
        math_unsigned(0),
        math_sub(slot_math(0, u8_t), slot_math(1, u8_t)),
    );
    let witness = direct_affine_witness(y.clone(), exact_sub(u8_t, x.clone(), y.clone()));
    verify_and_forge(
        &cu,
        &goal,
        std::slice::from_ref(&prem),
        &[],
        &affine_bound_proof(&goal, assume(0, prem.clone()), witness.clone()),
    );
    let reversed_prem = prop_le(x, y);
    expect_err(
        &cu,
        &goal,
        std::slice::from_ref(&reversed_prem),
        &[],
        &affine_bound_proof(&goal, assume(0, reversed_prem.clone()), witness),
    );

    // Correlated add, subtract, and multiply bounds with SSA root definitions.
    let cs = slot_int_context(&[0, 1, 2], i32_t);
    let (a, b, root) = (slot_int(0, i32_t), slot_int(1, i32_t), slot_int(2, i32_t));
    let (ax_sub, p_add, g_add) = (
        prop_eq(
            root.clone(),
            exact_sub(i32_t, signed_lit(i32_t, i32::MAX as i128), b.clone()),
        ),
        prop_le(a.clone(), root.clone()),
        math_le(
            math_add(slot_math(0, i32_t), slot_math(1, i32_t)),
            math_signed(i32::MAX as i128),
        ),
    );
    verify_and_forge(
        &cs,
        &g_add,
        std::slice::from_ref(&p_add),
        std::slice::from_ref(&ax_sub),
        &affine_bound_proof(
            &g_add,
            assume(0, p_add.clone()),
            crate::affine_witness(
                root.clone(),
                exact_add(i32_t, a.clone(), b.clone()),
                vec![0],
                vec![None],
            ),
        ),
    );

    let (ax_add, p_sub, g_sub) = (
        prop_eq(
            root.clone(),
            exact_add(i32_t, signed_lit(i32_t, i32::MIN as i128), b.clone()),
        ),
        prop_le(root.clone(), a.clone()),
        math_le(
            math_signed(i32::MIN as i128),
            math_sub(slot_math(0, i32_t), slot_math(1, i32_t)),
        ),
    );
    verify_and_forge(
        &cs,
        &g_sub,
        std::slice::from_ref(&p_sub),
        std::slice::from_ref(&ax_add),
        &affine_bound_proof(
            &g_sub,
            assume(0, p_sub.clone()),
            crate::affine_witness(
                root.clone(),
                exact_sub(i32_t, a.clone(), b.clone()),
                vec![0],
                vec![None],
            ),
        ),
    );

    // Correlated multiply bounds (positive max, mutated goal rejection, i1 decline, i2 twin).
    let ax_div_max = prop_eq(
        root.clone(),
        exact_div(i32_t, signed_lit(i32_t, i32::MAX as i128), b.clone()),
    );
    let p_mul = conjunction([
        prop_le(signed_lit(i32_t, 1), b.clone()),
        prop_le(a.clone(), root.clone()),
    ]);
    let g_mul = math_le(
        math_mul(slot_math(0, i32_t), slot_math(1, i32_t)),
        math_signed(i32::MAX as i128),
    );
    let w_mul = crate::affine_witness(root, exact_mul(i32_t, a, b), vec![0], vec![None]);
    verify_and_forge(
        &cs,
        &g_mul,
        std::slice::from_ref(&p_mul),
        std::slice::from_ref(&ax_div_max),
        &affine_bound_proof(&g_mul, assume(0, p_mul.clone()), w_mul.clone()),
    );
    let bad_g_mul = math_le(
        math_mul(slot_math(0, i32_t), slot_math(1, i32_t)),
        math_signed(0),
    );
    expect_err(
        &cs,
        &bad_g_mul,
        std::slice::from_ref(&p_mul),
        std::slice::from_ref(&ax_div_max),
        &affine_bound_proof(&bad_g_mul, assume(0, p_mul.clone()), w_mul),
    );

    let mut den_i1 = Denotation::new();
    let (a1, b1) = (slot_int(0, i1_t), slot_int(1, i1_t));
    let w_i1 = direct_affine_witness(
        exact_div(i1_t, signed_lit(i1_t, 0), b1.clone()),
        exact_mul(i1_t, a1, b1),
    );
    let g_i1 = math_le(
        math_mul(slot_math(0, i1_t), slot_math(1, i1_t)),
        math_signed(0),
    );
    let ev_i1 = den_i1.var(0);
    assert!(
        den_i1
            .correlated_multiply_bound_evidence(&Proposition::Truth, ev_i1, &w_i1, &g_i1, &[])
            .unwrap()
            .is_none()
    );

    let ci2 = slot_int_context(&[0, 1], i2_t);
    let (a2, b2) = (slot_int(0, i2_t), slot_int(1, i2_t));
    let root2 = exact_div(i2_t, signed_lit(i2_t, 1), b2.clone());
    let p_i2 = conjunction([
        prop_le(signed_lit(i2_t, 1), b2.clone()),
        prop_le(a2.clone(), root2.clone()),
    ]);
    let g_i2 = math_le(
        math_mul(slot_math(0, i2_t), slot_math(1, i2_t)),
        math_signed(1),
    );
    verify_and_forge(
        &ci2,
        &g_i2,
        std::slice::from_ref(&p_i2),
        &[],
        &affine_bound_proof(
            &g_i2,
            assume(0, p_i2.clone()),
            direct_affine_witness(root2, exact_mul(i2_t, a2, b2)),
        ),
    );

    // IntegerSubtractOrder, IntegerAddOrder, IntegerSubtractAntitone + rejections.
    let c4 = slot_int_context(&[0, 1, 2, 3, 4], i32_t);
    let (v0, v1, v2, v3, v4) = (
        slot_int(0, i32_t),
        slot_int(1, i32_t),
        slot_int(2, i32_t),
        slot_int(3, i32_t),
        slot_int(4, i32_t),
    );
    let pos_v1 = prop_lt(signed_lit(i32_t, 0), v1.clone());
    let sub_eq = prop_eq(v2.clone(), exact_sub(i32_t, v0.clone(), v1.clone()));
    let lt_sub = prop_lt(v2.clone(), v0.clone());
    verify_and_forge(
        &c4,
        &lt_sub,
        &[sub_eq.clone(), pos_v1.clone()],
        &[],
        &proof_of(
            lt_sub.clone(),
            ProofRule::IntegerSubtractOrder {
                difference: Arc::new(assume(0, sub_eq.clone())),
                positive: Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );
    let bad_lt_sub = prop_lt(v0.clone(), v2.clone());
    expect_err(
        &c4,
        &bad_lt_sub,
        &[sub_eq.clone(), pos_v1.clone()],
        &[],
        &proof_of(
            bad_lt_sub.clone(),
            ProofRule::IntegerSubtractOrder {
                difference: Arc::new(assume(0, sub_eq)),
                positive: Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );

    let add_eq = prop_eq(v2.clone(), exact_add(i32_t, v0.clone(), v1.clone()));
    let lt_add = prop_lt(v0.clone(), v2.clone());
    verify_and_forge(
        &c4,
        &lt_add,
        &[add_eq.clone(), pos_v1.clone()],
        &[],
        &proof_of(
            lt_add.clone(),
            ProofRule::IntegerAddOrder {
                sum: Arc::new(assume(0, add_eq.clone())),
                positive: Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );
    expect_err(
        &c4,
        &lt_sub,
        &[add_eq.clone(), pos_v1.clone()],
        &[],
        &proof_of(
            lt_sub.clone(),
            ProofRule::IntegerAddOrder {
                sum: Arc::new(assume(0, add_eq)),
                positive: Arc::new(assume(1, pos_v1)),
            },
        ),
    );

    let (sm_eq, lg_eq, ord_v, anti_g) = (
        prop_eq(v2.clone(), exact_sub(i32_t, v0.clone(), v3.clone())),
        prop_eq(v4.clone(), exact_sub(i32_t, v0, v1.clone())),
        prop_lt(v1, v3),
        prop_lt(v2, v4),
    );
    verify_and_forge(
        &c4,
        &anti_g,
        &[sm_eq.clone(), lg_eq.clone(), ord_v.clone()],
        &[],
        &sub_antitone_proof(
            anti_g.clone(),
            assume(0, sm_eq),
            assume(1, lg_eq),
            assume(2, ord_v),
        ),
    );
}

#[test]
fn correlated_forbidden_roots_positive_negative_out_of_interval_and_mutations() {
    let i8_t = signed_type(8);
    let signed = |value: i128| signed_lit(i8_t, value);
    for (mul_k, add_c, low, high) in [
        (2i128, 1i128, -5i128, 5i128),
        (-2, 1, -5, 5),
        (1, 10, -5, 5),
    ] {
        let context = slot_int_context(&[0, 1, 2, 3, 4], i8_t);
        let (root, mid, dividend, divisor, scaled) = (
            slot_int(0, i8_t),
            slot_int(1, i8_t),
            slot_int(2, i8_t),
            slot_int(3, i8_t),
            slot_int(4, i8_t),
        );
        let axioms = [
            prop_eq(mid.clone(), exact_add(i8_t, root.clone(), signed(5))),
            prop_eq(dividend.clone(), exact_add(i8_t, mid, signed(1))),
            prop_eq(scaled.clone(), exact_mul(i8_t, root.clone(), signed(mul_k))),
            prop_eq(divisor.clone(), exact_add(i8_t, scaled, signed(add_c))),
        ];
        let (lo_p, hi_p) = (
            prop_le(signed(low), root.clone()),
            prop_le(root.clone(), signed(high)),
        );
        let assumptions = [lo_p.clone(), hi_p.clone()];
        let make_goal = |min_dividend| {
            disjunction([
                prop_le(divisor.clone(), signed(-2)),
                prop_le(signed(1), divisor.clone()),
                conjunction([
                    prop_le(divisor.clone(), signed(-1)),
                    prop_le(signed(min_dividend), dividend.clone()),
                ]),
            ])
        };
        let goal = make_goal(-127);
        let witness = IntegerCorrelatedForbiddenRootWitness {
            dividend: CorrelatedAffineBranchWitness {
                root: root.clone(),
                target: dividend.clone(),
                steps: vec![correlated_step(0, None), correlated_step(1, None)],
            },
            divisor: CorrelatedAffineBranchWitness {
                root,
                target: divisor.clone(),
                steps: vec![correlated_step(2, None), correlated_step(3, None)],
            },
            definition_axiom_count: 4,
            lower_bound_axiom: 4,
            upper_bound_axiom: 5,
            conclusion: conjunction([lo_p, hi_p]),
        };
        let parameters = [slot_id(0)];
        let proof = proof_of(
            goal.clone(),
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: Arc::new(witness.clone()),
            },
        );
        let mut denoted = verify_bounded_proof_evidence_with_machine_parameters(
            &context,
            &goal,
            &assumptions,
            &axioms,
            &parameters,
            &proof,
            &mut budget(),
            false,
        )
        .expect("correlated forbidden roots accepted");
        let _ = forge_term_and_assert_rejected(&mut denoted);

        let bad_goal = make_goal(-126);
        assert!(
            verify_bounded_proof_evidence_with_machine_parameters(
                &context,
                &bad_goal,
                &assumptions,
                &axioms,
                &parameters,
                &proof_of(
                    bad_goal.clone(),
                    ProofRule::IntegerCorrelatedForbiddenRoots {
                        witness: Arc::new(witness),
                    },
                ),
                &mut budget(),
                false,
            )
            .is_err()
        );
    }
}

// ------------------------------------------------------------------------
// 6. SourceContentTheory & SourceIntegerTheory
// ------------------------------------------------------------------------

#[test]
fn source_integer_identity_proofs_agree_without_arithmetic_assumptions() {
    use mathematical_kernel::{check_signature, check_type, judgment_assumption_closure};

    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let theory = SourceIntegerTheory::new(&mut arena, &mut declarations).unwrap();
    let positions = theory.positions();
    let carrier = positions.vocabulary.carrier;
    let term = SourceIntegerTheory::set_proof(&mut arena, &declarations, carrier).unwrap();
    let int = arena.insert(Term::Constant {
        declaration: carrier,
        levels: vec![],
    });
    let (x, y) = (
        arena.insert(Term::Variable(1)),
        arena.insert(Term::Variable(0)),
    );
    let path = arena.insert(Term::Id {
        ty: int,
        left: x,
        right: y,
    });
    let under_p = shift(&mut arena, path, 0, 1);
    let under_pq = shift(&mut arena, path, 0, 2);
    let mut statement = arena.insert(Term::Id {
        ty: under_pq,
        left: x,
        right: y,
    });
    for domain in [under_p, path, int, int] {
        statement = arena.insert(Term::Pi {
            domain,
            codomain: statement,
        });
    }
    let mut step_budget = Budget::new(250_000);
    let signature = check_signature(&mut arena, &declarations, &mut step_budget).unwrap();
    let context = Context::empty().with_signature(signature.clone());
    check_type(&mut arena, &context, term, statement, &mut step_budget).unwrap();
    assert!(judgment_assumption_closure(&arena, &signature, &[term, statement]).is_empty());
    SourceIntegerTheory::resume(&mut arena, &mut declarations, positions).unwrap();
    declarations.remove(carrier as usize + 1);
    assert!(SourceIntegerTheory::resume(&mut arena, &mut declarations, positions).is_err());
    assert!(SourceIntegerTheory::set_proof(&mut arena, &declarations, carrier).is_none());
}

#[test]
fn abstract_source_integer_cannot_resume_as_an_inductive_model() {
    let mut arena = TermArena::new();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let declarations = vec![
        Declaration::assumption(0, universe),
        Declaration::assumption(0, universe),
    ];
    let carrier = 1;
    let mut legacy = Denotation::new_in(arena, declarations);
    legacy.tables.integer = Some(carrier);
    assert_eq!(legacy.integer().unwrap(), carrier);
    let vocabulary = SourceIntegerVocabulary {
        carrier,
        less_than: legacy.integer_less_than().unwrap(),
        less_or_equal: legacy.integer_less_or_equal().unwrap(),
        add: legacy.binary_op_position(BinaryOp::Add).unwrap(),
        subtract: legacy.binary_op_position(BinaryOp::Sub).unwrap(),
        multiply: legacy.binary_op_position(BinaryOp::Mul).unwrap(),
    };
    let numerals = legacy.declare_numerals().unwrap();
    let positions = SourceIntegerPositions {
        vocabulary,
        numeral_zero: numerals.zero,
        numeral_double: numerals.double,
        numeral_odd: numerals.odd,
        numeral_negate: numerals.negate,
    };
    let (mut arena, mut declarations) = (legacy.arena, legacy.declarations.into_vec());
    assert!(SourceIntegerTheory::resume(&mut arena, &mut declarations, positions).is_err());
    assert!(SourceIntegerTheory::set_proof(&mut arena, &declarations, carrier).is_none());
}

#[test]
fn source_content_and_source_integer_theories() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut content_theory = SourceContentTheory::new(&mut arena, &mut decls);
    let p0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let p1 = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let c_is0 = content_theory
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::IntervalSet,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_is0_again = content_theory
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::IntervalSet,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_cq0 = content_theory
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::Quantity,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_is1 = content_theory
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::IntervalSet,
            p1,
            Level::Constant(1),
        )
        .unwrap();
    assert!(arena.structurally_equal(c_is0, c_is0_again));
    assert!(!arena.structurally_equal(c_is0, c_cq0));
    assert!(!arena.structurally_equal(c_is0, c_is1));
    assert_eq!(decls.len(), 2);

    // SourceIntegerTheory: VectorStep budget bound (Total <= 10 * Length) + safety roster.
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = SourceIntegerTheory::new(&mut arena, &mut decls).unwrap();
    let vocab = theory.vocabulary();
    let c0 = |a: &mut TermArena, declaration| {
        a.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    };
    let (int, add_h, mul_h, le_h, lt_h) = (
        c0(&mut arena, vocab.carrier),
        c0(&mut arena, vocab.add),
        c0(&mut arena, vocab.multiply),
        c0(&mut arena, vocab.less_or_equal),
        c0(&mut arena, vocab.less_than),
    );
    let decl_int = |a: &mut TermArena, ds: &mut Vec<Declaration>| {
        let position = ds.len() as u32;
        ds.push(Declaration::assumption(0, int));
        a.insert(Term::Constant {
            declaration: position,
            levels: Vec::new(),
        })
    };
    let first_input = decls.len() as u32;
    let (total, len, item, next_total, next_len) = (
        decl_int(&mut arena, &mut decls),
        decl_int(&mut arena, &mut decls),
        decl_int(&mut arena, &mut decls),
        decl_int(&mut arena, &mut decls),
        decl_int(&mut arena, &mut decls),
    );
    let after_inputs = decls.len() as u32;
    let ten = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(10))
        .unwrap();
    let nine = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(9))
        .unwrap();
    let one = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(1))
        .unwrap();
    let zero = theory
        .literal(&mut arena, &mut decls, BigInt::zero())
        .unwrap();

    let ten_len = arena.apply_binary(mul_h, ten, len);
    let h_inv = arena.apply_binary(le_h, total, ten_len);
    let h_item = arena.apply_binary(le_h, item, ten);
    let sum_tot = arena.apply_binary(add_h, total, item);
    let h_tot = arena.insert(Term::Id {
        ty: int,
        left: next_total,
        right: sum_tot,
    });
    let sum_len = arena.apply_binary(add_h, len, one);
    let h_len = arena.insert(Term::Id {
        ty: int,
        left: next_len,
        right: sum_len,
    });
    let ten_next = arena.apply_binary(mul_h, ten, next_len);
    let goal = arena.apply_binary(le_h, next_total, ten_next);
    let assumptions = [h_inv, h_item, h_tot, h_len];
    let proof = theory
        .predicate_from_assumptions(&mut arena, &mut decls, goal, &assumptions, 0)
        .unwrap()
        .expect("proves VectorStep");
    let mut expected = goal;
    for &assumption in assumptions.iter().rev() {
        expected = arena.insert(Term::Pi {
            domain: assumption,
            codomain: expected,
        });
    }
    let evidence = MathematicalProofEvidence {
        signature: decls.clone(),
        level_arity: 0,
        context: Vec::new(),
        term: proof,
        expected,
    };
    verify_mathematical_proof_evidence(&mut arena, &evidence, &mut budget())
        .expect("VectorStep checks");
    let mut roster = theory.source_safety_roster();
    roster.sort_unstable();
    for declaration in proof_evidence_assumption_closure(&arena, &evidence) {
        assert!(
            roster.binary_search(&declaration).is_ok()
                || (first_input..after_inputs).contains(&declaration),
            "unexpected assumption {declaration}"
        );
    }

    assert!(
        theory
            .predicate_from_assumptions(&mut arena, &mut decls, goal, &[h_inv, h_tot, h_len], 0)
            .unwrap()
            .is_none()
    );
    let nine_next = arena.apply_binary(mul_h, nine, next_len);
    let tighter = arena.apply_binary(le_h, next_total, nine_next);
    assert!(
        theory
            .predicate_from_assumptions(&mut arena, &mut decls, tighter, &assumptions, 0)
            .unwrap()
            .is_none()
    );
    for target in [goal, tighter] {
        assert!(
            !decls
                .iter()
                .any(|d| d.body.is_none() && arena.structurally_equal(d.ty, target))
        );
    }

    let two = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(2))
        .unwrap();
    let three = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(3))
        .unwrap();
    let five = theory
        .literal(&mut arena, &mut decls, BigInt::from_u64(5))
        .unwrap();
    let two_plus_three = arena.apply_binary(add_h, two, three);
    let eq_23_5 = arena.insert(Term::Id {
        ty: int,
        left: two_plus_three,
        right: five,
    });
    let pr_closed = theory
        .closed_predicate(&mut arena, &mut decls, eq_23_5)
        .unwrap()
        .expect("2+3=5");
    verify_mathematical_proof_evidence(
        &mut arena,
        &MathematicalProofEvidence {
            signature: decls.clone(),
            level_arity: 0,
            context: Vec::new(),
            term: pr_closed,
            expected: eq_23_5,
        },
        &mut budget(),
    )
    .unwrap();
    let lt_2_5 = arena.apply_binary(lt_h, two, five);
    assert!(
        theory
            .closed_predicate(&mut arena, &mut decls, lt_2_5)
            .unwrap()
            .is_some()
    );
    let bad_lt = arena.apply_binary(lt_h, five, two);
    assert!(
        theory
            .closed_predicate(&mut arena, &mut decls, bad_lt)
            .unwrap()
            .is_none()
    );

    // Resume reuses vocabulary & proves goals; refuses swapped/shifted/truncated records.
    let saved = theory.positions();
    let declaration_before_resume = decls.len();
    let mut resumed = SourceIntegerTheory::resume(&mut arena, &mut decls, saved).unwrap();
    assert_eq!(decls.len(), declaration_before_resume);
    assert!(
        resumed
            .predicate_from_assumptions(&mut arena, &mut decls, goal, &assumptions, 0)
            .unwrap()
            .is_some()
    );
    let mut bad_swap = saved;
    std::mem::swap(
        &mut bad_swap.vocabulary.add,
        &mut bad_swap.vocabulary.subtract,
    );
    assert!(SourceIntegerTheory::resume(&mut arena, &mut decls, bad_swap).is_err());
    let mut bad_shift = saved;
    bad_shift.vocabulary.carrier += 1;
    assert!(SourceIntegerTheory::resume(&mut arena, &mut decls, bad_shift).is_err());
    let mut truncated = decls[..5].to_vec();
    assert!(SourceIntegerTheory::resume(&mut arena, &mut truncated, saved).is_err());

    // Part <= sum when other part >= 0 (both sides), and fails without non-negativity.
    let x_plus_y = arena.apply_binary(add_h, total, item);
    let x_le_sum = arena.apply_binary(le_h, total, x_plus_y);
    let y_le_sum = arena.apply_binary(le_h, item, x_plus_y);
    let zero_le_item = arena.apply_binary(le_h, zero, item);
    let zero_le_total = arena.apply_binary(le_h, zero, total);
    assert!(
        resumed
            .predicate_from_assumptions(&mut arena, &mut decls, x_le_sum, &[zero_le_item], 0)
            .unwrap()
            .is_some()
    );
    assert!(
        resumed
            .predicate_from_assumptions(&mut arena, &mut decls, y_le_sum, &[zero_le_total], 0)
            .unwrap()
            .is_some()
    );
    assert!(
        resumed
            .predicate_from_assumptions(&mut arena, &mut decls, x_le_sum, &[], 0)
            .unwrap()
            .is_none()
    );

    // Dependent Sigma premise explicitly refused as Unsupported.
    let v0 = arena.insert(Term::Variable(0));
    let dep_body = arena.insert(Term::Id {
        ty: int,
        left: v0,
        right: zero,
    });
    let dep_signature = arena.insert(Term::Sigma {
        domain: int,
        codomain: dep_body,
    });
    assert!(matches!(
        resumed.predicate_from_assumptions(&mut arena, &mut decls, x_le_sum, &[dep_signature], 0),
        Err(BoundedDenotationError::Unsupported(_))
    ));
}

// ------------------------------------------------------------------------
// 7. Connectives, disjunctions, content conservation, equality transport
// ------------------------------------------------------------------------

#[test]
fn connectives_disjunctions_content_conservation_and_equality_transport() {
    let u8_t = unsigned_type(8);
    let context = slot_int_context(&[0, 1, 2], u8_t);
    let (x, y, z) = (slot_int(0, u8_t), slot_int(1, u8_t), slot_int(2, u8_t));
    let (p, q, r) = (
        prop_le(x.clone(), y.clone()),
        prop_le(y.clone(), z.clone()),
        prop_le(x.clone(), z.clone()),
    );

    for (premise, goal) in [
        (
            conjunction([p.clone(), q.clone()]),
            conjunction([q.clone(), p.clone()]),
        ),
        (
            conjunction([p.clone(), q.clone()]),
            conjunction([p.clone(), p.clone(), q.clone()]),
        ),
        (
            conjunction([conjunction([p.clone(), q.clone()]), r.clone()]),
            conjunction([p.clone(), q.clone(), r.clone()]),
        ),
        (conjunction([Proposition::Truth, p.clone()]), p.clone()),
        (p.clone(), conjunction([p.clone(), Proposition::Truth])),
        (
            disjunction([p.clone(), q.clone()]),
            disjunction([q.clone(), p.clone()]),
        ),
        (disjunction([Proposition::Falsehood, p.clone()]), p.clone()),
        (p.clone(), disjunction([p.clone(), Proposition::Falsehood])),
        (
            implication(conjunction([p.clone(), q.clone()]), r.clone()),
            implication(conjunction([q.clone(), p.clone()]), r.clone()),
        ),
        (
            disjunction([prop_eq(x.clone(), y.clone()), r.clone()]),
            disjunction([prop_eq(y.clone(), x.clone()), r.clone()]),
        ),
        (
            conjunction([prop_eq(x.clone(), y.clone()), r.clone()]),
            conjunction([prop_eq(y.clone(), x.clone()), r.clone()]),
        ),
        (
            disjunction([
                prop_lt(unsigned_lit(u8_t, 5), unsigned_lit(u8_t, 2)),
                p.clone(),
            ]),
            p.clone(),
        ),
        (
            conjunction([Proposition::Falsehood, p.clone()]),
            Proposition::Falsehood,
        ),
        (
            conjunction([
                prop_eq(unsigned_lit(u8_t, 3), unsigned_lit(u8_t, 3)),
                p.clone(),
            ]),
            p.clone(),
        ),
    ] {
        let proof = predicate_denotation_proof(goal.clone(), assume(0, premise.clone()));
        if goal == Proposition::Falsehood {
            let mut denoted =
                verify_ok(&context, &goal, std::slice::from_ref(&premise), &[], &proof);
            let _ = forge_term_and_assert_rejected(&mut denoted);
        } else {
            let denoted =
                verify_and_forge(&context, &goal, std::slice::from_ref(&premise), &[], &proof);
            assert_rechecks_and_rejects_forge(&denoted);
        }
    }

    let bad_p = conjunction([prop_eq(x.clone(), y), r.clone()]);
    let bad_g = conjunction([prop_eq(x.clone(), z), r.clone()]);
    expect_err(
        &context,
        &bad_g,
        std::slice::from_ref(&bad_p),
        &[],
        &predicate_denotation_proof(bad_g.clone(), assume(0, bad_p.clone())),
    );

    // Disjunction intro/elim + 64-member disjunction tags.
    let disj = disjunction([p.clone(), q.clone(), r.clone()]);
    verify_and_forge(
        &context,
        &disj,
        std::slice::from_ref(&q),
        &[],
        &disj_intro_proof(disj.clone(), assume(0, q.clone()), 1),
    );
    let elim = proof_of(
        disj.clone(),
        ProofRule::DisjunctionElimination {
            disjunction: Arc::new(assume(0, disj.clone())),
            branches: [p, q, r]
                .into_iter()
                .enumerate()
                .map(|(index, branch)| {
                    Arc::new(disj_intro_proof(disj.clone(), assume(1, branch), index))
                })
                .collect(),
        },
    );
    verify_and_forge(&context, &disj, std::slice::from_ref(&disj), &[], &elim);

    let many: Vec<Proposition> = (0..64u128)
        .map(|value| prop_le(x.clone(), unsigned_lit(u8_t, value)))
        .collect();
    let wide_disj = disjunction(many.clone());
    for index in [0usize, 31, 63] {
        verify_ok(
            &context,
            &wide_disj,
            std::slice::from_ref(&many[index]),
            &[],
            &disj_intro_proof(wide_disj.clone(), assume(0, many[index].clone()), index),
        );
    }

    // Content conservation transitivity (IdEliminate), reflexivity (Refl), & rejection.
    let root = PlaceId::new(1).unwrap();
    let content_ctx = PropositionContext::from_value_types_and_places(
        [],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "items".into(),
    };
    let make_content_term = |field: &str| ContentTerm::Projection {
        projection: ContentProjectionIdentity {
            domain: ContentDomainId::new(1).unwrap(),
            projection_report_fingerprint: 7,
        },
        subject: ContentStructuralPlace {
            version: ContentPlaceVersion::Current,
            root,
            segments: vec![ContentPlaceSegment::Field(field.into())],
        },
    };
    let conservation = |left: &str, right: &str| {
        Proposition::ContentConservation(ContentConservation::new(
            algebra.clone(),
            make_content_term(left),
            make_content_term(right),
        ))
    };
    for (first_pair, second_pair, goal_pair, signature_len) in [
        (("a", "b"), ("b", "c"), ("a", "c"), 5),
        (("a", "c"), ("b", "c"), ("a", "b"), 5),
        (("b", "c"), ("a", "b"), ("a", "c"), 5),
        (("a", "b"), ("a", "b"), ("a", "a"), 4),
        (("a", "b"), ("a", "b"), ("b", "b"), 4),
    ] {
        let (p1, p2, g) = (
            conservation(first_pair.0, first_pair.1),
            conservation(second_pair.0, second_pair.1),
            conservation(goal_pair.0, goal_pair.1),
        );
        let denoted = verify_and_forge(
            &content_ctx,
            &g,
            &[],
            &[p1.clone(), p2.clone()],
            &eq_trans_proof(g.clone(), semantic_axiom(0, p1), semantic_axiom(1, p2)),
        );
        assert_eq!(denoted.proof_evidence.signature.len(), signature_len);
        assert!(matches!(
            denoted.arena.get(denoted.proof_evidence.term),
            Term::IdEliminate { .. }
        ));
    }
    let cc_aa = conservation("a", "a");
    let denoted_refl = verify_and_forge(
        &content_ctx,
        &cc_aa,
        &[],
        &[],
        &primitive(PrimitiveJudgment::ReflexiveEquality, cc_aa.clone()),
    );
    assert!(matches!(
        denoted_refl.arena.get(denoted_refl.proof_evidence.term),
        Term::Refl { .. }
    ));
    let (p_ab, g_ac) = (conservation("a", "b"), conservation("a", "c"));
    expect_err(
        &content_ctx,
        &g_ac,
        &[],
        &[p_ab.clone(), cc_aa.clone()],
        &eq_trans_proof(
            g_ac.clone(),
            semantic_axiom(0, p_ab),
            semantic_axiom(1, cc_aa),
        ),
    );
}

// ------------------------------------------------------------------------
// 8. Default-stack depth/width, scope restoration, budget & logical table
// ------------------------------------------------------------------------

#[test]
fn default_stack_depth_width_scope_restoration_and_logical_table_invariants() {
    let u8_t = unsigned_type(8);
    std::thread::spawn(move || {
        let atom = prop_le(slot_int(0, u8_t), slot_int(1, u8_t));
        let mut nested = atom.clone();
        for _ in 0..8192 {
            nested = implication(atom.clone(), nested);
        }
        let mut denotation = Denotation::new();
        assert_eq!(
            denotation.denote(&nested).unwrap(),
            denotation.denote(&nested).unwrap()
        );

        let wide = conjunction(vec![atom.clone(); 16_384]);
        let mut wide_denotation = Denotation::new();
        assert!(wide_denotation.denote(&wide).is_ok());

        let (mut true_chain, mut false_chain, mut false_conj) = (
            Proposition::Truth,
            Proposition::Falsehood,
            Proposition::Falsehood,
        );
        for _ in 0..8192 {
            true_chain = implication(atom.clone(), true_chain);
            false_chain = implication(atom.clone(), false_chain);
            false_conj = conjunction([atom.clone(), false_conj]);
        }
        let true_term = wide_denotation.denote(&true_chain).unwrap();
        assert!(
            wide_denotation
                .closed_inhabitant(true_term)
                .unwrap()
                .is_some()
        );
        let false_term = wide_denotation.denote(&false_chain).unwrap();
        assert!(
            wide_denotation
                .closed_inhabitant(false_term)
                .unwrap()
                .is_none()
        );
        let (fc_term, atom_term, evidence) = (
            wide_denotation.denote(&false_conj).unwrap(),
            wide_denotation.denote(&atom).unwrap(),
            wide_denotation.var(0),
        );
        assert!(
            wide_denotation
                .oriented_evidence(fc_term, atom_term, evidence)
                .unwrap()
                .is_some()
        );

        for valid in [true, false] {
            let mut chain = primitive(
                PrimitiveJudgment::Truth,
                if valid {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                },
            );
            for _ in 0..4096 {
                chain = predicate_denotation_proof(Proposition::Truth, chain);
            }
            let result = verify_bounded_proof_evidence(
                &PropositionContext::default(),
                &Proposition::Truth,
                &[],
                &[],
                &chain,
                &mut budget(),
            );
            assert_eq!(result.is_ok(), valid);
        }
    })
    .join()
    .expect("default-stack thread succeeded");

    // Shared allowance across failed alternatives (allowance in 0..=3).
    let mut denotation = Denotation::new();
    let a = denotation
        .denote(&prop_le(slot_int(0, u8_t), slot_int(1, u8_t)))
        .unwrap();
    let b = denotation
        .denote(&prop_le(slot_int(1, u8_t), slot_int(0, u8_t)))
        .unwrap();
    let conj = denotation.sigma(a, a);
    let evidence = denotation.var(0);
    for allowance in 0..=3u64 {
        let mut remaining = allowance;
        assert!(
            denotation
                .oriented_coercion(conj, b, evidence, &mut remaining)
                .unwrap()
                .is_none()
        );
        assert!(remaining <= allowance);
    }

    // Scope restoration after scope errors.
    let context = slot_int_context(&[0, 1], u8_t);
    let (p, q) = (
        prop_le(slot_int(0, u8_t), slot_int(1, u8_t)),
        prop_le(slot_int(1, u8_t), slot_int(0, u8_t)),
    );
    let mut elaboration = Elaboration::new(
        Denotation::new(),
        &context,
        &p,
        std::slice::from_ref(&p),
        &[],
        &[],
        false,
    )
    .unwrap();
    let bad_imp = proof_of(
        implication(q.clone(), q.clone()),
        ProofRule::ImplicationIntroduction {
            body: Arc::new(assume(99, q)),
        },
    );
    assert!(elaboration.node(&bad_imp).is_err());
    assert_eq!(
        (
            elaboration.depth,
            elaboration.local_roster.len(),
            elaboration.local_positions.len()
        ),
        (1, 0, 0)
    );
    assert!(elaboration.node(&assume(0, p.clone())).is_ok());

    // Logical table: equal leaf denotations, arity errors, & occurs_free overflow.
    let mut table_den = Denotation::new();
    assert_eq!(
        table_den
            .denote(&prop_eq(slot_int(0, u8_t), slot_int(1, u8_t)))
            .unwrap(),
        table_den
            .denote(&math_eq(slot_math(0, u8_t), slot_math(1, u8_t)))
            .unwrap()
    );
    assert!(table_den.denote(&conjunction([p.clone()])).is_err());
    assert!(table_den.denote(&disjunction([p])).is_err());
    let var_max = table_den.var(u32::MAX);
    assert!(table_den.occurs_free(var_max, u32::MAX));
    assert!(!table_den.occurs_free(var_max, 0));
    let two = table_den.two;
    let var0 = table_den.var(0);
    let dep_cod = table_den.id(two, var0, table_den.two_zero);
    let dep_sig = table_den.sigma(two, dep_cod);
    assert!(table_den.closed_inhabitant(dep_sig).unwrap().is_none());
    let (zero_id, one_id) = (
        table_den.id(two, table_den.two_zero, table_den.two_zero),
        table_den.id(two, table_den.two_one, table_den.two_one),
    );
    let sum_tt = table_den.tagged_sum(zero_id, one_id);
    let inhabitant = table_den
        .closed_inhabitant(sum_tt)
        .unwrap()
        .expect("inhabited sum");
    assert!(
        matches!(table_den.arena.get(inhabitant), Term::Pair { first, .. } if table_den.arena.get(first) == Term::TwoZero)
    );
}

#[test]
fn retired_integer_order_multiply_pow2_and_discreteness_rules_have_zero_rule_instances() {
    let u8_t = unsigned_type(8);
    let i32_t = signed_type(32);
    let context = slot_int_context(&[0, 1, 2, 3], i32_t);
    let (a, b, c, r) = (
        slot_int(0, i32_t),
        slot_int(1, i32_t),
        slot_int(2, i32_t),
        slot_int(3, i32_t),
    );
    let (ma, mb, mc) = (
        slot_math(0, i32_t),
        slot_math(1, i32_t),
        slot_math(2, i32_t),
    );

    // 1. IntegerMultiplyOrder (left and right + negative twin).
    let nonneg_c = math_le(math_signed(0), mc.clone());
    let a_le_b = math_le(ma.clone(), mb.clone());
    for goal in [
        math_le(
            math_mul(ma.clone(), mc.clone()),
            math_mul(mb.clone(), mc.clone()),
        ),
        math_le(
            math_mul(mc.clone(), ma.clone()),
            math_mul(mc.clone(), mb.clone()),
        ),
    ] {
        let denoted = verify_and_forge(
            &context,
            &goal,
            &[nonneg_c.clone(), a_le_b.clone()],
            &[],
            &mul_order_proof(
                goal.clone(),
                assume(0, nonneg_c.clone()),
                assume(1, a_le_b.clone()),
            ),
        );
        assert_eq!(closure_len(&denoted), 3);
    }
    let bad_mul = math_le(math_mul(mb.clone(), mc.clone()), math_mul(ma.clone(), mc));
    expect_err(
        &context,
        &bad_mul,
        &[nonneg_c.clone(), a_le_b.clone()],
        &[],
        &mul_order_proof(bad_mul.clone(), assume(0, nonneg_c), assume(1, a_le_b)),
    );

    // 2. IntegerPowerOfTwoOrder (open, closed, and negative twin).
    let pow2 = |exponent| math_shl(math_signed(1), exponent);
    let pow_proof = |goal: Proposition, order: Proposition| {
        proof_of(
            goal,
            ProofRule::IntegerPowerOfTwoOrder {
                order: Arc::new(assume(0, order)),
            },
        )
    };
    let (exp_prem, pow_goal) = (
        math_le(math_signed(3), ma.clone()),
        math_le(pow2(math_signed(3)), pow2(ma.clone())),
    );
    let d_pow = verify_and_forge(
        &context,
        &pow_goal,
        std::slice::from_ref(&exp_prem),
        &[],
        &pow_proof(pow_goal.clone(), exp_prem.clone()),
    );
    assert_eq!(closure_len(&d_pow), 1);

    let (closed_exp, closed_pow) = (
        math_le(math_signed(2), math_signed(5)),
        math_le(pow2(math_signed(2)), pow2(math_signed(5))),
    );
    let d_pow_closed = verify_and_forge(
        &PropositionContext::default(),
        &closed_pow,
        std::slice::from_ref(&closed_exp),
        &[],
        &pow_proof(closed_pow.clone(), closed_exp.clone()),
    );
    assert_eq!(closure_len(&d_pow_closed), 0);

    let (neg_exp, neg_pow) = (
        math_le(math_signed(-1), ma.clone()),
        math_le(pow2(math_signed(-1)), pow2(ma.clone())),
    );
    expect_err(
        &context,
        &neg_pow,
        std::slice::from_ref(&neg_exp),
        &[],
        &pow_proof(neg_pow.clone(), neg_exp.clone()),
    );

    // 3. Open IntegerOrderDiscreteness (`a < b |- a + 1 <= b`) + negative twin.
    let a_lt_b = math_lt(ma.clone(), mb.clone());
    let disc_goal = math_le(math_add(ma.clone(), math_signed(1)), mb.clone());
    let d_disc = verify_and_forge(
        &context,
        &disc_goal,
        std::slice::from_ref(&a_lt_b),
        &[],
        &proof_of(
            disc_goal.clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(assume(0, a_lt_b.clone())),
            },
        ),
    );
    assert_eq!(closure_len(&d_disc), 2);
    let bad_disc = math_le(math_add(ma, math_signed(2)), mb);
    expect_err(
        &context,
        &bad_disc,
        std::slice::from_ref(&a_lt_b),
        &[],
        &proof_of(
            bad_disc.clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(assume(0, a_lt_b.clone())),
            },
        ),
    );

    // 4. IntegerAddOrder (open and closed).
    let add_def = prop_eq(r.clone(), exact_add(i32_t, a.clone(), b.clone()));
    let pos_b = prop_lt(signed_lit(i32_t, 0), b.clone());
    let add_goal = prop_lt(a.clone(), r);
    let d_add = verify_and_forge(
        &context,
        &add_goal,
        &[add_def.clone(), pos_b.clone()],
        &[],
        &proof_of(
            add_goal.clone(),
            ProofRule::IntegerAddOrder {
                sum: Arc::new(assume(0, add_def)),
                positive: Arc::new(assume(1, pos_b)),
            },
        ),
    );
    assert_eq!(closure_len(&d_add), 3);

    let r8 = slot_int(0, u8_t);
    let closed_add_def = prop_eq(
        r8.clone(),
        exact_add(u8_t, unsigned_lit(u8_t, 2), unsigned_lit(u8_t, 3)),
    );
    let closed_pos = prop_lt(unsigned_lit(u8_t, 0), unsigned_lit(u8_t, 3));
    let closed_add_goal = prop_lt(unsigned_lit(u8_t, 2), r8);
    let d_add_closed = verify_and_forge(
        &slot_int_context(&[0], u8_t),
        &closed_add_goal,
        &[closed_add_def.clone(), closed_pos.clone()],
        &[],
        &proof_of(
            closed_add_goal.clone(),
            ProofRule::IntegerAddOrder {
                sum: Arc::new(assume(0, closed_add_def)),
                positive: Arc::new(assume(1, closed_pos)),
            },
        ),
    );
    assert_eq!(closure_len(&d_add_closed), 1);

    // 5. Order transitivity, strict transitivity, antisymmetry, and substitution.
    let (le_ab, le_bc, le_ac) = (
        prop_le(a.clone(), b.clone()),
        prop_le(b.clone(), c.clone()),
        prop_le(a.clone(), c.clone()),
    );
    let d_le_tr = verify_and_forge(
        &context,
        &le_ac,
        &[le_ab.clone(), le_bc.clone()],
        &[],
        &proof_of(
            le_ac.clone(),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(assume(0, le_ab.clone())),
                middle_less_or_equal_right: Arc::new(assume(1, le_bc)),
            },
        ),
    );
    assert_eq!(closure_len(&d_le_tr), 3);

    let (lt_ab, lt_bc, lt_ac) = (
        prop_lt(a.clone(), b.clone()),
        prop_lt(b.clone(), c.clone()),
        prop_lt(a.clone(), c.clone()),
    );
    let d_lt_tr = verify_and_forge(
        &context,
        &lt_ac,
        &[lt_ab.clone(), lt_bc.clone()],
        &[],
        &proof_of(
            lt_ac.clone(),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: Arc::new(assume(0, lt_ab)),
                middle_to_right: Arc::new(assume(1, lt_bc)),
            },
        ),
    );
    assert_eq!(closure_len(&d_lt_tr), 3);

    let (le_ba, eq_ab) = (prop_le(b.clone(), a.clone()), prop_eq(a.clone(), b.clone()));
    let d_anti = verify_and_forge(
        &context,
        &eq_ab,
        &[le_ab.clone(), le_ba.clone()],
        &[],
        &order_antisym_proof(eq_ab.clone(), assume(0, le_ab.clone()), assume(1, le_ba)),
    );
    assert_eq!(closure_len(&d_anti), 2);

    let eq_bc = prop_eq(b, c);
    let d_sub = verify_and_forge(
        &context,
        &le_ac,
        &[le_ab.clone(), eq_bc.clone()],
        &[],
        &order_subst_proof(le_ac.clone(), assume(0, le_ab), assume(1, eq_bc), 1),
    );
    assert_eq!(closure_len(&d_sub), 3);
}

#[test]
fn unsigned_saturating_subtraction_antitone_derives_without_rule_axioms() {
    let u32_t = unsigned_type(32);
    let (s, l, m1, m2, b1, b2) = (
        int_var(1, u32_t),
        int_var(2, u32_t),
        int_var(3, u32_t),
        int_var(4, u32_t),
        int_var(5, u32_t),
        int_var(6, u32_t),
    );
    let context = int_context(6, u32_t);
    let sat_after = prop_eq(s.clone(), saturating_sub(u32_t, m1.clone(), b1.clone()));
    let sat_before = prop_eq(l.clone(), saturating_sub(u32_t, m2.clone(), b2.clone()));
    let exact_after = prop_eq(s.clone(), exact_sub(u32_t, m1.clone(), b1.clone()));
    let exact_before = prop_eq(l.clone(), exact_sub(u32_t, m2.clone(), b2.clone()));
    let ord_le = conjunction([
        prop_le(m1.clone(), m2.clone()),
        prop_le(b2.clone(), b1.clone()),
    ]);

    let run_antitone =
        |goal: &Proposition, smaller: &Proposition, larger: &Proposition, order: &Proposition| {
            verify_and_forge(
                &context,
                goal,
                &[smaller.clone(), larger.clone(), order.clone()],
                &[],
                &sub_antitone_proof(
                    goal.clone(),
                    assume(0, smaller.clone()),
                    assume(1, larger.clone()),
                    assume(2, order.clone()),
                ),
            )
        };

    // 1-3. (sat, sat) non-strict and strict via minuend / subtrahend.
    assert_eq!(
        closure_len(&run_antitone(
            &prop_le(s.clone(), l.clone()),
            &sat_after,
            &sat_before,
            &ord_le
        )),
        6
    );
    let ord_lt_m = conjunction([
        prop_lt(m1.clone(), m2.clone()),
        prop_le(b2.clone(), b1.clone()),
        prop_lt(b2.clone(), m2.clone()),
    ]);
    assert_eq!(
        closure_len(&run_antitone(
            &prop_lt(s.clone(), l.clone()),
            &sat_after,
            &sat_before,
            &ord_lt_m
        )),
        6
    );
    let ord_lt_b = conjunction([
        prop_le(m1.clone(), m2.clone()),
        prop_lt(b2.clone(), b1.clone()),
        prop_lt(b2.clone(), m2.clone()),
    ]);
    assert_eq!(
        closure_len(&run_antitone(
            &prop_lt(s.clone(), l.clone()),
            &sat_after,
            &sat_before,
            &ord_lt_b
        )),
        6
    );

    // 4. (sat, exact) and (exact, sat) non-strict.
    run_antitone(
        &prop_le(s.clone(), l.clone()),
        &sat_after,
        &exact_before,
        &ord_le,
    );
    run_antitone(
        &prop_le(s.clone(), l.clone()),
        &exact_after,
        &sat_before,
        &ord_le,
    );

    // 5 & 5b. (sat, reflexive variable) and (sat, reflexive literal).
    let zero = unsigned_lit(u32_t, 0);
    let max_u32 = unsigned_lit(u32_t, u128::from(u32::MAX));
    for target in [m2.clone(), max_u32] {
        let refl_target = prop_eq(target.clone(), target.clone());
        let ord_refl = conjunction([
            prop_le(m1.clone(), target.clone()),
            prop_le(zero.clone(), b1.clone()),
        ]);
        run_antitone(
            &prop_le(s.clone(), target),
            &sat_after,
            &refl_target,
            &ord_refl,
        );
    }

    // 6-8. Negative twins: strict without `b2 < m2`, reversed `l <= s`, and unclamped `0 - 1`.
    let one = unsigned_lit(u32_t, 1);
    let neg_one = exact_sub(u32_t, zero.clone(), one.clone());
    for (goal, smaller, larger, order) in [
        (
            prop_lt(s.clone(), l.clone()),
            sat_after.clone(),
            sat_before.clone(),
            conjunction([prop_lt(m1, m2), prop_le(b2, b1)]),
        ),
        (prop_le(l, s), sat_after, sat_before, ord_le),
        (
            prop_le(zero.clone(), neg_one.clone()),
            prop_eq(
                zero.clone(),
                saturating_sub(u32_t, zero.clone(), one.clone()),
            ),
            prop_eq(neg_one.clone(), neg_one),
            conjunction([prop_le(zero.clone(), zero), prop_le(one.clone(), one)]),
        ),
    ] {
        expect_err(
            &context,
            &goal,
            &[smaller.clone(), larger.clone(), order.clone()],
            &[],
            &sub_antitone_proof(
                goal.clone(),
                assume(0, smaller),
                assume(1, larger),
                assume(2, order),
            ),
        );
    }
}

#[test]
fn closed_exact_shift_left_large_counts_pass_kernel_budget() {
    let (u64_t, u32_t) = (unsigned_type(64), unsigned_type(32));
    let context = PropositionContext::default();
    for (carrier, value, count, max_val) in [
        (u64_t, 1u128, 8u128, u64::MAX as u128),
        (u64_t, 0, 8, u64::MAX as u128),
        (u64_t, 4, 8, u64::MAX as u128),
        (u64_t, 1, 15, u64::MAX as u128),
        (u64_t, 1, 63, u64::MAX as u128),
        (u32_t, 30, 16, u32::MAX as u128),
    ] {
        let goal = prop_le(
            exact_shl(
                carrier,
                carrier,
                unsigned_lit(carrier, value),
                unsigned_lit(carrier, count),
            ),
            unsigned_lit(carrier, max_val),
        );
        let proof = order_subst_proof(
            goal.clone(),
            closed_int_proof(math_le(
                math_shl(math_unsigned(value), math_unsigned(count)),
                math_unsigned(max_val),
            )),
            primitive(
                PrimitiveJudgment::ReflexiveEquality,
                math_eq(math_unsigned(max_val), math_unsigned(max_val)),
            ),
            1,
        );
        crate::accept_proof_evidence(&context, &goal, &[], &[], &proof)
            .unwrap_or_else(|error| panic!("failed for ({value} << {count}): {error:?}"));
    }
}

#[test]
fn mixed_width_shift_transport_checks_the_count_and_representability() {
    let (value_type, count_type) = (unsigned_type(32), unsigned_type(8));
    let context = slot_context(&[
        (0, ScalarType::Integer(value_type)),
        (1, ScalarType::Integer(count_type)),
    ]);
    let maximum = u128::from(u32::MAX);
    let fits = |value, count| math_le(math_shl(value, count), math_unsigned(maximum));
    let goal = fits(slot_math(0, value_type), slot_math(1, count_type));
    let check = |value, count, premise_count, expected: bool| {
        let axioms = [
            prop_eq(slot_int(0, value_type), unsigned_lit(value_type, value)),
            prop_eq(slot_int(1, count_type), unsigned_lit(count_type, count)),
        ];
        let proof = transport_proof(
            goal.clone(),
            closed_int_proof(fits(math_unsigned(value), math_unsigned(premise_count))),
            axiom_arcs(&axioms),
        );
        if expected {
            verify_ok(&context, &goal, &[], &axioms, &proof);
        } else {
            expect_err(&context, &goal, &[], &axioms, &proof);
        }
        assert_eq!(
            crate::accept_proof_evidence(&context, &goal, &[], &axioms, &proof).is_ok(),
            expected,
            "value {value}, count {count}, premise count {premise_count}"
        );
    };
    for count in 0..32 {
        let limit = maximum >> count;
        check(limit, count, count, true);
        check(1, count, count, true);
        check(1, count, count ^ 1, false);
        if count != 0 {
            check(limit + 1, count, count, false);
        }
    }
}

#[test]
fn value_equality_transport_shift_left_passes_kernel_budget() {
    let u64_t = unsigned_type(64);
    let context = typed_context(&[
        (3, ScalarType::Integer(u64_t)),
        (4, ScalarType::Integer(u64_t)),
    ]);
    for (value, count) in [(1u128, 8u128), (0, 8), (1, 15), (30, 16), (1, 63)] {
        let axioms = [
            prop_eq(int_var(3, u64_t), unsigned_lit(u64_t, value)),
            prop_eq(int_var(4, u64_t), unsigned_lit(u64_t, count)),
        ];
        let goal = math_le(
            math_shl(math_var(3, u64_t), math_var(4, u64_t)),
            math_unsigned(u64::MAX as u128),
        );
        let proof = transport_proof(
            goal.clone(),
            closed_int_proof(math_le(
                math_shl(math_unsigned(value), math_unsigned(count)),
                math_unsigned(u64::MAX as u128),
            )),
            axiom_arcs(&axioms),
        );
        crate::accept_proof_evidence(&context, &goal, &[], &axioms, &proof)
            .unwrap_or_else(|error| panic!("failed for ({value} << {count}): {error:?}"));
    }
}

#[test]
fn value_equality_transport_large_pow2_shift_left_with_negative_twin() {
    let u64_t = unsigned_type(64);
    let context = slot_int_context(&[0], u64_t);
    let shl = exact_shl(
        u64_t,
        u64_t,
        unsigned_lit(u64_t, 1),
        unsigned_lit(u64_t, 40),
    );
    let def_v = prop_eq(slot_int(0, u64_t), shl.clone());
    let premise = closed_int_proof(math_le(math_embed(shl), math_unsigned(u64::MAX as u128)));

    let good = math_le(slot_math(0, u64_t), math_unsigned(u64::MAX as u128));
    verify_and_forge(
        &context,
        &good,
        std::slice::from_ref(&def_v),
        &[],
        &transport_proof(
            good.clone(),
            premise.clone(),
            vec![assume_arc(def_v.clone(), 0)],
        ),
    );
    let bad = math_le(slot_math(0, u64_t), math_unsigned(u32::MAX as u128));
    expect_err(
        &context,
        &bad,
        std::slice::from_ref(&def_v),
        &[],
        &transport_proof(bad.clone(), premise, vec![assume_arc(def_v.clone(), 0)]),
    );
}

#[test]
fn value_equality_transport_boolean_equal_not_and_open_refl_with_negative_twins() {
    let u64_t = unsigned_type(64);
    let context = slot_context(&[
        (0, ScalarType::Integer(u64_t)),
        (1, ScalarType::Integer(u64_t)),
        (2, ScalarType::Integer(u64_t)),
        (3, ScalarType::Integer(u64_t)),
        (
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            5,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            6,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            7,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            8,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);
    let (x, a, b) = (slot_int(0, u64_t), slot_int(2, u64_t), slot_int(3, u64_t));
    let (b_xy, b_ab, b_eq, b_refl, b_not) = (
        slot_bool(4),
        slot_bool(5),
        slot_bool(6),
        slot_bool(7),
        slot_bool(8),
    );
    let def_ab = assume_arc(
        prop_eq(b_ab.clone(), int_le_term(u64_t, a.clone(), b.clone())),
        0,
    );
    let def_eq = assume_arc(prop_eq(b_eq.clone(), bool_eq(b_xy.clone(), b_ab)), 1);
    let def_refl = assume_arc(
        prop_eq(b_refl.clone(), int_le_term(u64_t, x.clone(), x.clone())),
        2,
    );
    let def_not = assume_arc(prop_eq(b_not.clone(), bool_not(b_xy.clone())), 3);
    let def_xy_true = assume_arc(prop_eq(b_xy.clone(), ScalarTerm::Boolean(true)), 4);
    let (eq_true, not_false, refl_prem) = (
        prop_eq(b_eq, ScalarTerm::Boolean(true)),
        prop_eq(b_not, ScalarTerm::Boolean(false)),
        prop_le(x.clone(), x),
    );
    let assumptions = [
        def_ab.conclusion.clone(),
        def_eq.conclusion.clone(),
        def_refl.conclusion.clone(),
        def_not.conclusion.clone(),
        def_xy_true.conclusion.clone(),
        eq_true.clone(),
        not_false.clone(),
        refl_prem.clone(),
    ];

    let not_goal = prop_eq(b_xy, ScalarTerm::Boolean(true));
    verify_and_forge(
        &context,
        &not_goal,
        &assumptions,
        &[],
        &transport_proof(not_goal.clone(), assume(6, not_false), vec![def_not]),
    );

    let good_goal = prop_le(a.clone(), b.clone());
    let eqs_eq = vec![def_ab, def_eq, def_xy_true];
    verify_and_forge(
        &context,
        &good_goal,
        &assumptions,
        &[],
        &transport_proof(
            good_goal.clone(),
            assume(5, eq_true.clone()),
            eqs_eq.clone(),
        ),
    );

    let refl_goal = prop_eq(b_refl, ScalarTerm::Boolean(true));
    verify_and_forge(
        &context,
        &refl_goal,
        &assumptions,
        &[],
        &transport_proof(refl_goal.clone(), assume(7, refl_prem), vec![def_refl]),
    );

    let bad_goal = prop_lt(b, a);
    expect_err(
        &context,
        &bad_goal,
        &assumptions,
        &[],
        &transport_proof(bad_goal.clone(), assume(5, eq_true), eqs_eq),
    );
}

#[test]
fn value_equality_transport_multi_branch_disjunction_with_negative_twin() {
    let u64_t = unsigned_type(64);
    let context = slot_context(&[
        (0, ScalarType::Integer(u64_t)),
        (
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ]);
    let value = slot_int(0, u64_t);
    let (b1, b3, b4) = (slot_bool(1), slot_bool(2), slot_bool(3));
    let eqs = vec![
        assume_arc(
            prop_eq(
                b1.clone(),
                int_eq_term(u64_t, value.clone(), unsigned_lit(u64_t, 1)),
            ),
            0,
        ),
        assume_arc(
            prop_eq(
                b3.clone(),
                int_eq_term(u64_t, value.clone(), unsigned_lit(u64_t, 3)),
            ),
            1,
        ),
        assume_arc(
            prop_eq(
                b4.clone(),
                int_eq_term(u64_t, value.clone(), unsigned_lit(u64_t, 4)),
            ),
            2,
        ),
    ];
    let premise = disjunction([
        prop_eq(b1, ScalarTerm::Boolean(true)),
        prop_eq(b3, ScalarTerm::Boolean(true)),
        prop_eq(b4, ScalarTerm::Boolean(true)),
    ]);
    let assumptions = [
        eqs[0].conclusion.clone(),
        eqs[1].conclusion.clone(),
        eqs[2].conclusion.clone(),
        premise.clone(),
    ];
    let good_goal = disjunction([
        prop_eq(value.clone(), unsigned_lit(u64_t, 1)),
        prop_eq(value.clone(), unsigned_lit(u64_t, 3)),
        prop_eq(value.clone(), unsigned_lit(u64_t, 4)),
    ]);
    verify_and_forge(
        &context,
        &good_goal,
        &assumptions,
        &[],
        &transport_proof(good_goal.clone(), assume(3, premise.clone()), eqs.clone()),
    );
    let bad_goal = disjunction([
        prop_eq(value.clone(), unsigned_lit(u64_t, 1)),
        prop_eq(value.clone(), unsigned_lit(u64_t, 3)),
        prop_eq(value, unsigned_lit(u64_t, 5)),
    ]);
    expect_err(
        &context,
        &bad_goal,
        &assumptions,
        &[],
        &transport_proof(bad_goal.clone(), assume(3, premise), eqs),
    );
}

#[test]
fn value_equality_transport_closed_opaque_ops_with_negative_twins() {
    let u64_t = unsigned_type(64);
    let context = slot_int_context(&[0, 1, 2], u64_t);
    let (x, y, z) = (slot_int(0, u64_t), slot_int(1, u64_t), slot_int(2, u64_t));
    let wmul_xx = wrapping_mul(u64_t, x.clone(), x.clone());
    let wmul_44 = wrapping_mul(u64_t, unsigned_lit(u64_t, 4), unsigned_lit(u64_t, 4));
    let def_x4 = prop_eq(x.clone(), unsigned_lit(u64_t, 4));
    let concl_wmul = math_le(math_embed(wmul_xx.clone()), math_unsigned(16));
    verify_and_forge(
        &context,
        &concl_wmul,
        std::slice::from_ref(&def_x4),
        &[],
        &transport_proof(
            concl_wmul.clone(),
            closed_int_proof(math_le(math_embed(wmul_44), math_unsigned(16))),
            vec![assume_arc(def_x4.clone(), 0)],
        ),
    );

    // Negative twin: `4 *% 4 <= 15` is false and must be refused.
    let bad_concl_wmul = math_le(math_embed(wmul_xx), math_unsigned(15));
    expect_err(
        &context,
        &bad_concl_wmul,
        std::slice::from_ref(&def_x4),
        &[],
        &transport_proof(
            bad_concl_wmul.clone(),
            closed_int_proof(math_le(math_unsigned(16), math_unsigned(15))),
            vec![assume_arc(def_x4.clone(), 0)],
        ),
    );

    // `ExactIntegerShiftRight`: `120 >> 1 + 120 >> 1 >= 120`.
    let shr_120 = exact_shr(
        u64_t,
        u64_t,
        unsigned_lit(u64_t, 120),
        unsigned_lit(u64_t, 1),
    );
    let eqs = vec![
        assume_arc(prop_eq(x.clone(), unsigned_lit(u64_t, 120)), 0),
        assume_arc(prop_eq(y.clone(), unsigned_lit(u64_t, 1)), 1),
        assume_arc(prop_eq(z, exact_shr(u64_t, u64_t, x, y)), 2),
    ];
    let assumptions: Vec<_> = eqs.iter().map(|node| node.conclusion.clone()).collect();
    let concl_shr = math_le(
        slot_math(0, u64_t),
        math_add(slot_math(2, u64_t), slot_math(2, u64_t)),
    );
    verify_and_forge(
        &context,
        &concl_shr,
        &assumptions,
        &[],
        &transport_proof(
            concl_shr.clone(),
            closed_int_proof(math_le(
                math_unsigned(120),
                math_add(math_embed(shr_120.clone()), math_embed(shr_120)),
            )),
            eqs.clone(),
        ),
    );
    let bad_concl_shr = math_le(
        math_unsigned(121),
        math_add(slot_math(2, u64_t), slot_math(2, u64_t)),
    );
    expect_err(
        &context,
        &bad_concl_shr,
        &assumptions,
        &[],
        &transport_proof(bad_concl_shr.clone(), truth_proof(), eqs),
    );
}

#[test]
fn source_integer_projection_counts_successors_without_assumptions() {
    use mathematical_kernel::{
        PlainData, check_signature, check_type, judgment_assumption_closure,
    };

    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let theory = SourceIntegerTheory::new(&mut arena, &mut declarations).unwrap();
    let carrier = theory.positions().vocabulary.carrier;
    let integers = PlainData::recursive(vec![0, 0, 1]).unwrap();
    let naturals = PlainData::recursive(vec![0, 1]).unwrap();
    let data = declarations.len() as u32;
    declarations.extend(naturals.declarations(&mut arena, data));
    let mut constant = |declaration| {
        arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    };
    let natural = constant(data);
    let zero = constant(naturals.constructor_entry(data, 0));
    let successor = constant(naturals.constructor_entry(data, 1));
    let mut integer = constant(integers.constructor_entry(carrier, 0));
    let step = constant(integers.constructor_entry(carrier, 2));
    let mut expected = zero;
    let mut step_budget = Budget::new(250_000);
    let signature = check_signature(&mut arena, &declarations, &mut step_budget).unwrap();
    let context = Context::empty().with_signature(signature.clone());
    for _ in 0..4 {
        let projected = SourceIntegerTheory::natural_depth(
            &mut arena,
            &declarations,
            carrier,
            integer,
            natural,
            zero,
            successor,
        )
        .unwrap();
        let statement = arena.insert(Term::Id {
            ty: natural,
            left: projected,
            right: expected,
        });
        let proof = arena.insert(Term::Refl {
            ty: natural,
            value: expected,
        });
        check_type(&mut arena, &context, proof, statement, &mut step_budget).unwrap();
        assert!(judgment_assumption_closure(&arena, &signature, &[proof, statement]).is_empty());
        integer = arena.apply_arguments(step, &[integer]);
        expected = arena.apply_arguments(successor, &[expected]);
    }
    declarations.remove(carrier as usize + 1);
    assert!(
        SourceIntegerTheory::natural_depth(
            &mut arena,
            &declarations,
            carrier,
            integer,
            natural,
            zero,
            successor,
        )
        .is_none()
    );
}

#[test]
fn quotient_reconstruction_depends_only_on_the_dividend() {
    let i32_t = signed_type(32);
    let context = slot_int_context(&[0], i32_t);
    let variable = slot_math(0, i32_t);
    let difference = math_sub(variable.clone(), math_signed(3));
    for dividend in [variable, difference] {
        for divisor in [math_signed(7), math_signed(-7)] {
            let quotient = math_quot(dividend.clone(), divisor.clone());
            let remainder = math_rem(dividend.clone(), divisor.clone());
            for (first, second) in [(&quotient, &divisor), (&divisor, &quotient)] {
                let product = math_mul(first.clone(), second.clone());
                for (left, right) in [(&product, &remainder), (&remainder, &product)] {
                    let sum = math_add(left.clone(), right.clone());
                    let goal = if dividend < sum {
                        math_eq(dividend.clone(), sum)
                    } else {
                        math_eq(sum, dividend.clone())
                    };
                    let checked = verify_and_forge(
                        &context,
                        &goal,
                        &[],
                        &[],
                        &closed_int_proof(goal.clone()),
                    );
                    assert_eq!(closure_len(&checked), 1);
                }
            }
        }
    }
}

#[test]
fn checked_bytes_are_distinct_and_share_one_definition_per_large_literal() {
    use mathematical_kernel::arithmetic::{CheckedIntegerPrefix, IntegerTheoryTier};
    let prefix = CheckedIntegerPrefix::get(IntegerTheoryTier::Order);
    let mut state = Denotation::from_checked_integer_prefix(prefix);
    let start = state.declarations.len();
    let chains = prefix.theory().common_numerals().unwrap();
    for magnitude in 0..=255 {
        assert_eq!(
            state.binary_integer(false, magnitude).unwrap(),
            chains.byte_start + magnitude as u32
        );
    }
    for magnitude in 1..=128 {
        assert_eq!(
            state.binary_integer(true, magnitude).unwrap(),
            chains.neg_byte_start + magnitude as u32 - 1
        );
    }
    for magnitude in [256, 1u128 << 64, u128::from(u64::MAX)] {
        state.binary_integer(false, magnitude).unwrap();
    }
    assert_eq!(state.declarations.len(), start);
    let large = 0x1234_5678_9abc_def0;
    for _ in 0..2 {
        state.binary_term(false, large).unwrap();
    }
    assert_eq!(state.declarations.len(), start + 1);
    let integer = state.integer_constant().unwrap();
    for left in [255, large] {
        let first = state.binary_term(false, left).unwrap();
        let second = state.binary_term(false, left + 1).unwrap();
        let proof = state.refl(integer, first);
        let goal = state.id(integer, first, second);
        assert!(
            prefix
                .verify_delta_proof_evidence_with_assumption_count(
                    &mut state.arena,
                    state.declarations.delta_slice(start),
                    0,
                    &[],
                    proof,
                    goal,
                    &mut budget()
                )
                .is_err()
        );
    }
}

#[test]
fn repeated_equality_schema_is_closed_and_rejects_body_and_argument_forgery() {
    use mathematical_kernel::arithmetic::CheckedIntegerPrefix;
    let carrier = unsigned_type(8);
    let context = slot_int_context(&[0, 1, 2, 3, 4, 5], carrier);
    let mut assumptions = Vec::new();
    let mut children = Vec::new();
    let mut goals = Vec::new();
    for start in [0, 3] {
        let left = slot_int(start, carrier);
        let middle = slot_int(start + 1, carrier);
        let right = slot_int(start + 2, carrier);
        let first = prop_eq(left.clone(), middle.clone());
        let second = prop_eq(middle, right.clone());
        let goal = prop_eq(left, right);
        children.push(Arc::new(eq_trans_proof(
            goal.clone(),
            assume(assumptions.len(), first.clone()),
            assume(assumptions.len() + 1, second.clone()),
        )));
        goals.push(goal);
        assumptions.extend([first, second]);
    }
    let goal = conjunction(goals);
    let proof = proof_of(goal.clone(), ProofRule::ConjunctionIntroduction(children));
    let (mut checked, receipt) = verify_bounded_proof_evidence_with_receipt(
        &context,
        &goal,
        &assumptions,
        &[],
        &[],
        &proof,
        &mut budget(),
        false,
    )
    .unwrap();
    assert_eq!(receipt.assumption_closure, 6);
    assert_eq!(
        verify_bounded_proof_evidence_receipt_only(
            &context,
            &goal,
            &assumptions,
            &[],
            &[],
            &proof,
            &mut budget(),
            false
        )
        .unwrap(),
        receipt
    );
    let prefix = CheckedIntegerPrefix::get(
        required_integer_theory_tier(&goal, &assumptions, &[], &proof).unwrap(),
    );
    let evidence = &checked.proof_evidence;
    let arena = &mut checked.arena;
    let Term::Pair { first, second } = arena.get(evidence.term) else {
        panic!("expected conjunction");
    };
    let mut head = first;
    let mut args = Vec::new();
    while let Term::Apply { function, argument } = arena.get(head) {
        args.push(argument);
        head = function;
    }
    args.reverse();
    assert_eq!(args.len(), 5);
    let Term::Constant { declaration, .. } = arena.get(head) else {
        panic!("expected schema");
    };
    assert!(declaration as usize >= prefix.signature_len());
    // Independently recheck the same pair with direct applications and with
    // the original identity eliminator, removing the schema from the signature.
    let core = prefix.theory().core().unwrap();
    let integer = arena.insert_constant(core.int);
    for inline in [false, true] {
        let mut ordinary = evidence.clone();
        let mut rebuild = |mut term| {
            let mut arguments = Vec::new();
            while let Term::Apply { function, argument } = arena.get(term) {
                arguments.push(argument);
                term = function;
            }
            assert_eq!(term, head);
            let mut body = evidence.signature[declaration as usize].body.unwrap();
            for arg in arguments.into_iter().rev() {
                let Term::Lambda { body: inner, .. } = arena.get(body) else {
                    panic!("schema binder");
                };
                body = substitute(arena, inner, arg);
            }
            if !inline {
                return body;
            }
            let mut spine = Vec::new();
            while let Term::Apply { function, argument } = arena.get(body) {
                spine.push(argument);
                body = function;
            }
            assert_eq!(body, arena.insert_constant(core.int_eq_trans));
            let [proof, base, endpoint, middle, left] = spine[..] else {
                panic!("transitivity arguments");
            };
            let bound = arena.insert_variable(0);
            let domain = arena.insert(Term::Id {
                ty: integer,
                left: middle,
                right: bound,
            });
            let right = arena.insert_variable(1);
            let result = arena.insert(Term::Id {
                ty: integer,
                left,
                right,
            });
            let inner = arena.insert_lambda(domain, result);
            let motive = arena.insert_lambda(integer, inner);
            arena.insert(Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            })
        };
        let pair = (rebuild(first), rebuild(second));
        ordinary.term = arena.insert_pair(pair.0, pair.1);
        ordinary.signature.truncate(declaration as usize);
        let closure = prefix
            .verify_proof_evidence_with_assumption_count(arena, &ordinary, &mut budget())
            .unwrap();
        assert_eq!(closure, receipt.assumption_closure as usize);
    }
    let mut forged = evidence.clone();
    forged.signature[declaration as usize].body = Some(arena.insert_two_zero());
    assert!(
        prefix
            .verify_proof_evidence(arena, &forged, &mut budget())
            .is_err()
    );
    let mut forged = evidence.clone();
    args.swap(0, 1);
    let swapped = args
        .into_iter()
        .fold(head, |function, arg| arena.insert_apply(function, arg));
    forged.term = arena.insert_pair(swapped, second);
    assert!(
        prefix
            .verify_proof_evidence(arena, &forged, &mut budget())
            .is_err()
    );
}
