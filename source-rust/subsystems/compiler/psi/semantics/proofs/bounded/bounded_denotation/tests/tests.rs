// End-to-end kernel verification and forgery-rejection tests for bounded denotation rules and source theories.

use super::*;
use crate::{
    CorrelatedAffineBranchWitness, CorrelatedAffineStepWitness, IntegerAffineWitness,
    IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness, forge_term_and_assert_rejected,
};
use mathematical_kernel::{Term, proof_evidence_assumption_closure};
use semantic_vocabulary::{
    ContentConservation, ContentDomainId, ContentPlaceSegment, ContentPlaceVersion,
    ContentProjectionIdentity, ContentStructuralPlace, PlaceId, StructuralPlaceKind,
};
use terminal_psi::PrimitiveJudgment;

fn int_ty(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).unwrap()
}
fn u8_ty() -> IntegerType {
    int_ty(IntegerSign::Unsigned, 8)
}
fn u16_ty() -> IntegerType {
    int_ty(IntegerSign::Unsigned, 16)
}
fn u32_ty() -> IntegerType {
    int_ty(IntegerSign::Unsigned, 32)
}
fn u64_ty() -> IntegerType {
    int_ty(IntegerSign::Unsigned, 64)
}
fn i1_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 1)
}
fn i2_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 2)
}
fn i8_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 8)
}
fn i16_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 16)
}
fn i32_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 32)
}
fn i128_ty() -> IntegerType {
    int_ty(IntegerSign::Signed, 128)
}

fn budget() -> Budget {
    Budget::new(DEFAULT_CONVERSION_STEPS)
}
fn vid(n: u32) -> ValueId {
    ValueId::new(u64::from(n) + 1).unwrap()
}
fn val(n: u32, value_type: IntegerType) -> ScalarTerm {
    ScalarTerm::value(vid(n), ScalarType::Integer(value_type))
}
fn bval(n: u32) -> ScalarTerm {
    ScalarTerm::value(vid(n), ScalarType::Boolean)
}
fn u(value_type: IntegerType, v: u128) -> ScalarTerm {
    ScalarTerm::integer(value_type, IntegerValue::Unsigned(v)).unwrap()
}
fn s(value_type: IntegerType, v: i128) -> ScalarTerm {
    ScalarTerm::integer(value_type, IntegerValue::Signed(v)).unwrap()
}
fn mlit_u(v: u128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Unsigned(v))
}
fn mlit_s(v: i128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Signed(v))
}
fn mvar(n: u32, value_type: IntegerType) -> IntegerMathTerm {
    IntegerMathTerm::MathValue {
        source_type: value_type,
        value: vid(n),
    }
}
fn ctx_of(pairs: &[(u32, ScalarType)]) -> PropositionContext {
    PropositionContext::from_value_types(pairs.iter().map(|&(id, ty)| (vid(id), ty))).unwrap()
}
fn ctx_int(ids: &[u32], value_type: IntegerType) -> PropositionContext {
    ctx_of(
        &ids.iter()
            .map(|&id| (id, ScalarType::Integer(value_type)))
            .collect::<Vec<_>>(),
    )
}
fn ctx_bool(ids: &[u32]) -> PropositionContext {
    ctx_of(
        &ids.iter()
            .map(|&id| (id, ScalarType::Boolean))
            .collect::<Vec<_>>(),
    )
}
fn node(conclusion: Proposition, rule: ProofRule) -> ProofNode {
    ProofNode { conclusion, rule }
}
fn assume(index: usize, prop: Proposition) -> ProofNode {
    node(prop, ProofRule::Assumption { index })
}
fn sax(index: usize, prop: Proposition) -> ProofNode {
    node(prop, ProofRule::SemanticAxiom { index })
}
fn prim(primitive_judgment: PrimitiveJudgment, prop: Proposition) -> ProofNode {
    node(prop, ProofRule::Primitive(primitive_judgment))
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
    let d = test_utilities::verify_and_assert_forged(context, goal, assumptions, axioms, proof);
    let mut copy = BoundedDenotation {
        arena: d.arena.clone(),
        proof_evidence: d.proof_evidence.clone(),
        rules: d.rules.clone(),
        assumptions: d.assumptions.clone(),
        semantic_axioms: d.semantic_axioms.clone(),
    };
    let _ = forge_term_and_assert_rejected(&mut copy);
    d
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
fn add_s(value_type: IntegerType, l: ScalarTerm, r: ScalarTerm) -> ScalarTerm {
    ScalarTerm::ExactIntegerAdd {
        scalar_type: value_type,
        left: Box::new(l),
        right: Box::new(r),
    }
}
fn sub_s(value_type: IntegerType, l: ScalarTerm, r: ScalarTerm) -> ScalarTerm {
    ScalarTerm::ExactIntegerSubtract {
        scalar_type: value_type,
        left: Box::new(l),
        right: Box::new(r),
    }
}
fn mul_s(value_type: IntegerType, l: ScalarTerm, r: ScalarTerm) -> ScalarTerm {
    ScalarTerm::ExactIntegerMultiply {
        scalar_type: value_type,
        left: Box::new(l),
        right: Box::new(r),
    }
}
fn div_s(value_type: IntegerType, l: ScalarTerm, r: ScalarTerm) -> ScalarTerm {
    ScalarTerm::ExactIntegerDivide {
        scalar_type: value_type,
        left: Box::new(l),
        right: Box::new(r),
    }
}
fn bnot(scalar_term: ScalarTerm) -> ScalarTerm {
    ScalarTerm::BooleanNot {
        operand: Box::new(scalar_term),
    }
}
fn beq(l: ScalarTerm, r: ScalarTerm) -> ScalarTerm {
    ScalarTerm::BooleanEqual {
        left: Box::new(l),
        right: Box::new(r),
    }
}
fn le(l: ScalarTerm, r: ScalarTerm) -> Proposition {
    Proposition::LessOrEqual(l, r)
}
fn lt(l: ScalarTerm, r: ScalarTerm) -> Proposition {
    Proposition::LessThan(l, r)
}
fn eq(l: ScalarTerm, r: ScalarTerm) -> Proposition {
    Proposition::Equal(l, r)
}
fn mle(l: IntegerMathTerm, r: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessOrEqual(l, r)
}
fn mlt(l: IntegerMathTerm, r: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessThan(l, r)
}
fn meq(left: IntegerMathTerm, right: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathEqual(left, right)
}
fn imp(premise: Proposition, conclusion: Proposition) -> Proposition {
    Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    }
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
        u8_ty(),
        IntegerType::unbounded(IntegerSign::Signed),
        IntegerType::address(64).unwrap(),
    ] {
        let context = ctx_int(&[0, 1, 2], carrier);
        let (x, y, z) = (val(0, carrier), val(1, carrier), val(2, carrier));
        // x <= x also checks that a repeated endpoint changes only on the selected side.
        for (comparison, fixed) in [(lt as fn(_, _) -> _, &z), (le, &z), (le, &x)] {
            for (endpoint, relation, goal) in [
                (
                    0,
                    comparison(x.clone(), fixed.clone()),
                    comparison(y.clone(), fixed.clone()),
                ),
                (
                    1,
                    comparison(fixed.clone(), x.clone()),
                    comparison(fixed.clone(), y.clone()),
                ),
            ] {
                let equality = eq(y.clone(), x.clone());
                let assumptions = [relation.clone(), equality.clone()];
                let proof = node(
                    goal.clone(),
                    ProofRule::IntegerOrderSubstitution {
                        relation: std::sync::Arc::new(assume(0, relation.clone())),
                        equality: std::sync::Arc::new(assume(1, equality.clone())),
                        endpoint,
                    },
                );
                let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
                assert_order_theorem_application(&checked, checked.proof_evidence.term);
                let both_changed = comparison(y.clone(), y.clone());
                let invalid = node(both_changed.clone(), proof.rule);
                expect_err(&context, &both_changed, &assumptions, &[], &invalid);
            }
        }
    }
}

#[test]
fn address_order_substitution_restates_the_bound_on_its_numeric_embedding() {
    let address = IntegerType::address(64).unwrap();
    let context = ctx_int(&[1], address);
    let zero = u(address, 0);
    let relation = le(zero.clone(), val(1, address));
    let equality = eq(zero.clone(), zero);
    let assumptions = [relation.clone(), equality.clone()];
    let goal = mle(mlit_u(0), mvar(1, address));
    let proof = node(
        goal.clone(),
        ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(assume(0, relation)),
            equality: std::sync::Arc::new(assume(1, equality)),
            endpoint: 0,
        },
    );
    let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
    assert_order_theorem_application(&checked, checked.proof_evidence.term);
    let wrong_bound = mle(mlit_u(1), mvar(1, address));
    expect_err(
        &context,
        &wrong_bound,
        &assumptions,
        &[],
        &node(wrong_bound.clone(), proof.rule),
    );
}

#[test]
fn exact_source_order_projection_uses_checked_correspondence() {
    let small = u8_ty();
    let context = ctx_int(&[1, 2], small);
    let x = || Box::new(val(2, small));
    let one = || Box::new(u(small, 1));
    let two = || Box::new(u(small, 2));
    for expression in [
        ScalarTerm::IntegerWiden {
            source_type: small,
            target_type: u16_ty(),
            operand: x(),
        },
        ScalarTerm::IntegerExactCast {
            source_type: small,
            target_type: u16_ty(),
            operand: x(),
        },
        ScalarTerm::ExactIntegerDivide {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::WrappingIntegerDivide {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::SaturatingIntegerDivide {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::ExactIntegerRemainder {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::WrappingIntegerRemainder {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::SaturatingIntegerRemainder {
            scalar_type: small,
            left: x(),
            right: two(),
        },
        ScalarTerm::ExactIntegerShiftLeft {
            value_type: small,
            count_type: small,
            value: x(),
            count: two(),
        },
        ScalarTerm::ExactIntegerShiftLeft {
            value_type: small,
            count_type: small,
            value: one(),
            count: x(),
        },
        ScalarTerm::IntegerWiden {
            source_type: small,
            target_type: u16_ty(),
            operand: Box::new(ScalarTerm::ExactIntegerDivide {
                scalar_type: small,
                left: x(),
                right: two(),
            }),
        },
    ] {
        let carrier = expression.scalar_type().as_integer().unwrap();
        let goal = le(u(carrier, 0), expression.clone());
        let Proposition::IntegerMathLessOrEqual(_, right) =
            &crate::lift_exact_integer_order(&goal).unwrap()
        else {
            unreachable!()
        };
        let order = mle(mvar(1, small), right.clone());
        let equality = meq(mlit_u(0), mvar(1, small));
        let assumptions = [order.clone(), equality.clone()];
        let proof = node(
            goal.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(assume(0, order)),
                equality: std::sync::Arc::new(assume(1, equality)),
                endpoint: 0,
            },
        );
        let checked = verify_and_forge(&context, &goal, &assumptions, &[], &proof);
        assert_order_theorem_application(&checked, checked.proof_evidence.term);
        let wrong = le(u(carrier, 1), expression);
        expect_err(
            &context,
            &wrong,
            &assumptions,
            &[],
            &node(wrong.clone(), proof.rule),
        );
    }

    // Negative controls: signed wrapping division and mismatched operands must be refused.
    let signed = i8_ty();
    let signed_ctx = ctx_int(&[1, 2], signed);
    let signed_wrap_div = ScalarTerm::WrappingIntegerDivide {
        scalar_type: signed,
        left: Box::new(val(2, signed)),
        right: Box::new(s(signed, 2)),
    };
    let signed_goal = le(s(signed, 0), signed_wrap_div);
    let signed_math_quot =
        IntegerMathTerm::Quotient(Box::new(mvar(2, signed)), Box::new(mlit_u(2)));
    let signed_order = mle(mvar(1, signed), signed_math_quot);
    let signed_eq = meq(mlit_u(0), mvar(1, signed));
    expect_err(
        &signed_ctx,
        &signed_goal,
        &[signed_order.clone(), signed_eq.clone()],
        &[],
        &node(
            signed_goal.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(assume(0, signed_order)),
                equality: std::sync::Arc::new(assume(1, signed_eq)),
                endpoint: 0,
            },
        ),
    );
}

#[test]
fn product_substitution_changes_only_the_factor_with_evidence() {
    let value_type = u64_ty();
    let context = ctx_int(&[1, 2, 3], value_type);
    let x = mvar(1, value_type);
    let y = mvar(2, value_type);
    let z = mvar(3, value_type);
    let mul = |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right));
    let original = mul(x.clone(), z.clone());
    let relation = Proposition::IntegerMathLessOrEqual(original.clone(), original.clone());
    let equality = meq(x.clone(), y.clone());
    let assumptions = [equality.clone()];
    let prove = |product| {
        let goal = Proposition::IntegerMathLessOrEqual(original.clone(), product);
        node(
            goal,
            ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(prim(
                    PrimitiveJudgment::ClosedIntegerRelation,
                    relation.clone(),
                )),
                equality: std::sync::Arc::new(assume(0, equality.clone())),
                endpoint: 1,
            },
        )
    };
    let changed = prove(mul(y.clone(), z));
    verify_and_forge(&context, &changed.conclusion, &assumptions, &[], &changed);
    let wrong = prove(mul(y.clone(), y));
    expect_err(&context, &wrong.conclusion, &assumptions, &[], &wrong);
}

#[test]
fn exact_closures_contracts_equality_order_and_primitive_decisions() {
    let u8 = u8_ty();
    // Contract entailment discharge shape: signature.len() == 4, closure == {0..=3}
    let context = ctx_int(&[0, 1], u8);
    let (x, y) = (val(0, u8), val(1, u8));
    let p = le(x.clone(), y.clone());
    let d = verify_and_forge(
        &context,
        &p,
        std::slice::from_ref(&p),
        &[],
        &assume(0, p.clone()),
    );
    assert!(d.proof_evidence.signature.len() > 2);
    assert_eq!(d.proof_evidence.context.len(), 1);
    assert_eq!(
        proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
        2,
        "only the two integer variables remain as assumptions"
    );
    assert_eq!(d.rules, vec![AcceptedProofRule::Assumption]);

    // Discharged hypotheses stay inside the evidence term (ImplicationIntroduction)
    let imp_goal = imp(p.clone(), p.clone());
    let imp_proof = node(
        imp_goal.clone(),
        ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(assume(0, p.clone())),
        },
    );
    let d_imp = verify_and_forge(&context, &imp_goal, &[], &[], &imp_proof);
    assert!(d_imp.proof_evidence.context.is_empty());
    assert!(d_imp.assumptions.is_empty());

    // Order weakening uses checked int_lt_to_le: only x and y are assumptions.
    let lt_xy = lt(x.clone(), y.clone());
    let wk = node(
        p.clone(),
        ProofRule::IntegerOrderWeakening {
            relation: std::sync::Arc::new(assume(0, lt_xy.clone())),
        },
    );
    let d_wk = verify_and_forge(&context, &p, std::slice::from_ref(&lt_xy), &[], &wk);
    assert_eq!(
        proof_evidence_assumption_closure(&d_wk.arena, &d_wk.proof_evidence).len(),
        2,
        "order weakening introduces zero arithmetic law assumptions"
    );

    // Closed equality is Refl in the kernel with zero assumptions.
    let sum_2_0 =
        ScalarTerm::wrapping_integer_add(u64_ty(), u(u64_ty(), 2), u(u64_ty(), 0)).unwrap();
    let eq_1 = eq(sum_2_0, u(u64_ty(), 2));
    let d_eq = verify_and_forge(
        &PropositionContext::default(),
        &eq_1,
        &[],
        &[],
        &prim(PrimitiveJudgment::ClosedIntegerRelation, eq_1.clone()),
    );
    assert!(d_eq.proof_evidence.context.is_empty());
    assert!(matches!(
        d_eq.arena.get(d_eq.proof_evidence.term),
        Term::Refl { .. }
    ));
    assert!(
        proof_evidence_assumption_closure(&d_eq.arena, &d_eq.proof_evidence).is_empty(),
        "closed integer equality needs zero assumptions"
    );

    // Closed order checks completely inside the inductive integer theory with zero assumptions.
    let lt_1_2 = lt(u(u8, 1), u(u8, 2));
    let mut d_ord = verify_and_forge(
        &PropositionContext::default(),
        &lt_1_2,
        &[],
        &[],
        &prim(PrimitiveJudgment::ClosedIntegerRelation, lt_1_2.clone()),
    );
    assert!(
        proof_evidence_assumption_closure(&d_ord.arena, &d_ord.proof_evidence).is_empty(),
        "closed literal order uses zero assumed laws"
    );
    // Find the first numeral prefix definition (1 = int_odd int_zero) and
    // verify that stripping or tampering its body causes the kernel to reject.
    let Term::Apply { function, .. } = d_ord.arena.get(d_ord.proof_evidence.expected) else {
        panic!("expected order application");
    };
    let Term::Apply {
        argument: one_t, ..
    } = d_ord.arena.get(function)
    else {
        panic!("expected left operand of order");
    };
    let Term::Constant {
        declaration: one_decl,
        ..
    } = d_ord.arena.get(one_t)
    else {
        panic!("expected numeral prefix constant for 1");
    };
    let mut missing_def = d_ord.proof_evidence.clone();
    missing_def.signature[one_decl as usize].body = None;
    assert!(
        verify_mathematical_proof_evidence(&mut d_ord.arena, &missing_def, &mut budget()).is_err()
    );
    let mut tampered = d_ord.proof_evidence.clone();
    // Point `1` at `int_zero` so `1 < 2` no longer matches `int_even_before_odd` on `1`.
    let zero_pos = d_ord
        .proof_evidence
        .signature
        .iter()
        .position(|d| {
            d.body.is_some_and(|b| {
                matches!(d_ord.arena.get(b), Term::Apply { argument, .. } if matches!(d_ord.arena.get(argument), Term::Constant { declaration: 1, .. }))
            })
        })
        .expect("int_zero definition");
    let zero = d_ord.arena.insert(Term::Constant {
        declaration: u32::try_from(zero_pos).unwrap(),
        levels: Vec::new(),
    });
    tampered.signature[one_decl as usize].body = Some(zero);
    assert!(
        verify_mathematical_proof_evidence(&mut d_ord.arena, &tampered, &mut budget()).is_err()
    );

    // Truth has empty signature and empty closure
    let d_t = verify_ok(
        &PropositionContext::default(),
        &Proposition::Truth,
        &[],
        &[],
        &prim(PrimitiveJudgment::Truth, Proposition::Truth),
    );
    assert!(d_t.proof_evidence.signature.is_empty());
    assert!(proof_evidence_assumption_closure(&d_t.arena, &d_t.proof_evidence).is_empty());

    // Closed primitive false order rejected before derivation
    let false_lt = lt(u(u8, 5), u(u8, 2));
    expect_err(
        &PropositionContext::default(),
        &false_lt,
        &[],
        &[],
        &prim(PrimitiveJudgment::ClosedIntegerRelation, false_lt.clone()),
    );
}

#[test]
fn equality_symmetry_transitivity_order_substitution_and_semantic_axioms() {
    let u8 = u8_ty();
    let context = ctx_int(&[0, 1, 2], u8);
    let (x, y, z) = (val(0, u8), val(1, u8), val(2, u8));
    let (exy, eyz, exz, eyx) = (
        eq(x.clone(), y.clone()),
        eq(y.clone(), z.clone()),
        eq(x.clone(), z.clone()),
        eq(y.clone(), x.clone()),
    );
    let symmetry_proof = node(
        eyx.clone(),
        ProofRule::EqualitySymmetry {
            equality: std::sync::Arc::new(assume(0, exy.clone())),
        },
    );
    let symmetry_evidence = verify_and_forge(
        &context,
        &eyx,
        std::slice::from_ref(&exy),
        &[],
        &symmetry_proof,
    );
    assert_eq!(
        symmetry_evidence
            .arena
            .get(symmetry_evidence.proof_evidence.term),
        Term::Variable(0)
    );
    assert_eq!(
        proof_evidence_assumption_closure(
            &symmetry_evidence.arena,
            &symmetry_evidence.proof_evidence
        )
        .len(),
        2,
        "only the two integer variables remain in the assumption closure"
    );

    // Non-canonicalized Boolean equality symmetry becomes IdElim
    let bctx = ctx_bool(&[0, 1]);
    let (eb01, eb10) = (eq(bval(0), bval(1)), eq(bval(1), bval(0)));
    let bsym = node(
        eb10.clone(),
        ProofRule::EqualitySymmetry {
            equality: std::sync::Arc::new(assume(0, eb01.clone())),
        },
    );
    let d_bsym = verify_and_forge(&bctx, &eb10, std::slice::from_ref(&eb01), &[], &bsym);
    assert!(matches!(
        d_bsym.arena.get(d_bsym.proof_evidence.term),
        Term::IdElim { .. }
    ));

    let tr = node(
        exz.clone(),
        ProofRule::EqualityTransitivity {
            left_equals_middle: std::sync::Arc::new(assume(0, exy.clone())),
            middle_equals_right: std::sync::Arc::new(assume(1, eyz.clone())),
        },
    );
    let d_tr = verify_and_forge(&context, &exz, &[exy.clone(), eyz.clone()], &[], &tr);
    assert!(matches!(
        d_tr.arena.get(d_tr.proof_evidence.term),
        Term::IdElim { .. }
    ));

    // Integer math transitivity becomes IdElim
    let (mxy, myz, mxz) = (
        meq(mvar(0, u8), mvar(1, u8)),
        meq(mvar(1, u8), mvar(2, u8)),
        meq(mvar(0, u8), mvar(2, u8)),
    );
    let mtr = node(
        mxz.clone(),
        ProofRule::EqualityTransitivity {
            left_equals_middle: std::sync::Arc::new(assume(0, mxy.clone())),
            middle_equals_right: std::sync::Arc::new(assume(1, myz.clone())),
        },
    );
    let d_mtr = verify_and_forge(&context, &mxz, &[mxy.clone(), myz.clone()], &[], &mtr);
    assert!(matches!(
        d_mtr.arena.get(d_mtr.proof_evidence.term),
        Term::IdElim { .. }
    ));

    // Fixed <-> math equality crossing in both directions
    let d_fm = verify_and_forge(
        &context,
        &mxy,
        std::slice::from_ref(&exy),
        &[],
        &assume(0, mxy.clone()),
    );
    assert_eq!(d_fm.arena.get(d_fm.proof_evidence.term), Term::Variable(0));
    let d_mf = verify_and_forge(
        &context,
        &exy,
        std::slice::from_ref(&mxy),
        &[],
        &assume(0, exy.clone()),
    );
    assert_eq!(d_mf.arena.get(d_mf.proof_evidence.term), Term::Variable(0));

    // Order substitution citation + mismatch rejection
    let (lxz, lyz) = (lt(x.clone(), z.clone()), lt(y.clone(), z.clone()));
    let subst = node(
        lyz.clone(),
        ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(assume(0, lxz.clone())),
            equality: std::sync::Arc::new(assume(1, exy.clone())),
            endpoint: 0,
        },
    );
    let d_sub = verify_and_forge(&context, &lyz, &[lxz.clone(), exy.clone()], &[], &subst);
    assert_rechecks_and_rejects_forge(&d_sub);
    let bad_subst = node(
        lyz.clone(),
        ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(assume(0, lxz.clone())),
            equality: std::sync::Arc::new(assume(1, exy.clone())),
            endpoint: 1,
        },
    );
    expect_err(&context, &lyz, &[lxz.clone(), exy.clone()], &[], &bad_subst);

    // Semantic axioms bind after assumption roster
    let ax_node = sax(0, eyz.clone());
    let d_ax = verify_and_forge(
        &context,
        &eyz,
        std::slice::from_ref(&exy),
        std::slice::from_ref(&eyz),
        &ax_node,
    );
    assert_eq!(d_ax.proof_evidence.context.len(), 2);
    assert_eq!(d_ax.semantic_axioms.len(), 1);
    assert!(d_ax.assumptions.is_empty());

    // Wrong goal rejected
    expect_err(
        &context,
        &exz,
        std::slice::from_ref(&exy),
        &[],
        &assume(0, exy.clone()),
    );
}

// ------------------------------------------------------------------------
// 2. Binary numerals & carry/signed-zero closures
// ------------------------------------------------------------------------

#[test]
fn equality_composition_keeps_both_directions_free_of_rule_assumptions() {
    let carrier = u8_ty();
    let context = ctx_int(&[0, 1, 2], carrier);
    let (x, y, z) = (val(0, carrier), val(1, carrier), val(2, carrier));
    for (start, middle) in [(&x, &y), (&y, &x)] {
        let first = eq(start.clone(), middle.clone());
        let second = eq(middle.clone(), start.clone());
        let assumptions = [first.clone(), second.clone()];
        let rule = ProofRule::EqualityTransitivity {
            left_equals_middle: std::sync::Arc::new(assume(0, first)),
            middle_equals_right: std::sync::Arc::new(assume(1, second)),
        };
        let goal = eq(start.clone(), start.clone());
        let checked = verify_and_forge(
            &context,
            &goal,
            &assumptions,
            &[],
            &node(goal.clone(), rule.clone()),
        );
        assert!(matches!(
            checked.arena.get(checked.proof_evidence.term),
            Term::IdElim { .. }
        ));
        assert_eq!(
            proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence).len(),
            2,
            "only the two input values belong in the assumption closure"
        );

        let wrong = eq(start.clone(), z.clone());
        expect_err(
            &context,
            &wrong,
            &assumptions,
            &[],
            &node(wrong.clone(), rule),
        );
    }
}

#[test]
fn binary_carry_signed_zero_closures_and_large_opaque_values() {
    let i8 = i8_ty();
    for (lo, hi) in [(0i128, 1i128), (2, 3), (7, 8), (-2, -1), (-1, 0)] {
        for upper_closed in [false, true] {
            let ctx = ctx_int(&[0], i8);
            let x = val(0, i8);
            let (prem, goal) = if upper_closed {
                (le(x.clone(), s(i8, lo)), lt(x.clone(), s(i8, hi)))
            } else {
                (le(s(i8, hi), x.clone()), lt(s(i8, lo), x.clone()))
            };
            let proof = node(
                goal.clone(),
                ProofRule::IntegerOrderDiscreteness {
                    relation: std::sync::Arc::new(assume(0, prem.clone())),
                },
            );
            let d = verify_and_forge(&ctx, &goal, std::slice::from_ref(&prem), &[], &proof);
            assert_rechecks_and_rejects_forge(&d);
        }
    }
    // Large closed values (>128-bit) stay exact opaque identity without new capacity limit
    let mut bigs = [
        IntegerMathTerm::ShiftLeft {
            value: Box::new(mlit_u(1)),
            count: Box::new(mlit_u(65535)),
        },
        IntegerMathTerm::ShiftLeft {
            value: Box::new(mlit_u(2)),
            count: Box::new(mlit_u(65534)),
        },
    ];
    bigs.sort();
    let goal = meq(bigs[0].clone(), bigs[1].clone());
    let d = verify_and_forge(
        &PropositionContext::default(),
        &goal,
        &[],
        &[],
        &prim(PrimitiveJudgment::ClosedIntegerRelation, goal.clone()),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d.arena, &d.proof_evidence).len(),
        1,
        "only the single opaque large value remains as an assumption"
    );
    assert!(matches!(
        d.arena.get(d.proof_evidence.term),
        Term::Refl { .. }
    ));
}

// ------------------------------------------------------------------------
// 3. Booleans: truth tables, case analysis, linear size, non-boolean skip
// ------------------------------------------------------------------------

#[test]
fn boolean_case_exhaustion_uses_only_the_scrutinee() {
    let context = ctx_bool(&[0, 1]);
    for literal in [false, true] {
        let cases = |other| {
            Proposition::Disjunction(vec![
                eq(bval(0), ScalarTerm::Boolean(literal)),
                eq(ScalarTerm::Boolean(!literal), other),
            ])
        };
        let goal = cases(bval(0));
        let proof = node(goal.clone(), ProofRule::StructuralCaseExhaustion);
        let checked = verify_and_forge(&context, &goal, &[], &[], &proof);
        assert_eq!(
            proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence),
            vec![0]
        );
        let wrong = cases(bval(1));
        expect_err(
            &context,
            &wrong,
            &[],
            &[],
            &node(wrong.clone(), ProofRule::StructuralCaseExhaustion),
        );
    }
}

#[test]
fn boolean_cases_cover_a_computed_integer_comparison() {
    let value_type = u8_ty();
    let context = ctx_int(&[0, 1], value_type);
    let comparison =
        ScalarTerm::integer_less_than(value_type, val(0, value_type), val(1, value_type)).unwrap();
    let cases = Proposition::Disjunction(
        [false, true]
            .map(|literal| eq(comparison.clone(), ScalarTerm::Boolean(literal)))
            .into(),
    );
    let proof = node(cases.clone(), ProofRule::StructuralCaseExhaustion);
    verify_and_forge(&context, &cases, &[], &[], &proof);
}

#[test]
fn boolean_truth_tables_case_analysis_transport_and_linear_growth() {
    let u8 = u8_ty();
    // Closed truth tables: empty signature + wrong-value rejection
    for a in [false, true] {
        let not_a = eq(bnot(ScalarTerm::Boolean(a)), ScalarTerm::Boolean(!a));
        let d = verify_and_forge(
            &PropositionContext::default(),
            &not_a,
            &[],
            &[],
            &node(
                not_a.clone(),
                ProofRule::PredicateDenotation {
                    premise: std::sync::Arc::new(prim(
                        PrimitiveJudgment::Truth,
                        Proposition::Truth,
                    )),
                },
            ),
        );
        assert!(d.proof_evidence.signature.is_empty());
        let wrong = eq(bnot(ScalarTerm::Boolean(a)), ScalarTerm::Boolean(a));
        expect_err(
            &PropositionContext::default(),
            &wrong,
            &[],
            &[],
            &node(
                wrong.clone(),
                ProofRule::PredicateDenotation {
                    premise: std::sync::Arc::new(prim(
                        PrimitiveJudgment::Truth,
                        Proposition::Truth,
                    )),
                },
            ),
        );
        for b in [false, true] {
            let eq_ab = eq(
                beq(ScalarTerm::Boolean(a), ScalarTerm::Boolean(b)),
                ScalarTerm::Boolean(a == b),
            );
            let d2 = verify_ok(
                &PropositionContext::default(),
                &eq_ab,
                &[],
                &[],
                &node(
                    eq_ab.clone(),
                    ProofRule::PredicateDenotation {
                        premise: std::sync::Arc::new(prim(
                            PrimitiveJudgment::Truth,
                            Proposition::Truth,
                        )),
                    },
                ),
            );
            assert!(proof_evidence_assumption_closure(&d2.arena, &d2.proof_evidence).is_empty());
        }
    }
    // Symbolic boolean distinctness & closure {0, 1}
    let context = ctx_bool(&[0, 1]);
    let (b, c) = (bval(0), bval(1));
    let eq_bc = eq(b.clone(), c.clone());
    let symmetry_evidence = verify_and_forge(
        &context,
        &eq_bc,
        std::slice::from_ref(&eq_bc),
        &[],
        &assume(0, eq_bc.clone()),
    );
    assert_eq!(
        proof_evidence_assumption_closure(
            &symmetry_evidence.arena,
            &symmetry_evidence.proof_evidence
        ),
        vec![0, 1]
    );

    // Nested boolean equality keeps linear arena size <= 6*d + 32
    for depth in [8usize, 32] {
        let mut term = b.clone();
        for _ in 0..depth {
            term = beq(term, ScalarTerm::Boolean(true));
        }
        let mut denominator = Denotation::new();
        denominator.scalar_term(&term).unwrap();
        assert!(
            denominator.arena.len() <= 6 * depth + 32,
            "arena {} > {}",
            denominator.arena.len(),
            6 * depth + 32
        );
    }

    // Double negation, (b==c) => (b==c)==true, crossed negations, nested in implication domain
    let cases: Vec<(Proposition, Proposition)> = vec![
        (
            eq(bnot(bnot(b.clone())), ScalarTerm::Boolean(true)),
            eq(b.clone(), ScalarTerm::Boolean(true)),
        ),
        (
            eq_bc.clone(),
            eq(beq(b.clone(), c.clone()), ScalarTerm::Boolean(true)),
        ),
        (
            eq(bnot(b.clone()), c.clone()),
            eq(b.clone(), bnot(c.clone())),
        ),
        (
            imp(
                eq(bnot(bnot(b.clone())), ScalarTerm::Boolean(true)),
                eq(c.clone(), ScalarTerm::Boolean(true)),
            ),
            imp(
                eq(b.clone(), ScalarTerm::Boolean(true)),
                eq(c.clone(), ScalarTerm::Boolean(true)),
            ),
        ),
    ];
    for (prem, goal) in cases {
        let proof = node(
            goal.clone(),
            ProofRule::PredicateDenotation {
                premise: std::sync::Arc::new(assume(0, prem.clone())),
            },
        );
        let d = verify_and_forge(&context, &goal, std::slice::from_ref(&prem), &[], &proof);
        assert_rechecks_and_rejects_forge(&d);
    }

    // Value equality transport through boolean endpoints
    let p_true = eq(b.clone(), ScalarTerm::Boolean(true));
    let g_true = eq(c.clone(), ScalarTerm::Boolean(true));
    let vet = node(
        g_true.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(0, p_true.clone())),
            equalities: vec![std::sync::Arc::new(assume(1, eq_bc.clone()))],
        },
    );
    verify_and_forge(
        &context,
        &g_true,
        &[p_true.clone(), eq_bc.clone()],
        &[],
        &vet,
    );

    // Boolean transport declines uncovered open leaf and skips non-boolean neutrals
    let mut denominator = Denotation::new();
    let (b_true, c_true, ev) = (
        denominator.denote(&p_true).unwrap(),
        denominator.denote(&g_true).unwrap(),
        denominator.var(0),
    );
    assert!(
        denominator
            .boolean_goal_transport(b_true, c_true, ev, true)
            .unwrap()
            .is_none()
    );
    let int_lt = eq(
        ScalarTerm::IntegerLessThan {
            scalar_type: u8,
            left: Box::new(val(0, u8)),
            right: Box::new(val(1, u8)),
        },
        ScalarTerm::Boolean(true),
    );
    let ilt_t = denominator.denote(&int_lt).unwrap();
    assert!(
        denominator
            .boolean_goal_transport(ilt_t, ilt_t, ev, false)
            .unwrap()
            .is_some()
    );
}

// ------------------------------------------------------------------------
// 4. Casts, policy/carrier distinctions, order translation & antisymmetry
// ------------------------------------------------------------------------

#[test]
fn casts_policy_distinctions_order_translation_and_antisymmetry() {
    let (u8, u16, u32, u64, i8, i16, i32) = (
        u8_ty(),
        u16_ty(),
        u32_ty(),
        u64_ty(),
        i8_ty(),
        i16_ty(),
        i32_ty(),
    );
    // Single exact cast edge i16 -> i8
    let context = ctx_of(&[(0, ScalarType::Integer(i16)), (1, ScalarType::Integer(i8))]);
    let (x16, x8) = (val(0, i16), val(1, i8));
    let def_cast = eq(
        x8.clone(),
        ScalarTerm::IntegerExactCast {
            source_type: i16,
            target_type: i8,
            operand: Box::new(x16.clone()),
        },
    );
    let (prem, goal) = (le(s(i16, -5), x16.clone()), le(s(i8, -5), x8.clone()));
    let wit = IntegerCastChainWitness {
        root: x16.clone(),
        target: x8.clone(),
        definition_axioms: vec![0],
    };
    let proof = node(
        goal.clone(),
        ProofRule::IntegerCastBound {
            root_bound: std::sync::Arc::new(assume(0, prem.clone())),
            witness: std::sync::Arc::new(wit),
        },
    );
    let d = verify_and_forge(
        &context,
        &goal,
        std::slice::from_ref(&prem),
        std::slice::from_ref(&def_cast),
        &proof,
    );
    assert_rechecks_and_rejects_forge(&d);
    expect_err(&context, &goal, std::slice::from_ref(&prem), &[], &proof);

    // Multi-edge chain i16 -> u16 -> i8 and Truth-root u8 -> u64 carrier membership
    let ctx_m = ctx_of(&[
        (0, ScalarType::Integer(i16)),
        (1, ScalarType::Integer(u16)),
        (2, ScalarType::Integer(i8)),
    ]);
    let (a, b, c) = (val(0, i16), val(1, u16), val(2, i8));
    let ax0 = eq(
        b.clone(),
        ScalarTerm::IntegerExactCast {
            source_type: i16,
            target_type: u16,
            operand: Box::new(a.clone()),
        },
    );
    let ax1 = eq(
        c.clone(),
        ScalarTerm::IntegerExactCast {
            source_type: u16,
            target_type: i8,
            operand: Box::new(b.clone()),
        },
    );
    let (p_hi, g_hi) = (le(a.clone(), s(i16, 40)), le(c.clone(), s(i8, 40)));
    let wit_m = IntegerCastChainWitness {
        root: a.clone(),
        target: c.clone(),
        definition_axioms: vec![0, 1],
    };
    verify_and_forge(
        &ctx_m,
        &g_hi,
        std::slice::from_ref(&p_hi),
        &[ax0, ax1],
        &node(
            g_hi.clone(),
            ProofRule::IntegerCastBound {
                root_bound: std::sync::Arc::new(assume(0, p_hi.clone())),
                witness: std::sync::Arc::new(wit_m),
            },
        ),
    );

    let ctx_w = ctx_of(&[(0, ScalarType::Integer(u8)), (1, ScalarType::Integer(u64))]);
    let (w8, w64) = (val(0, u8), val(1, u64));
    let ax_w = eq(
        w64.clone(),
        ScalarTerm::IntegerWiden {
            source_type: u8,
            target_type: u64,
            operand: Box::new(w8.clone()),
        },
    );
    for g in [le(u(u64, 0), w64.clone()), le(w64.clone(), u(u64, 255))] {
        let wit_w = IntegerCastChainWitness {
            root: w8.clone(),
            target: w64.clone(),
            definition_axioms: vec![0],
        };
        let pr = node(
            g.clone(),
            ProofRule::IntegerCastBound {
                root_bound: std::sync::Arc::new(prim(PrimitiveJudgment::Truth, Proposition::Truth)),
                witness: std::sync::Arc::new(wit_w),
            },
        );
        verify_and_forge(&ctx_w, &g, &[], std::slice::from_ref(&ax_w), &pr);
    }

    // Fixed scalar policy/carrier distinctions are not definitional equalities
    let mut denominator = Denotation::new();
    let (v0, v1) = (val(0, u8), val(1, u8));
    let wa = denominator
        .fixed_scalar_term(&ScalarTerm::WrappingIntegerAdd {
            scalar_type: u8,
            left: Box::new(v0.clone()),
            right: Box::new(v1.clone()),
        })
        .unwrap();
    let sa = denominator
        .fixed_scalar_term(&ScalarTerm::SaturatingIntegerAdd {
            scalar_type: u8,
            left: Box::new(v0.clone()),
            right: Box::new(v1.clone()),
        })
        .unwrap();
    assert!(!denominator.arena.structurally_equal(wa, sa));
    let w16 = denominator
        .fixed_scalar_term(&ScalarTerm::IntegerWiden {
            source_type: u8,
            target_type: u16,
            operand: Box::new(v0.clone()),
        })
        .unwrap();
    let w32 = denominator
        .fixed_scalar_term(&ScalarTerm::IntegerWiden {
            source_type: u8,
            target_type: u32,
            operand: Box::new(v0.clone()),
        })
        .unwrap();
    assert!(!denominator.arena.structurally_equal(w16, w32));
    let sh8 = denominator
        .fixed_scalar_term(&ScalarTerm::ExactIntegerShiftLeft {
            value_type: u8,
            count_type: u8,
            value: Box::new(v0.clone()),
            count: Box::new(v1.clone()),
        })
        .unwrap();
    let sh16 = denominator
        .fixed_scalar_term(&ScalarTerm::ExactIntegerShiftLeft {
            value_type: u8,
            count_type: u16,
            value: Box::new(v0.clone()),
            count: Box::new(val(2, u16)),
        })
        .unwrap();
    assert!(!denominator.arena.structurally_equal(sh8, sh16));

    // Order translation: open + closed numeral + rejections + 16384-deep addend rejection
    let ctx_t = ctx_int(&[0, 1, 2], i32);
    let (ma, mb, mc) = (mvar(0, i32), mvar(1, i32), mvar(2, i32));
    let prem_t = mle(ma.clone(), mb.clone());
    let goal_t = mle(
        IntegerMathTerm::Add(Box::new(ma.clone()), Box::new(mc.clone())),
        IntegerMathTerm::Add(Box::new(mb.clone()), Box::new(mc.clone())),
    );
    let tr_p = node(
        goal_t.clone(),
        ProofRule::IntegerMathOrderTranslation {
            relation: std::sync::Arc::new(assume(0, prem_t.clone())),
            addend: std::sync::Arc::new(mc.clone()),
        },
    );
    let d_tr = verify_and_forge(&ctx_t, &goal_t, std::slice::from_ref(&prem_t), &[], &tr_p);
    assert_rechecks_and_rejects_forge(&d_tr);
    let (closed_p, closed_g) = (
        mle(mlit_s(-4), mlit_s(2)),
        mle(
            IntegerMathTerm::Add(Box::new(mlit_s(-4)), Box::new(mlit_s(-3))),
            IntegerMathTerm::Add(Box::new(mlit_s(2)), Box::new(mlit_s(-3))),
        ),
    );
    verify_and_forge(
        &ctx_t,
        &closed_g,
        std::slice::from_ref(&closed_p),
        &[],
        &node(
            closed_g.clone(),
            ProofRule::IntegerMathOrderTranslation {
                relation: std::sync::Arc::new(assume(0, closed_p.clone())),
                addend: std::sync::Arc::new(mlit_s(-3)),
            },
        ),
    );
    let bad_strict = mlt(
        IntegerMathTerm::Add(Box::new(mlit_s(-4)), Box::new(mlit_s(-3))),
        IntegerMathTerm::Add(Box::new(mlit_s(2)), Box::new(mlit_s(-3))),
    );
    expect_err(
        &ctx_t,
        &bad_strict,
        std::slice::from_ref(&closed_p),
        &[],
        &node(
            bad_strict.clone(),
            ProofRule::IntegerMathOrderTranslation {
                relation: std::sync::Arc::new(assume(0, closed_p.clone())),
                addend: std::sync::Arc::new(mlit_s(-3)),
            },
        ),
    );
    let mut deep_add = mlit_s(1);
    for _ in 0..16_384 {
        deep_add = IntegerMathTerm::Add(Box::new(deep_add), Box::new(mlit_s(1)));
    }
    expect_err(
        &ctx_t,
        &goal_t,
        std::slice::from_ref(&prem_t),
        &[],
        &node(
            goal_t.clone(),
            ProofRule::IntegerMathOrderTranslation {
                relation: std::sync::Arc::new(assume(0, prem_t.clone())),
                addend: std::sync::Arc::new(deep_add),
            },
        ),
    );

    // Multiply order: left-multiplied and mirrored forms, plus rejections for
    // unproved nonnegativity, strict/reversed premises, mismatched factors, and unproved operands
    let nonneg_a = mle(mlit_s(0), ma.clone());
    let rel_bc = mle(mb.clone(), mc.clone());
    let mul_left_goal = mle(
        IntegerMathTerm::Multiply(Box::new(ma.clone()), Box::new(mb.clone())),
        IntegerMathTerm::Multiply(Box::new(ma.clone()), Box::new(mc.clone())),
    );
    let mul_right_goal = mle(
        IntegerMathTerm::Multiply(Box::new(mb.clone()), Box::new(ma.clone())),
        IntegerMathTerm::Multiply(Box::new(mc.clone()), Box::new(ma.clone())),
    );
    let mul_left_p = node(
        mul_left_goal.clone(),
        ProofRule::IntegerMultiplyOrder {
            nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
            relation: std::sync::Arc::new(assume(1, rel_bc.clone())),
        },
    );
    let d_mul_left = verify_and_forge(
        &ctx_t,
        &mul_left_goal,
        &[nonneg_a.clone(), rel_bc.clone()],
        &[],
        &mul_left_p,
    );
    assert_rechecks_and_rejects_forge(&d_mul_left);
    let mul_right_p = node(
        mul_right_goal.clone(),
        ProofRule::IntegerMultiplyOrder {
            nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
            relation: std::sync::Arc::new(assume(1, rel_bc.clone())),
        },
    );
    let d_mul_right = verify_and_forge(
        &ctx_t,
        &mul_right_goal,
        &[nonneg_a.clone(), rel_bc.clone()],
        &[],
        &mul_right_p,
    );
    assert_rechecks_and_rejects_forge(&d_mul_right);
    // Reject unproved nonnegativity (assumption missing)
    expect_err(
        &ctx_t,
        &mul_left_goal,
        std::slice::from_ref(&rel_bc),
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
                relation: std::sync::Arc::new(assume(0, rel_bc.clone())),
            },
        ),
    );
    // Reject strict nonnegativity premise (`0 < a`)
    let strict_a = mlt(mlit_s(0), ma.clone());
    expect_err(
        &ctx_t,
        &mul_left_goal,
        &[strict_a.clone(), rel_bc.clone()],
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, strict_a)),
                relation: std::sync::Arc::new(assume(1, rel_bc.clone())),
            },
        ),
    );
    // Reject strict relation premise (`b < c`)
    let strict_bc = mlt(mb.clone(), mc.clone());
    expect_err(
        &ctx_t,
        &mul_left_goal,
        &[nonneg_a.clone(), strict_bc.clone()],
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
                relation: std::sync::Arc::new(assume(1, strict_bc)),
            },
        ),
    );
    // Reject reversed nonnegativity (`a <= 0`)
    let rev_a = mle(ma.clone(), mlit_s(0));
    expect_err(
        &ctx_t,
        &mul_left_goal,
        &[rev_a.clone(), rel_bc.clone()],
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, rev_a)),
                relation: std::sync::Arc::new(assume(1, rel_bc.clone())),
            },
        ),
    );
    // Reject reversed relation (`c <= b`)
    let rev_bc = mle(mc.clone(), mb.clone());
    expect_err(
        &ctx_t,
        &mul_left_goal,
        &[nonneg_a.clone(), rev_bc.clone()],
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
                relation: std::sync::Arc::new(assume(1, rev_bc)),
            },
        ),
    );
    // Reject mismatched factors (`a * b <= c * a` mixed orientation or wrong factor)
    let mixed_goal = mle(
        IntegerMathTerm::Multiply(Box::new(ma.clone()), Box::new(mb.clone())),
        IntegerMathTerm::Multiply(Box::new(mc.clone()), Box::new(ma.clone())),
    );
    expect_err(
        &ctx_t,
        &mixed_goal,
        &[nonneg_a.clone(), rel_bc.clone()],
        &[],
        &node(
            mixed_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
                relation: std::sync::Arc::new(assume(1, rel_bc.clone())),
            },
        ),
    );
    // Reject unproved relation operand
    expect_err(
        &ctx_t,
        &mul_left_goal,
        std::slice::from_ref(&nonneg_a),
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_a.clone())),
                relation: std::sync::Arc::new(assume(1, rel_bc)),
            },
        ),
    );

    // Order antisymmetry (signed + unsigned + literal + reversed + rejections)
    for value_type in [u8, i32] {
        let c = ctx_int(&[0, 1], value_type);
        let (p0, p1) = (val(0, value_type), val(1, value_type));
        let (fwd, bwd, eq_g, eq_rev) = (
            le(p0.clone(), p1.clone()),
            le(p1.clone(), p0.clone()),
            eq(p0.clone(), p1.clone()),
            eq(p1.clone(), p0.clone()),
        );
        verify_and_forge(
            &c,
            &eq_g,
            &[fwd.clone(), bwd.clone()],
            &[],
            &node(
                eq_g.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: std::sync::Arc::new(assume(0, fwd.clone())),
                    backward: std::sync::Arc::new(assume(1, bwd.clone())),
                },
            ),
        );
        verify_and_forge(
            &c,
            &eq_rev,
            &[fwd.clone(), bwd.clone()],
            &[],
            &node(
                eq_rev.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: std::sync::Arc::new(assume(1, bwd.clone())),
                    backward: std::sync::Arc::new(assume(0, fwd.clone())),
                },
            ),
        );
        expect_err(
            &c,
            &eq_rev,
            &[fwd.clone(), bwd.clone()],
            &[],
            &node(
                eq_rev.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: std::sync::Arc::new(assume(0, fwd.clone())),
                    backward: std::sync::Arc::new(assume(1, bwd.clone())),
                },
            ),
        );
        expect_err(
            &c,
            &eq_g,
            &[lt(p0.clone(), p1.clone()), bwd.clone()],
            &[],
            &node(
                eq_g.clone(),
                ProofRule::IntegerOrderAntisymmetry {
                    forward: std::sync::Arc::new(assume(0, lt(p0.clone(), p1.clone()))),
                    backward: std::sync::Arc::new(assume(1, bwd.clone())),
                },
            ),
        );
    }
}

#[test]
fn two_mathematical_orders_certify_equality_of_their_exact_endpoints() {
    let carrier = u64_ty();
    let at = |id| IntegerMathTerm::embed(val(id, carrier)).unwrap();
    let a = at(2);
    let b = IntegerMathTerm::Add(Box::new(at(0)), Box::new(at(1)));
    let (a, b) = if a <= b { (a, b) } else { (b, a) };
    let premises = [
        Proposition::IntegerMathLessOrEqual(a.clone(), b.clone()),
        Proposition::IntegerMathLessOrEqual(b.clone(), a.clone()),
    ];
    let goal = Proposition::IntegerMathEqual(a, b);
    let proof = node(
        goal.clone(),
        ProofRule::IntegerOrderAntisymmetry {
            forward: std::sync::Arc::new(assume(0, premises[0].clone())),
            backward: std::sync::Arc::new(assume(1, premises[1].clone())),
        },
    );
    let context = ctx_int(&[0, 1, 2], carrier);
    verify_and_forge(&context, &goal, &premises, &[], &proof);
    expect_err(&context, &goal, &premises[..1], &[], &proof);
    let wrong = Proposition::IntegerMathEqual(at(0), at(2));
    expect_err(
        &context,
        &wrong,
        &premises,
        &[],
        &node(wrong.clone(), proof.rule),
    );
}

// ------------------------------------------------------------------------
// 5. Addition, Subtraction, Multiplication & Correlated Forbidden Roots
// ------------------------------------------------------------------------

#[test]
fn addition_subtraction_and_multiplication_bounds() {
    let (u8, u64, i1, i2, i32, i128) = (u8_ty(), u64_ty(), i1_ty(), i2_ty(), i32_ty(), i128_ty());
    // Exact add & subtract definition bounds across u8/u64/i32/i128 (lower/upper/reversed) + rejections
    for value_type in [u8, u64, i32, i128] {
        let c = ctx_int(&[0, 1, 2], value_type);
        let (x, y, out) = (val(0, value_type), val(1, value_type), val(2, value_type));
        let (a_lo, b_lo, a_hi, b_hi) = if value_type.sign() == IntegerSign::Unsigned {
            (
                u(value_type, 2),
                u(value_type, 3),
                u(value_type, 10),
                u(value_type, 20),
            )
        } else {
            (
                s(value_type, -5),
                s(value_type, -3),
                s(value_type, 10),
                s(value_type, 20),
            )
        };
        let (sum_lo, sum_hi, diff_lo, diff_hi) = if value_type.sign() == IntegerSign::Unsigned {
            (
                u(value_type, 5),
                u(value_type, 30),
                u(value_type, 0),
                u(value_type, 7),
            )
        } else {
            (
                s(value_type, -8),
                s(value_type, 30),
                s(value_type, -25),
                s(value_type, 13),
            )
        };
        for rev in [false, true] {
            let add_def = if rev {
                eq(add_s(value_type, x.clone(), y.clone()), out.clone())
            } else {
                eq(out.clone(), add_s(value_type, x.clone(), y.clone()))
            };
            let (pl, pr, gl) = (
                le(a_lo.clone(), x.clone()),
                le(b_lo.clone(), y.clone()),
                le(sum_lo.clone(), out.clone()),
            );
            verify_and_forge(
                &c,
                &gl,
                &[pl.clone(), pr.clone()],
                std::slice::from_ref(&add_def),
                &node(
                    gl.clone(),
                    ProofRule::IntegerExactAddDefinitionBound {
                        left_bound: std::sync::Arc::new(assume(0, pl)),
                        right_bound: std::sync::Arc::new(assume(1, pr)),
                        definition_axiom: 0,
                    },
                ),
            );
            let (pu, qv, gu) = (
                le(x.clone(), a_hi.clone()),
                le(y.clone(), b_hi.clone()),
                le(out.clone(), sum_hi.clone()),
            );
            verify_and_forge(
                &c,
                &gu,
                &[pu.clone(), qv.clone()],
                std::slice::from_ref(&add_def),
                &node(
                    gu.clone(),
                    ProofRule::IntegerExactAddDefinitionBound {
                        left_bound: std::sync::Arc::new(assume(0, pu)),
                        right_bound: std::sync::Arc::new(assume(1, qv)),
                        definition_axiom: 0,
                    },
                ),
            );

            let sub_def = if rev {
                eq(sub_s(value_type, x.clone(), y.clone()), out.clone())
            } else {
                eq(out.clone(), sub_s(value_type, x.clone(), y.clone()))
            };
            if value_type.sign() == IntegerSign::Signed {
                let (p1, p2, g1) = (
                    le(a_lo.clone(), x.clone()),
                    le(y.clone(), b_hi.clone()),
                    le(diff_lo.clone(), out.clone()),
                );
                verify_and_forge(
                    &c,
                    &g1,
                    &[p1.clone(), p2.clone()],
                    std::slice::from_ref(&sub_def),
                    &node(
                        g1.clone(),
                        ProofRule::IntegerExactSubtractDefinitionBound {
                            left_bound: std::sync::Arc::new(assume(0, p1)),
                            right_bound: std::sync::Arc::new(assume(1, p2)),
                            definition_axiom: 0,
                        },
                    ),
                );
                let (p3, p4, g2) = (
                    le(x.clone(), a_hi.clone()),
                    le(b_lo.clone(), y.clone()),
                    le(out.clone(), diff_hi.clone()),
                );
                verify_and_forge(
                    &c,
                    &g2,
                    &[p3.clone(), p4.clone()],
                    std::slice::from_ref(&sub_def),
                    &node(
                        g2.clone(),
                        ProofRule::IntegerExactSubtractDefinitionBound {
                            left_bound: std::sync::Arc::new(assume(0, p3)),
                            right_bound: std::sync::Arc::new(assume(1, p4)),
                            definition_axiom: 0,
                        },
                    ),
                );
            }
        }
        let bad_def = eq(out.clone(), add_s(value_type, x.clone(), y.clone()));
        let (pl, pr, bad_g) = (
            le(a_lo.clone(), x.clone()),
            le(b_lo.clone(), y.clone()),
            le(sum_hi.clone(), out.clone()),
        );
        expect_err(
            &c,
            &bad_g,
            &[pl.clone(), pr.clone()],
            std::slice::from_ref(&bad_def),
            &node(
                bad_g.clone(),
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound: std::sync::Arc::new(assume(0, pl)),
                    right_bound: std::sync::Arc::new(assume(1, pr)),
                    definition_axiom: 0,
                },
            ),
        );
    }

    // Unsigned subtraction conditional domain (open + rejection)
    let cu = ctx_int(&[0, 1], u8);
    let (x, y) = (val(0, u8), val(1, u8));
    let prem = le(y.clone(), x.clone());
    let goal = mle(
        mlit_u(0),
        IntegerMathTerm::Subtract(Box::new(mvar(0, u8)), Box::new(mvar(1, u8))),
    );
    let wit = IntegerAffineWitness {
        root: y.clone(),
        target: sub_s(u8, x.clone(), y.clone()),
        definition_axioms: vec![],
        literal_axioms: vec![],
    };
    verify_and_forge(
        &cu,
        &goal,
        std::slice::from_ref(&prem),
        &[],
        &node(
            goal.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, prem.clone())),
                witness: std::sync::Arc::new(wit.clone()),
            },
        ),
    );
    expect_err(
        &cu,
        &goal,
        std::slice::from_ref(&le(x.clone(), y.clone())),
        &[],
        &node(
            goal.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, le(x.clone(), y.clone()))),
                witness: std::sync::Arc::new(wit),
            },
        ),
    );

    // Correlated add & subtract bounds with SSA root definitions
    let cs = ctx_int(&[0, 1, 2], i32);
    let (a, b, root) = (val(0, i32), val(1, i32), val(2, i32));
    let ax_sub = eq(
        root.clone(),
        sub_s(i32, s(i32, i32::MAX as i128), b.clone()),
    );
    let p_add = le(a.clone(), root.clone());
    let g_add = mle(
        IntegerMathTerm::Add(Box::new(mvar(0, i32)), Box::new(mvar(1, i32))),
        mlit_s(i32::MAX as i128),
    );
    let w_add = IntegerAffineWitness {
        root: root.clone(),
        target: add_s(i32, a.clone(), b.clone()),
        definition_axioms: vec![0],
        literal_axioms: vec![None],
    };
    verify_and_forge(
        &cs,
        &g_add,
        std::slice::from_ref(&p_add),
        std::slice::from_ref(&ax_sub),
        &node(
            g_add.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, p_add.clone())),
                witness: std::sync::Arc::new(w_add),
            },
        ),
    );

    let ax_add = eq(
        root.clone(),
        add_s(i32, s(i32, i32::MIN as i128), b.clone()),
    );
    let p_sub = le(root.clone(), a.clone());
    let g_sub = mle(
        mlit_s(i32::MIN as i128),
        IntegerMathTerm::Subtract(Box::new(mvar(0, i32)), Box::new(mvar(1, i32))),
    );
    let w_sub = IntegerAffineWitness {
        root: root.clone(),
        target: sub_s(i32, a.clone(), b.clone()),
        definition_axioms: vec![0],
        literal_axioms: vec![None],
    };
    verify_and_forge(
        &cs,
        &g_sub,
        std::slice::from_ref(&p_sub),
        std::slice::from_ref(&ax_add),
        &node(
            g_sub.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, p_sub.clone())),
                witness: std::sync::Arc::new(w_sub),
            },
        ),
    );

    // Correlated multiply bounds (positive max, i2 twin, i1 decline, mutated goal rejection)
    let ax_div_max = eq(
        root.clone(),
        div_s(i32, s(i32, i32::MAX as i128), b.clone()),
    );
    let p_mul =
        Proposition::Conjunction(vec![le(s(i32, 1), b.clone()), le(a.clone(), root.clone())]);
    let g_mul = mle(
        IntegerMathTerm::Multiply(Box::new(mvar(0, i32)), Box::new(mvar(1, i32))),
        mlit_s(i32::MAX as i128),
    );
    let w_mul = IntegerAffineWitness {
        root: root.clone(),
        target: mul_s(i32, a.clone(), b.clone()),
        definition_axioms: vec![0],
        literal_axioms: vec![None],
    };
    verify_and_forge(
        &cs,
        &g_mul,
        std::slice::from_ref(&p_mul),
        std::slice::from_ref(&ax_div_max),
        &node(
            g_mul.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, p_mul.clone())),
                witness: std::sync::Arc::new(w_mul.clone()),
            },
        ),
    );
    let bad_g_mul = mle(
        IntegerMathTerm::Multiply(Box::new(mvar(0, i32)), Box::new(mvar(1, i32))),
        mlit_s(0),
    );
    expect_err(
        &cs,
        &bad_g_mul,
        std::slice::from_ref(&p_mul),
        std::slice::from_ref(&ax_div_max),
        &node(
            bad_g_mul.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, p_mul.clone())),
                witness: std::sync::Arc::new(w_mul),
            },
        ),
    );

    let mut den_i1 = Denotation::new();
    let (a1, b1) = (val(0, i1), val(1, i1));
    let w_i1 = IntegerAffineWitness {
        root: div_s(i1, s(i1, 0), b1.clone()),
        target: mul_s(i1, a1, b1),
        definition_axioms: vec![],
        literal_axioms: vec![],
    };
    let g_i1 = mle(
        IntegerMathTerm::Multiply(Box::new(mvar(0, i1)), Box::new(mvar(1, i1))),
        mlit_s(0),
    );
    let ev_i1 = den_i1.var(0);
    assert!(
        den_i1
            .correlated_multiply_bound_evidence(&Proposition::Truth, ev_i1, &w_i1, &g_i1, &[])
            .unwrap()
            .is_none()
    );

    let ci2 = ctx_int(&[0, 1], i2);
    let (a2, b2) = (val(0, i2), val(1, i2));
    let root2 = div_s(i2, s(i2, 1), b2.clone());
    let p_i2 = Proposition::Conjunction(vec![
        le(s(i2, 1), b2.clone()),
        le(a2.clone(), root2.clone()),
    ]);
    let g_i2 = mle(
        IntegerMathTerm::Multiply(Box::new(mvar(0, i2)), Box::new(mvar(1, i2))),
        mlit_s(1),
    );
    let w_i2 = IntegerAffineWitness {
        root: root2,
        target: mul_s(i2, a2, b2),
        definition_axioms: vec![],
        literal_axioms: vec![],
    };
    verify_and_forge(
        &ci2,
        &g_i2,
        std::slice::from_ref(&p_i2),
        &[],
        &node(
            g_i2.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assume(0, p_i2.clone())),
                witness: std::sync::Arc::new(w_i2),
            },
        ),
    );

    // IntegerSubtractOrder, IntegerAddOrder, IntegerSubtractAntitone + rejections
    let c4 = ctx_int(&[0, 1, 2, 3, 4], i32);
    let (v0, v1, v2, v3, v4) = (
        val(0, i32),
        val(1, i32),
        val(2, i32),
        val(3, i32),
        val(4, i32),
    );
    let (sub_eq, pos_v1, lt_sub) = (
        eq(v2.clone(), sub_s(i32, v0.clone(), v1.clone())),
        lt(s(i32, 0), v1.clone()),
        lt(v2.clone(), v0.clone()),
    );
    verify_and_forge(
        &c4,
        &lt_sub,
        &[sub_eq.clone(), pos_v1.clone()],
        &[],
        &node(
            lt_sub.clone(),
            ProofRule::IntegerSubtractOrder {
                difference: std::sync::Arc::new(assume(0, sub_eq.clone())),
                positive: std::sync::Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );
    expect_err(
        &c4,
        &lt(v0.clone(), v2.clone()),
        &[sub_eq, pos_v1.clone()],
        &[],
        &node(
            lt(v0.clone(), v2.clone()),
            ProofRule::IntegerSubtractOrder {
                difference: std::sync::Arc::new(assume(
                    0,
                    eq(v2.clone(), sub_s(i32, v0.clone(), v1.clone())),
                )),
                positive: std::sync::Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );

    let (add_eq, lt_add) = (
        eq(v2.clone(), add_s(i32, v0.clone(), v1.clone())),
        lt(v0.clone(), v2.clone()),
    );
    verify_and_forge(
        &c4,
        &lt_add,
        &[add_eq.clone(), pos_v1.clone()],
        &[],
        &node(
            lt_add.clone(),
            ProofRule::IntegerAddOrder {
                sum: std::sync::Arc::new(assume(0, add_eq.clone())),
                positive: std::sync::Arc::new(assume(1, pos_v1.clone())),
            },
        ),
    );
    expect_err(
        &c4,
        &lt(v2.clone(), v0.clone()),
        &[add_eq, pos_v1],
        &[],
        &node(
            lt(v2.clone(), v0.clone()),
            ProofRule::IntegerAddOrder {
                sum: std::sync::Arc::new(assume(
                    0,
                    eq(v2.clone(), add_s(i32, v0.clone(), v1.clone())),
                )),
                positive: std::sync::Arc::new(assume(1, lt(s(i32, 0), v1.clone()))),
            },
        ),
    );

    let (sm_eq, lg_eq, ord_v, anti_g) = (
        eq(v2.clone(), sub_s(i32, v0.clone(), v3.clone())),
        eq(v4.clone(), sub_s(i32, v0.clone(), v1.clone())),
        lt(v1.clone(), v3.clone()),
        lt(v2.clone(), v4.clone()),
    );
    verify_and_forge(
        &c4,
        &anti_g,
        &[sm_eq.clone(), lg_eq.clone(), ord_v.clone()],
        &[],
        &node(
            anti_g.clone(),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sm_eq)),
                larger: std::sync::Arc::new(assume(1, lg_eq)),
                order: std::sync::Arc::new(assume(2, ord_v)),
            },
        ),
    );
}

#[test]
fn correlated_forbidden_roots_positive_negative_out_of_interval_and_mutations() {
    let i8 = i8_ty();
    for (mul_k, add_c, lo, hi) in [
        (2i128, 1i128, -5i128, 5i128),
        (-2, 1, -5, 5),
        (1, 10, -5, 5),
    ] {
        let ctx5 = ctx_int(&[0, 1, 2, 3, 4], i8);
        let (r, d_mid, divd, divr, t_mul) =
            (val(0, i8), val(1, i8), val(2, i8), val(3, i8), val(4, i8));
        let axioms = vec![
            eq(d_mid.clone(), add_s(i8, r.clone(), s(i8, 5))),
            eq(divd.clone(), add_s(i8, d_mid.clone(), s(i8, 1))),
            eq(t_mul.clone(), mul_s(i8, r.clone(), s(i8, mul_k))),
            eq(divr.clone(), add_s(i8, t_mul.clone(), s(i8, add_c))),
        ];
        let (lo_p, hi_p) = (le(s(i8, lo), r.clone()), le(r.clone(), s(i8, hi)));
        let assumptions = vec![lo_p.clone(), hi_p.clone()];
        let goal = Proposition::Disjunction(vec![
            le(divr.clone(), s(i8, -2)),
            le(s(i8, 1), divr.clone()),
            Proposition::Conjunction(vec![
                le(divr.clone(), s(i8, -1)),
                le(s(i8, -127), divd.clone()),
            ]),
        ]);
        let witness = IntegerCorrelatedForbiddenRootWitness {
            dividend: CorrelatedAffineBranchWitness {
                root: r.clone(),
                target: divd.clone(),
                steps: vec![
                    CorrelatedAffineStepWitness {
                        definition_axiom: 0,
                        literal_axiom: None,
                    },
                    CorrelatedAffineStepWitness {
                        definition_axiom: 1,
                        literal_axiom: None,
                    },
                ],
            },
            divisor: CorrelatedAffineBranchWitness {
                root: r.clone(),
                target: divr.clone(),
                steps: vec![
                    CorrelatedAffineStepWitness {
                        definition_axiom: 2,
                        literal_axiom: None,
                    },
                    CorrelatedAffineStepWitness {
                        definition_axiom: 3,
                        literal_axiom: None,
                    },
                ],
            },
            definition_axiom_count: 4,
            lower_bound_axiom: 4,
            upper_bound_axiom: 5,
            conclusion: Proposition::Conjunction(vec![lo_p, hi_p]),
        };
        let parameters = [vid(0)];
        let proof = node(
            goal.clone(),
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: std::sync::Arc::new(witness.clone()),
            },
        );
        let mut d = verify_bounded_proof_evidence_with_machine_parameters(
            &ctx5,
            &goal,
            &assumptions,
            &axioms,
            &parameters,
            &proof,
            &mut budget(),
            false,
        )
        .expect("correlated forbidden roots accepted");
        let _ = forge_term_and_assert_rejected(&mut d);

        let bad_goal = Proposition::Disjunction(vec![
            le(divr.clone(), s(i8, -2)),
            le(s(i8, 1), divr.clone()),
            Proposition::Conjunction(vec![
                le(divr.clone(), s(i8, -1)),
                le(s(i8, -126), divd.clone()),
            ]),
        ]);
        assert!(
            verify_bounded_proof_evidence_with_machine_parameters(
                &ctx5,
                &bad_goal,
                &assumptions,
                &axioms,
                &parameters,
                &node(
                    bad_goal.clone(),
                    ProofRule::IntegerCorrelatedForbiddenRoots {
                        witness: std::sync::Arc::new(witness)
                    }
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
    let x = arena.insert(Term::Variable(1));
    let y = arena.insert(Term::Variable(0));
    let path = arena.insert(Term::Id {
        ty: int,
        left: x,
        right: y,
    });
    let under_p = shift(&mut arena, path, 0, 1);
    let under_pq = shift(&mut arena, path, 0, 2);
    let equal = arena.insert(Term::Id {
        ty: under_pq,
        left: x,
        right: y,
    });
    let mut statement = equal;
    for domain in [under_p, path, int, int] {
        statement = arena.insert(Term::Pi {
            domain,
            codomain: statement,
        });
    }
    let mut budget = Budget::new(250_000);
    let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
    let context = Context::empty().with_signature(signature.clone());
    check_type(&mut arena, &context, term, statement, &mut budget).unwrap();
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
    let mut declarations = vec![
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
    arena = legacy.arena;
    declarations = legacy.declarations;
    assert!(SourceIntegerTheory::resume(&mut arena, &mut declarations, positions).is_err());
    assert!(SourceIntegerTheory::set_proof(&mut arena, &declarations, carrier).is_none());
}

#[test]
fn source_content_and_source_integer_theories() {
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut ct = SourceContentTheory::new(&mut arena, &mut decls);
    let p0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let p1 = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let c_is0 = ct
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::IntervalSet,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_is0_again = ct
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::IntervalSet,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_cq0 = ct
        .carrier(
            &mut arena,
            &mut decls,
            ContentAlgebraKind::Quantity,
            p0,
            Level::Constant(0),
        )
        .unwrap();
    let c_is1 = ct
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

    // SourceIntegerTheory: VectorStep budget bound (Total <= 10 * Length) + safety roster
    let mut arena = TermArena::new();
    let mut decls = Vec::new();
    let mut theory = SourceIntegerTheory::new(&mut arena, &mut decls).unwrap();
    let v = theory.vocabulary();
    let int = arena.insert(Term::Constant {
        declaration: v.carrier,
        levels: Vec::new(),
    });
    let add_h = arena.insert(Term::Constant {
        declaration: v.add,
        levels: Vec::new(),
    });
    let mul_h = arena.insert(Term::Constant {
        declaration: v.multiply,
        levels: Vec::new(),
    });
    let le_h = arena.insert(Term::Constant {
        declaration: v.less_or_equal,
        levels: Vec::new(),
    });
    let lt_h = arena.insert(Term::Constant {
        declaration: v.less_than,
        levels: Vec::new(),
    });
    let decl_int = |a: &mut TermArena, ds: &mut Vec<Declaration>| {
        let p = ds.len() as u32;
        ds.push(Declaration::assumption(0, int));
        a.insert(Term::Constant {
            declaration: p,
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
    for &a in assumptions.iter().rev() {
        expected = arena.insert(Term::Pi {
            domain: a,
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
    let mut roster: Vec<u32> = theory.source_safety_roster();
    roster.sort_unstable();
    for d in proof_evidence_assumption_closure(&arena, &evidence) {
        assert!(
            roster.binary_search(&d).is_ok() || (first_input..after_inputs).contains(&d),
            "unexpected assumption {d}"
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
    for g in [goal, tighter] {
        assert!(
            !decls
                .iter()
                .any(|d| d.body.is_none() && arena.structurally_equal(d.ty, g))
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
    let evidence_c = MathematicalProofEvidence {
        signature: decls.clone(),
        level_arity: 0,
        context: Vec::new(),
        term: pr_closed,
        expected: eq_23_5,
    };
    verify_mathematical_proof_evidence(&mut arena, &evidence_c, &mut budget()).unwrap();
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

    // Resume reuses vocabulary & proves goals; refuses swapped/shifted/truncated records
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
    let mut trunc = decls[..5].to_vec();
    assert!(SourceIntegerTheory::resume(&mut arena, &mut trunc, saved).is_err());

    // Part <= sum when other part >= 0 (both sides), and fails without non-negativity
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

    // Dependent Sigma premise explicitly refused as Unsupported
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
    let u8 = u8_ty();
    let context = ctx_int(&[0, 1, 2], u8);
    let (x, y, z) = (val(0, u8), val(1, u8), val(2, u8));
    let (p, q, r) = (
        le(x.clone(), y.clone()),
        le(y.clone(), z.clone()),
        le(x.clone(), z.clone()),
    );

    let conv_cases: Vec<(Proposition, Proposition)> = vec![
        (
            Proposition::Conjunction(vec![p.clone(), q.clone()]),
            Proposition::Conjunction(vec![q.clone(), p.clone()]),
        ),
        (
            Proposition::Conjunction(vec![p.clone(), q.clone()]),
            Proposition::Conjunction(vec![p.clone(), p.clone(), q.clone()]),
        ),
        (
            Proposition::Conjunction(vec![
                Proposition::Conjunction(vec![p.clone(), q.clone()]),
                r.clone(),
            ]),
            Proposition::Conjunction(vec![p.clone(), q.clone(), r.clone()]),
        ),
        (
            Proposition::Conjunction(vec![Proposition::Truth, p.clone()]),
            p.clone(),
        ),
        (
            p.clone(),
            Proposition::Conjunction(vec![p.clone(), Proposition::Truth]),
        ),
        (
            Proposition::Disjunction(vec![p.clone(), q.clone()]),
            Proposition::Disjunction(vec![q.clone(), p.clone()]),
        ),
        (
            Proposition::Disjunction(vec![Proposition::Falsehood, p.clone()]),
            p.clone(),
        ),
        (
            p.clone(),
            Proposition::Disjunction(vec![p.clone(), Proposition::Falsehood]),
        ),
        (
            imp(
                Proposition::Conjunction(vec![p.clone(), q.clone()]),
                r.clone(),
            ),
            imp(
                Proposition::Conjunction(vec![q.clone(), p.clone()]),
                r.clone(),
            ),
        ),
        (
            Proposition::Disjunction(vec![eq(x.clone(), y.clone()), r.clone()]),
            Proposition::Disjunction(vec![eq(y.clone(), x.clone()), r.clone()]),
        ),
        (
            Proposition::Conjunction(vec![eq(x.clone(), y.clone()), r.clone()]),
            Proposition::Conjunction(vec![eq(y.clone(), x.clone()), r.clone()]),
        ),
        (
            Proposition::Disjunction(vec![lt(u(u8, 5), u(u8, 2)), p.clone()]),
            p.clone(),
        ),
        (
            Proposition::Conjunction(vec![Proposition::Falsehood, p.clone()]),
            Proposition::Falsehood,
        ),
        (
            Proposition::Conjunction(vec![eq(u(u8, 3), u(u8, 3)), p.clone()]),
            p.clone(),
        ),
    ];
    for (prem, goal) in conv_cases {
        let pr = node(
            goal.clone(),
            ProofRule::PredicateDenotation {
                premise: std::sync::Arc::new(assume(0, prem.clone())),
            },
        );
        if goal == Proposition::Falsehood {
            let mut d = verify_ok(&context, &goal, std::slice::from_ref(&prem), &[], &pr);
            let _ = forge_term_and_assert_rejected(&mut d);
        } else {
            let d = verify_and_forge(&context, &goal, std::slice::from_ref(&prem), &[], &pr);
            assert_rechecks_and_rejects_forge(&d);
        }
    }

    let bad_p = Proposition::Conjunction(vec![eq(x.clone(), y.clone()), r.clone()]);
    let bad_g = Proposition::Conjunction(vec![eq(x.clone(), z.clone()), r.clone()]);
    expect_err(
        &context,
        &bad_g,
        std::slice::from_ref(&bad_p),
        &[],
        &node(
            bad_g.clone(),
            ProofRule::PredicateDenotation {
                premise: std::sync::Arc::new(assume(0, bad_p.clone())),
            },
        ),
    );

    // Disjunction intro/elim + 64-member disjunction tags
    let disj = Proposition::Disjunction(vec![p.clone(), q.clone(), r.clone()]);
    let intro = node(
        disj.clone(),
        ProofRule::DisjunctionIntroduction {
            disjunct: std::sync::Arc::new(assume(0, q.clone())),
            index: 1,
        },
    );
    verify_and_forge(&context, &disj, std::slice::from_ref(&q), &[], &intro);
    let elim = node(
        disj.clone(),
        ProofRule::DisjunctionElimination {
            disjunction: std::sync::Arc::new(assume(0, disj.clone())),
            branches: vec![
                std::sync::Arc::new(node(
                    disj.clone(),
                    ProofRule::DisjunctionIntroduction {
                        disjunct: std::sync::Arc::new(assume(1, p.clone())),
                        index: 0,
                    },
                )),
                std::sync::Arc::new(node(
                    disj.clone(),
                    ProofRule::DisjunctionIntroduction {
                        disjunct: std::sync::Arc::new(assume(1, q.clone())),
                        index: 1,
                    },
                )),
                std::sync::Arc::new(node(
                    disj.clone(),
                    ProofRule::DisjunctionIntroduction {
                        disjunct: std::sync::Arc::new(assume(1, r.clone())),
                        index: 2,
                    },
                )),
            ],
        },
    );
    verify_and_forge(&context, &disj, std::slice::from_ref(&disj), &[], &elim);

    let many: Vec<Proposition> = (0..64u128).map(|i| le(x.clone(), u(u8, i))).collect();
    let wide_disj = Proposition::Disjunction(many.clone());
    for disjunct_index in [0usize, 31, 63] {
        let pr = node(
            wide_disj.clone(),
            ProofRule::DisjunctionIntroduction {
                disjunct: std::sync::Arc::new(assume(0, many[disjunct_index].clone())),
                index: disjunct_index,
            },
        );
        verify_ok(
            &context,
            &wide_disj,
            std::slice::from_ref(&many[disjunct_index]),
            &[],
            &pr,
        );
    }

    // Content conservation transitivity (IdElim), reflexivity (Refl), & rejection
    let root = PlaceId::new(1).unwrap();
    let c_ctx = PropositionContext::from_value_types_and_places(
        [],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let alg = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "items".into(),
    };
    let cterm = |field: &str| ContentTerm::Projection {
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
    let cons = |l: &str, r: &str| {
        Proposition::ContentConservation(ContentConservation::new(alg.clone(), cterm(l), cterm(r)))
    };
    for (a, b, c, signature_len) in [
        (("a", "b"), ("b", "c"), ("a", "c"), 5),
        (("a", "c"), ("b", "c"), ("a", "b"), 5),
        (("b", "c"), ("a", "b"), ("a", "c"), 5),
        (("a", "b"), ("a", "b"), ("a", "a"), 4),
        (("a", "b"), ("a", "b"), ("b", "b"), 4),
    ] {
        let (p1, p2, g) = (cons(a.0, a.1), cons(b.0, b.1), cons(c.0, c.1));
        let pr = node(
            g.clone(),
            ProofRule::EqualityTransitivity {
                left_equals_middle: std::sync::Arc::new(sax(0, p1.clone())),
                middle_equals_right: std::sync::Arc::new(sax(1, p2.clone())),
            },
        );
        let d = verify_and_forge(&c_ctx, &g, &[], &[p1, p2], &pr);
        assert_eq!(d.proof_evidence.signature.len(), signature_len);
        assert!(matches!(
            d.arena.get(d.proof_evidence.term),
            Term::IdElim { .. }
        ));
    }
    let cc00 = cons("a", "a");
    let d_refl = verify_and_forge(
        &c_ctx,
        &cc00,
        &[],
        &[],
        &prim(PrimitiveJudgment::ReflexiveEquality, cc00.clone()),
    );
    assert!(matches!(
        d_refl.arena.get(d_refl.proof_evidence.term),
        Term::Refl { .. }
    ));
    let (p_ab, g_ac) = (cons("a", "b"), cons("a", "c"));
    expect_err(
        &c_ctx,
        &g_ac,
        &[],
        &[p_ab.clone(), cc00.clone()],
        &node(
            g_ac.clone(),
            ProofRule::EqualityTransitivity {
                left_equals_middle: std::sync::Arc::new(sax(0, p_ab)),
                middle_equals_right: std::sync::Arc::new(sax(1, cc00)),
            },
        ),
    );
}

// ------------------------------------------------------------------------
// 8. Default-stack depth/width, scope restoration, budget & logical table
// ------------------------------------------------------------------------

#[test]
fn default_stack_depth_width_scope_restoration_and_logical_table_invariants() {
    let u8 = u8_ty();
    std::thread::spawn(move || {
        let context = ctx_int(&[0, 1], u8);
        let atom = le(val(0, u8), val(1, u8));
        let mut nested = atom.clone();
        for _ in 0..8192 {
            nested = imp(atom.clone(), nested);
        }
        let mut denominator = Denotation::new();
        let t1 = denominator.denote(&nested).unwrap();
        let t2 = denominator.denote(&nested).unwrap();
        assert_eq!(t1, t2);

        let wide = Proposition::Conjunction(vec![atom.clone(); 16_384]);
        let mut den_w = Denotation::new();
        assert!(den_w.denote(&wide).is_ok());

        let mut true_chain = Proposition::Truth;
        for _ in 0..8192 {
            true_chain = imp(atom.clone(), true_chain);
        }
        let t_ty = den_w.denote(&true_chain).unwrap();
        assert!(den_w.closed_inhabitant(t_ty).unwrap().is_some());
        let mut false_chain = Proposition::Falsehood;
        for _ in 0..8192 {
            false_chain = imp(atom.clone(), false_chain);
        }
        let f_ty = den_w.denote(&false_chain).unwrap();
        assert!(den_w.closed_inhabitant(f_ty).unwrap().is_none());

        let mut false_conj = Proposition::Falsehood;
        for _ in 0..8192 {
            false_conj = Proposition::Conjunction(vec![atom.clone(), false_conj]);
        }
        let (fc_ty, g_ty, ev) = (
            den_w.denote(&false_conj).unwrap(),
            den_w.denote(&atom).unwrap(),
            den_w.var(0),
        );
        assert!(den_w.oriented_evidence(fc_ty, g_ty, ev).unwrap().is_some());

        for valid in [true, false] {
            let mut pnode = prim(
                PrimitiveJudgment::Truth,
                if valid {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                },
            );
            for _ in 0..4096 {
                pnode = node(
                    Proposition::Truth,
                    ProofRule::PredicateDenotation {
                        premise: std::sync::Arc::new(pnode),
                    },
                );
            }
            let verify_bounded_proof_evidence_result = verify_bounded_proof_evidence(
                &PropositionContext::default(),
                &Proposition::Truth,
                &[],
                &[],
                &pnode,
                &mut budget(),
            );
            if valid {
                verify_bounded_proof_evidence_result.expect("4096-deep valid chain passes");
            } else {
                assert!(verify_bounded_proof_evidence_result.is_err());
            }
        }
        let _ = context;
    })
    .join()
    .expect("default-stack thread succeeded");

    // Shared allowance across failed alternatives (allowance in 0..=3)
    let mut denominator = Denotation::new();
    let a = denominator.denote(&le(val(0, u8), val(1, u8))).unwrap();
    let b = denominator.denote(&le(val(1, u8), val(0, u8))).unwrap();
    let conj = denominator.sigma(a, a);
    let ev = denominator.var(0);
    for allow in 0..=3u64 {
        let mut rem = allow;
        assert!(
            denominator
                .oriented_coercion(conj, b, ev, &mut rem)
                .unwrap()
                .is_none()
        );
        assert!(rem <= allow);
    }

    // Scope restoration after scope errors
    let context = ctx_int(&[0, 1], u8);
    let (p, q) = (le(val(0, u8), val(1, u8)), le(val(1, u8), val(0, u8)));
    let mut elab = Elaboration::new(
        Denotation::new(),
        &context,
        &p,
        std::slice::from_ref(&p),
        &[],
        &[],
        false,
    )
    .unwrap();
    let bad_imp = node(
        imp(q.clone(), q.clone()),
        ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(assume(99, q.clone())),
        },
    );
    assert!(elab.node(&bad_imp).is_err());
    assert_eq!(
        (
            elab.depth,
            elab.local_roster.len(),
            elab.local_positions.len()
        ),
        (1, 0, 0)
    );
    assert!(elab.node(&assume(0, p.clone())).is_ok());

    // Logical table: distinct syntax with equal leaf denotations, arity errors, & occurs_free overflow
    let mut den2 = Denotation::new();
    let (t_f, t_m) = (
        den2.denote(&eq(val(0, u8), val(1, u8))).unwrap(),
        den2.denote(&meq(mvar(0, u8), mvar(1, u8))).unwrap(),
    );
    assert_eq!(t_f, t_m);
    assert!(
        den2.denote(&Proposition::Conjunction(vec![p.clone()]))
            .is_err()
    );
    assert!(
        den2.denote(&Proposition::Disjunction(vec![p.clone()]))
            .is_err()
    );
    let v_max = den2.var(u32::MAX);
    assert!(den2.occurs_free(v_max, u32::MAX));
    assert!(!den2.occurs_free(v_max, 0));
    let dom = den2.two;
    let v0 = den2.var(0);
    let dep_cod = den2.id(dom, v0, den2.two_zero);
    let dep_signature = den2.sigma(dom, dep_cod);
    assert!(den2.closed_inhabitant(dep_signature).unwrap().is_none());
    let (z_id, o_id) = (
        den2.id(dom, den2.two_zero, den2.two_zero),
        den2.id(dom, den2.two_one, den2.two_one),
    );
    let sum_tt = den2.tagged_sum(z_id, o_id);
    let inh = den2
        .closed_inhabitant(sum_tt)
        .unwrap()
        .expect("inhabited sum");
    assert!(
        matches!(den2.arena.get(inh), Term::Pair { first, .. } if den2.arena.get(first) == Term::TwoZero)
    );
}

#[test]
fn retired_integer_order_multiply_pow2_and_discreteness_rules_have_zero_rule_instances() {
    let u8 = u8_ty();
    let i32_t = i32_ty();
    let context = ctx_int(&[0, 1, 2, 3], i32_t);
    let (a, b, c, r) = (val(0, i32_t), val(1, i32_t), val(2, i32_t), val(3, i32_t));
    let (ma, mb, mc) = (mvar(0, i32_t), mvar(1, i32_t), mvar(2, i32_t));
    let mlit = |v: i128| IntegerMathTerm::literal(IntegerValue::Signed(v));

    // 1. IntegerMultiplyOrder (left and right): only the three integer variables
    //    (a, b, c) appear in the assumption closure — zero rule_instance or law axioms.
    let nonneg_c = mle(mlit(0), mc.clone());
    let a_le_b = mle(ma.clone(), mb.clone());
    let mul_right_goal = mle(
        IntegerMathTerm::Multiply(Box::new(ma.clone()), Box::new(mc.clone())),
        IntegerMathTerm::Multiply(Box::new(mb.clone()), Box::new(mc.clone())),
    );
    let mul_right = verify_and_forge(
        &context,
        &mul_right_goal,
        &[nonneg_c.clone(), a_le_b.clone()],
        &[],
        &node(
            mul_right_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_c.clone())),
                relation: std::sync::Arc::new(assume(1, a_le_b.clone())),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&mul_right.arena, &mul_right.proof_evidence).len(),
        3,
        "right IntegerMultiplyOrder must use only the 3 integer variables as assumptions"
    );

    let mul_left_goal = mle(
        IntegerMathTerm::Multiply(Box::new(mc.clone()), Box::new(ma.clone())),
        IntegerMathTerm::Multiply(Box::new(mc.clone()), Box::new(mb.clone())),
    );
    let mul_left = verify_and_forge(
        &context,
        &mul_left_goal,
        &[nonneg_c.clone(), a_le_b.clone()],
        &[],
        &node(
            mul_left_goal.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, nonneg_c.clone())),
                relation: std::sync::Arc::new(assume(1, a_le_b.clone())),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&mul_left.arena, &mul_left.proof_evidence).len(),
        3,
        "left IntegerMultiplyOrder must use only the 3 integer variables as assumptions"
    );
    // Negative twin: reversed product order rejected.
    let bad_mul = mle(
        IntegerMathTerm::Multiply(Box::new(mb.clone()), Box::new(mc.clone())),
        IntegerMathTerm::Multiply(Box::new(ma.clone()), Box::new(mc.clone())),
    );
    expect_err(
        &context,
        &bad_mul,
        &[nonneg_c, a_le_b],
        &[],
        &node(
            bad_mul.clone(),
            ProofRule::IntegerMultiplyOrder {
                nonnegative: std::sync::Arc::new(assume(0, mle(mlit(0), mc.clone()))),
                relation: std::sync::Arc::new(assume(1, mle(ma.clone(), mb.clone()))),
            },
        ),
    );

    // 2. IntegerPowerOfTwoOrder (open and closed): zero rule_instance / law axioms.
    let pow2 = |e: IntegerMathTerm| IntegerMathTerm::ShiftLeft {
        value: Box::new(mlit(1)),
        count: Box::new(e),
    };
    let exp_prem = mle(mlit(3), ma.clone());
    let pow_goal = mle(pow2(mlit(3)), pow2(ma.clone()));
    let d_pow = verify_and_forge(
        &context,
        &pow_goal,
        std::slice::from_ref(&exp_prem),
        &[],
        &node(
            pow_goal.clone(),
            ProofRule::IntegerPowerOfTwoOrder {
                order: std::sync::Arc::new(assume(0, exp_prem.clone())),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_pow.arena, &d_pow.proof_evidence).len(),
        1,
        "open IntegerPowerOfTwoOrder must use only the exponent variable as an assumption"
    );

    let closed_exp_prem = mle(mlit(2), mlit(5));
    let closed_pow_goal = mle(pow2(mlit(2)), pow2(mlit(5)));
    let d_pow_closed = verify_and_forge(
        &PropositionContext::default(),
        &closed_pow_goal,
        std::slice::from_ref(&closed_exp_prem),
        &[],
        &node(
            closed_pow_goal.clone(),
            ProofRule::IntegerPowerOfTwoOrder {
                order: std::sync::Arc::new(assume(0, closed_exp_prem.clone())),
            },
        ),
    );
    assert!(
        proof_evidence_assumption_closure(&d_pow_closed.arena, &d_pow_closed.proof_evidence)
            .is_empty(),
        "closed IntegerPowerOfTwoOrder must have empty assumption closure"
    );
    // Negative twin: negative low exponent rejected.
    let neg_exp = mle(mlit(-1), ma.clone());
    let neg_pow_goal = mle(pow2(mlit(-1)), pow2(ma.clone()));
    expect_err(
        &context,
        &neg_pow_goal,
        std::slice::from_ref(&neg_exp),
        &[],
        &node(
            neg_pow_goal.clone(),
            ProofRule::IntegerPowerOfTwoOrder {
                order: std::sync::Arc::new(assume(0, neg_exp.clone())),
            },
        ),
    );

    // 3. Open IntegerOrderDiscreteness (`a < b |- a + 1 <= b`): only a and b assumed.
    let a_lt_b = mlt(ma.clone(), mb.clone());
    let disc_goal = mle(
        IntegerMathTerm::Add(Box::new(ma.clone()), Box::new(mlit(1))),
        mb.clone(),
    );
    let d_disc = verify_and_forge(
        &context,
        &disc_goal,
        std::slice::from_ref(&a_lt_b),
        &[],
        &node(
            disc_goal.clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: std::sync::Arc::new(assume(0, a_lt_b.clone())),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_disc.arena, &d_disc.proof_evidence).len(),
        2,
        "open IntegerOrderDiscreteness must use only a and b as assumptions"
    );
    // Negative twin: `a < b |- a + 2 <= b` rejected.
    let bad_disc = mle(
        IntegerMathTerm::Add(Box::new(ma.clone()), Box::new(mlit(2))),
        mb.clone(),
    );
    expect_err(
        &context,
        &bad_disc,
        std::slice::from_ref(&a_lt_b),
        &[],
        &node(
            bad_disc.clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: std::sync::Arc::new(assume(0, a_lt_b.clone())),
            },
        ),
    );

    // 4. IntegerAddOrder (open and closed): zero rule_instance / law axioms.
    let add_def = eq(
        r.clone(),
        ScalarTerm::exact_integer_add(i32_t, a.clone(), b.clone()).unwrap(),
    );
    let pos_b = lt(s(i32_t, 0), b.clone());
    let add_ord_goal = lt(a.clone(), r.clone());
    let d_add = verify_and_forge(
        &context,
        &add_ord_goal,
        &[add_def.clone(), pos_b.clone()],
        &[],
        &node(
            add_ord_goal.clone(),
            ProofRule::IntegerAddOrder {
                sum: std::sync::Arc::new(assume(0, add_def)),
                positive: std::sync::Arc::new(assume(1, pos_b)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_add.arena, &d_add.proof_evidence).len(),
        3,
        "open IntegerAddOrder must use only a, b, and r as assumptions"
    );
    let u8_ctx = ctx_int(&[0], u8);
    let r8 = val(0, u8);
    let closed_add_def = eq(
        r8.clone(),
        ScalarTerm::exact_integer_add(u8, u(u8, 2), u(u8, 3)).unwrap(),
    );
    let closed_pos = lt(u(u8, 0), u(u8, 3));
    let closed_add_goal = lt(u(u8, 2), r8.clone());
    let d_add_closed = verify_and_forge(
        &u8_ctx,
        &closed_add_goal,
        &[closed_add_def.clone(), closed_pos.clone()],
        &[],
        &node(
            closed_add_goal.clone(),
            ProofRule::IntegerAddOrder {
                sum: std::sync::Arc::new(assume(0, closed_add_def)),
                positive: std::sync::Arc::new(assume(1, closed_pos)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_add_closed.arena, &d_add_closed.proof_evidence).len(),
        1,
        "closed IntegerAddOrder must use only r as an assumption"
    );

    // 5. IntegerLessOrEqualTransitivity, IntegerStrictOrderTransitivity,
    //    IntegerOrderAntisymmetry, and IntegerOrderSubstitution: zero law axioms.
    let le_ab = le(a.clone(), b.clone());
    let le_bc = le(b.clone(), c.clone());
    let le_ac = le(a.clone(), c.clone());
    let d_le_tr = verify_and_forge(
        &context,
        &le_ac,
        &[le_ab.clone(), le_bc.clone()],
        &[],
        &node(
            le_ac.clone(),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: std::sync::Arc::new(assume(0, le_ab.clone())),
                middle_less_or_equal_right: std::sync::Arc::new(assume(1, le_bc)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_le_tr.arena, &d_le_tr.proof_evidence).len(),
        3
    );

    let lt_ab = lt(a.clone(), b.clone());
    let lt_bc = lt(b.clone(), c.clone());
    let lt_ac = lt(a.clone(), c.clone());
    let d_lt_tr = verify_and_forge(
        &context,
        &lt_ac,
        &[lt_ab.clone(), lt_bc.clone()],
        &[],
        &node(
            lt_ac.clone(),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: std::sync::Arc::new(assume(0, lt_ab)),
                middle_to_right: std::sync::Arc::new(assume(1, lt_bc)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_lt_tr.arena, &d_lt_tr.proof_evidence).len(),
        3
    );

    let le_ba = le(b.clone(), a.clone());
    let eq_ab = eq(a.clone(), b.clone());
    let d_anti = verify_and_forge(
        &context,
        &eq_ab,
        &[le_ab.clone(), le_ba.clone()],
        &[],
        &node(
            eq_ab.clone(),
            ProofRule::IntegerOrderAntisymmetry {
                forward: std::sync::Arc::new(assume(0, le_ab)),
                backward: std::sync::Arc::new(assume(1, le_ba)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_anti.arena, &d_anti.proof_evidence).len(),
        2
    );

    let eq_bc = eq(b.clone(), c.clone());
    let d_sub = verify_and_forge(
        &context,
        &le_ac,
        &[le(a.clone(), b.clone()), eq_bc.clone()],
        &[],
        &node(
            le_ac.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(assume(0, le(a, b))),
                equality: std::sync::Arc::new(assume(1, eq_bc)),
                endpoint: 1,
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_sub.arena, &d_sub.proof_evidence).len(),
        3
    );
}

#[test]
fn unsigned_saturating_subtraction_antitone_derives_without_rule_axioms() {
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let v = |id: u64| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty));
    let (s, l, m1, m2, b1, b2) = (v(1), v(2), v(3), v(4), v(5), v(6));
    let context = PropositionContext::from_value_types(
        (1..=6).map(|id| (ValueId::new(id).unwrap(), ScalarType::Integer(u32_ty))),
    )
    .unwrap();
    let sat_sub = |left: &ScalarTerm, right: &ScalarTerm| ScalarTerm::SaturatingIntegerSubtract {
        scalar_type: u32_ty,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let exact_sub = |left: &ScalarTerm, right: &ScalarTerm| ScalarTerm::ExactIntegerSubtract {
        scalar_type: u32_ty,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let sat_after = eq(s.clone(), sat_sub(&m1, &b1));
    let sat_before = eq(l.clone(), sat_sub(&m2, &b2));
    let exact_after = eq(s.clone(), exact_sub(&m1, &b1));
    let exact_before = eq(l.clone(), exact_sub(&m2, &b2));

    // 1. (sat, sat) non-strict: m1 <= m2 && b2 <= b1 |- s <= l
    let ord_le =
        Proposition::Conjunction(vec![le(m1.clone(), m2.clone()), le(b2.clone(), b1.clone())]);
    let d_sat_le = verify_and_forge(
        &context,
        &le(s.clone(), l.clone()),
        &[sat_after.clone(), sat_before.clone(), ord_le.clone()],
        &[],
        &node(
            le(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, sat_before.clone())),
                order: std::sync::Arc::new(assume(2, ord_le.clone())),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_sat_le.arena, &d_sat_le.proof_evidence).len(),
        6,
        "sat/sat <= must depend only on the 6 integer variables"
    );

    // 2. (sat, sat) strict via strict minuend: m1 < m2 && b2 <= b1 && b2 < m2 |- s < l
    let ord_lt_m = Proposition::Conjunction(vec![
        lt(m1.clone(), m2.clone()),
        le(b2.clone(), b1.clone()),
        lt(b2.clone(), m2.clone()),
    ]);
    let d_sat_lt_m = verify_and_forge(
        &context,
        &lt(s.clone(), l.clone()),
        &[sat_after.clone(), sat_before.clone(), ord_lt_m.clone()],
        &[],
        &node(
            lt(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, sat_before.clone())),
                order: std::sync::Arc::new(assume(2, ord_lt_m)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_sat_lt_m.arena, &d_sat_lt_m.proof_evidence).len(),
        6
    );

    // 3. (sat, sat) strict via strict subtrahend: m1 <= m2 && b2 < b1 && b2 < m2 |- s < l
    let ord_lt_b = Proposition::Conjunction(vec![
        le(m1.clone(), m2.clone()),
        lt(b2.clone(), b1.clone()),
        lt(b2.clone(), m2.clone()),
    ]);
    let d_sat_lt_b = verify_and_forge(
        &context,
        &lt(s.clone(), l.clone()),
        &[sat_after.clone(), sat_before.clone(), ord_lt_b.clone()],
        &[],
        &node(
            lt(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, sat_before.clone())),
                order: std::sync::Arc::new(assume(2, ord_lt_b)),
            },
        ),
    );
    assert_eq!(
        proof_evidence_assumption_closure(&d_sat_lt_b.arena, &d_sat_lt_b.proof_evidence).len(),
        6
    );

    // 4. (sat, exact) and (exact, sat) non-strict.
    verify_and_forge(
        &context,
        &le(s.clone(), l.clone()),
        &[sat_after.clone(), exact_before.clone(), ord_le.clone()],
        &[],
        &node(
            le(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, exact_before)),
                order: std::sync::Arc::new(assume(2, ord_le.clone())),
            },
        ),
    );
    verify_and_forge(
        &context,
        &le(s.clone(), l.clone()),
        &[exact_after.clone(), sat_before.clone(), ord_le.clone()],
        &[],
        &node(
            le(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, exact_after)),
                larger: std::sync::Arc::new(assume(1, sat_before.clone())),
                order: std::sync::Arc::new(assume(2, ord_le.clone())),
            },
        ),
    );

    // 5. (sat, reflexive): s = m1 -_sat b1, m2 = m2, m1 <= m2 && 0 <= b1 |- s <= m2
    let zero_u32 = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0)).unwrap();
    let refl_m2 = eq(m2.clone(), m2.clone());
    let ord_refl =
        Proposition::Conjunction(vec![le(m1.clone(), m2.clone()), le(zero_u32, b1.clone())]);
    verify_and_forge(
        &context,
        &le(s.clone(), m2.clone()),
        &[sat_after.clone(), refl_m2.clone(), ord_refl.clone()],
        &[],
        &node(
            le(s.clone(), m2.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, refl_m2)),
                order: std::sync::Arc::new(assume(2, ord_refl)),
            },
        ),
    );

    // 5b. (sat, reflexive literal): s = m1 -_sat b1, MAX = MAX, m1 <= MAX && 0 <= b1 |- s <= MAX
    let max_u32 =
        ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(u128::from(u32::MAX))).unwrap();
    let refl_max = eq(max_u32.clone(), max_u32.clone());
    let zero_u32_lit = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0)).unwrap();
    let ord_refl_max = Proposition::Conjunction(vec![
        le(m1.clone(), max_u32.clone()),
        le(zero_u32_lit, b1.clone()),
    ]);
    verify_and_forge(
        &context,
        &le(s.clone(), max_u32.clone()),
        &[sat_after.clone(), refl_max.clone(), ord_refl_max.clone()],
        &[],
        &node(
            le(s.clone(), max_u32),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, refl_max)),
                order: std::sync::Arc::new(assume(2, ord_refl_max)),
            },
        ),
    );

    // 6. Negative twin: strict `<` without `b2 < m2` (zero plateau) is rejected.
    let ord_no_pos = Proposition::Conjunction(vec![lt(m1, m2), le(b2, b1)]);
    expect_err(
        &context,
        &lt(s.clone(), l.clone()),
        &[sat_after.clone(), sat_before.clone(), ord_no_pos.clone()],
        &[],
        &node(
            lt(s.clone(), l.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after.clone())),
                larger: std::sync::Arc::new(assume(1, sat_before.clone())),
                order: std::sync::Arc::new(assume(2, ord_no_pos)),
            },
        ),
    );

    // 7. Negative twin: reversed conclusion `l <= s` is rejected.
    expect_err(
        &context,
        &le(l.clone(), s.clone()),
        &[sat_after.clone(), sat_before.clone(), ord_le.clone()],
        &[],
        &node(
            le(l, s.clone()),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_after)),
                larger: std::sync::Arc::new(assume(1, sat_before)),
                order: std::sync::Arc::new(assume(2, ord_le)),
            },
        ),
    );

    // 8. Negative twin: `(sat, exact)` with an unclamped expression as `larger`
    // (`0 - 1 == -1`) cannot conclude `0 <= 0 - 1` by forging a carrier bound.
    let zero = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(0)).unwrap();
    let one = ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(1)).unwrap();
    let neg_one = exact_sub(&zero, &one);
    let sat_zero = eq(zero.clone(), sat_sub(&zero, &one));
    let exact_neg_one = eq(neg_one.clone(), neg_one.clone());
    let ord_trivial =
        Proposition::Conjunction(vec![le(zero.clone(), zero.clone()), le(one.clone(), one)]);
    let unsound_goal = le(zero, neg_one);
    expect_err(
        &context,
        &unsound_goal,
        &[sat_zero.clone(), exact_neg_one.clone(), ord_trivial.clone()],
        &[],
        &node(
            unsound_goal.clone(),
            ProofRule::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(assume(0, sat_zero)),
                larger: std::sync::Arc::new(assume(1, exact_neg_one)),
                order: std::sync::Arc::new(assume(2, ord_trivial)),
            },
        ),
    );
    let _ = s;
}

#[test]
fn closed_exact_shift_left_large_counts_pass_kernel_budget() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let context = PropositionContext::default();
    for (ty, val, count, max_val) in [
        (u64_ty, 1u128, 8u128, u64::MAX as u128),
        (u64_ty, 0u128, 8u128, u64::MAX as u128),
        (u64_ty, 4u128, 8u128, u64::MAX as u128),
        (u64_ty, 1u128, 15u128, u64::MAX as u128),
        (u64_ty, 1u128, 63u128, u64::MAX as u128),
        (u32_ty, 30u128, 16u128, u32::MAX as u128),
    ] {
        let expression = ScalarTerm::ExactIntegerShiftLeft {
            value_type: ty,
            count_type: ty,
            value: Box::new(ScalarTerm::integer(ty, IntegerValue::Unsigned(val)).unwrap()),
            count: Box::new(ScalarTerm::integer(ty, IntegerValue::Unsigned(count)).unwrap()),
        };
        let bound = ScalarTerm::integer(ty, IntegerValue::Unsigned(max_val)).unwrap();
        let goal = le(expression.clone(), bound.clone());
        let lifted = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::ShiftLeft {
                value: Box::new(mlit_u(val)),
                count: Box::new(mlit_u(count)),
            },
            mlit_u(max_val),
        );
        let closed_lifted = node(
            lifted,
            ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        );
        let proof = node(
            goal.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: std::sync::Arc::new(closed_lifted),
                equality: std::sync::Arc::new(node(
                    meq(mlit_u(max_val), mlit_u(max_val)),
                    ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                )),
                endpoint: 1,
            },
        );
        crate::accept_proof_evidence(&context, &goal, &[], &[], &proof)
            .unwrap_or_else(|e| panic!("failed for ({val} << {count}): {e:?}"));
    }
}

#[test]
fn mixed_width_shift_transport_checks_the_count_and_representability() {
    let value_type = u32_ty();
    let count_type = u8_ty();
    let context = ctx_of(&[
        (0, ScalarType::Integer(value_type)),
        (1, ScalarType::Integer(count_type)),
    ]);
    let maximum = u128::from(u32::MAX);
    let fits = |value, count| {
        mle(
            IntegerMathTerm::ShiftLeft {
                value: Box::new(value),
                count: Box::new(count),
            },
            mlit_u(maximum),
        )
    };
    let goal = fits(mvar(0, value_type), mvar(1, count_type));
    let check = |value, count, premise_count, expected: bool| {
        let axioms = [
            eq(val(0, value_type), u(value_type, value)),
            eq(val(1, count_type), u(count_type, count)),
        ];
        let proof = node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: std::sync::Arc::new(prim(
                    PrimitiveJudgment::ClosedIntegerRelation,
                    fits(mlit_u(value), mlit_u(premise_count)),
                )),
                equalities: vec![
                    std::sync::Arc::new(sax(0, axioms[0].clone())),
                    std::sync::Arc::new(sax(1, axioms[1].clone())),
                ],
            },
        );
        // Exercise the mathematical checker directly even if the admission layer
        // would reject the derivation before handing it to the kernel.
        if expected {
            verify_ok(&context, &goal, &[], &axioms, &proof);
        } else {
            expect_err(&context, &goal, &[], &axioms, &proof);
        }
        let result = crate::accept_proof_evidence(&context, &goal, &[], &axioms, &proof);
        assert_eq!(
            result.is_ok(),
            expected,
            "value {value}, count {count}, premise count {premise_count}"
        );
    };
    for count in 0..32 {
        let limit = maximum >> count;
        check(limit, count, count, true);
        // Both closed shifts of one fit. Only the matching premise can prove the goal.
        check(1, count, count, true);
        check(1, count, count ^ 1, false);
        if count != 0 {
            // The conclusion and operand identities still match, but the premise is false.
            check(limit + 1, count, count, false);
        }
    }
}

#[test]
fn value_equality_transport_shift_left_passes_kernel_budget() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let value_3 = ValueId::new(3).unwrap();
    let value_4 = ValueId::new(4).unwrap();
    let context = PropositionContext::from_value_types([
        (value_3, ScalarType::Integer(u64_ty)),
        (value_4, ScalarType::Integer(u64_ty)),
    ])
    .unwrap();
    for (val, count) in [(1u128, 8u128), (0, 8), (1, 15), (30, 16), (1, 63)] {
        let axioms = [
            eq(
                ScalarTerm::value(value_3, ScalarType::Integer(u64_ty)),
                ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(val)).unwrap(),
            ),
            eq(
                ScalarTerm::value(value_4, ScalarType::Integer(u64_ty)),
                ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(count)).unwrap(),
            ),
        ];
        let goal = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::ShiftLeft {
                value: Box::new(IntegerMathTerm::MathValue {
                    source_type: u64_ty,
                    value: value_3,
                }),
                count: Box::new(IntegerMathTerm::MathValue {
                    source_type: u64_ty,
                    value: value_4,
                }),
            },
            mlit_u(u64::MAX as u128),
        );
        let prem = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::ShiftLeft {
                value: Box::new(mlit_u(val)),
                count: Box::new(mlit_u(count)),
            },
            mlit_u(u64::MAX as u128),
        );
        let proof = node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: std::sync::Arc::new(node(
                    prem,
                    ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                )),
                equalities: vec![
                    std::sync::Arc::new(node(
                        axioms[0].clone(),
                        ProofRule::SemanticAxiom { index: 0 },
                    )),
                    std::sync::Arc::new(node(
                        axioms[1].clone(),
                        ProofRule::SemanticAxiom { index: 1 },
                    )),
                ],
            },
        );
        crate::accept_proof_evidence(&context, &goal, &[], &axioms, &proof)
            .unwrap_or_else(|e| panic!("failed for ({val} << {count}): {e:?}"));
    }
}

#[test]
fn value_equality_transport_large_pow2_shift_left_with_negative_twin() {
    let u64 = u64_ty();
    let context = ctx_int(&[0], u64);
    let v = val(0, u64);
    let shl = ScalarTerm::ExactIntegerShiftLeft {
        value_type: u64,
        count_type: u64,
        value: Box::new(u(u64, 1)),
        count: Box::new(u(u64, 40)),
    };
    let def_v = eq(v, shl.clone());
    let prem = prim(
        PrimitiveJudgment::ClosedIntegerRelation,
        mle(
            IntegerMathTerm::Embed(Box::new(shl)),
            mlit_u(u64::MAX as u128),
        ),
    );
    let good = mle(mvar(0, u64), mlit_u(u64::MAX as u128));
    let good_proof = node(
        good.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(prem.clone()),
            equalities: vec![std::sync::Arc::new(assume(0, def_v.clone()))],
        },
    );
    verify_and_forge(
        &context,
        &good,
        std::slice::from_ref(&def_v),
        &[],
        &good_proof,
    );

    let bad = mle(mvar(0, u64), mlit_u(u32::MAX as u128));
    let bad_proof = node(
        bad.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(prem),
            equalities: vec![std::sync::Arc::new(assume(0, def_v.clone()))],
        },
    );
    expect_err(&context, &bad, &[def_v], &[], &bad_proof);
}

#[test]
fn value_equality_transport_boolean_equal_not_and_open_refl_with_negative_twins() {
    let u64 = u64_ty();
    let context = ctx_of(&[
        (0, ScalarType::Integer(u64)),
        (1, ScalarType::Integer(u64)),
        (2, ScalarType::Integer(u64)),
        (3, ScalarType::Integer(u64)),
        (4, ScalarType::Boolean),
        (5, ScalarType::Boolean),
        (6, ScalarType::Boolean),
        (7, ScalarType::Boolean),
        (8, ScalarType::Boolean),
    ]);
    let (x, _y, a, b) = (val(0, u64), val(1, u64), val(2, u64), val(3, u64));
    let (b_xy, b_ab, b_eq, b_refl, b_not) = (bval(4), bval(5), bval(6), bval(7), bval(8));
    let cmp_ab = ScalarTerm::IntegerLessOrEqual {
        scalar_type: u64,
        left: Box::new(a.clone()),
        right: Box::new(b.clone()),
    };
    let cmp_xx = ScalarTerm::IntegerLessOrEqual {
        scalar_type: u64,
        left: Box::new(x.clone()),
        right: Box::new(x.clone()),
    };
    let def_ab = std::sync::Arc::new(assume(0, eq(b_ab, cmp_ab)));
    let def_eq = std::sync::Arc::new(assume(1, eq(b_eq.clone(), beq(b_xy.clone(), bval(5)))));
    let def_refl = std::sync::Arc::new(assume(2, eq(b_refl.clone(), cmp_xx)));
    let def_not = std::sync::Arc::new(assume(3, eq(b_not.clone(), bnot(b_xy.clone()))));
    let def_xy_true = std::sync::Arc::new(assume(4, eq(b_xy.clone(), ScalarTerm::Boolean(true))));
    let eq_true = eq(b_eq, ScalarTerm::Boolean(true));
    let not_false = eq(b_not, ScalarTerm::Boolean(false));
    let refl_prem = le(x.clone(), x);
    let assumptions = vec![
        def_ab.conclusion.clone(),
        def_eq.conclusion.clone(),
        def_refl.conclusion.clone(),
        def_not.conclusion.clone(),
        def_xy_true.conclusion.clone(),
        eq_true.clone(),
        not_false.clone(),
        refl_prem.clone(),
    ];
    // From `!b_xy == false`, prove `b_xy == true`.
    let not_goal = eq(b_xy, ScalarTerm::Boolean(true));
    let not_proof = node(
        not_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(6, not_false)),
            equalities: vec![def_not],
        },
    );
    verify_and_forge(&context, &not_goal, &assumptions, &[], &not_proof);

    // From `b_xy == true` and `(b_xy == b_ab) == true`, prove `a <= b`.
    let good_goal = le(a.clone(), b.clone());
    let eqs_eq = vec![def_ab, def_eq, def_xy_true];
    let good_proof = node(
        good_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(5, eq_true.clone())),
            equalities: eqs_eq.clone(),
        },
    );
    verify_and_forge(&context, &good_goal, &assumptions, &[], &good_proof);

    // Open `x <= x` reflexivity: `b_refl == true` from `x <= x`.
    let refl_goal = eq(b_refl, ScalarTerm::Boolean(true));
    let refl_proof = node(
        refl_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(7, refl_prem)),
            equalities: vec![def_refl],
        },
    );
    verify_and_forge(&context, &refl_goal, &assumptions, &[], &refl_proof);

    // Negative twin: `b < a` does not follow from `a <= b`.
    let bad_goal = lt(b, a);
    let bad_proof = node(
        bad_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(5, eq_true)),
            equalities: eqs_eq,
        },
    );
    expect_err(&context, &bad_goal, &assumptions, &[], &bad_proof);
}

#[test]
fn value_equality_transport_multi_branch_disjunction_with_negative_twin() {
    let u64 = u64_ty();
    let context = ctx_of(&[
        (0, ScalarType::Integer(u64)),
        (1, ScalarType::Boolean),
        (2, ScalarType::Boolean),
        (3, ScalarType::Boolean),
    ]);
    let c = val(0, u64);
    let (b1, b3, b4) = (bval(1), bval(2), bval(3));
    let eq_c = |n: u128| ScalarTerm::IntegerEqual {
        scalar_type: u64,
        left: Box::new(c.clone()),
        right: Box::new(u(u64, n)),
    };
    let eqs = vec![
        std::sync::Arc::new(assume(0, eq(b1.clone(), eq_c(1)))),
        std::sync::Arc::new(assume(1, eq(b3.clone(), eq_c(3)))),
        std::sync::Arc::new(assume(2, eq(b4.clone(), eq_c(4)))),
    ];
    let prem_prop = Proposition::Disjunction(vec![
        eq(b1, ScalarTerm::Boolean(true)),
        eq(b3, ScalarTerm::Boolean(true)),
        eq(b4, ScalarTerm::Boolean(true)),
    ]);
    let assumptions = vec![
        eqs[0].conclusion.clone(),
        eqs[1].conclusion.clone(),
        eqs[2].conclusion.clone(),
        prem_prop.clone(),
    ];
    let good_goal = Proposition::Disjunction(vec![
        eq(c.clone(), u(u64, 1)),
        eq(c.clone(), u(u64, 3)),
        eq(c.clone(), u(u64, 4)),
    ]);
    let good_proof = node(
        good_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(3, prem_prop.clone())),
            equalities: eqs.clone(),
        },
    );
    verify_and_forge(&context, &good_goal, &assumptions, &[], &good_proof);

    let bad_goal = Proposition::Disjunction(vec![
        eq(c.clone(), u(u64, 1)),
        eq(c.clone(), u(u64, 3)),
        eq(c, u(u64, 5)),
    ]);
    let bad_proof = node(
        bad_goal.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(assume(3, prem_prop)),
            equalities: eqs,
        },
    );
    expect_err(&context, &bad_goal, &assumptions, &[], &bad_proof);
}

#[test]
fn value_equality_transport_closed_opaque_ops_with_negative_twins() {
    let u64 = u64_ty();
    let truth = prim(PrimitiveJudgment::Truth, Proposition::Truth);
    let context = ctx_int(&[0, 1, 2], u64);
    let (x, y, z) = (val(0, u64), val(1, u64), val(2, u64));
    let wmul_xx = ScalarTerm::WrappingIntegerMultiply {
        scalar_type: u64,
        left: Box::new(x.clone()),
        right: Box::new(x.clone()),
    };
    let wmul_44 = ScalarTerm::WrappingIntegerMultiply {
        scalar_type: u64,
        left: Box::new(u(u64, 4)),
        right: Box::new(u(u64, 4)),
    };
    let def_x4 = eq(x.clone(), u(u64, 4));
    let prem_wmul = mle(IntegerMathTerm::Embed(Box::new(wmul_44)), mlit_u(16));
    let concl_wmul = mle(
        IntegerMathTerm::Embed(Box::new(wmul_xx.clone())),
        mlit_u(16),
    );
    let wmul_proof = node(
        concl_wmul.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(prim(PrimitiveJudgment::ClosedIntegerRelation, prem_wmul)),
            equalities: vec![std::sync::Arc::new(assume(0, def_x4.clone()))],
        },
    );
    verify_and_forge(
        &context,
        &concl_wmul,
        std::slice::from_ref(&def_x4),
        &[],
        &wmul_proof,
    );

    // Negative twin: `4 *% 4 <= 15` is false and must be refused.
    let bad_prem_wmul = mle(mlit_u(16), mlit_u(15));
    let bad_concl_wmul = mle(IntegerMathTerm::Embed(Box::new(wmul_xx)), mlit_u(15));
    let bad_wmul_proof = node(
        bad_concl_wmul.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(prim(
                PrimitiveJudgment::ClosedIntegerRelation,
                bad_prem_wmul,
            )),
            equalities: vec![std::sync::Arc::new(assume(0, def_x4.clone()))],
        },
    );
    expect_err(&context, &bad_concl_wmul, &[def_x4], &[], &bad_wmul_proof);

    // `ExactIntegerShiftRight`: `120 >> 1 + 120 >> 1 >= 120`.
    let shr_xy = ScalarTerm::ExactIntegerShiftRight {
        value_type: u64,
        count_type: u64,
        value: Box::new(x.clone()),
        count: Box::new(y.clone()),
    };
    let shr_120 = ScalarTerm::ExactIntegerShiftRight {
        value_type: u64,
        count_type: u64,
        value: Box::new(u(u64, 120)),
        count: Box::new(u(u64, 1)),
    };
    let eqs = vec![
        std::sync::Arc::new(assume(0, eq(x, u(u64, 120)))),
        std::sync::Arc::new(assume(1, eq(y, u(u64, 1)))),
        std::sync::Arc::new(assume(2, eq(z, shr_xy))),
    ];
    let assumptions: Vec<_> = eqs.iter().map(|e| e.conclusion.clone()).collect();
    let prem_shr = mle(
        mlit_u(120),
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Embed(Box::new(shr_120.clone()))),
            Box::new(IntegerMathTerm::Embed(Box::new(shr_120))),
        ),
    );
    let concl_shr = mle(
        mvar(0, u64),
        IntegerMathTerm::Add(Box::new(mvar(2, u64)), Box::new(mvar(2, u64))),
    );
    let shr_proof = node(
        concl_shr.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(prim(PrimitiveJudgment::ClosedIntegerRelation, prem_shr)),
            equalities: eqs.clone(),
        },
    );
    verify_and_forge(&context, &concl_shr, &assumptions, &[], &shr_proof);

    let bad_concl_shr = mle(
        mlit_u(121),
        IntegerMathTerm::Add(Box::new(mvar(2, u64)), Box::new(mvar(2, u64))),
    );
    let bad_shr_proof = node(
        bad_concl_shr.clone(),
        ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(truth),
            equalities: eqs,
        },
    );
    expect_err(&context, &bad_concl_shr, &assumptions, &[], &bad_shr_proof);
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
    let mut budget = Budget::new(250_000);
    let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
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
        check_type(&mut arena, &context, proof, statement, &mut budget).unwrap();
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
            successor
        )
        .is_none()
    );
}

#[test]
fn quotient_reconstruction_depends_only_on_the_dividend() {
    let context = ctx_int(&[0], i32_ty());
    // Canonical equality puts a variable before Add and a difference after it.
    let variable = mvar(0, i32_ty());
    let difference = IntegerMathTerm::Subtract(Box::new(variable.clone()), Box::new(mlit_s(3)));
    for dividend in [variable, difference] {
        for divisor in [mlit_s(7), mlit_s(-7)] {
            let quotient =
                IntegerMathTerm::Quotient(Box::new(dividend.clone()), Box::new(divisor.clone()));
            let remainder =
                IntegerMathTerm::Remainder(Box::new(dividend.clone()), Box::new(divisor.clone()));
            for (first, second) in [(&quotient, &divisor), (&divisor, &quotient)] {
                let product =
                    IntegerMathTerm::Multiply(Box::new(first.clone()), Box::new(second.clone()));
                for (left, right) in [(&product, &remainder), (&remainder, &product)] {
                    let sum = IntegerMathTerm::Add(Box::new(left.clone()), Box::new(right.clone()));
                    let goal = if dividend < sum {
                        meq(dividend.clone(), sum)
                    } else {
                        meq(sum, dividend.clone())
                    };
                    let proof = prim(PrimitiveJudgment::ClosedIntegerRelation, goal.clone());
                    let checked = verify_and_forge(&context, &goal, &[], &[], &proof);
                    assert_eq!(
                        proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence)
                            .len(),
                        1,
                        "only the dividend may be assumed for {goal:?}"
                    );
                }
            }
        }
    }
}
