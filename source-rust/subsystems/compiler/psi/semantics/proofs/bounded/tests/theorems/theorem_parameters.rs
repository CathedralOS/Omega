// Integration tests for bounded theorem parameter telescopes, carrier bounds,
// hypotheses, address subjects, and IEEE float order chains.

use std::slice::from_ref;
use std::sync::Arc;

use crate::common::*;
use proof_admission::{
    BoundedTheoremError, Budget, Context, PrimitiveJudgment, ProofNode, ProofRule, Signature, Term,
    denote_bounded_implication_type, infer_sort, verify_bounded_theorem,
};
use semantic_vocabulary::{
    IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerType, Proposition, ScalarTerm,
    ScalarType, ValueId,
};

fn u8_fixture() -> (ScalarType, ValueId, ScalarTerm, ScalarTerm) {
    let integer = unsigned_type(8);
    let id = value_id(1);
    (
        ScalarType::Integer(integer),
        id,
        int_var(1, integer),
        typed_lit(integer, 0),
    )
}

fn address_fixture() -> (ScalarType, ValueId, ScalarTerm, ScalarTerm) {
    let address = IntegerType::address(64).unwrap();
    let id = value_id(1);
    (
        ScalarType::Integer(address),
        id,
        int_var(1, address),
        typed_lit(address, 0),
    )
}

fn carrier_bound_proof(goal: &Proposition) -> ProofNode {
    proof_of(
        goal.clone(),
        ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    )
}

#[test]
fn the_expected_implication_is_formed_without_automatically_proving_it() {
    let (scalar, id, subject, zero) = u8_fixture();
    let expected = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        &[],
        &[],
        &prop_lt(zero, subject),
        &mut Budget::default(),
    )
    .expect("nonnegativity does not prove strict positivity, but the requirement has a type");
    let (domains, body) = pi_domains(&expected.arena, expected.ty);
    assert_eq!(domains.len(), 3, "the u8 subject and both carrier bounds");
    assert!(matches!(expected.arena.get(body), Term::Squash { .. }));
}

#[test]
fn fixed_subjects_carrier_bounds_and_even_unused_premises_are_bound() {
    let (scalar, id, subject, zero) = u8_fixture();
    let premise = prop_lt(zero.clone(), subject.clone());
    let goal = prop_le(zero, subject);
    let mut theorem = verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        from_ref(&premise),
        &[],
        &carrier_bound_proof(&goal),
        &mut Budget::default(),
    )
    .expect("the exact carrier supplies nonnegativity for arbitrary u8 inputs");
    let proof_evidence = &theorem.denotation.proof_evidence;
    assert!(proof_evidence.context.is_empty());
    assert!(
        theorem.denotation.assumptions.is_empty(),
        "the derivation did not use the authored premise"
    );
    let (domains, body) = pi_domains(&theorem.denotation.arena, proof_evidence.expected);
    assert_eq!(
        domains.len(),
        4,
        "subject, two carrier bounds, and the full authored premise"
    );
    assert!(matches!(
        theorem.denotation.arena.get(domains[3]),
        Term::Squash { .. }
    ));
    assert!(matches!(
        theorem.denotation.arena.get(body),
        Term::Squash { .. }
    ));
    let context = Context::empty().with_signature(Signature::from_declarations(
        proof_evidence.signature.clone(),
    ));
    assert!(
        infer_sort(
            &mut theorem.denotation.arena,
            &context,
            proof_evidence.expected,
            &mut Budget::default()
        )
        .unwrap()
        .is_strict()
    );
}

#[test]
fn the_same_carrier_cannot_prove_the_next_stricter_bound() {
    let (scalar, id, subject, zero) = u8_fixture();
    let goal = prop_lt(zero, subject);
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &carrier_bound_proof(&goal),
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn a_duplicated_or_omitted_subject_cannot_change_the_theorem_telescope() {
    let (scalar, id, subject, zero) = u8_fixture();
    let goal = prop_le(zero, subject);
    let proof = carrier_bound_proof(&goal);
    let input = (id, scalar);
    assert!(matches!(
        verify_bounded_theorem(&[input, input], &[], &[], &goal, &[], &[], &proof, &mut Budget::default()),
        Err(BoundedTheoremError::DuplicateSubject(found)) if found == id
    ));
    assert!(
        verify_bounded_theorem(
            &[],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn a_singleton_conjunction_is_not_a_canonical_contract_conclusion() {
    let (scalar, id, subject, zero) = u8_fixture();
    let premise = disjunction([
        prop_lt(subject.clone(), zero.clone()),
        prop_lt(zero.clone(), subject.clone()),
    ]);
    let conclusion = conjunction([prop_lt(zero, subject)]);
    let refused = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        &[],
        &[premise],
        &conclusion,
        &mut Budget::default(),
    )
    .err()
    .expect("the producer must preserve canonical proposition arity");
    assert!(format!("{refused:?}").contains("NonCanonicalConjunctionArity(1)"));
}

#[test]
fn a_hypothesis_binds_between_the_subjects_and_the_premises() {
    let (scalar, id, subject, zero) = u8_fixture();
    let goal = prop_le(zero, subject);
    let inner = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        &[],
        &[],
        &goal,
        &mut Budget::default(),
    )
    .unwrap();
    let expected = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        from_ref(&inner),
        &[],
        &goal,
        &mut Budget::default(),
    )
    .unwrap();
    let expected_domains = pi_domains(&expected.arena, expected.ty).0;
    assert_eq!(
        expected_domains.len(),
        4,
        "the subject, its two bounds and the hypothesis"
    );
    assert!(matches!(
        expected.arena.get(expected_domains[3]),
        Term::Pi { .. }
    ));

    let mut theorem = verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        from_ref(&inner),
        &goal,
        &[],
        &[],
        &carrier_bound_proof(&goal),
        &mut Budget::default(),
    )
    .expect("the proof need not use its hypothesis");
    let proof_evidence = &theorem.denotation.proof_evidence;
    let proved = pi_domains(&theorem.denotation.arena, proof_evidence.expected).0;
    assert_eq!(proved.len(), 4, "the proof binds the same hypothesis");
    assert!(matches!(
        theorem.denotation.arena.get(proved[3]),
        Term::Pi { .. }
    ));
    let context = Context::empty().with_signature(Signature::from_declarations(
        proof_evidence.signature.clone(),
    ));
    infer_sort(
        &mut theorem.denotation.arena,
        &context,
        proof_evidence.expected,
        &mut Budget::default(),
    )
    .expect("the hypothesis's declarations arrive with it");
}

fn disjunction_under_an_applied_implication(index: usize) -> (Proposition, Proposition, ProofNode) {
    let (_, _, subject, zero) = u8_fixture();
    let premise = prop_lt(zero.clone(), subject.clone());
    let goal = disjunction([prop_lt(subject, zero), premise.clone()]);
    let introduced = disj_intro_proof(goal.clone(), assumption_proof(premise.clone(), 1), index);
    let imp = proof_of(
        implication(premise.clone(), goal.clone()),
        ProofRule::ImplicationIntroduction {
            body: Arc::new(introduced),
        },
    );
    let proof = proof_of(
        goal.clone(),
        ProofRule::ImplicationElimination {
            implication: Arc::new(imp),
            premise: assume_arc(premise.clone(), 0),
        },
    );
    (premise, goal, proof)
}

#[test]
fn a_disjunction_introduced_inside_an_applied_implication_keeps_its_type() {
    let (scalar, id, _, _) = u8_fixture();
    let (premise, goal, proof) = disjunction_under_an_applied_implication(1);
    verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        from_ref(&premise),
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the pair is checked against the disjunction it introduces");
}

#[test]
fn a_disjunction_introduced_inside_an_applied_implication_still_names_its_disjunct() {
    let (scalar, id, _, _) = u8_fixture();
    let (premise, goal, proof) = disjunction_under_an_applied_implication(0);
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &goal,
            from_ref(&premise),
            &[],
            &proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn an_address_subject_binds_only_its_lower_carrier_bound() {
    let (scalar, id, subject, zero) = address_fixture();
    let expected = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        &[],
        &[],
        &prop_le(zero, subject),
        &mut Budget::default(),
    )
    .expect("an address subject has a logical type");
    assert_eq!(
        pi_domains(&expected.arena, expected.ty).0.len(),
        2,
        "an address is zero or positive on every target; its upper endpoint is the target's"
    );
}

#[test]
fn an_address_theorem_is_proved_from_its_premise() {
    let (scalar, id, subject, zero) = address_fixture();
    let one = typed_lit(scalar.as_integer().unwrap(), 1);
    let premise = prop_eq(subject.clone(), one.clone());
    let goal = prop_lt(zero.clone(), subject.clone());
    let proof = proof_of(
        goal.clone(),
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: Arc::new(closed_int_proof(prop_lt(zero, one.clone()))),
            middle_to_right: Arc::new(proof_of(
                prop_le(one.clone(), subject.clone()),
                ProofRule::IntegerOrderWeakening {
                    relation: Arc::new(proof_of(
                        prop_eq(one, subject),
                        ProofRule::EqualitySymmetry {
                            equality: assume_arc(premise.clone(), 0),
                        },
                    )),
                },
            )),
        },
    );
    verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        from_ref(&premise),
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the premise alone establishes the conclusion");
}

#[test]
fn an_address_theorem_assumes_its_lower_carrier_bound() {
    let (scalar, id, subject, zero) = address_fixture();
    let goal = prop_le(zero, subject);
    verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        &[],
        &[],
        &carrier_bound_proof(&goal),
        &mut Budget::default(),
    )
    .expect("every numeric address is zero or positive");
}

#[test]
fn an_address_theorem_cannot_assume_an_upper_carrier_bound() {
    let (scalar, id, subject, _) = address_fixture();
    let address = scalar.as_integer().unwrap();
    let goal = prop_le(subject, int_lit(address, address.maximum_value().unwrap()));
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &carrier_bound_proof(&goal),
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn an_ieee_float_order_chain_theorem_checks_within_default_budget() {
    let format = IeeeFloatFormat::Binary64;
    let scalar = ScalarType::IeeeFloat(format);
    let id = value_id(1);
    let subject = float_var(1, format);
    let float_lit =
        |value: f64| ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(value.to_bits()));
    let lt = |left, right| Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::LessThan,
        format,
        left,
        right,
    };
    let premise = lt(float_lit(1.0), subject.clone());
    let chain_proof = |goal: &Proposition, closed_step: Proposition| {
        proof_of(
            goal.clone(),
            ProofRule::IeeeFloatOrderChain(vec![
                Arc::new(proof_of(
                    closed_step,
                    ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation),
                )),
                assume_arc(premise.clone(), 0),
            ]),
        )
    };
    let goal = lt(float_lit(0.0), subject.clone());
    let theorem = verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        from_ref(&premise),
        &[],
        &chain_proof(&goal, lt(float_lit(0.0), float_lit(1.0))),
        &mut Budget::default(),
    )
    .expect("IEEE float order chain theorem should verify within default budget");
    assert_eq!(
        theorem
            .denotation
            .assumptions
            .iter()
            .map(|row| row.index)
            .collect::<Vec<_>>(),
        vec![0]
    );

    // Negative twin: a stronger unproved goal (subject > 2.0f64 from subject > 1.0f64) is refused.
    let stronger_goal = lt(float_lit(2.0), subject);
    let forged = chain_proof(&stronger_goal, lt(float_lit(2.0), float_lit(1.0)));
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &stronger_goal,
            from_ref(&premise),
            &[],
            &forged,
            &mut Budget::default()
        )
        .is_err()
    );
}
