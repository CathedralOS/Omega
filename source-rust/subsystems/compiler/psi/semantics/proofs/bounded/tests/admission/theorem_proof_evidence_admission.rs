// Integration tests verifying theorem obligation admission and mathematical-core
// judgment, including negative controls for wrong goals, wrong proofs, forged
// closures, and missing declarations.

use crate::common::*;
use proof_admission::{
    AcceptedFactRoute, AcceptedProofRule, CoreError, EvidenceError, EvidenceRoute,
    MathematicalCoreDecision, Obligation, ObligationClass, ProofError, ProofEvidenceEnvelope,
    ProofNode, ProofRule, ProofSystemMarker, Term, denote_bounded_proof_evidence,
    lift_fixed_integer_relation, proof_evidence_assumption_closure,
    verify_mathematical_proof_evidence, verify_obligation,
};
use semantic_vocabulary::{EvidenceIdentity, ObligationId, Proposition};

fn equal(left: u64, right: u64) -> Proposition {
    let u64_ty = unsigned_type(64);
    prop_eq(int_var(left, u64_ty), int_var(right, u64_ty))
}

fn symmetry_proof_evidence() -> ProofNode {
    proof_of(
        equal(2, 1),
        ProofRule::EqualitySymmetry {
            equality: assume_arc(equal(1, 2), 0),
        },
    )
}

fn admit_with_axioms(
    goal: Proposition,
    requires: &[Proposition],
    axioms: &[Proposition],
    proof: ProofNode,
) -> Result<MathematicalCoreDecision, EvidenceError> {
    let accepted = verify_obligation(
        &int_context(&[1, 2, 3], unsigned_type(64)),
        &Obligation {
            id: ObligationId::new(7).expect("obligation identity"),
            proposition: goal,
            class: ObligationClass::Derivable,
        },
        requires,
        axioms,
        EvidenceRoute::ProofEvidenceDerived(ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(7).expect("evidence identity"),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof,
        })
        .as_ref(),
    )?;
    let AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = accepted.route else {
        panic!("a proof evidence record envelope is accepted on the proof evidence route");
    };
    Ok(acceptance.mathematical_core)
}

#[test]
fn the_symmetry_theorem_obligation_is_judged_by_the_kernel_at_admission() {
    let MathematicalCoreDecision::Judged(receipt) =
        admit_with_axioms(equal(2, 1), &[equal(1, 2)], &[], symmetry_proof_evidence())
            .expect("the shipped symmetry proof evidence discharges the ensures obligation");
    assert!(receipt.declarations > 2);
    assert_eq!((receipt.assumption_closure, receipt.context_depth), (2, 1));
    assert!(receipt.arena_slots > 0);
}

#[test]
fn a_wrong_goal_rejects_at_the_admission() {
    assert!(matches!(
        admit_with_axioms(equal(2, 3), &[equal(1, 2)], &[], symmetry_proof_evidence()).unwrap_err(),
        EvidenceError::ProofEvidence(ProofError::ProofEvidenceConclusionMismatch(_))
    ));
}

#[test]
fn a_wrong_proof_rejects_at_the_admission() {
    assert!(matches!(
        admit_with_axioms(
            equal(2, 1),
            &[equal(1, 2)],
            &[],
            assumption_proof(equal(2, 1), 0)
        )
        .unwrap_err(),
        EvidenceError::ProofEvidence(ProofError::AssumptionConclusionMismatch(0, _))
    ));
    assert!(matches!(
        admit_with_axioms(equal(2, 1), &[equal(1, 3)], &[], symmetry_proof_evidence()).unwrap_err(),
        EvidenceError::ProofEvidence(ProofError::AssumptionConclusionMismatch(0, _))
    ));
}

#[test]
fn a_wrong_axiom_names_the_cited_slot_and_both_statements() {
    let error = admit_with_axioms(
        equal(2, 1),
        &[],
        &[Proposition::Truth, equal(1, 3)],
        axiom_proof(equal(2, 1), 1),
    )
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "proof evidence: semantic axiom 1: proof requires %2 == %1; supplied %1 == %3"
    );
}

#[test]
fn the_kernel_rejects_a_forged_claim_over_the_same_elaborated_judgment() {
    let context = int_context(&[1, 2, 3], unsigned_type(64));
    let mut denoted = denote_bounded_proof_evidence(
        &context,
        &equal(2, 1),
        &[equal(1, 2)],
        &[],
        &symmetry_proof_evidence(),
    )
    .expect("the proof evidence denotes");
    verify_mathematical_proof_evidence(&mut denoted.arena, &denoted.proof_evidence, &mut budget())
        .expect("the honest judgment verifies");
    assert_eq!(
        denoted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::EqualitySymmetry
        ]
    );

    let Term::Id { ty, left, right } = denoted.arena.get(denoted.proof_evidence.expected) else {
        panic!("the goal denotes to an identity");
    };
    let mut swapped_goal = denoted.proof_evidence.clone();
    swapped_goal.expected = id(&mut denoted.arena, ty, right, left);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut denoted.arena, &swapped_goal, &mut budget()),
        Err(CoreError::TypeMismatch { .. })
    ));

    let mut refl_proof = denoted.proof_evidence.clone();
    refl_proof.term = refl(&mut denoted.arena, ty, left);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut denoted.arena, &refl_proof, &mut budget()),
        Err(CoreError::TypeMismatch { .. })
    ));

    let signature_length = u32::try_from(denoted.proof_evidence.signature.len()).unwrap();
    assert_eq!(
        proof_evidence_assumption_closure(&denoted.arena, &denoted.proof_evidence),
        vec![signature_length - 2, signature_length - 1]
    );
    let mut dropped_decl = denoted.proof_evidence.clone();
    dropped_decl.signature.pop();
    assert_eq!(
        verify_mathematical_proof_evidence(&mut denoted.arena, &dropped_decl, &mut budget()),
        Err(CoreError::UnknownDeclaration {
            declaration: signature_length - 1,
            signature_len: (signature_length - 1) as usize,
        })
    );
}

#[test]
fn the_equal_integer_math_citation_crossing_is_judged_by_the_kernel() {
    let goal = lift_fixed_integer_relation(&equal(1, 2)).expect("the fixed equality lifts");
    let decision = admit_with_axioms(goal.clone(), &[equal(1, 2)], &[], assumption_proof(goal, 0))
        .expect("the bounded rules accept the normalized citation");
    assert!(matches!(decision, MathematicalCoreDecision::Judged(_)));
}
