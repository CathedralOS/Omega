// Unit tests for obligation verification, borrowed proof envelopes, admission
// refusal priority, and strict `ProofSystemMarker` versioning.

use super::{
    AdmissionEvidence, AdmissionKind, AdmissionSiteId, AuthorizedAdmission, EvidenceError,
    EvidenceIdentity, EvidenceRoute, Obligation, ObligationClass, ObligationId, ProofSystemMarker,
    Proposition, PropositionContext, verify_obligation,
};
use semantic_vocabulary::{ProfileDecisionId, PropositionId};
#[test]
fn borrowed_proof_evidence_keep_identity_and_check_the_actual_premises() {
    let context = PropositionContext::default();
    let goal = Proposition::Atom(PropositionId::new(6).unwrap());
    let owned = EvidenceRoute::ProofEvidenceDerived(super::ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(7).unwrap(),
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof: crate::ProofNode {
            conclusion: goal.clone(),
            rule: crate::ProofRule::Assumption { index: 0 },
        },
    });
    let EvidenceRoute::ProofEvidenceDerived(stored) = &owned else {
        unreachable!()
    };
    let borrowed = stored.as_ref();
    assert!(std::ptr::eq(borrowed.proof, &stored.proof));
    assert_eq!(borrowed.identity, stored.identity);
    assert_eq!(borrowed.proof_system_marker, stored.proof_system_marker);
    let query = obligation(goal.clone(), ObligationClass::Derivable);
    let assumptions = std::slice::from_ref(&goal);
    let through_route =
        verify_obligation(&context, &query, assumptions, &[], owned.as_ref()).unwrap();
    let through_envelope = verify_obligation(
        &context,
        &query,
        assumptions,
        &[],
        EvidenceRoute::ProofEvidenceDerived(borrowed),
    )
    .unwrap();
    assert_eq!(through_route, through_envelope);
    let super::AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = &through_route.route
    else {
        unreachable!()
    };
    assert!(matches!(
        acceptance.mathematical_core,
        crate::MathematicalCoreDecision::Judged(_)
    ));
    let wrong = [Proposition::Atom(PropositionId::new(8).unwrap())];
    assert!(matches!(
        verify_obligation(&context, &query, &wrong, &[], owned.as_ref()),
        Err(EvidenceError::ProofEvidence(
            crate::ProofError::AssumptionConclusionMismatch(0, _)
        ))
    ));
}

fn obligation(proposition: Proposition, class: ObligationClass) -> Obligation {
    Obligation {
        id: ObligationId::new(1).expect("obligation identity"),
        proposition,
        class,
    }
}

fn admission() -> AdmissionEvidence {
    AdmissionEvidence {
        site: AdmissionSiteId::new(2).expect("site identity"),
        kind: AdmissionKind::ProviderFact,
        authority_identity: EvidenceIdentity::new(3).expect("authority identity"),
        evidence_identity: EvidenceIdentity::new(4).expect("evidence identity"),
        profile_decision: ProfileDecisionId::new(5).expect("profile decision"),
    }
}

#[test]
fn admission_cannot_replace_a_derivable_obligation() {
    let evidence = admission();
    let authorized = AuthorizedAdmission {
        site: evidence.site,
        kind: evidence.kind,
        authority_identity: evidence.authority_identity,
    };
    assert_eq!(
        verify_obligation(
            &PropositionContext::default(),
            &obligation(
                Proposition::Truth,
                ObligationClass::AdmissionAuthorized(authorized),
            ),
            &[],
            &[],
            EvidenceRoute::Admitted(evidence),
        )
        .expect_err("admission must not replace derivation"),
        EvidenceError::AdmissionCannotReplaceDerivation
    );
}

#[test]
fn admission_rejects_authority_substitution_and_receiver_acceptance() {
    let evidence = admission();
    let proposition = Proposition::Atom(PropositionId::new(6).expect("proposition identity"));
    let authorized = AuthorizedAdmission {
        site: evidence.site,
        kind: evidence.kind,
        authority_identity: EvidenceIdentity::new(99).expect("other authority"),
    };
    assert_eq!(
        verify_obligation(
            &PropositionContext::default(),
            &obligation(
                proposition.clone(),
                ObligationClass::AdmissionAuthorized(authorized),
            ),
            &[],
            &[],
            EvidenceRoute::Admitted(evidence),
        )
        .expect_err("substituted authority must reject"),
        EvidenceError::AdmissionSiteMismatch
    );

    let authorized = AuthorizedAdmission {
        site: evidence.site,
        kind: evidence.kind,
        authority_identity: evidence.authority_identity,
    };
    assert_eq!(
        verify_obligation(
            &PropositionContext::default(),
            &obligation(
                proposition,
                ObligationClass::AdmissionAuthorized(authorized),
            ),
            &[],
            &[],
            EvidenceRoute::Admitted(evidence),
        )
        .expect_err("receiver admission evidence must reject"),
        EvidenceError::AdmissionNotAcceptedByProfile
    );
}

#[test]
fn proof_system_marker_has_no_compatibility_ladder() {
    assert_eq!(ProofSystemMarker::new(12), Some(ProofSystemMarker::CURRENT));
    assert!(ProofSystemMarker::new(13).is_none());
    assert!(ProofSystemMarker::new(11).is_none());
    assert!(ProofSystemMarker::new(10).is_none());
    assert!(ProofSystemMarker::new(9).is_none());
    assert!(ProofSystemMarker::new(8).is_none());
    assert!(ProofSystemMarker::new(7).is_none());
    assert!(ProofSystemMarker::new(6).is_none());
    assert!(ProofSystemMarker::new(5).is_none());
    assert!(ProofSystemMarker::new(4).is_none());
    assert_eq!(ProofSystemMarker::new(0), None);
    assert_eq!(ProofSystemMarker::new(1), None);
    assert_eq!(ProofSystemMarker::new(2), None);
    assert_eq!(ProofSystemMarker::new(3), None);
}
