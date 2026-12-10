//! Tests a theorem machine's obligation discharged through the admission and
//! judged by the common mathematical core.
//!
//! The authored theorem is `machine equal_symmetric(a: u64, b: u64)
//! requires a == b ensures b == a { }`. Lowering reconstructs its
//! `ensures` clause as a Terminal obligation whose assumption roster is
//! the machine's `requires`, and ships the proof evidence
//! `EqualitySymmetry { Assumption 0 }` in the proof bundle. The verifier
//! hands that obligation, roster and decoded proof evidence to
//! `verify_obligation`, which is what these tests call directly: the
//! admission re-decides the proof evidence with the bounded rules *and*
//! denotes it into the core's judgment — `a == b` and `b == a` share
//! the canonical `Id Int m_a m_b` denotation, so the judgment is
//! `[h : Id Int m_a m_b] ⊢ h : Id Int m_a m_b`, which the kernel
//! checks. The accepted fact records the kernel's decision and the
//! judgment's measurements.
//!
//! Four invalid controls each reject: a wrong goal and a wrong proof at
//! the admission, and a forged closure and a missing dependency at the
//! kernel on the exact elaborated judgment. This shows the kernel really
//! decides this proof evidence rather than standing by.

use std::collections::BTreeSet;

use proof_admission::{
    AcceptedFactRoute, AcceptedProofRule, Budget, ProofEvidenceEnvelope, CoreError,
    DEFAULT_CONVERSION_STEPS, EvidenceError, EvidenceRoute, MathematicalCoreDecision, Obligation,
    ObligationClass, ProofError, ProofNode, ProofRule, ProofSystemMarker, Term,
    proof_evidence_assumption_closure, denote_bounded_proof_evidence, lift_fixed_integer_relation,
    verify_mathematical_proof_evidence, verify_obligation,
};
use semantic_vocabulary::{
    EvidenceIdentity, IntegerSign, IntegerType, ObligationId, Proposition, PropositionContext,
    ScalarTerm, ScalarType, ValueId,
};

fn u64_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"))
}

/// The theorem's parameters `a`, `b`, `c` as the verifier's scalar values.
fn parameter(identity: u64) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(identity).expect("parameter identity"),
        u64_type(),
    )
}

fn context() -> PropositionContext {
    PropositionContext::from_value_types(
        [1, 2, 3].map(|identity| (ValueId::new(identity).expect("identity"), u64_type())),
    )
    .expect("parameter context")
}

fn equal(left: u64, right: u64) -> Proposition {
    Proposition::Equal(parameter(left), parameter(right))
}

fn obligation(proposition: Proposition) -> Obligation {
    Obligation {
        id: ObligationId::new(7).expect("obligation identity"),
        proposition,
        class: ObligationClass::Derivable,
    }
}

fn envelope(proof: ProofNode) -> EvidenceRoute {
    EvidenceRoute::ProofEvidenceDerived(ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(7).expect("evidence identity"),
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    })
}

fn cite(index: usize, proposition: Proposition) -> ProofNode {
    ProofNode {
        conclusion: proposition,
        rule: ProofRule::Assumption { index },
    }
}

/// `EqualitySymmetry { Assumption 0 }` concluding `b == a` — the shape
/// lowering ships for `requires a == b ensures b == a`.
fn symmetry_proof_evidence() -> ProofNode {
    ProofNode {
        conclusion: equal(2, 1),
        rule: ProofRule::EqualitySymmetry {
            equality: std::sync::Arc::new(cite(0, equal(1, 2))),
        },
    }
}

fn admit(
    goal: Proposition,
    requires: &[Proposition],
    proof: ProofNode,
) -> Result<MathematicalCoreDecision, EvidenceError> {
    let accepted = verify_obligation(
        &context(),
        &obligation(goal),
        requires,
        &[],
        envelope(proof).as_ref(),
    )?;
    let AcceptedFactRoute::ProofEvidenceDerived { acceptance, .. } = accepted.route else {
        panic!("a proof evidence record envelope is accepted on the proof evidence route");
    };
    Ok(acceptance.mathematical_core)
}

#[test]
fn the_symmetry_theorem_obligation_is_judged_by_the_kernel_at_admission() {
    let decision = admit(equal(2, 1), &[equal(1, 2)], symmetry_proof_evidence())
        .expect("the shipped symmetry proof evidence discharges the ensures obligation");
    // The integer carrier is an inductive declaration, so the judgment's
    // assumption closure commits only to the two mathematical endpoints
    // alongside one bound premise.
    let MathematicalCoreDecision::Judged(receipt) = decision;
    assert!(receipt.declarations > 2);
    assert_eq!(receipt.assumption_closure, 2);
    assert_eq!(receipt.context_depth, 1);
    assert!(receipt.arena_slots > 0);
}

#[test]
fn a_wrong_goal_rejects_at_the_admission() {
    // The verifier reconstructs `b == c`; the proof evidence proves `b == a`.
    // The goal is bound by the receiver, never read from the proof evidence.
    assert!(matches!(
        admit(equal(2, 3), &[equal(1, 2)], symmetry_proof_evidence()).expect_err("wrong goal"),
        EvidenceError::ProofEvidence(ProofError::ProofEvidenceConclusionMismatch(_))
    ));
}

#[test]
fn a_wrong_proof_rejects_at_the_admission() {
    // Citing the premise as if it already read `b == a`: the cited roster
    // entry is `a == b`, and symmetry is not applied for free.
    assert!(matches!(
        admit(equal(2, 1), &[equal(1, 2)], cite(0, equal(2, 1))).expect_err("wrong proof"),
        EvidenceError::ProofEvidence(ProofError::AssumptionConclusionMismatch(0, _))
    ));
    // A symmetry step over a premise that is not in the roster.
    assert!(matches!(
        admit(equal(2, 1), &[equal(1, 3)], symmetry_proof_evidence()).expect_err("missing premise"),
        EvidenceError::ProofEvidence(ProofError::AssumptionConclusionMismatch(0, _))
    ));
}

#[test]
fn a_wrong_axiom_names_the_cited_slot_and_both_statements() {
    let proof = ProofNode {
        conclusion: equal(2, 1),
        rule: ProofRule::SemanticAxiom { index: 1 },
    };
    let error = verify_obligation(
        &context(),
        &obligation(equal(2, 1)),
        &[],
        &[Proposition::Truth, equal(1, 3)],
        envelope(proof).as_ref(),
    )
    .unwrap_err();
    assert_eq!(
        error.to_string(),
        "proof evidence: semantic axiom 1: proof requires %2 == %1; supplied %1 == %3"
    );
}

#[test]
fn the_kernel_rejects_a_forged_claim_over_the_same_elaborated_judgment() {
    // The exact judgment the admission hands the kernel, re-elaborated
    // here so the forgeries land on the term the kernel really checks.
    let mut denoted = denote_bounded_proof_evidence(
        &context(),
        &equal(2, 1),
        &[equal(1, 2)],
        &[],
        &symmetry_proof_evidence(),
    )
    .expect("the proof evidence denotes");
    verify_mathematical_proof_evidence(
        &mut denoted.arena,
        &denoted.proof_evidence,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect("the honest judgment verifies");
    assert_eq!(
        denoted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::EqualitySymmetry
        ]
    );

    // Wrong goal at the kernel: the honest evidence is the cited
    // premise variable `h : Id Int m_a m_b`; claiming the non-canonical
    // orientation `Id Int m_b m_a` — a different denoted type, however
    // propositionally equivalent — mismatches in the kernel.
    let Term::Id { ty, left, right } = denoted.arena.get(denoted.proof_evidence.expected) else {
        panic!("the goal denotes to an identity");
    };
    let forged_goal = denoted.arena.insert(Term::Id {
        ty,
        left: right,
        right: left,
    });
    let mut forged = denoted.proof_evidence.clone();
    forged.expected = forged_goal;
    assert!(matches!(
        verify_mathematical_proof_evidence(
            &mut denoted.arena,
            &forged,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        ),
        Err(CoreError::TypeMismatch { .. })
    ));

    // Wrong proof at the kernel: `refl Int m_a` inhabits
    // `Id Int m_a m_a`, offered for the goal `Id Int m_a m_b` — the
    // endpoints never convert, so the kernel rejects the term.
    let Term::Id {
        ty: carrier,
        left: endpoint,
        ..
    } = denoted.arena.get(denoted.proof_evidence.expected)
    else {
        panic!("the goal denotes to an identity");
    };
    let mut forged = denoted.proof_evidence.clone();
    forged.term = denoted.arena.insert(Term::Refl {
        ty: carrier,
        value: endpoint,
    });
    assert!(matches!(
        verify_mathematical_proof_evidence(
            &mut denoted.arena,
            &forged,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        ),
        Err(CoreError::TypeMismatch { .. })
    ));

    // Forged closure: the judgment commits to exactly the two parameters
    // (the integer carrier is checked inductive, not an assumption). Dropping
    // the last declaration leaves the constant naming it dangling, and the
    // kernel refuses the signature — a missing dependency, not a weaker judgment.
    let sig_len = u32::try_from(denoted.proof_evidence.signature.len()).unwrap();
    assert_eq!(
        proof_evidence_assumption_closure(&denoted.arena, &denoted.proof_evidence),
        BTreeSet::from([sig_len - 2, sig_len - 1])
    );
    let mut forged = denoted.proof_evidence.clone();
    forged.signature.pop();
    assert_eq!(
        verify_mathematical_proof_evidence(
            &mut denoted.arena,
            &forged,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        ),
        Err(CoreError::UnknownDeclaration {
            declaration: sig_len - 1,
            signature_len: (sig_len - 1) as usize,
        })
    );
}

#[test]
fn the_equal_integer_math_citation_crossing_is_judged_by_the_kernel() {
    // The bounded citation matcher accepts `a == b` cited where its lifted
    // `IntegerMathEqual` form is the goal: one normalized relation under
    // the bounded rules. Both sides denote the same `Id Int m_a m_b` now
    // — the `Id`-versus-atom shape crossing is closed — so the kernel
    // judges the citation's own variable as evidence.
    let goal = lift_fixed_integer_relation(&equal(1, 2)).expect("the fixed equality lifts");
    let decision = admit(goal.clone(), &[equal(1, 2)], cite(0, goal))
        .expect("the bounded rules accept the normalized citation");
    assert!(matches!(decision, MathematicalCoreDecision::Judged(_)));
}
