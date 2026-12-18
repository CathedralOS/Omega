// Shared kernel verification, forged-goal rejection, and refusal helpers for bounded denotation tests.

use mathematical_kernel::{Budget, DEFAULT_CONVERSION_STEPS, verify_mathematical_proof_evidence};
use semantic_vocabulary::{Proposition, PropositionContext};

use super::{BoundedDenotation, verify_bounded_proof_evidence};
use crate::proof::ProofNode;

pub(crate) fn verify_and_assert_forged(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> BoundedDenotation {
    let mut denoted = verify_bounded_proof_evidence(
        context,
        goal,
        assumptions,
        axioms,
        proof,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect("checked proof evidence must pass the kernel");
    let mut forged = denoted.proof_evidence.clone();
    forged.expected = denoted.denotation_forged_falsehood();
    verify_mathematical_proof_evidence(
        &mut denoted.arena,
        &forged,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect_err("forged expectation must be rejected");
    denoted
}

pub(crate) fn assert_refused(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) {
    let result = verify_bounded_proof_evidence(
        context,
        goal,
        assumptions,
        axioms,
        proof,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    );
    assert!(result.is_err(), "invalid proof evidence must be refused");
}
