use mathematical_kernel::{Budget, DEFAULT_CONVERSION_STEPS, verify_mathematical_certificate};
use semantic_vocabulary::{Proposition, PropositionContext};

use super::{BoundedDenotation, verify_bounded_certificate};
use crate::proof::ProofNode;

pub(crate) fn verify_and_assert_forged(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> BoundedDenotation {
    let mut denoted = verify_bounded_certificate(
        context,
        goal,
        assumptions,
        axioms,
        proof,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect("checked certificate must pass the kernel");
    let mut forged = denoted.certificate.clone();
    forged.expected = denoted.denotation_forged_falsehood();
    verify_mathematical_certificate(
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
    let result = verify_bounded_certificate(
        context,
        goal,
        assumptions,
        axioms,
        proof,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    );
    assert!(result.is_err(), "invalid certificate must be refused");
}
