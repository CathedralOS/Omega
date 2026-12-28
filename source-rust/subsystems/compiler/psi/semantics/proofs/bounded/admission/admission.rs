// Verifies an `Obligation` against its selected `EvidenceRoute` and authorized
// premises, returning an `AcceptedFact` that records the checked route.
//
// `verify_obligation_with_machine_parameters` validates `obligation.proposition`
// against `PropositionContext` first, then dispatches by route: `KernelDerived`
// runs `decide_validated_primitive`; `ProofEvidenceDerived` checks the proof tree
// through `accept_proof_evidence_with_machine_parameters` and preserves the
// envelope identity and `ProofSystemMarker`; `Admitted` enforces the fail-closed
// authorization ladder below; and `SourceChecked` is rejected outside operation
// checking.
//
// Scope boundary: receiver-side admission evidence is never accepted here
// (`AdmissionNotAcceptedByProfile`), and `SourceChecked` routes are only valid
// inside an enclosing operation gate.

pub use terminal_psi::ProofSystemMarker;
pub use terminal_psi::{AdmissionEvidence, AdmissionKind, EvidenceRoute, ProofEvidenceEnvelope};

use semantic_vocabulary::{
    AdmissionSiteId, EvidenceIdentity, ObligationId, Proposition, PropositionContext,
};

use crate::{PrimitiveJudgment, ProofEvidenceAcceptance};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AuthorizedAdmission {
    pub site: AdmissionSiteId, // Exact admission site authorized for this obligation.
    pub kind: AdmissionKind,   // Must match `AdmissionEvidence.kind` verbatim.
    pub authority_identity: EvidenceIdentity, // Prevents substituting another authority's evidence.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationClass {
    Derivable,
    AdmissionAuthorized(AuthorizedAdmission),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Obligation {
    pub id: ObligationId,
    pub proposition: Proposition,
    pub class: ObligationClass,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcceptedFactRoute {
    KernelDerived(PrimitiveJudgment),
    ProofEvidenceDerived {
        identity: EvidenceIdentity,
        proof_system_marker: ProofSystemMarker,
        acceptance: ProofEvidenceAcceptance,
    },
    Admitted(AdmissionEvidence),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedFact {
    pub obligation: ObligationId,
    pub proposition: Proposition,
    pub route: AcceptedFactRoute,
}

pub fn verify_proof_evidence_borrowed(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof_evidence: ProofEvidenceEnvelope<&crate::ProofNode>,
) -> Result<AcceptedFactRoute, EvidenceError> {
    context
        .validate(goal)
        .map_err(EvidenceError::MalformedProposition)?;
    let acceptance = crate::proof::accept_proof_evidence_validated(
        context,
        goal,
        assumptions,
        semantic_axioms,
        &[],
        proof_evidence.proof,
    )
    .map_err(EvidenceError::ProofEvidence)?;
    Ok(AcceptedFactRoute::ProofEvidenceDerived {
        identity: proof_evidence.identity,
        proof_system_marker: proof_evidence.proof_system_marker,
        acceptance,
    })
}

pub fn verify_obligation(
    context: &PropositionContext,
    obligation: &Obligation,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    route: EvidenceRoute<&crate::ProofNode>,
) -> Result<AcceptedFact, EvidenceError> {
    verify_obligation_with_machine_parameters(
        context,
        obligation,
        assumptions,
        semantic_axioms,
        &[],
        route,
    )
}

pub fn verify_obligation_with_machine_parameters(
    context: &PropositionContext,
    obligation: &Obligation,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    machine_parameter_values: &[semantic_vocabulary::ValueId],
    route: EvidenceRoute<&crate::ProofNode>,
) -> Result<AcceptedFact, EvidenceError> {
    context
        .validate(&obligation.proposition)
        .map_err(EvidenceError::MalformedProposition)?;
    let route = match route {
        EvidenceRoute::KernelDerived(judgment) => {
            crate::kernel::decide_validated_primitive(&obligation.proposition, judgment)
                .map_err(EvidenceError::Kernel)?;
            AcceptedFactRoute::KernelDerived(judgment)
        }
        EvidenceRoute::ProofEvidenceDerived(proof_evidence) => {
            let acceptance = crate::proof::accept_proof_evidence_validated(
                context,
                &obligation.proposition,
                assumptions,
                semantic_axioms,
                machine_parameter_values,
                proof_evidence.proof,
            )
            .map_err(EvidenceError::ProofEvidence)?;
            AcceptedFactRoute::ProofEvidenceDerived {
                identity: proof_evidence.identity,
                proof_system_marker: proof_evidence.proof_system_marker,
                acceptance,
            }
        }
        EvidenceRoute::Admitted(evidence) => {
            // Check in strict priority order: an obligation must be authorized for
            // admission, must not already be derivable by a primitive judgment, and
            // must match site/kind/authority before failing closed at the profile gate.
            let ObligationClass::AdmissionAuthorized(authorized) = obligation.class else {
                return Err(EvidenceError::AdmissionCannotReplaceDerivation);
            };
            if primitive_derivation(&obligation.proposition).is_some() {
                return Err(EvidenceError::AdmissionCannotReplaceDerivation);
            }
            if evidence.site != authorized.site
                || evidence.kind != authorized.kind
                || evidence.authority_identity != authorized.authority_identity
            {
                return Err(EvidenceError::AdmissionSiteMismatch);
            }
            return Err(EvidenceError::AdmissionNotAcceptedByProfile);
        }
        EvidenceRoute::SourceChecked => {
            return Err(EvidenceError::SourceCheckedOutsideOperation);
        }
    };
    Ok(AcceptedFact {
        obligation: obligation.id,
        proposition: obligation.proposition.clone(),
        route,
    })
}

fn primitive_derivation(proposition: &Proposition) -> Option<PrimitiveJudgment> {
    if *proposition == Proposition::Truth {
        return Some(PrimitiveJudgment::Truth);
    }
    crate::kernel::check_proposition_integer_math_size(proposition).ok()?;
    [
        PrimitiveJudgment::ReflexiveEquality,
        PrimitiveJudgment::ClosedIntegerRelation,
        PrimitiveJudgment::ClosedIeeeFloatRelation,
        PrimitiveJudgment::IntegerCarrierBound,
    ]
    .into_iter()
    .find(|judgment| {
        crate::kernel::decide_validated_primitive_after_size_check(proposition, *judgment).is_ok()
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceError {
    MalformedProposition(semantic_vocabulary::PropositionError),
    Kernel(crate::KernelError),
    ProofEvidence(crate::ProofError),
    AdmissionCannotReplaceDerivation,
    AdmissionSiteMismatch,
    AdmissionNotAcceptedByProfile,
    SourceCheckedOutsideOperation,
}

impl std::fmt::Display for EvidenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ProofEvidence(error) => write!(formatter, "proof evidence: {error}"),
            Self::MalformedProposition(_)
            | Self::Kernel(_)
            | Self::AdmissionCannotReplaceDerivation
            | Self::AdmissionSiteMismatch
            | Self::AdmissionNotAcceptedByProfile
            | Self::SourceCheckedOutsideOperation => write!(formatter, "{self:?}"),
        }
    }
}

impl std::error::Error for EvidenceError {}

#[cfg(test)]
mod tests;
