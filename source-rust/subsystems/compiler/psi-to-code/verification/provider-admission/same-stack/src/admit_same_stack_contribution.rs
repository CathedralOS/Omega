// Binds the caller-stack contribution of an opaque same-stack provider to its
// selected provider plan, requirement identity, and admission receipt so native
// call records can carry verified frame evidence through register allocation,
// frame accounting, and image publication.
//
// `admit_same_stack_contribution` verifies that the candidate's plan report
// identity, BLAKE3 plan commitment, and requirement identity match the selected
// plan and that `alignment` is a nonzero power of two. It then derives a compact
// FNV-1a `report_identity` and a domain-separated BLAKE3 `commitment`
// (`omega.task.same-stack-contribution.v1\0`). When an opaque provider reaches
// hosted native bindings whose foreign frames have no finite bound,
// `AdmittedSameStackContribution::with_hosted_foreign_frames` folds those
// sorted, deduplicated receipts into `commitment` under
// `omega.task.same-stack-contribution.hosted.v1\0` so callers inherit the
// hosted-stack requirement.
//
// Scope boundary: this crate validates and seals one provider's stack
// contribution record; it does not compute frame sizes or walk call graphs.
//
// Unit tests live in `tests.rs` (zero-byte leaf digest pin, plan/requirement
// mismatch rejection, zero receipt and invalid alignment rejection, and hosted
// foreign-frame commitment updates).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
use wire::fnv1a::Fnv1a;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackContributionError(pub std::sync::Arc<str>);

impl std::fmt::Display for StackContributionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for StackContributionError {}

macro_rules! normalized_id {
    ($name:ident, $label:literal) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u64);

        impl $name {
            pub fn from_normalized_identity(identity: u64) -> Result<Self, StackContributionError> {
                if identity == 0 {
                    return Err(StackContributionError(
                        format!("normalized {} identity cannot be zero", $label).into(),
                    ));
                }
                Ok(Self(identity))
            }

            pub const fn normalized_identity(self) -> u64 {
                self.0
            }
        }
    };
}

macro_rules! commitment_digest {
    ($name:ident) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub const fn from_digest(digest: [u8; 32]) -> Self {
                Self(digest)
            }

            pub const fn as_bytes(self) -> [u8; 32] {
                self.0
            }

            #[inline]
            pub const fn is_zero(self) -> bool {
                let mut byte_index = 0;
                while byte_index < 32 {
                    if self.0[byte_index] != 0 {
                        return false;
                    }
                    byte_index += 1;
                }
                true
            }
        }
    };
}

normalized_id!(
    AdmittedStackContributionReportId,
    "admitted-stack-contribution-report"
);
normalized_id!(
    SameStackContributionAdmissionReceiptId,
    "same-stack-contribution-admission-receipt"
);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SameStackContributionAdmissionCandidate {
    pub provider_plan_report_identity: u64, // Historical compact report coordinate; not admission authority.
    pub provider_plan_commitment: SameStackProviderPlanCommitment, // Strong BLAKE3 identity of the selected provider plan.
    pub requirement_identity: terminal_psi::TerminalIdentityIndex,
    pub receipt: SameStackContributionAdmissionReceiptId,
    pub bytes: u64,
    pub alignment: u64,
}

commitment_digest!(SameStackProviderPlanCommitment);
commitment_digest!(SameStackContributionCommitment);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct AdmittedSameStackContribution {
    report_identity: AdmittedStackContributionReportId,
    commitment: SameStackContributionCommitment, // BLAKE3 commitment over the contribution and any folded `hosted_foreign_frames`.
    provider_plan_report_identity: u64,
    provider_plan_commitment: SameStackProviderPlanCommitment,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    receipt: SameStackContributionAdmissionReceiptId,
    bytes: u64,
    alignment: u64,                       // Guaranteed nonzero power of two.
    hosted_foreign_frames: Vec<[u8; 32]>, // Sorted and deduplicated receipts of unbounded hosted foreign callees.
}

impl AdmittedSameStackContribution {
    /// Carry the hosted native bindings an opaque same-stack provider reaches.
    /// Their foreign frames have no finite bound, so the caller inherits them
    /// and must itself run on a hosted stack with loader headroom.
    #[must_use]
    pub fn with_hosted_foreign_frames(
        mut self,
        receipts: impl IntoIterator<Item = [u8; 32]>,
    ) -> Self {
        let mut merged = self.hosted_foreign_frames;
        let previous_len = merged.len();
        merged.extend(receipts);
        if merged.len() == previous_len {
            self.hosted_foreign_frames = merged;
            return self;
        }
        if merged.len() > 1 {
            if !merged.is_sorted() {
                merged.sort_unstable();
            }
            merged.dedup();
        }
        self.hosted_foreign_frames = merged;
        if self.hosted_foreign_frames.len() == previous_len {
            return self;
        }
        let base_commitment = self.base_commitment();
        let mut hash = wire::digest_encoder::DomainDigestEncoder::new(
            b"omega.task.same-stack-contribution.hosted.v1\0",
        );
        hash.raw(&base_commitment.as_bytes());
        hash.u64(self.hosted_foreign_frames.len() as u64);
        for receipt in &self.hosted_foreign_frames {
            hash.raw(receipt);
        }
        self.commitment = SameStackContributionCommitment::from_digest(hash.finish());
        self
    }

    #[inline]
    fn base_commitment(&self) -> SameStackContributionCommitment {
        admitted_contribution_commitment_fields(
            self.provider_plan_report_identity,
            self.provider_plan_commitment,
            self.requirement_identity,
            self.receipt,
            self.bytes,
            self.alignment,
        )
    }

    /// Hosted native-binding receipts whose unbounded frames run above `bytes`.
    pub fn hosted_foreign_frames(&self) -> &[[u8; 32]] {
        &self.hosted_foreign_frames
    }

    pub const fn report_identity(&self) -> AdmittedStackContributionReportId {
        self.report_identity
    }

    pub const fn commitment(&self) -> SameStackContributionCommitment {
        self.commitment
    }

    pub const fn provider_plan_report_identity(&self) -> u64 {
        self.provider_plan_report_identity
    }

    pub const fn provider_plan_commitment(&self) -> SameStackProviderPlanCommitment {
        self.provider_plan_commitment
    }

    pub const fn requirement_identity(&self) -> terminal_psi::TerminalIdentityIndex {
        self.requirement_identity
    }

    pub const fn receipt(&self) -> SameStackContributionAdmissionReceiptId {
        self.receipt
    }

    pub const fn bytes(&self) -> u64 {
        self.bytes
    }

    pub const fn alignment(&self) -> u64 {
        self.alignment
    }
}

pub fn admit_same_stack_contribution(
    candidate: SameStackContributionAdmissionCandidate,
    selected_provider_plan_report_identity: u64,
    selected_provider_plan_commitment: SameStackProviderPlanCommitment,
    selected_requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> Result<AdmittedSameStackContribution, StackContributionError> {
    if selected_provider_plan_report_identity == 0 {
        return Err(StackContributionError(
            "selected provider-plan report identity for same-stack admission cannot be zero".into(),
        ));
    }
    if selected_provider_plan_commitment.is_zero() {
        return Err(StackContributionError(
            "selected provider-plan commitment for same-stack admission cannot be zero".into(),
        ));
    }
    if candidate.provider_plan_report_identity != selected_provider_plan_report_identity {
        return Err(StackContributionError(
            format!(
                "same-stack admission provider-plan report identity 0x{:016x} does not match selected report identity 0x{selected_provider_plan_report_identity:016x}",
                candidate.provider_plan_report_identity
            )
            .into(),
        ));
    }
    if candidate.provider_plan_commitment.is_zero()
        || candidate.provider_plan_commitment != selected_provider_plan_commitment
    {
        return Err(StackContributionError(
            "same-stack admission provider-plan commitment does not match the exact selected plan"
                .into(),
        ));
    }
    if selected_requirement_identity.is_absent() {
        return Err(StackContributionError(
            "selected requirement identity for same-stack admission cannot be absent".into(),
        ));
    }
    if candidate.requirement_identity != selected_requirement_identity {
        return Err(StackContributionError(
            "same-stack admission requirement identity does not match the selected identity".into(),
        ));
    }
    if !candidate.alignment.is_power_of_two() {
        return Err(StackContributionError(
            format!(
                "same-stack admission alignment {} is not a nonzero power of two",
                candidate.alignment
            )
            .into(),
        ));
    }

    let report_identity =
        AdmittedStackContributionReportId(admitted_contribution_report_fingerprint(&candidate));
    let commitment = admitted_contribution_commitment(&candidate);
    Ok(AdmittedSameStackContribution {
        report_identity,
        commitment,
        provider_plan_report_identity: candidate.provider_plan_report_identity,
        provider_plan_commitment: candidate.provider_plan_commitment,
        requirement_identity: candidate.requirement_identity,
        receipt: candidate.receipt,
        bytes: candidate.bytes,
        alignment: candidate.alignment,
        hosted_foreign_frames: Vec::new(),
    })
}

#[inline]
fn admitted_contribution_report_fingerprint(
    candidate: &SameStackContributionAdmissionCandidate,
) -> u64 {
    let mut hash = Fnv1a::new();
    hash.u64(candidate.provider_plan_report_identity);
    hash.bytes(&candidate.provider_plan_commitment.as_bytes());
    hash.u64(candidate.requirement_identity.0 as u64);
    hash.u64(candidate.receipt.normalized_identity());
    hash.u64(candidate.bytes);
    hash.u64(candidate.alignment);
    hash.finish_or(Fnv1a::OFFSET_BASIS)
}

#[inline]
fn admitted_contribution_commitment(
    candidate: &SameStackContributionAdmissionCandidate,
) -> SameStackContributionCommitment {
    admitted_contribution_commitment_fields(
        candidate.provider_plan_report_identity,
        candidate.provider_plan_commitment,
        candidate.requirement_identity,
        candidate.receipt,
        candidate.bytes,
        candidate.alignment,
    )
}

#[inline]
fn admitted_contribution_commitment_fields(
    provider_plan_report_identity: u64,
    provider_plan_commitment: SameStackProviderPlanCommitment,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    receipt: SameStackContributionAdmissionReceiptId,
    bytes: u64,
    alignment: u64,
) -> SameStackContributionCommitment {
    let mut hash =
        wire::digest_encoder::DomainDigestEncoder::new(b"omega.task.same-stack-contribution.v1\0");
    hash.u64(provider_plan_report_identity);
    hash.raw(&provider_plan_commitment.as_bytes());
    hash.u32(requirement_identity.0);
    hash.u64(receipt.normalized_identity());
    hash.u64(bytes);
    hash.u64(alignment);
    SameStackContributionCommitment::from_digest(hash.finish())
}

#[cfg(test)]
mod tests;
