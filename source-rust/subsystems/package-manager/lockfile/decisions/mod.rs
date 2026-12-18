// We record source-scoped historical policy decisions and their bounded
// canonical text representation for one exact source subject (including its
// target). Complete-policy subjects (`RootRole`, `SourceReplacement`, and
// `Row`) are keyed by comparison digests rather than candidate-graph indices so
// removed packages and replaced roots need no invented owner.
//
// `capture_policy` in `policy.rs` snapshots a complete `PackagePolicyResolution`
// under the byte and count ceilings, and `text.rs` serializes and recovers the
// `omega-policy-decisions 2` text framing while enforcing strict ascending
// subject order and bounded owned-byte usage.

// Scope boundary: this module stores inert historical intent only. Recovery
// validates structure and source association rather than whether an audit
// occurred, and we deliberately provide no conversion back to a fresh
// root-policy resolution — rejections stay rejections, and recording a decision
// cannot by itself authorize publication.

mod policy;
mod text;

use crate::resolution::graph::CanonicalSourceClosureSubjectFingerprint;
use crate::review::ReviewOnlyRootPolicyDisposition;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum HistoricalPackagePolicyDecisionSubject {
    RootRole,
    SourceReplacement([u8; 32]),
    Row([u8; 32]),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HistoricalPackagePolicyDecision {
    subject: HistoricalPackagePolicyDecisionSubject,
    disposition: ReviewOnlyRootPolicyDisposition,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HistoricalPackagePolicyDecisions {
    source_subject: CanonicalSourceClosureSubjectFingerprint,
    baseline_source_subject: Option<[u8; 32]>,
    comparison: [u8; 32],
    decisions: Vec<HistoricalPackagePolicyDecision>, // Strictly sorted by `subject` with no duplicates.
}

impl HistoricalPackagePolicyDecisions {
    pub const fn source_subject(&self) -> &CanonicalSourceClosureSubjectFingerprint {
        &self.source_subject
    }

    pub fn decisions(&self) -> &[HistoricalPackagePolicyDecision] {
        &self.decisions
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HistoricalPackagePolicyRecoveryUsage {
    owned_bytes: usize,
    decisions: usize,
}

impl HistoricalPackagePolicyRecoveryUsage {
    pub const fn owned_bytes(&self) -> usize {
        self.owned_bytes
    }

    pub const fn decisions(&self) -> usize {
        self.decisions
    }

    fn for_policy_decisions(
        decisions: usize,
        maximum_owned_bytes: usize,
    ) -> Result<Self, HistoricalPackagePolicyError> {
        let owned_bytes = decisions
            .checked_mul(std::mem::size_of::<HistoricalPackagePolicyDecision>())
            .filter(|bytes| *bytes <= maximum_owned_bytes)
            .ok_or(HistoricalPackagePolicyError::AllocationLimitExceeded)?;
        Ok(Self {
            owned_bytes,
            decisions,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HistoricalPackagePolicyLimits {
    maximum_bytes: usize,
    maximum_decisions: usize,
}

impl HistoricalPackagePolicyLimits {
    pub const fn new(maximum_bytes: usize, maximum_decisions: usize) -> Self {
        Self {
            maximum_bytes,
            maximum_decisions,
        }
    }

    fn bounded(self) -> Self {
        Self::new(
            self.maximum_bytes.min(8 * 1024 * 1024),
            self.maximum_decisions.min(65_536),
        )
    }
}

impl Default for HistoricalPackagePolicyLimits {
    fn default() -> Self {
        Self::new(8 * 1024 * 1024, 65_536)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum HistoricalPackagePolicyError {
    ByteLimitExceeded,
    DecisionLimitExceeded,
    AllocationLimitExceeded,
    AllocationFailed,
    InvalidFraming,
    UnsupportedVersion,
    SourceSubjectMismatch,
    NonCanonicalDecisions,
    ResolutionMismatch,
}

impl fmt::Display for HistoricalPackagePolicyError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::ByteLimitExceeded => "historical policy exceeds the record-byte limit",
            Self::DecisionLimitExceeded => "historical policy exceeds the decision limit",
            Self::AllocationLimitExceeded => "historical policy exceeds the owned-storage limit",
            Self::AllocationFailed => "historical policy allocation failed",
            Self::InvalidFraming => "historical policy has invalid canonical framing",
            Self::UnsupportedVersion => "unsupported historical policy version; archive omega.lock and run omega packages update for a fresh review",
            Self::SourceSubjectMismatch => "historical policy belongs to a different source graph, root, or target",
            Self::NonCanonicalDecisions => "historical policy repeats or misorders decisions",
            Self::ResolutionMismatch => "historical policy capture requires the exact complete current resolution",
        })
    }
}

impl std::error::Error for HistoricalPackagePolicyError {}
