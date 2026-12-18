// We capture a complete `PackagePolicyResolution` into inert historical
// decisions while enforcing the canonical text byte ceiling upfront.

use super::{
    HistoricalPackagePolicyDecision, HistoricalPackagePolicyDecisionSubject as Subject,
    HistoricalPackagePolicyDecisions, HistoricalPackagePolicyError as Error,
    HistoricalPackagePolicyLimits,
};
use crate::resolution::graph::CanonicalSourceClosureSubject;
use crate::review::{
    PackagePolicyChangeSet, PackagePolicyDecisionSubject, PackagePolicyResolution,
};

impl HistoricalPackagePolicyDecisions {
    pub(crate) fn capture_policy(
        source: &CanonicalSourceClosureSubject,
        changes: &PackagePolicyChangeSet,
        resolution: &PackagePolicyResolution,
        limits: HistoricalPackagePolicyLimits,
    ) -> Result<Self, Error> {
        let limits = limits.bounded();
        if changes.candidate_source_subject() != source.fingerprint() {
            return Err(Error::SourceSubjectMismatch);
        }
        if resolution.comparison() != changes.fingerprint() {
            return Err(Error::ResolutionMismatch);
        }
        let supplied = resolution.decisions();
        if supplied.len() > limits.maximum_decisions {
            return Err(Error::DecisionLimitExceeded);
        }
        // `"decision root-role accept\n"` is the shortest possible decision line,
        // so exceeding this count guarantees we will blow `maximum_bytes` before
        // we allocate the `decisions` vector.
        if supplied.len() > limits.maximum_bytes / "decision root-role accept\n".len() {
            return Err(Error::ByteLimitExceeded);
        }
        let mut decisions = Vec::new();
        crate::reserve!(decisions, supplied.len(), Error);
        decisions.extend(
            supplied
                .iter()
                .map(|decision| HistoricalPackagePolicyDecision {
                    subject: match decision.subject {
                        PackagePolicyDecisionSubject::RootRole => Subject::RootRole,
                        PackagePolicyDecisionSubject::SourceReplacement(digest) => {
                            Subject::SourceReplacement(digest)
                        }
                        PackagePolicyDecisionSubject::Row(digest) => Subject::Row(digest),
                    },
                    disposition: decision.disposition,
                }),
        );
        let history = Self {
            source_subject: source.fingerprint().clone(),
            baseline_source_subject: changes
                .baseline_source_subject()
                .map(|source| *source.as_bytes()),
            comparison: resolution.comparison().digest(),
            decisions,
        };
        history.canonical_text_length(source, limits)?;
        Ok(history)
    }
}
