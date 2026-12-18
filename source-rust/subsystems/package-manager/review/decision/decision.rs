// Mechanism (Notes Last Updated: 2026-12-17)
//
// We resolve root-project policy choices (`resolve_package_policy_decisions`)
// over one complete `PackagePolicyChangeSet` and delegate editable review
// document rendering and recovery to `document.rs`.
//
// A comparison already owns checked findings, their source associations, and
// its top-level `PackagePolicyChangeFingerprint`. `resolve_package_policy_decisions`
// verifies the caller's comparison fingerprint, collects every decision subject
// (root-role flip, source replacement, and policy row change) into a sorted
// table, and requires exactly one `PackagePolicyDecision`
// (`AcceptCandidateChange` or `RejectCandidateChange`) for every blocking
// subject — rejecting unknown, missing, duplicate, stale, or advisory-only
// choices.

// Scope Boundary
//
// This module binds user decisions to one exact policy comparison and renders
// or recovers the editable review document (`document.rs`). It does not
// compute policy diffs (`review/compare`), mutate lockfiles (`transaction`), or
// re-run candidate compilation (`review/candidate`).

mod document;

pub(crate) use document::{
    PackagePolicyReviewError, recover_package_policy_review, render_build_lineage,
    render_build_request, render_package_policy_review,
};

use crate::review::timings;
use crate::review::{PackagePolicyChangeFingerprint, PackagePolicyChangeSet};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum ReviewOnlyRootPolicyDisposition {
    AcceptCandidateChange,
    RejectCandidateChange,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PackagePolicyDecisionSubject {
    RootRole,
    SourceReplacement([u8; 32]),
    Row([u8; 32]),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackagePolicyDecision {
    pub subject: PackagePolicyDecisionSubject,
    pub disposition: ReviewOnlyRootPolicyDisposition,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackagePolicyResolution {
    comparison: PackagePolicyChangeFingerprint, // Exact comparison fingerprint these decisions answer.
    decisions: Vec<PackagePolicyDecision>, // Sorted by `subject`; contains exactly one decision per required subject.
}

impl PackagePolicyResolution {
    pub const fn comparison(&self) -> PackagePolicyChangeFingerprint {
        self.comparison
    }

    pub fn decisions(&self) -> &[PackagePolicyDecision] {
        &self.decisions
    }

    pub(crate) fn all_required_changes_accepted(&self) -> bool {
        self.decisions.iter().all(|decision| {
            decision.disposition == ReviewOnlyRootPolicyDisposition::AcceptCandidateChange
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackagePolicyDecisionError {
    WrongComparison,
    TooManyDecisions,
    UnknownSubject(PackagePolicyDecisionSubject),
    NonBlockingChange(PackagePolicyDecisionSubject),
    DuplicateDecision(PackagePolicyDecisionSubject),
    MissingDecision(PackagePolicyDecisionSubject),
    DuplicateComparisonSubject(PackagePolicyDecisionSubject),
    AllocationFailed,
}

impl fmt::Display for PackagePolicyDecisionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongComparison => formatter.write_str(
                "package decisions belong to a different baseline, candidate, graph, or target",
            ),
            Self::TooManyDecisions => {
                formatter.write_str("package decisions exceed the number of required choices")
            }
            Self::UnknownSubject(subject) => {
                write!(
                    formatter,
                    "package decision references an unknown change: {subject:?}"
                )
            }
            Self::NonBlockingChange(subject) => {
                write!(
                    formatter,
                    "package change does not require a decision: {subject:?}"
                )
            }
            Self::DuplicateDecision(subject) => {
                write!(formatter, "package decisions repeat a change: {subject:?}")
            }
            Self::MissingDecision(subject) => {
                write!(
                    formatter,
                    "package change needs an explicit decision: {subject:?}"
                )
            }
            Self::DuplicateComparisonSubject(subject) => {
                write!(
                    formatter,
                    "package comparison repeats a decision subject: {subject:?}"
                )
            }
            Self::AllocationFailed => formatter.write_str("package decision allocation failed"),
        }
    }
}

impl std::error::Error for PackagePolicyDecisionError {}

pub(crate) fn resolve_package_policy_decisions(
    changes: &PackagePolicyChangeSet,
    comparison: [u8; 32],
    decisions: &[PackagePolicyDecision],
) -> Result<PackagePolicyResolution, PackagePolicyDecisionError> {
    let _stage = timings::stage("policy_decision_resolution");
    use PackagePolicyDecisionError as Error;
    use PackagePolicyDecisionSubject as Subject;

    if comparison != changes.fingerprint().digest() {
        return Err(Error::WrongComparison);
    }
    let row_count = changes
        .packages()
        .iter()
        .try_fold(0usize, |count, package| {
            count
                .checked_add(package.rows().len())
                .ok_or(Error::AllocationFailed)
        })?;
    let count = row_count
        .checked_add(usize::from(changes.root_role_change().is_some()))
        .and_then(|count| count.checked_add(changes.source_replacements().len()))
        .ok_or(Error::AllocationFailed)?;
    let mut subjects = Vec::new();
    crate::reserve!(subjects, count, Error);
    let mut required_count = 0usize;
    if changes.root_role_change().is_some() {
        subjects.push((Subject::RootRole, true));
        required_count += 1;
    }
    let source_replacements = changes.source_replacements();
    required_count += source_replacements.len();
    subjects.extend(source_replacements.iter().map(|replacement| {
        (
            Subject::SourceReplacement(replacement.fingerprint().digest()),
            true,
        )
    }));
    for package in changes.packages() {
        subjects.extend(package.rows().iter().map(|row| {
            let required = row.requires_decision();
            required_count += usize::from(required);
            (Subject::Row(row.fingerprint().digest()), required)
        }));
    }
    if subjects.len() > 1 && !subjects.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        subjects.sort_unstable_by_key(|(subject, _)| *subject);
        for repeated in subjects.windows(2) {
            if repeated[0].0 == repeated[1].0 {
                return Err(Error::DuplicateComparisonSubject(repeated[0].0));
            }
        }
    }
    if decisions.len() > required_count {
        return Err(Error::TooManyDecisions);
    }
    let mut sorted = Vec::new();
    crate::reserve!(sorted, decisions.len(), Error);
    for decision in decisions {
        let index = lookup_subject_index(&subjects, decision.subject)
            .ok_or(Error::UnknownSubject(decision.subject))?;
        if !subjects[index].1 {
            return Err(Error::NonBlockingChange(decision.subject));
        }
        sorted.push(*decision);
    }
    if sorted.len() > 1
        && !sorted
            .windows(2)
            .all(|pair| pair[0].subject < pair[1].subject)
    {
        sorted.sort_unstable_by_key(|decision| decision.subject);
        for repeated in sorted.windows(2) {
            if repeated[0].subject == repeated[1].subject {
                return Err(Error::DuplicateDecision(repeated[0].subject));
            }
        }
    }
    let mut selected = sorted.iter();
    for (subject, required) in subjects {
        if required
            && selected
                .next()
                .is_none_or(|decision| decision.subject != subject)
        {
            return Err(Error::MissingDecision(subject));
        }
    }
    Ok(PackagePolicyResolution {
        comparison: changes.fingerprint(),
        decisions: sorted,
    })
}

fn lookup_subject_index<S: Ord + Copy>(subjects: &[(S, bool)], target: S) -> Option<usize> {
    let (first, _) = subjects.first()?;
    match first.cmp(&target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = subjects.len() - 1;
    if last_index == 0 {
        return None;
    }
    match subjects[last_index].0.cmp(&target) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    subjects[1..last_index]
        .binary_search_by_key(&target, |(subject, _)| *subject)
        .ok()
        .map(|offset| offset + 1)
}
