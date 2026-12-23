//! Review the packages in one resolved source closure. The first pass discovers consumer
//! bindings and the second records evidence against those bindings. Both share the same accounting.

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We drive two-pass candidate review (`review_resolved_packages`) over one
// `ExactTargetPackageSourceClosure` using a single `PackageBuildSession` so
// resource accounting accumulates across both passes:
//   1. Discovery pass: derives the `PackageOccurrenceRoster` and reviews every
//      package occurrence in dependency-first order (`occurrences.rs` /
//      `occurrences/fresh.rs`), retaining checked source reviews and products
//      for potential reuse.
//   2. Bound pass: extracts non-authoritative semantic-binding proposals from
//      the discovery pass (`semantic_bindings.rs`). If no bindings were
//      discovered, discovery's reviews are final. Otherwise we run a second
//      pass with those bindings attached, carrying forward unchanged
//      occurrences and reusing discovery's checked source judgment whenever
//      only downstream bindings changed.
//
// Eligible immutable bundled dependencies (`bundled_review_store.rs`) can hit
// the in-process retained review table and skip duplicate Product review within
// one invocation after full occurrence-key and eligibility verification.

// Scope Boundary
//
// This module produces a fresh `CompilerIssuedPackageReviewSet` bound to
// resolver-owned source custody (`custody.rs`, `review_set.rs`). It does not
// compare candidate reviews against an accepted lockfile baseline
// (`review/compare`) or resolve user accept/reject decisions (`review/decision`).

mod bundled_review_store;
mod custody;
mod error;
mod occurrences;
mod review_set;
mod semantic_bindings;

pub(crate) use bundled_review_store::{
    clear_in_process_bundled_reviews, evaluated_build_product_digest,
    is_eligible_bundled_review_evaluated,
};
pub(crate) use custody::verify_transitive_source_custody;
pub use error::{CompileResolvedPackageReviewCause, CompileResolvedPackageReviewsError};
pub use review_set::PackageSourceVerificationPhase;
pub(crate) use review_set::{CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet};
pub(crate) use semantic_bindings::ConsumerScopedSemanticBindingReviewInput;

use crate::resolution::graph::CanonicalSourceClosureSubject;
use package_compilation::build_execution::BuildSnapshotRequest;

use crate::build_session::PackageBuildSession;
use crate::resolution::graph::ExactTargetPackageSourceClosure;
use crate::review::timings;
use occurrences::{PackageReviewPass, RetainedPackageReviews};
use semantic_bindings::{candidate_semantic_binding_inputs, semantic_bindings_by_consumer};

pub(crate) use crate::build_session::PackageSourceBindings;

#[derive(Clone, Copy)]
pub(crate) struct CandidateReview<'request, 'closure> {
    pub target_closure: &'request ExactTargetPackageSourceClosure<'closure>,
    pub root_build_snapshot: Option<&'request BuildSnapshotRequest>, // Applied only to the closure root; dependencies always use activation snapshots.
}

pub(crate) fn review_resolved_packages(
    candidate: CandidateReview<'_, '_>,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<CompilerIssuedPackageReviewSet, CompileResolvedPackageReviewsError> {
    session.require_open()?;
    let result = review_candidate(candidate, session, source_bindings, builds);
    let accounting = match &result {
        Ok(compiled) => compiled.source_completion_accounting(),
        Err(error) => error
            .source_completion_accounting()
            .cloned()
            .unwrap_or_default(),
    };
    session.record_source_completion(accounting);
    result.map(|compiled| compiled.reviews)
}

fn review_candidate(
    candidate: CandidateReview<'_, '_>,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let CandidateReview {
        target_closure,
        root_build_snapshot,
    } = candidate;
    let _requested = timings::requested(source_bindings.collect_timings);
    let _stage = timings::stage("candidate_compilation");
    source_bindings.size_for(target_closure.source_closure());
    let roster = derive_pass_roster(target_closure)?;
    let preliminary = {
        let _pass = timings::subject_stage(|| {
            format!(
                "review_pass discovery root={}",
                target_closure
                    .source_closure()
                    .graph()
                    .root()
                    .name()
                    .as_str()
            )
        });
        note_pass_accounting("discovery", || {
            review_pass_with_roster(
                target_closure,
                &roster,
                &[],
                root_build_snapshot,
                None,
                true,
                session,
                source_bindings,
                builds,
            )
        })?
    };
    let discovered = candidate_semantic_binding_inputs(
        &preliminary.reviews,
        target_closure.source_closure().graph().root(),
    )
    .map_err(|error| {
        error.with_source_completion_accounting(preliminary.source_completion_accounting())
    })?;
    if discovered.is_empty() {
        return Ok(preliminary);
    }
    let accounting = preliminary.source_completion_accounting();
    let _pass = timings::subject_stage(|| {
        format!(
            "review_pass bound root={} discovered_bindings={}",
            target_closure
                .source_closure()
                .graph()
                .root()
                .name()
                .as_str(),
            discovered.len()
        )
    });
    note_pass_accounting("bound", || {
        review_pass_with_roster(
            target_closure,
            &roster,
            &discovered,
            root_build_snapshot,
            Some(preliminary),
            false,
            session,
            source_bindings,
            builds,
        )
    })
    .map_err(|error| error.with_source_completion_accounting(accounting))
}

fn note_pass_accounting(
    pass: &'static str,
    run: impl FnOnce() -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError>,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let result = run()?;
    let occurrences = result.occurrences.len();
    let carried = result.carried;
    let reused_source = result.reused_source;
    timings::note(|| {
        format!(
            "review_pass {pass} occurrences={occurrences} carried={carried} reused_source={reused_source}"
        )
    });
    Ok(result)
}

fn derive_pass_roster(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
) -> Result<crate::lock::PackageOccurrenceRoster, CompileResolvedPackageReviewsError> {
    let closure = target_closure.source_closure();
    let source = CanonicalSourceClosureSubject::from_resolved(target_closure, Default::default())
        .map_err(|error| {
        CompileResolvedPackageReviewsError::new(
            crate::review::CompileResolvedPackageReviewCause::Projection {
                package: closure.graph().root().clone(),
                diagnostics: vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid),
                ],
            },
        )
    })?;
    crate::lock::PackageOccurrenceRoster::derive(&source).map_err(|error| {
        CompileResolvedPackageReviewsError::new(
            crate::review::CompileResolvedPackageReviewCause::Projection {
                package: closure.graph().root().clone(),
                diagnostics: vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid),
                ],
            },
        )
    })
}

fn review_pass_with_roster(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
    roster: &crate::lock::PackageOccurrenceRoster,
    bindings: &[ConsumerScopedSemanticBindingReviewInput],
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    prior: Option<RetainedPackageReviews>,
    retain_source_reviews: bool,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
    let execution_profile = target::TargetProfile::host_if_supported();
    let bindings =
        semantic_bindings_by_consumer(target_closure, execution_profile, roster, bindings)?;
    let plan = PackageReviewPass::admit(
        target_closure,
        execution_profile,
        roster,
        &bindings,
        root_build_snapshot,
    )?;
    plan.review(
        session,
        source_bindings,
        builds,
        prior,
        retain_source_reviews,
    )
}

pub(crate) fn build_observation_commitment(
    summary: &package_compilation::build_execution::BuildObservationSummary,
) -> [u8; 32] {
    summary.identity().digest()
}
