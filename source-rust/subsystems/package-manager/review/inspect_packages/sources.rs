// Compare executed inspection sources and fresh compiler findings against a target's accepted lock baseline.

use super::{PackageInspectionError, failure};
use crate::build_session::PackageBuildSession;
use crate::lock::PackageLockTarget;
use crate::resolution::graph::{
    CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectLimits,
    ResolvedPackageSourceClosure, mutable_local_graph_matches,
};
use crate::review::{
    CandidateReview, CompilerIssuedPackageReviewSet, PackagePolicyChangeLimits,
    PackagePolicyChangeSet, PackageSourceBindings, compare_package_policy_changes,
    review_resolved_packages,
};
use package_compilation::build_execution::BuildSnapshotRequest;
use target::TargetProfile;

pub struct PackageInspectionSources {
    pub(super) builds: crate::project::PackageReviewBuilds,
    pub(super) closure: ResolvedPackageSourceClosure,
    pub(super) identity: std::sync::Arc<super::InspectionIdentity>, // Ties these sources to the `PreparedPackageInspection` that resolved them.
}

pub(super) fn review(
    sources: &PackageInspectionSources,
    target: TargetProfile,
    accepted: Option<&PackageLockTarget>,
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    session: &mut PackageBuildSession,
    source_bindings: &mut PackageSourceBindings,
) -> Result<
    (
        CanonicalSourceClosureSubject,
        CompilerIssuedPackageReviewSet,
        PackagePolicyChangeSet,
    ),
    PackageInspectionError,
> {
    let closure = &sources.closure;
    // Read-only inspection refuses to review a source graph that drifted from `omega.lock`;
    // callers must run `omega packages update` to refresh selectors and accept graph changes.
    if let Some(accepted) = accepted
        && !mutable_local_graph_matches(
            accepted.source(),
            closure,
            CanonicalSourceClosureSubjectLimits::default(),
        )
        .map_err(failure)?
    {
        return Err(failure(
            "executed source graph differs from the accepted graph; use omega packages update for fresh review; no selector was refreshed",
        ));
    }
    let exact = closure.for_exact_target(target);
    let reviews = review_resolved_packages(
        CandidateReview {
            target_closure: &exact,
            root_build_snapshot,
        },
        session,
        source_bindings,
        &sources.builds,
    )
    .map_err(PackageInspectionError::from)?;
    let changes = compare_package_policy_changes(
        accepted,
        &reviews,
        &exact,
        PackagePolicyChangeLimits::default(),
    )
    .map_err(failure)?;
    let source = CanonicalSourceClosureSubject::from_resolved(
        &exact,
        CanonicalSourceClosureSubjectLimits::default(),
    )
    .map_err(failure)?;
    Ok((source, reviews, changes))
}
