// We coordinate package review across the package manager's review boundary:
// admitting candidate packages and checking them through the shared build
// session (`candidate`, `build_session`), diffing source patches (`audit`),
// comparing normalized policy rows against the accepted lock baseline
// (`compare`), rendering and recovering root-project policy decisions
// (`decision`, `rendering`), enforcing accepted restricted build grants
// (`restricted_build_grants`), assembling proposed target lock sections
// (`package_change`), and serving read-only inspections (`inspect_packages`,
// `inspect_source`) with optional stage timing (`timings`).
//
// We intentionally stop at producing reviewed evidence, policy diffs, and
// proposed lock targets in memory; persisting `build.omg` or `omega.lock`
// belongs to the enclosing transaction layer.

#[path = "audit/audit.rs"]
mod audit;
#[path = "candidate/candidate.rs"]
mod candidate;
#[path = "compare/compare.rs"]
mod compare;
#[path = "decision/decision.rs"]
mod decision;
mod restricted_build_grants;
pub(crate) mod timings;

pub(crate) use candidate::verify_transitive_source_custody;

pub(crate) use audit::{PackageSourcePatchError, render_package_source_patch};
pub(crate) use candidate::{
    CandidateReview, CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet,
    PackageSourceBindings, clear_in_process_bundled_reviews, evaluated_build_product_digest,
    is_eligible_bundled_review_evaluated, review_resolved_packages,
};
pub use candidate::{
    CompileResolvedPackageReviewCause, CompileResolvedPackageReviewsError,
    PackageSourceVerificationPhase,
};
pub(crate) use compare::{
    PackagePolicyChangeError, PackagePolicyChangeFingerprint, PackagePolicyChangeKind,
    PackagePolicyChangeLimits, PackagePolicyChangeSet, PackagePolicyDependencyPath,
    PackagePolicyReplacementSite, compare_package_policy_changes,
};
pub(crate) use decision::{
    PackagePolicyDecisionSubject, PackagePolicyResolution, PackagePolicyReviewError,
    ReviewOnlyRootPolicyDisposition, recover_package_policy_review, render_build_lineage,
    render_build_request, render_package_policy_review,
};
pub(crate) use restricted_build_grants::OccurrenceBuildGrants;
pub use restricted_build_grants::UngrantedRestrictedBuildRequest;

#[path = "build_session/build_session.rs"]
pub(crate) mod build_session;
#[path = "inspect_packages/inspect_packages.rs"]
mod inspect_packages;
#[path = "inspect_source/inspect_source.rs"]
pub mod inspect_source;
#[path = "package_change/package_change.rs"]
mod package_change;
mod rendering;

pub use inspect_packages::{
    PackageInspectionError, PackageInspectionOptions, PackageInspectionOutcome,
    PackageInspectionSources, PackageInspectionTransaction, PreparedPackageInspection,
};
pub(crate) use package_change::{
    PackageChangeError, PackageChangeReview, review_package_change_reusing,
};
