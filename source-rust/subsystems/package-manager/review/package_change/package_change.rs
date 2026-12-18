// We run candidate checking, policy comparison, and proposed lock target
// construction for a single target profile. `review_package_change_reusing`
// snapshots `compiler_input_identity` before compiling the exact target closure
// through the shared `PackageBuildSession`, re-checks compiler identity once
// compilation returns so toolchain drift during review cannot slip through, and
// compares the resulting compiler-issued policy rows against the accepted
// `omega.lock` target section. `PackageChangeReview::propose_lock_target` then
// re-verifies compiler identity, confirms the resolution matches the comparison
// fingerprint with all required changes accepted, re-checks transitive source
// custody after compilation, and assembles the proposed `PackageLockTarget`.
//
// We intentionally keep this step pure with respect to project files: we return
// a proposed `PackageLockTarget` in memory and leave writing `build.omg` and
// `omega.lock` to the caller's transaction commit.

use crate::build_session::PackageBuildSession;
use package_compilation::build_execution::BuildSnapshotRequest;

mod error;
pub(crate) use error::PackageChangeError;

use crate::lock::{
    HistoricalPackagePolicyDecisions, HistoricalPackagePolicyLimits, PackageLockTarget,
};
use crate::resolution::graph::{
    CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectLimits,
    ResolvedPackageSourceClosure,
};
use crate::review::{
    CandidateReview, CompilerIssuedPackageReviewSet, PackagePolicyChangeLimits,
    PackagePolicyChangeSet, PackagePolicyResolution, PackageSourceBindings,
    PackageSourceVerificationPhase, compare_package_policy_changes, review_resolved_packages,
    verify_transitive_source_custody,
};
use target::TargetProfile;

#[derive(Debug)]
pub struct PackageChangeReview {
    source_closure: ResolvedPackageSourceClosure,
    reviews: CompilerIssuedPackageReviewSet,
    changes: PackagePolicyChangeSet,
    target: TargetProfile,
    compiler_identity: [u8; 32], // Captured before compilation and re-checked after compile and before lock proposal.
}

impl PackageChangeReview {
    pub const fn source_closure(&self) -> &ResolvedPackageSourceClosure {
        &self.source_closure
    }

    pub const fn reviews(&self) -> &CompilerIssuedPackageReviewSet {
        &self.reviews
    }

    pub const fn changes(&self) -> &PackagePolicyChangeSet {
        &self.changes
    }

    pub const fn target(&self) -> TargetProfile {
        self.target
    }

    pub fn propose_lock_target(
        &self,
        resolution: &PackagePolicyResolution,
    ) -> Result<PackageLockTarget, PackageChangeError> {
        verify_compiler_identity(self.compiler_identity)?;
        if resolution.comparison() != self.changes.fingerprint() {
            return Err(PackageChangeError::Decisions(
                crate::lock::HistoricalPackagePolicyError::ResolutionMismatch,
            ));
        }
        if !resolution.all_required_changes_accepted() {
            return Err(PackageChangeError::RejectedChanges);
        }
        verify_transitive_source_custody(
            &self.source_closure,
            self.source_closure.graph().root(),
            PackageSourceVerificationPhase::AfterCompilation,
        )
        .map_err(PackageChangeError::Compilation)?;
        let source = CanonicalSourceClosureSubject::from_resolved(
            &self.source_closure.for_exact_target(self.target),
            CanonicalSourceClosureSubjectLimits::default(),
        )
        .map_err(PackageChangeError::SourceSubject)?;
        let decisions = HistoricalPackagePolicyDecisions::capture_policy(
            &source,
            &self.changes,
            resolution,
            HistoricalPackagePolicyLimits::default(),
        )
        .map_err(PackageChangeError::Decisions)?;
        PackageLockTarget::from_accepted_reviews(
            source,
            &self.reviews,
            self.compiler_identity,
            decisions,
        )
        .map_err(PackageChangeError::Lock)
    }
}

pub fn review_package_change_reusing(
    source_closure: ResolvedPackageSourceClosure,
    target: TargetProfile,
    accepted: Option<&PackageLockTarget>,
    session: &mut PackageBuildSession,
    root_build_snapshot: Option<&BuildSnapshotRequest>,
    source_bindings: &mut PackageSourceBindings,
    builds: &crate::project::PackageReviewBuilds,
) -> Result<PackageChangeReview, PackageChangeError> {
    if accepted.is_some_and(|accepted| accepted.target() != target) {
        return Err(PackageChangeError::Comparison(
            crate::review::PackagePolicyChangeError::TargetMismatch,
        ));
    }
    let compiler_identity = crate::dependencies::compiler_input_identity()
        .map_err(PackageChangeError::CompilerIdentity)?;
    let target_closure = source_closure.for_exact_target(target);
    let reviews = review_resolved_packages(
        CandidateReview {
            target_closure: &target_closure,
            root_build_snapshot,
        },
        session,
        source_bindings,
        builds,
    )
    .map_err(PackageChangeError::Compilation)?;
    verify_compiler_identity(compiler_identity)?;
    let changes = compare_package_policy_changes(
        accepted,
        &reviews,
        &target_closure,
        PackagePolicyChangeLimits::default(),
    )
    .map_err(PackageChangeError::Comparison)?;
    Ok(PackageChangeReview {
        source_closure,
        reviews,
        changes,
        target,
        compiler_identity,
    })
}

fn verify_compiler_identity(expected: [u8; 32]) -> Result<(), PackageChangeError> {
    let current = crate::dependencies::compiler_input_identity()
        .map_err(PackageChangeError::CompilerIdentity)?;
    if current != expected {
        return Err(PackageChangeError::CompilerIdentity(
            "compiler or toolchain library inputs changed after review; run omega packages update again"
                .into(),
        ));
    }
    Ok(())
}
