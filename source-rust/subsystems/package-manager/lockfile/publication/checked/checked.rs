// We perform verified publication of a reviewed `build.omg` replacement and all
// retained target sections of `omega.lock` (`publish_reviewed_package_change`).
// Before committing, we verify that the project root, staged snapshot, and
// replacement digests agree, that live `build.omg` and `omega.lock` did not
// drift during review, that no previously accepted target is silently dropped,
// that every review's policy comparison matches the current lock baseline, and
// that neither external-local dependencies nor the staged project root changed
// before the transaction writes.

// Scope boundary: this module owns pre-commit equivalence and freshness checks;
// atomic journaling, locking, and crash recovery live in
// `PackageFileTransaction`.

use build_consent::source_acquisition::local::operations::resolve_local_source;
mod error;
use PublishReviewedPackageChangeError as Error;
pub(crate) use error::PublishReviewedPackageChangeError;

use super::{PackageFileTransaction, ReviewedProposal};
use crate::declarations::BuildFileReplacement;
use crate::lock::{PackageLock, PackageLockRecoveryLimits};
use crate::resolution::graph::PackageRootSourceRequest;
use crate::review::PackageChangeReview;
use crate::review::{
    PackagePolicyChangeLimits, PackagePolicyResolution, compare_package_policy_changes,
};
use build_consent::source_acquisition::local::staging::StagedLocalSnapshot;
use build_consent::source_acquisition::{SourceContentDigest, SourceLineage};

pub fn publish_reviewed_package_change(
    transaction: &mut PackageFileTransaction,
    proposal: ReviewedProposal,
    replacement: &BuildFileReplacement,
    stage: &StagedLocalSnapshot,
    reviews: &[(&PackageChangeReview, &PackagePolicyResolution)],
    accepted_lock: Option<&str>,
) -> Result<PackageLock, Error> {
    if transaction.project_root() != stage.canonical_live_root()
        || stage.replacement_path().as_str() != "build.omg"
        || stage.expected_sha256() != replacement.expected_sha256()
        || stage.replacement_sha256()
            != &crate::digest_encoder::content_identity(replacement.replacement_source().as_bytes())
    {
        return Err(Error::Association("edit, stage, and project root differ"));
    }
    let planned_root = replacement
        .build_path()
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| std::path::Path::new("."));
    if planned_root.canonicalize().ok().as_deref() != Some(stage.canonical_live_root()) {
        return Err(Error::Association("edit plan belongs to another project"));
    }
    let (before_build, before_lock) = transaction.read_pair().map_err(Error::Publication)?;
    if before_lock.as_deref() != accepted_lock.map(str::as_bytes) {
        return Err(Error::Association("accepted lock changed during review"));
    }
    let actual: [u8; 32] = crate::digest_encoder::content_identity(&before_build);
    if &actual != replacement.expected_sha256() {
        return Err(Error::Association("build.omg changed during review"));
    }
    let limits = PackageLockRecoveryLimits::default();
    let maximum_targets = limits.maximum_targets;
    let accepted = accepted_lock
        .map(|text| PackageLock::recover_text(text, limits))
        .transpose()
        .map_err(Error::Lock)?;
    if reviews.is_empty() || reviews.len() > maximum_targets {
        return Err(Error::Association(
            "publication requires a bounded nonempty target set",
        ));
    }
    if accepted.as_ref().is_some_and(|lock| {
        lock.targets().iter().any(|target| {
            !reviews
                .iter()
                .any(|(review, _)| review.target() == target.target())
        })
    }) {
        return Err(Error::Association(
            "publication would drop an accepted target without review",
        ));
    }
    let mut targets = Vec::new();
    targets
        .try_reserve_exact(reviews.len())
        .map_err(|_| Error::Association("target allocation failed"))?;
    let staged_content =
        SourceContentDigest::derive(stage.normalized().content_identity.as_bytes());
    for (review, resolution) in reviews {
        verify_staged_review(stage, &staged_content, review)?;
        let closure = review.source_closure().for_exact_target(review.target());
        let comparison = compare_package_policy_changes(
            accepted
                .as_ref()
                .and_then(|lock| lock.target(review.target())),
            review.reviews(),
            &closure,
            PackagePolicyChangeLimits::default(),
        )
        .map_err(Error::Comparison)?;
        if comparison.fingerprint() != review.changes().fingerprint() {
            return Err(Error::Association(
                "review used a different acceptance baseline",
            ));
        }
        targets.push(
            review
                .propose_lock_target(resolution)
                .map_err(Error::Review)?,
        );
    }
    let proposed = PackageLock::from_targets(targets).map_err(Error::Lock)?;
    let text = proposed.canonical_text().map_err(Error::Lock)?;
    verify_live_dependencies(reviews[0].0)?;
    stage
        .verify_live_source_unchanged()
        .map_err(Error::Source)?;
    transaction
        .publish(
            proposal,
            &before_build,
            replacement.replacement_source().as_bytes(),
            before_lock.as_deref(),
            text.as_bytes(),
            |_| Ok(()),
        )
        .map_err(Error::Publication)?;
    Ok(proposed)
}

fn verify_live_dependencies(review: &PackageChangeReview) -> Result<(), Error> {
    let closure = review.source_closure();
    for custody in closure.custodies() {
        if custody.key() == closure.graph().root() {
            continue;
        }
        let SourceLineage::ExternalLocal(lineage) = custody.key().source_lineage() else {
            continue;
        };
        let path = lineage.canonical_absolute_path();
        let current = resolve_local_source(path, custody.source_limits()).map_err(Error::Source)?;
        if custody.materialization().content()
            != &SourceContentDigest::derive(current.content_identity.as_bytes())
        {
            return Err(Error::Source(
                build_consent::source_acquisition::SourceResolveError::LocalSourceChanged {
                    path: path.to_path_buf(),
                },
            ));
        }
    }
    Ok(())
}

fn verify_staged_review(
    stage: &StagedLocalSnapshot,
    staged_content: &SourceContentDigest,
    review: &PackageChangeReview,
) -> Result<(), Error> {
    let closure = review.source_closure();
    let Some(root) = closure.custody(closure.graph().root()) else {
        return Err(Error::Association("review has no root source"));
    };
    let PackageRootSourceRequest::ExternalLocal {
        requested_root,
        source_context,
    } = closure.source_requests().root().request()
    else {
        return Err(Error::Association(
            "review root is not the staged local project",
        ));
    };
    let SourceLineage::ExternalLocal(lineage) = root.key().source_lineage() else {
        return Err(Error::Association(
            "review root has a different source lineage",
        ));
    };
    if requested_root != stage.requested_root()
        || lineage.canonical_absolute_path() != stage.canonical_live_root()
        || lineage.source_context() != source_context
        || root.materialization().content() != staged_content
    {
        return Err(Error::Association(
            "review root differs from the proposed source",
        ));
    }
    Ok(())
}
