// We verify transitive source custody and selection evidence across a
// compilation scope. Retained in-memory captures already own the exact bytes
// consumed by compilation, whereas persistent on-disk snapshots require
// physical snapshot verification before their compiled review is accepted.

use super::{CompileResolvedPackageReviewsError, PackageSourceVerificationPhase};
use crate::declarations::PackageKey;
use crate::resolution::PackageCompilationScope;
use crate::resolution::graph::ResolvedPackageSourceClosure;
use crate::review::timings;
use build_consent::source_acquisition::local::operations::verify_package_source_snapshot;

pub(crate) fn verify_transitive_source_custody(
    closure: &ResolvedPackageSourceClosure,
    compiling_package: &PackageKey,
    phase: PackageSourceVerificationPhase,
) -> Result<(), CompileResolvedPackageReviewsError> {
    let _stage = timings::stage("source_custody_verification");
    verify_selected_source_custody(
        &PackageCompilationScope::new(closure, compiling_package),
        phase,
    )
}

pub(super) fn verify_selected_source_custody(
    scope: &PackageCompilationScope<'_>,
    phase: PackageSourceVerificationPhase,
) -> Result<(), CompileResolvedPackageReviewsError> {
    let closure = scope.closure();
    let compiling_package = scope.root();
    for source_package in scope.packages() {
        let custody = closure
            .custody(source_package)
            .expect("validated source closure retains every reachable custody");
        if custody.captured_source().is_none() {
            verify_package_source_snapshot(
                custody.snapshot_root(),
                custody.materialization().content(),
                custody.source_limits(),
            )
            .map_err(|error| {
                CompileResolvedPackageReviewsError::new(
                    crate::review::CompileResolvedPackageReviewCause::SourceCustody {
                        compiling_package: compiling_package.clone(),
                        source_package: source_package.clone(),
                        phase,
                        error,
                    },
                )
            })?;
        }
        custody.selection_evidence().revalidate().map_err(|error| {
            CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::SourceSelectionCustody {
                    compiling_package: compiling_package.clone(),
                    source_package: source_package.clone(),
                    phase,
                    error,
                },
            )
        })?;
    }
    Ok(())
}
