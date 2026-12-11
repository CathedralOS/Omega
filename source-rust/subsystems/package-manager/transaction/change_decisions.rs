// Render per-target compiler policy review documents and recover user per-change decisions during `install`, `update`, and `--resume`.

use super::state;
use super::{PackageCommandError, failure};
use crate::lockfile::publication::PackageFileTransaction;
use crate::review::PackageChangeReview;
use crate::review::{
    PackagePolicyResolution, PackagePolicyReviewError, recover_package_policy_review,
    render_package_policy_review,
};
use platform_custody::record_file::{RecordFileRoot, RootRecordRead};
use state::{LIMITS, read, review_name, state_document_path, text, write};
use std::fmt::Write as _;
use std::path::PathBuf;

pub(super) struct Choices<'a> {
    pub blocked: bool,
    pub resolutions: Vec<PackagePolicyResolution>,
    pub reads: Vec<RootRecordRead<'a>>,
    pub report: String,
    pub paths: Vec<PathBuf>,
}

pub(super) fn prepare<'a>(
    files: &'a RecordFileRoot,
    transaction: &PackageFileTransaction,
    reviews: &[PackageChangeReview],
    resume: bool,
    missing_baseline: bool,
) -> Result<Choices<'a>, PackageCommandError> {
    let mut result = Choices {
        blocked: false,
        resolutions: Vec::with_capacity(reviews.len()),
        reads: Vec::with_capacity(reviews.len()),
        report: String::new(),
        paths: Vec::with_capacity(reviews.len()),
    };
    if missing_baseline {
        result
            .report
            .push_str("No accepted lock baseline: reviewing the complete candidate graph.\n");
    }
    let mut total_bytes = 0usize;
    for review in reviews {
        let name = review_name(review.target());
        if !resume {
            let text = render_package_policy_review(review.changes(), LIMITS.maximum_bytes)
                .map_err(failure)?;
            total_bytes = total_bytes
                .checked_add(text.len())
                .filter(|total| *total <= LIMITS.maximum_bytes)
                .ok_or_else(|| {
                    failure("combined package review documents exceed the byte limit")
                })?;
            write(files, &name, &text)?;
        }
        let read = read(files, &name)?.ok_or_else(|| {
            failure(format!(
                "missing review document {name}; discard the proposal and regenerate findings"
            ))
        })?;
        if resume {
            total_bytes = total_bytes
                .checked_add(read.bytes().len())
                .filter(|total| *total <= LIMITS.maximum_bytes)
                .ok_or_else(|| {
                    failure("combined package review documents exceed the byte limit")
                })?;
        }
        let text = text(&read)?;
        match recover_package_policy_review(review.changes(), text, LIMITS.maximum_bytes) {
            Ok(resolution) => {
                if !resolution.all_required_changes_accepted() {
                    result.blocked = true;
                    let _ = writeln!(
                        result.report,
                        "{}: one or more changes were rejected; this proposal cannot publish.",
                        review.target().target_name()
                    );
                }
                result.resolutions.push(resolution);
            }
            Err(PackagePolicyReviewError::UnresolvedDecision(_)) => {
                result.blocked = true;
            }
            Err(error) => {
                return Err(failure(format!(
                    "cannot resume {name}: {error}; accepted project files are unchanged"
                )));
            }
        }
        result.reads.push(read);
        result.paths.push(state_document_path(transaction, &name));
        let _ = writeln!(
            result.report,
            "{}: checked {} source packages.",
            review.target().target_name(),
            review.source_closure().custodies().len()
        );
        for package in review.changes().packages() {
            if package.audit_recommended() {
                let _ = writeln!(
                    result.report,
                    "Audit recommended: {} [{}].",
                    package.key().name().as_str(),
                    crate::Hex(&package.key().identity().digest()[..6])
                );
            }
        }
    }
    Ok(result)
}
