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
    pub blocked: bool, // True if any required change is still pending or explicitly rejected.
    pub resolutions: Vec<PackagePolicyResolution>, // Parallel to `reviews`; only complete when `!blocked`.
    pub reads: Vec<RootRecordRead<'a>>, // Retained handles re-verified right before publication.
    pub report: String,
    pub paths: Vec<PathBuf>, // User-facing paths to `build/package-manager/review-<target>.txt`.
}

fn append_missing_baseline_note(report: &mut String) {
    report.push_str("No accepted lock baseline: reviewing the complete candidate graph.\n");
}

fn append_target_rejection_note(report: &mut String, target_name: &str) {
    let _ = writeln!(
        report,
        "{target_name}: one or more changes were rejected; this proposal cannot publish."
    );
}

fn append_target_checked_summary(
    report: &mut String,
    target_name: &str,
    source_package_count: usize,
) {
    let _ = writeln!(
        report,
        "{target_name}: checked {source_package_count} source packages."
    );
}

fn append_audit_recommendation(report: &mut String, package_name: &str, identity_prefix: &[u8; 6]) {
    let _ = writeln!(
        report,
        "Audit recommended: {package_name} [{}].",
        crate::Hex(identity_prefix)
    );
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
        append_missing_baseline_note(&mut result.report);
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
                    append_target_rejection_note(&mut result.report, review.target().target_name());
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
        append_target_checked_summary(
            &mut result.report,
            review.target().target_name(),
            review.source_closure().custodies().len(),
        );
        for package in review.changes().packages() {
            if package.audit_recommended() {
                let identity_prefix: [u8; 6] = package.key().identity().digest()[..6]
                    .try_into()
                    .expect("6-byte digest prefix");
                append_audit_recommendation(
                    &mut result.report,
                    package.key().name().as_str(),
                    &identity_prefix,
                );
            }
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn change_decision_report_helpers_emit_canonical_lines() {
        let mut report = String::new();
        append_missing_baseline_note(&mut report);
        append_target_rejection_note(&mut report, "linux_x86_64");
        append_target_checked_summary(&mut report, "linux_x86_64", 4);
        append_audit_recommendation(
            &mut report,
            "core_io",
            &[0xde, 0xad, 0xbe, 0xef, 0x01, 0x23],
        );
        append_target_checked_summary(&mut report, "macos_arm64", 0);

        let expected = concat!(
            "No accepted lock baseline: reviewing the complete candidate graph.\n",
            "linux_x86_64: one or more changes were rejected; this proposal cannot publish.\n",
            "linux_x86_64: checked 4 source packages.\n",
            "Audit recommended: core_io [deadbeef0123].\n",
            "macos_arm64: checked 0 source packages.\n",
        );
        assert_eq!(report, expected);
    }
}
