// Retained-root record helpers for command proposals (`proposal`) and review documents inside `build/package-manager`.

use super::{PackageCommandError, PackageCommandOutcome, PackageCommandStatus, failure};
use crate::lockfile::publication::{PackageFileTransaction, PackagePublicationError};
use platform_custody::record_file::RecordFileError;
use platform_custody::record_file::{RecordFileLimits, RecordFileRoot, RootRecordRead};
use std::path::{Path, PathBuf};
use target::TargetProfile;

pub(super) use crate::lockfile::publication::PROPOSAL_FILE as PROPOSAL;
pub(super) const LIMITS: RecordFileLimits = RecordFileLimits {
    maximum_bytes: 128 * 1024 * 1024,
};

pub(super) fn file_failure(error: RecordFileError) -> PackageCommandError {
    failure(PackagePublicationError::File(error))
}

pub(super) fn read<'a>(
    files: &'a RecordFileRoot,
    name: &str,
) -> Result<Option<RootRecordRead<'a>>, PackageCommandError> {
    files
        .read_optional(Path::new(name), LIMITS)
        .map_err(file_failure)
}

pub(super) fn text<'a>(read: &'a RootRecordRead<'_>) -> Result<&'a str, PackageCommandError> {
    std::str::from_utf8(read.bytes()).map_err(|_| failure("package command state is not UTF-8"))
}

pub(super) fn write(
    files: &RecordFileRoot,
    name: &str,
    text: &str,
) -> Result<(), PackageCommandError> {
    if let Some(before) = files
        .read_optional(Path::new(name), LIMITS)
        .map_err(file_failure)?
    {
        before
            .replace(text.as_bytes(), LIMITS)
            .map_err(file_failure)
    } else {
        files
            .write_new(Path::new(name), text.as_bytes(), LIMITS)
            .map_err(file_failure)
    }
}

pub(super) fn write_proposal(
    files: &RecordFileRoot,
    text: &str,
) -> Result<(), PackageCommandError> {
    files
        .write_new(Path::new(PROPOSAL), text.as_bytes(), LIMITS)
        .map_err(file_failure)
}

pub(super) fn review_name(target: TargetProfile) -> String {
    format!("review-{}.txt", target.target_name())
}

fn state_document_path_for_root(root: &Path, name: &str) -> PathBuf {
    let mut path = PathBuf::with_capacity(
        root.as_os_str().len() + "/build/package-manager/".len() + name.len(),
    );
    path.push(root);
    path.push("build/package-manager");
    path.push(name);
    path
}

pub(super) fn state_document_path(transaction: &PackageFileTransaction, name: &str) -> PathBuf {
    state_document_path_for_root(transaction.project_root(), name)
}

// Remove only the pending `proposal` record; diagnostic review documents stay on disk
// for inspection, and accepted `build.omg`/`omega.lock` files are never rolled back.
pub(super) fn discard(
    transaction: &PackageFileTransaction,
) -> Result<PackageCommandOutcome, PackageCommandError> {
    let files = transaction.command_state_files().map_err(failure)?;
    let report = if let Some(proposal) = read(&files, PROPOSAL)? {
        proposal.remove(LIMITS).map_err(file_failure)?;
        "Discarded the pending package proposal. Existing review documents remain diagnostic files; accepted project files were not rolled back."
    } else {
        "No pending package review to discard."
    };
    Ok(PackageCommandOutcome {
        status: PackageCommandStatus::ReviewDiscarded,
        report: report.to_owned(),
        review_paths: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn review_name_and_state_document_path_match_canonical_layout() {
        assert_eq!(
            review_name(TargetProfile::LinuxX64),
            "review-linux_x86_64.txt"
        );
        assert_eq!(
            state_document_path_for_root(Path::new("/work/app"), "review-linux_x86_64.txt"),
            PathBuf::from("/work/app/build/package-manager/review-linux_x86_64.txt")
        );
        assert_eq!(
            state_document_path_for_root(Path::new("/"), "source-diff.txt"),
            PathBuf::from("/build/package-manager/source-diff.txt")
        );
    }
}
