// We coordinate recoverable journaled publication of the two accepted project
// files (`build.omg` and `omega.lock`). `PackageFileTransaction` acquires an
// exclusive `build/package-manager/transaction.lock` over capability-checked
// directory handles (`directory.rs`), writes a length-framed before/after
// commit-intent journal (`journal.rs`), and commits or recovers the pair
// without clobbering unrelated concurrent edits (`transaction.rs`).
// `checked/checked.rs` layers pre-commit review and source-freshness checks on
// top before publishing.

// Provenance: transaction, recovery, and concurrent-edit tests live in
// `tests.rs`.

#[path = "checked/checked.rs"]
mod checked;
mod directory;
mod error;
mod journal;
#[cfg(test)]
mod tests;
mod transaction;

pub(crate) use checked::publish_reviewed_package_change;
pub(crate) use error::PackagePublicationError;
pub(crate) use journal::ReviewedProposal;
pub(crate) use transaction::{PackageFileTransaction, ProjectFileInspection, ProjectFiles};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PackagePublicationLimits {
    pub maximum_file_bytes: usize,
    pub maximum_journal_bytes: usize, // Default 512 MiB + 256 fits four 128 MiB payloads plus framing.
}

impl Default for PackagePublicationLimits {
    fn default() -> Self {
        Self {
            maximum_file_bytes: 128 * 1024 * 1024,
            maximum_journal_bytes: 512 * 1024 * 1024 + 256,
        }
    }
}

impl PackagePublicationLimits {
    fn files(self) -> platform_custody::record_file::RecordFileLimits {
        platform_custody::record_file::RecordFileLimits {
            maximum_bytes: self.maximum_file_bytes,
        }
    }

    fn journal(self) -> platform_custody::record_file::RecordFileLimits {
        platform_custody::record_file::RecordFileLimits {
            maximum_bytes: self.maximum_journal_bytes,
        }
    }
}

const BUILD_FILE: &str = "build.omg";
const LOCK_FILE: &str = "omega.lock";
const JOURNAL_FILE: &str = "pending";
pub(crate) const PROPOSAL_FILE: &str = "proposal";
const TRANSACTION_LOCK: &str = "transaction.lock";
const STATE_DIRECTORY: &str = "package-manager";
