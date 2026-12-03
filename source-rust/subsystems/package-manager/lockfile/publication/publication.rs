// Recoverable journaled publication (`PackageFileTransaction` and `publish_reviewed_package_change`) for the two accepted project files (`build.omg` and `omega.lock`).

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
    pub maximum_journal_bytes: usize,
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
