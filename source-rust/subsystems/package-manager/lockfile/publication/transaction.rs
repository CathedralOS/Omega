// Forward-completing two-file transaction guard (`PackageFileTransaction`) for `build.omg` and `omega.lock`.
// The persistent lock file is never unlinked (its OS lock represents an active operation), and once the commit-intent journal is written any interrupted publication rolls forward on recovery after verifying that neither file contains unexpected third-party edits.

use platform_custody::record_file::{RecordFileLock, RecordFileRoot, RootRecordRead};
use std::path::Path;

use super::PROPOSAL_FILE;
use super::directory::ProjectDirectories;
use super::error::io_error;
use super::journal::{PackageFileJournal, ReviewedProposal};
use super::{
    BUILD_FILE, JOURNAL_FILE, LOCK_FILE, PackagePublicationError, PackagePublicationLimits,
    TRANSACTION_LOCK,
};
use crate::transaction::PackageCommandKind;
use platform_custody::record_file::RecordFileError;

/// The project declarations observed together under the publication lock.
/// A standalone source may have a build workspace while both files are absent.
pub(crate) struct ProjectFiles {
    pub build: Option<Vec<u8>>,
    pub lock: Option<Vec<u8>>,
}

pub struct PackageFileTransaction {
    directories: ProjectDirectories,
    project: RecordFileRoot,
    journal: RecordFileRoot,
    lock: RecordFileLock,
    limits: PackagePublicationLimits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublicationStep {
    IntentRecorded,
    BuildReplaced,
    LockReplaced,
}

impl PackageFileTransaction {
    pub fn open_if_present(
        root: &Path,
        limits: PackagePublicationLimits,
    ) -> Result<Option<Self>, PackagePublicationError> {
        let state_path = state_directory_path(root);
        match std::fs::symlink_metadata(&state_path) {
            Ok(_) => Self::open(root, limits).map(Some),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(io_error(&state_path, error)),
        }
    }

    pub fn open(
        root: &Path,
        limits: PackagePublicationLimits,
    ) -> Result<Self, PackagePublicationError> {
        let directories = ProjectDirectories::open(root)?;
        let project = RecordFileRoot::from_directory(
            directories
                .root
                .try_clone()
                .map_err(|error| io_error(root, error))?,
            directories.root_path.clone(),
        )?;
        let journal = RecordFileRoot::from_directory(
            directories
                .state
                .try_clone()
                .map_err(|error| io_error(root, error))?,
            directories.state_path(),
        )?;
        let lock = journal
            .try_lock(Path::new(TRANSACTION_LOCK))?
            .ok_or(PackagePublicationError::Busy)?;
        let result = Self {
            directories,
            project,
            journal,
            lock,
            limits,
        };
        result.verify()?;
        Ok(result)
    }

    pub fn project_root(&self) -> &Path {
        &self.directories.root_path
    }

    pub fn command_state_files(&self) -> Result<RecordFileRoot, PackagePublicationError> {
        self.verify()?;
        RecordFileRoot::from_directory(
            self.directories
                .state
                .try_clone()
                .map_err(|error| io_error(self.project_root(), error))?,
            self.directories.state_path(),
        )
        .map_err(PackagePublicationError::from)
    }

    pub fn has_pending(&self) -> Result<bool, PackagePublicationError> {
        self.verify()?;
        Ok(self
            .journal
            .read_optional(Path::new(JOURNAL_FILE), self.limits.journal())?
            .is_some())
    }

    pub fn read_pair(&self) -> Result<(Vec<u8>, Option<Vec<u8>>), PackagePublicationError> {
        let files = self.read_files()?;
        let build = files.build.ok_or_else(|| {
            io_error(
                &self.project_root().join(BUILD_FILE),
                std::io::ErrorKind::NotFound.into(),
            )
        })?;
        Ok((build, files.lock))
    }

    pub(crate) fn read_files(&self) -> Result<ProjectFiles, PackagePublicationError> {
        if self.has_pending()? {
            return Err(PackagePublicationError::RecoveryRequired);
        }
        let limits = self.limits.files();
        let mut lock = self.project.read_optional(Path::new(LOCK_FILE), limits)?;
        let mut build = if lock.is_some() {
            Some(self.project.read(Path::new(BUILD_FILE), limits)?)
        } else {
            self.project.read_optional(Path::new(BUILD_FILE), limits)?
        };
        let files = ProjectFiles {
            build: build
                .as_ref()
                .map(|file| self.copy(file.bytes()))
                .transpose()?,
            lock: lock
                .as_ref()
                .map(|file| self.copy(file.bytes()))
                .transpose()?,
        };
        for file in build.iter_mut().chain(lock.iter_mut()) {
            file.verify_current(limits)?;
        }
        self.verify()?;
        Ok(files)
    }

    pub fn publish(
        &mut self,
        proposal: ReviewedProposal,
        before_build: &[u8],
        after_build: &[u8],
        before_lock: Option<&[u8]>,
        after_lock: &[u8],
        mut checkpoint: impl FnMut(PublicationStep) -> Result<(), PackagePublicationError>,
    ) -> Result<(), PackagePublicationError> {
        if self.has_pending()? {
            return Err(PackagePublicationError::RecoveryRequired);
        }
        self.expect_file(BUILD_FILE, Some(before_build))?;
        self.expect_file(LOCK_FILE, before_lock)?;
        let journal = PackageFileJournal {
            proposal,
            before_build: self.copy(before_build)?,
            after_build: self.copy(after_build)?,
            before_lock: before_lock.map(|bytes| self.copy(bytes)).transpose()?,
            after_lock: self.copy(after_lock)?,
        };
        let encoded = journal.encode(self.limits)?;
        self.verify()?;
        self.expect_file(BUILD_FILE, Some(before_build))?;
        self.expect_file(LOCK_FILE, before_lock)?;
        let reviewed =
            self.read_proposal(proposal)?
                .ok_or(PackagePublicationError::ConcurrentEdit {
                    file: PROPOSAL_FILE,
                })?;
        self.journal
            .write_new(Path::new(JOURNAL_FILE), &encoded, self.limits.journal())
            .map_err(|error| {
                if matches!(error, RecordFileError::PublishedButUnconfirmed { .. }) {
                    PackagePublicationError::Pending(Box::new(error.into()))
                } else {
                    error.into()
                }
            })?;
        let result = (|| {
            checkpoint(PublicationStep::IntentRecorded)?;
            self.apply(&journal, Some(reviewed), &mut checkpoint)?;
            self.clear_journal(&encoded)
        })();
        result.map_err(|error| PackagePublicationError::Pending(Box::new(error)))
    }

    pub fn recover(&mut self) -> Result<Option<PackageCommandKind>, PackagePublicationError> {
        self.verify()?;
        let Some(record) = self
            .journal
            .read_optional(Path::new(JOURNAL_FILE), self.limits.journal())?
        else {
            return Ok(None);
        };
        let result = (|| {
            let journal = PackageFileJournal::recover(record.bytes(), self.limits)?;
            let proposal = self.read_proposal(journal.proposal)?;
            self.apply(&journal, proposal, &mut |_| Ok(()))?;
            record.remove(self.limits.journal())?;
            self.verify()?;
            Ok(Some(journal.proposal.kind))
        })();
        result.map_err(|error| PackagePublicationError::Pending(Box::new(error)))
    }

    fn expect_recorded_pair(
        &self,
        journal: &PackageFileJournal,
    ) -> Result<(), PackagePublicationError> {
        self.expect_either(
            BUILD_FILE,
            Some(&journal.before_build),
            &journal.after_build,
        )?;
        self.expect_either(
            LOCK_FILE,
            journal.before_lock.as_deref(),
            &journal.after_lock,
        )?;
        Ok(())
    }

    fn apply(
        &self,
        journal: &PackageFileJournal,
        proposal: Option<RootRecordRead<'_>>,
        checkpoint: &mut impl FnMut(PublicationStep) -> Result<(), PackagePublicationError>,
    ) -> Result<(), PackagePublicationError> {
        self.verify()?;
        self.expect_recorded_pair(journal)?;
        // Publication removes the proposal only after both project files match the review.
        if proposal.is_none() {
            self.expect_file(BUILD_FILE, Some(&journal.after_build))?;
            self.expect_file(LOCK_FILE, Some(&journal.after_lock))?;
        }
        self.replace(
            BUILD_FILE,
            Some(&journal.before_build),
            &journal.after_build,
        )?;
        checkpoint(PublicationStep::BuildReplaced)?;
        self.replace(
            LOCK_FILE,
            journal.before_lock.as_deref(),
            &journal.after_lock,
        )?;
        checkpoint(PublicationStep::LockReplaced)?;
        self.expect_file(BUILD_FILE, Some(&journal.after_build))?;
        self.expect_file(LOCK_FILE, Some(&journal.after_lock))?;
        if let Some(proposal) = proposal {
            proposal.remove(self.limits.files())?;
        }
        self.verify()
    }

    fn read_proposal(
        &self,
        expected: ReviewedProposal,
    ) -> Result<Option<RootRecordRead<'_>>, PackagePublicationError> {
        let proposal = self
            .journal
            .read_optional(Path::new(PROPOSAL_FILE), self.limits.files())?;
        if proposal.as_ref().is_some_and(|record| {
            crate::digest_encoder::content_identity(record.bytes()) != expected.digest
        }) {
            return Err(PackagePublicationError::ConcurrentEdit {
                file: PROPOSAL_FILE,
            });
        }
        Ok(proposal)
    }

    fn replace(
        &self,
        name: &'static str,
        before: Option<&[u8]>,
        after: &[u8],
    ) -> Result<(), PackagePublicationError> {
        self.verify()?;
        let read = self
            .project
            .read_optional(Path::new(name), self.limits.files())?;
        let actual = read.as_ref().map(|read| read.bytes());
        if actual == Some(after) {
            return Ok(());
        }
        if actual != before {
            return Err(PackagePublicationError::ConcurrentEdit { file: name });
        }
        if let Some(read) = read {
            read.replace_in(after, self.limits.files(), &self.journal)?;
        } else {
            self.project.write_new_in(
                Path::new(name),
                after,
                self.limits.files(),
                &self.journal,
            )?;
        }
        Ok(())
    }

    fn expect_file(
        &self,
        name: &'static str,
        expected: Option<&[u8]>,
    ) -> Result<(), PackagePublicationError> {
        let read = self
            .project
            .read_optional(Path::new(name), self.limits.files())?;
        if read.as_ref().map(|read| read.bytes()) != expected {
            return Err(PackagePublicationError::ConcurrentEdit { file: name });
        }
        Ok(())
    }

    fn expect_either(
        &self,
        name: &'static str,
        before: Option<&[u8]>,
        after: &[u8],
    ) -> Result<(), PackagePublicationError> {
        let read = self
            .project
            .read_optional(Path::new(name), self.limits.files())?;
        let actual = read.as_ref().map(|read| read.bytes());
        if actual != before && actual != Some(after) {
            return Err(PackagePublicationError::ConcurrentEdit { file: name });
        }
        Ok(())
    }

    fn clear_journal(&self, expected: &[u8]) -> Result<(), PackagePublicationError> {
        self.read_journal(expected)?.remove(self.limits.journal())?;
        self.verify()
    }

    fn read_journal(&self, expected: &[u8]) -> Result<RootRecordRead<'_>, PackagePublicationError> {
        let read = self
            .journal
            .read(Path::new(JOURNAL_FILE), self.limits.journal())?;
        if read.bytes() != expected {
            return Err(PackagePublicationError::InvalidJournal(
                "journal changed during publication",
            ));
        }
        Ok(read)
    }

    fn verify(&self) -> Result<(), PackagePublicationError> {
        self.directories.verify()?;
        self.lock.verify_current()?;
        Ok(())
    }

    fn copy(&self, bytes: &[u8]) -> Result<Vec<u8>, PackagePublicationError> {
        copy_bounded(bytes, self.limits)
    }
}

fn copy_bounded(
    bytes: &[u8],
    limits: PackagePublicationLimits,
) -> Result<Vec<u8>, PackagePublicationError> {
    if bytes.len() > limits.maximum_file_bytes {
        return Err(PackagePublicationError::ByteLimitExceeded);
    }
    let mut copied = Vec::new();
    crate::reserve!(copied, bytes.len(), PackagePublicationError);
    copied.extend_from_slice(bytes);
    Ok(copied)
}

/// Read-only view of a project root's `build.omg` and `omega.lock` that never
/// creates `build/package-manager`. When `build/package-manager` already
/// exists, it acquires `PackageFileTransaction`; otherwise it holds a
/// capability handle on the canonical project root and verifies directory
/// identity and absence of `build/package-manager` on every read.
pub(crate) enum ProjectFileInspection {
    Locked(PackageFileTransaction),
    ReadOnly {
        root_path: std::path::PathBuf,
        root: platform_custody::capability::fs::Dir,
        project: RecordFileRoot,
        limits: PackagePublicationLimits,
    },
}

impl ProjectFileInspection {
    pub fn open(
        root: &Path,
        limits: PackagePublicationLimits,
    ) -> Result<Self, PackagePublicationError> {
        if let Some(transaction) = PackageFileTransaction::open_if_present(root, limits)? {
            return Ok(Self::Locked(transaction));
        }
        let root_path = root.canonicalize().map_err(|error| io_error(root, error))?;
        let directory = platform_custody::capability::fs::Dir::open_ambient_dir(
            &root_path,
            platform_custody::capability::ambient_authority(),
        )
        .map_err(|error| io_error(&root_path, error))?;
        let project = RecordFileRoot::from_directory(
            directory
                .try_clone()
                .map_err(|error| io_error(&root_path, error))?,
            root_path.clone(),
        )?;
        let inspection = Self::ReadOnly {
            root_path,
            root: directory,
            project,
            limits,
        };
        inspection.verify_read_only()?;
        Ok(inspection)
    }

    pub fn project_root(&self) -> &Path {
        match self {
            Self::Locked(transaction) => transaction.project_root(),
            Self::ReadOnly { root_path, .. } => root_path,
        }
    }

    pub fn read_pair(&self) -> Result<(Vec<u8>, Option<Vec<u8>>), PackagePublicationError> {
        match self {
            Self::Locked(transaction) => transaction.read_pair(),
            Self::ReadOnly {
                project, limits, ..
            } => {
                self.verify_read_only()?;
                let file_limits = limits.files();
                let mut lock = project.read_optional(Path::new(LOCK_FILE), file_limits)?;
                let mut build = project.read(Path::new(BUILD_FILE), file_limits)?;
                let build_bytes = copy_bounded(build.bytes(), *limits)?;
                let lock_bytes = lock
                    .as_ref()
                    .map(|file| copy_bounded(file.bytes(), *limits))
                    .transpose()?;
                build.verify_current(file_limits)?;
                if let Some(lock) = lock.as_mut() {
                    lock.verify_current(file_limits)?;
                }
                self.verify_read_only()?;
                Ok((build_bytes, lock_bytes))
            }
        }
    }

    fn verify_read_only(&self) -> Result<(), PackagePublicationError> {
        let Self::ReadOnly {
            root_path, root, ..
        } = self
        else {
            return Ok(());
        };
        let current = platform_custody::capability::fs::Dir::open_ambient_dir(
            root_path,
            platform_custody::capability::ambient_authority(),
        )
        .map_err(|error| io_error(root_path, error))?;
        super::directory::same_directory(root, &current)?;
        let state_path = state_directory_path(root_path);
        match std::fs::symlink_metadata(&state_path) {
            Ok(_) => Err(PackagePublicationError::Busy),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(error) => Err(io_error(&state_path, error)),
        }
    }
}

fn state_directory_path(root: &Path) -> std::path::PathBuf {
    let mut path = std::path::PathBuf::with_capacity(
        root.as_os_str().len() + 1 + "build".len() + 1 + super::STATE_DIRECTORY.len(),
    );
    path.push(root);
    path.push("build");
    path.push(super::STATE_DIRECTORY);
    path
}
