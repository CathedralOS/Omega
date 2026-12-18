// Retained capability handle and identity verification for a Git cache entry's
// `snapshots/` publication collection (`RetainedGitSnapshots`).

use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
};

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::publication::direct_cache_child_name;
use crate::source_acquisition::custody::tree::StorageCustodyKind;
use crate::source_acquisition::limits::GIT_CACHE_SNAPSHOTS;
use crate::source_acquisition::tree::filesystem::io_error;

use super::custody::verify_retained_git_directory_identity;
use crate::source_acquisition::error::cache_invalid;

pub(crate) struct RetainedGitSnapshots {
    pub(crate) path: PathBuf,
    pub(crate) entry: CapabilityDirectory, // Owning cache-entry handle used to re-verify `directory`.
    pub(crate) directory: CapabilityDirectory, // Open `snapshots/` directory handle.
    pub(crate) identity: CapabilityMetadata, // Device/inode snapshot pinned when `snapshots/` was opened.
}

impl RetainedGitSnapshots {
    pub(crate) fn verify_identity(&self) -> Result<(), SourceResolveError> {
        verify_retained_git_directory_identity(
            &self.entry,
            OsStr::new(GIT_CACHE_SNAPSHOTS),
            &self.directory,
            &self.identity,
            &self.path,
            "Git snapshot collection no longer identifies the retained directory",
        )
    }

    pub(crate) fn publication_exists(
        &self,
        publication: &Path,
    ) -> Result<bool, SourceResolveError> {
        self.verify_identity()?;
        let name = direct_cache_child_name(StorageCustodyKind::Git, &self.path, publication)?;
        match self.directory.symlink_metadata(name) {
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => {
                Err(cache_invalid(
                    publication,
                    "Git snapshot publication is not a concrete directory",
                ))
            }
            Ok(_) => Ok(true),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(io_error(publication, error)),
        }
    }
}
