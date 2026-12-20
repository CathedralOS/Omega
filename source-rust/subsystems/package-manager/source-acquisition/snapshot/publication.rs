// Retained staging directories (`PendingMaterializedSnapshot`) and atomic publication into the `snapshots` directory.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
use crate::source_acquisition::custody::publication::{
    direct_cache_child_name, publish_cache_directory_from_open_parent,
};
#[cfg(test)]
use crate::source_acquisition::custody::tree::verify_cache_custody_root;
use crate::source_acquisition::custody::tree::{StorageCustodyKind, cache_custody_invalid};
use crate::source_acquisition::limits::STAGING_SEQUENCE;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
#[cfg(test)]
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

use super::permissions::{make_open_snapshot_root_publishable, remove_unpublished};
#[cfg(not(windows))]
use super::permissions::{make_open_snapshot_root_read_only, verify_open_snapshot_tree_modes};

pub(crate) struct PendingMaterializedSnapshot {
    pub(crate) root: PathBuf, // Display path of the stage directory (updated to publication path once renamed).
    pub(crate) parent: CapabilityDirectory, // Retained handle to the `snapshots` parent directory.
    pub(crate) directory: Option<CapabilityDirectory>, // Open stage handle; `None` once dropped for Windows rename or cleanup.
    pub(crate) retained_identity: CapabilityMetadata, // Verified inode/file-index identity of the stage so drop cleanup never deletes a foreign directory.
    pub(crate) stage_name: OsString,                  // Direct child entry name inside `parent`.
    pub(crate) kind: StorageCustodyKind,
    pub(crate) published: bool, // Suppresses `Drop` cleanup once atomic publication succeeds.
}

impl PendingMaterializedSnapshot {
    #[cfg(test)]
    pub(crate) fn create(
        kind: StorageCustodyKind,
        snapshots: &Path,
        prefix: &str,
    ) -> Result<Self, SourceResolveError> {
        Self::create_args(kind, snapshots, format_args!("{prefix}"))
    }

    #[cfg(test)]
    pub(crate) fn create_args(
        kind: StorageCustodyKind,
        snapshots: &Path,
        prefix: std::fmt::Arguments<'_>,
    ) -> Result<Self, SourceResolveError> {
        verify_cache_custody_root(snapshots, kind)?;
        let parent = open_absolute_directory_nofollow(snapshots)
            .map_err(|error| cache_custody_invalid(kind, snapshots, error.to_string()))?;
        Self::create_from_open_parent_args(kind, snapshots, &parent, prefix)
    }

    pub(crate) fn create_from_open_parent(
        kind: StorageCustodyKind,
        snapshots: &Path,
        retained_parent: &CapabilityDirectory,
        prefix: &str,
    ) -> Result<Self, SourceResolveError> {
        Self::create_from_open_parent_args(
            kind,
            snapshots,
            retained_parent,
            format_args!("{prefix}"),
        )
    }

    pub(crate) fn create_from_open_parent_args(
        kind: StorageCustodyKind,
        snapshots: &Path,
        retained_parent: &CapabilityDirectory,
        prefix: std::fmt::Arguments<'_>,
    ) -> Result<Self, SourceResolveError> {
        let parent = retained_parent.try_clone().at(snapshots)?;
        let pid = std::process::id();
        for _ in 0..128 {
            let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let stage_name = OsString::from(format!("{prefix}-{pid}-{sequence}"));
            match parent.create_dir(&stage_name) {
                Ok(()) => {
                    let root = snapshots.join(&stage_name);
                    let classified = parent.symlink_metadata(&stage_name).at(&root)?;
                    let directory = parent
                        .open_dir_nofollow(&stage_name)
                        .map_err(|error| cache_custody_invalid(kind, &root, error.to_string()))?;
                    let opened = directory.dir_metadata().at(&root)?;
                    if !classified.is_dir() || !same_capability_file_identity(&classified, &opened)
                    {
                        return Err(cache_custody_invalid(
                            kind,
                            &root,
                            "snapshot staging directory changed while being retained",
                        ));
                    }
                    return Ok(Self {
                        root,
                        parent,
                        directory: Some(directory),
                        retained_identity: opened,
                        stage_name,
                        kind,
                        published: false,
                    });
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(io_error(&snapshots.join(&stage_name), error)),
            }
        }
        Err(cache_custody_invalid(
            kind,
            snapshots,
            "could not allocate a unique materialized-snapshot staging directory",
        ))
    }

    pub(crate) fn directory(&self) -> Result<&CapabilityDirectory, SourceResolveError> {
        self.directory.as_ref().ok_or_else(|| {
            cache_custody_invalid(self.kind, &self.root, "snapshot stage handle is absent")
        })
    }

    pub(crate) fn publish(
        &mut self,
        snapshots: &Path,
        publication: &Path,
    ) -> Result<(), SourceResolveError> {
        let directory = self.directory()?;
        let retained = directory.dir_metadata().at(&self.root)?;
        let named = self
            .parent
            .symlink_metadata(&self.stage_name)
            .at(&self.root)?;
        if !named.is_dir() || !same_capability_file_identity(&retained, &named) {
            return Err(cache_custody_invalid(
                self.kind,
                &self.root,
                "snapshot stage pathname no longer identifies the retained directory",
            ));
        }
        let publication_name = direct_cache_child_name(self.kind, snapshots, publication)?;
        make_open_snapshot_root_publishable(directory, &self.root)?;
        // Windows rejects renaming a directory while any open handle refers to it.
        #[cfg(windows)]
        drop(self.directory.take());
        let renamed = std::cell::Cell::new(false);
        let publication_result = publish_cache_directory_from_open_parent(
            self.kind,
            snapshots,
            &self.parent,
            &self.stage_name,
            publication_name,
            Some(&retained),
            || renamed.set(true),
        );
        if renamed.get() {
            self.stage_name = publication_name.to_os_string();
            self.root = publication.to_path_buf();
        }
        publication_result?;

        // Re-seal the root (for macOS where we reopened `0700` to rename), verify canonical modes
        // across the whole tree, and confirm the published name still points to our retained inode.
        #[cfg(not(windows))]
        {
            let directory = self.directory()?;
            make_open_snapshot_root_read_only(directory, publication)?;
            verify_open_snapshot_tree_modes(self.kind, directory, publication)?;
            let published = self
                .parent
                .symlink_metadata(publication_name)
                .at(publication)?;
            if !published.is_dir() || !same_capability_file_identity(&retained, &published) {
                return Err(cache_custody_invalid(
                    self.kind,
                    publication,
                    "published snapshot does not identify the retained stage",
                ));
            }
        }
        self.published = true;
        Ok(())
    }
}

impl Drop for PendingMaterializedSnapshot {
    fn drop(&mut self) {
        if !self.published {
            remove_unpublished(
                self.directory.take(),
                &self.parent,
                &self.stage_name,
                Some(&self.retained_identity),
            );
        }
    }
}
