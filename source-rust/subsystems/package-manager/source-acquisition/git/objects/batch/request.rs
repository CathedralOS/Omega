// Private request-file allocation, capability identity verification, and
// fail-closed cleanup for `git cat-file` batch operations inside the retained
// cache parent.

use crate::source_acquisition::custody::platform::{
    same_capability_file_identity, verify_capability_cache_node_owner_and_mode,
    verify_macos_open_cache_extended_acl_custody,
};
use crate::source_acquisition::custody::tree::StorageCustodyKind;
use crate::source_acquisition::error::{SourceResolveError, cache_invalid};
use crate::source_acquisition::limits::STAGING_SEQUENCE;
use crate::source_acquisition::tree::filesystem::{IoResultAt, io_error};
use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
    OpenOptions as CapabilityOpenOptions,
};
use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

#[cfg(unix)]
use crate::source_acquisition::custody::publication::synchronize_directory;

pub(crate) struct PendingGitBatchRequest {
    pub(crate) parent: CapabilityDirectory,
    pub(crate) name: OsString,
    pub(crate) display_path: PathBuf,
    pub(crate) file: Option<File>, // `Some` while live; taken and dropped before unlinking so Windows allows removal.
    pub(crate) identity: Option<CapabilityMetadata>, // Device/inode snapshot pinned at creation.
    pub(crate) removed: bool,      // Suppresses the `Drop` fallback once `remove()` succeeds.
}

impl PendingGitBatchRequest {
    pub(crate) fn create(
        entry: &CapabilityDirectory,
        entry_root: &Path,
    ) -> Result<Self, SourceResolveError> {
        let parent = entry.try_clone().at(entry_root)?;
        let pid = std::process::id();
        let mut options = CapabilityOpenOptions::new();
        options
            .read(true)
            .write(true)
            .create_new(true)
            .follow(FollowSymlinks::No);
        #[cfg(unix)]
        options.mode(0o600);
        for _ in 0..128 {
            let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let name = OsString::from(format!(".omega-cat-file-batch.{pid}.{sequence}"));
            let capability_file = match parent.open_with(&name, &options) {
                Ok(file) => file,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(io_error(&entry_root.join(&name), error)),
            };
            let display_path = entry_root.join(&name);
            let file = capability_file.into_std();
            let mut pending = Self {
                parent,
                name,
                display_path,
                file: Some(file),
                identity: None,
                removed: false,
            };
            // Re-apply mode `0600` after open so inherited umask or default
            // directory permissions cannot leave the request file readable.
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;

                let mut permissions = pending
                    .file()
                    .metadata()
                    .at(&pending.display_path)?
                    .permissions();
                permissions.set_mode(0o600);
                pending
                    .file()
                    .set_permissions(permissions)
                    .at(&pending.display_path)?;
            }
            let identity = pending
                .parent
                .symlink_metadata(&pending.name)
                .at(&pending.display_path)?;
            pending.identity = Some(identity);
            pending.verify_current()?;
            return Ok(pending);
        }
        Err(cache_invalid(
            entry_root,
            "could not allocate a unique Git batch-request file",
        ))
    }

    pub(super) fn file(&self) -> &File {
        self.file
            .as_ref()
            .expect("live Git batch request retains its file")
    }

    pub(super) fn file_mut(&mut self) -> &mut File {
        self.file
            .as_mut()
            .expect("live Git batch request retains its file")
    }

    pub(crate) fn verify_current(&self) -> Result<(), SourceResolveError> {
        let identity = self.identity.as_ref().ok_or_else(|| {
            cache_invalid(
                &self.display_path,
                "Git batch-request identity has not been retained",
            )
        })?;
        verify_git_batch_request_identity(
            &self.parent,
            &self.name,
            &self.display_path,
            self.file(),
            identity,
        )
    }

    pub(crate) fn remove(&mut self) -> Result<(), SourceResolveError> {
        self.verify_current()?;
        drop(self.file.take());
        let named = self
            .parent
            .symlink_metadata(&self.name)
            .at(&self.display_path)?;
        if named.file_type().is_symlink()
            || !named.is_file()
            || !self
                .identity
                .as_ref()
                .is_some_and(|identity| same_capability_file_identity(identity, &named))
        {
            return Err(cache_invalid(
                &self.display_path,
                "Git batch-request name no longer identifies the retained file",
            ));
        }
        self.parent.remove_file(&self.name).at(&self.display_path)?;
        #[cfg(unix)]
        synchronize_directory(&self.parent).at(&self.display_path)?;
        self.removed = true;
        Ok(())
    }
}

fn verify_git_batch_request_identity(
    parent: &CapabilityDirectory,
    name: &OsStr,
    path: &Path,
    file: &File,
    expected: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    let named = parent.symlink_metadata(name).at(path)?;
    let opened = CapabilityMetadata::from_file(file).at(path)?;
    if named.file_type().is_symlink()
        || !named.is_file()
        || !opened.is_file()
        || !same_capability_file_identity(expected, &named)
        || !same_capability_file_identity(&opened, expected)
    {
        return Err(cache_invalid(
            path,
            "Git batch-request name does not identify the retained file",
        ));
    }
    verify_capability_cache_node_owner_and_mode(StorageCustodyKind::Git, path, &named)?;
    #[cfg(unix)]
    {
        if named.mode() & 0o7777 != 0o600 || opened.mode() & 0o7777 != 0o600 {
            return Err(cache_invalid(
                path,
                "Git batch-request file does not have exact private mode 0600",
            ));
        }
    }
    verify_macos_open_cache_extended_acl_custody(StorageCustodyKind::Git, path, file)?;
    Ok(())
}

// Re-verify file identity before unlinking on drop so we never delete an
// unrelated file if the directory entry was displaced.
impl Drop for PendingGitBatchRequest {
    fn drop(&mut self) {
        if self.removed {
            return;
        }
        let Ok(retained_name) = self.parent.symlink_metadata(&self.name) else {
            return;
        };
        if retained_name.file_type().is_symlink() || !retained_name.is_file() {
            return;
        }
        if let Some(file) = self.file.as_ref() {
            let Ok(opened) = CapabilityMetadata::from_file(file) else {
                return;
            };
            if !opened.is_file() || !same_capability_file_identity(&opened, &retained_name) {
                return;
            }
        } else if !self
            .identity
            .as_ref()
            .is_some_and(|identity| same_capability_file_identity(identity, &retained_name))
        {
            return;
        }
        drop(self.file.take());
        if let Ok(current_name) = self.parent.symlink_metadata(&self.name)
            && !current_name.file_type().is_symlink()
            && current_name.is_file()
            && same_capability_file_identity(&retained_name, &current_name)
        {
            let _ = self.parent.remove_file(&self.name);
        }
    }
}

#[cfg(test)]
pub(super) struct TemporaryFileGuard {
    pub(super) path: PathBuf,
}

#[cfg(test)]
impl Drop for TemporaryFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

#[cfg(all(test, unix))]
mod mode_tests {
    use super::PendingGitBatchRequest;
    use crate::source_acquisition::test_support::temp_root;
    use platform_custody::capability::ambient_authority;
    use platform_custody::capability::fs::Dir as CapabilityDirectory;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn batch_request_identity_rejects_special_mode_bits_on_01600_file() {
        let root = temp_root("git-batch-request-01600");
        std::fs::create_dir_all(&root).expect("create fixture root");
        std::fs::set_permissions(&root, std::fs::Permissions::from_mode(0o700))
            .expect("chmod fixture root");
        let directory = CapabilityDirectory::open_ambient_dir(&root, ambient_authority())
            .expect("open fixture root");
        let mut pending =
            PendingGitBatchRequest::create(&directory, &root).expect("create batch request");
        pending
            .file()
            .set_permissions(std::fs::Permissions::from_mode(0o1600))
            .expect("set sticky bit on batch request");
        let error = pending
            .verify_current()
            .expect_err("sticky bit on 01600 batch request must fail");
        assert!(
            error.to_string().contains("exact private mode 0600"),
            "unexpected error: {error}"
        );
        pending
            .file()
            .set_permissions(std::fs::Permissions::from_mode(0o600))
            .expect("restore 0600 mode");
        pending.remove().expect("remove batch request");
        let _ = std::fs::remove_dir_all(&root);
    }
}
