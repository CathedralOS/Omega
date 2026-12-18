// Capability-relative invalidation of rejected Git cache entries by removing
// `GIT_CACHE_METADATA` after verifying directory identity and syncing the
// parent directory on Unix.

use std::ffi::OsStr;
use std::path::Path;

use platform_custody::capability::fs::Dir as CapabilityDirectory;

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
#[cfg(all(test, unix))]
use crate::source_acquisition::custody::publication::direct_cache_child_name;
#[cfg(unix)]
use crate::source_acquisition::custody::publication::synchronize_directory;
#[cfg(all(test, unix))]
use crate::source_acquisition::custody::tree::{StorageCustodyKind, verify_git_cache_root_custody};
use crate::source_acquisition::limits::GIT_CACHE_METADATA;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
#[cfg(all(test, unix))]
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;

use crate::source_acquisition::error::cache_invalid;

#[cfg(all(test, unix))]
pub(crate) fn invalidate_git_cache_entry_from_retained_parent(
    entry_root: &Path,
) -> Result<(), SourceResolveError> {
    let store_root = entry_root
        .parent()
        .ok_or_else(|| cache_invalid(entry_root, "Git cache entry has no cache parent"))?;
    verify_git_cache_root_custody(store_root)?;
    let store_directory = open_absolute_directory_nofollow(store_root)
        .map_err(|error| cache_invalid(store_root, error.to_string()))?;
    let entry_name = direct_cache_child_name(StorageCustodyKind::Git, store_root, entry_root)?;
    invalidate_git_cache_entry_from_open_parent(
        store_root,
        &store_directory,
        entry_name,
        entry_root,
    )
}

pub(crate) fn invalidate_git_cache_entry_from_open_parent(
    store_root: &Path,
    store_directory: &CapabilityDirectory,
    entry_name: &OsStr,
    entry_root: &Path,
) -> Result<(), SourceResolveError> {
    let classified = store_directory
        .symlink_metadata(entry_name)
        .at(entry_root)?;
    if classified.file_type().is_symlink() || !classified.is_dir() {
        return Err(cache_invalid(
            entry_root,
            "Git cache invalidation target is not a concrete directory",
        ));
    }
    let entry_directory = store_directory
        .open_dir_nofollow(entry_name)
        .map_err(|error| cache_invalid(entry_root, error.to_string()))?;
    let opened = entry_directory.dir_metadata().at(entry_root)?;
    if !same_capability_file_identity(&classified, &opened) {
        return Err(cache_invalid(
            entry_root,
            "Git cache entry changed while opening it for invalidation",
        ));
    }
    // Treat an already-absent metadata record as already invalidated.
    match entry_directory.remove_file(GIT_CACHE_METADATA) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(io_error(&entry_root.join(GIT_CACHE_METADATA), error)),
    }
    synchronize_cache_parent(store_directory, store_root)
}

#[cfg(unix)]
pub(super) fn synchronize_cache_parent(
    store_directory: &CapabilityDirectory,
    store_root: &Path,
) -> Result<(), SourceResolveError> {
    synchronize_directory(store_directory).at(store_root)
}

#[cfg(not(unix))]
pub(super) fn synchronize_cache_parent(
    _store_directory: &CapabilityDirectory,
    _store_root: &Path,
) -> Result<(), SourceResolveError> {
    Ok(())
}
