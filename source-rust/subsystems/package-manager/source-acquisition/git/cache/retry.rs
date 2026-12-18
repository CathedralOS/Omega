// Cleanup of incomplete Git cache entries and classification of transient
// process failures that may preserve an already-verified cache.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::tree::{
    StorageCustodyKind, git_cache_custody_byte_limit, verify_cache_custody_from_open_root,
};
use crate::source_acquisition::limits::{GIT_CACHE_METADATA, LocalSourceLimits};
use crate::source_acquisition::snapshot::permissions::make_open_tree_owner_writable;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
use platform_custody::capability::fs::Dir as CapabilityDirectory;
use std::ffi::OsStr;
use std::path::Path;

use super::custody::{open_retained_git_directory, verify_retained_git_directory_identity};
use super::invalidation::synchronize_cache_parent;

// We never reconstruct metadata over unverified objects: if `GIT_CACHE_METADATA`
// is missing, verify custody of the incomplete directory and delete it so normal
// acquisition starts from a fresh bare repository.
pub(crate) fn discard_incomplete_entry(
    cache_root: &Path,
    parent: &CapabilityDirectory,
    entry_name: &OsStr,
    entry_root: &Path,
    limits: LocalSourceLimits,
) -> Result<bool, SourceResolveError> {
    let (entry, identity) = open_retained_git_directory(
        parent,
        entry_name,
        entry_root,
        "incomplete cache entry is not a concrete directory",
    )?;
    match entry.symlink_metadata(GIT_CACHE_METADATA) {
        Ok(_) => return Ok(false),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(io_error(&entry_root.join(GIT_CACHE_METADATA), error)),
    }
    verify_cache_custody_from_open_root(
        entry_root,
        entry.try_clone().at(entry_root)?,
        StorageCustodyKind::Git,
        git_cache_custody_byte_limit(limits),
    )?;
    verify_retained_git_directory_identity(
        parent,
        entry_name,
        &entry,
        &identity,
        entry_root,
        "incomplete cache entry changed before removal",
    )?;
    make_open_tree_owner_writable(&entry);
    entry.remove_open_dir_all().at(entry_root)?;
    synchronize_cache_parent(parent, cache_root)?;
    Ok(true)
}

// Transient process, timeout, and budget errors leave an already-verified cache
// intact; object, tree, snapshot, and cleanup errors require invalidation.
pub(crate) fn may_preserve_cache(error: &SourceResolveError) -> bool {
    matches!(
        error,
        SourceResolveError::Git { .. }
            | SourceResolveError::GitTimedOut { .. }
            | SourceResolveError::GitOutputOverflow { .. }
            | SourceResolveError::GitResolutionTimedOut { .. }
            | SourceResolveError::GitResolutionCommandLimit { .. }
            | SourceResolveError::GitResolutionCapturedOutputLimit { .. }
    )
}
