/*
Host-specific cache ownership, permission-mode, file-identity, and macOS
extended ACL custody checks.

Unix cache nodes must be owned by the effective user and never writable by group
or others. Non-Unix targets enforce portable kind, handle identity, and bounded
topology checks without promoting host ACLs into resolver isolation evidence. On
macOS, `verify_macos_cache_ancestor_acl_custody` steps down the ancestry walk by
opening each directory from its verified parent handle, reconciling identity
with its classification, and checking extended ACL allow entries through that
same handle.
*/

#[cfg(any(target_os = "macos", windows))]
use super::lock::same_classified_file_identity;
#[cfg(windows)]
pub(super) type ClassifiedMetadata = CapabilityMetadata;
#[cfg(not(windows))]
pub(super) type ClassifiedMetadata = std::fs::Metadata;

use super::tree::{StorageCustodyKind, cache_custody_invalid};
use crate::source_acquisition::SourceResolveError;
#[cfg(any(target_os = "macos", windows))]
use crate::source_acquisition::tree::filesystem::{IoResultAt, open_absolute_directory_nofollow};
#[cfg(any(target_os = "macos", windows))]
use platform_custody::capability::fs::FollowSymlinks;
#[cfg(any(target_os = "macos", windows))]
use platform_custody::capability::fs::OpenOptions as CapabilityOpenOptions;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
};
use std::ffi::OsStr;
use std::fs::File;
use std::path::Path;
macro_rules! non_windows_verify_stub {
    ($name:ident) => {
        #[cfg(not(windows))]
        pub(super) fn $name(
            _kind: StorageCustodyKind,
            _path: &Path,
            _parent: &CapabilityDirectory,
            _name: &OsStr,
            _classified: &CapabilityMetadata,
        ) -> Result<(), SourceResolveError> {
            Ok(())
        }
    };
}

pub(crate) fn same_capability_file_identity(
    left: &CapabilityMetadata,
    right: &CapabilityMetadata,
) -> bool {
    #[cfg(unix)]
    {
        left.dev() == right.dev() && left.ino() == right.ino()
    }
    #[cfg(windows)]
    {
        matches!(
            (
                left.volume_serial_number(),
                left.file_index(),
                right.volume_serial_number(),
                right.file_index(),
            ),
            (Some(lv), Some(li), Some(rv), Some(ri)) if lv == rv && li == ri
        )
    }
}

pub(crate) fn verify_capability_cache_node_owner_and_mode(
    kind: StorageCustodyKind,
    path: &Path,
    metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    #[cfg(unix)]
    {
        verify_owner_and_mode(
            kind,
            path,
            metadata.uid(),
            metadata.mode(),
            metadata.is_symlink(),
        )
    }
    #[cfg(not(unix))]
    {
        let _ = (kind, path, metadata);
        Ok(())
    }
}

pub(super) fn verify_cache_node_owner_and_mode(
    kind: StorageCustodyKind,
    path: &Path,
    metadata: &ClassifiedMetadata,
) -> Result<(), SourceResolveError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        verify_owner_and_mode(
            kind,
            path,
            metadata.uid(),
            metadata.mode(),
            metadata.is_symlink(),
        )
    }
    #[cfg(not(unix))]
    {
        let _ = (kind, path, metadata);
        Ok(())
    }
}

// A cache entry must belong to the resolver's effective user, and only a
// symbolic link (whose mode the platform ignores) may be group/other-writable.
#[cfg(unix)]
fn verify_owner_and_mode(
    kind: StorageCustodyKind,
    path: &Path,
    owner: u32,
    mode: u32,
    is_symlink: bool,
) -> Result<(), SourceResolveError> {
    if owner != rustix::process::geteuid().as_raw() {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache entry is not owned by the resolver's effective user",
        ));
    }
    if !is_symlink && mode & 0o022 != 0 {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache entry is writable by group or other users",
        ));
    }
    Ok(())
}

#[cfg(windows)]
pub(super) fn verify_windows_open_cache_directory_identity(
    kind: StorageCustodyKind,
    path: &Path,
    classified: &ClassifiedMetadata,
) -> Result<(), SourceResolveError> {
    let directory = open_absolute_directory_nofollow(path).map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not retain Windows cache custody directory: {error}"),
        )
    })?;
    let opened = directory.dir_metadata().at(path)?;
    if !opened.is_dir() || !same_classified_file_identity(classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache custody directory changed between classification and no-follow open",
        ));
    }
    Ok(())
}

#[cfg(windows)]
pub(super) fn retain_verified_windows_cache_ancestor(
    kind: StorageCustodyKind,
    path: &Path,
    classified: &ClassifiedMetadata,
    verified_parent: Option<&CapabilityDirectory>,
) -> Result<CapabilityDirectory, SourceResolveError> {
    let directory = match verified_parent {
        Some(parent) => parent.open_dir_nofollow(path.file_name().ok_or_else(|| {
            cache_custody_invalid(kind, path, "cache ancestor has no child component")
        })?),
        None => open_absolute_directory_nofollow(path),
    }
    .map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not retain Windows cache ancestry: {error}"),
        )
    })?;
    let opened = directory.dir_metadata().at(path)?;
    if !opened.is_dir() || !same_classified_file_identity(classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache ancestry changed between classification and no-follow open",
        ));
    }
    Ok(directory)
}

#[cfg(not(windows))]
pub(super) fn verify_windows_open_cache_directory_identity(
    _kind: StorageCustodyKind,
    _path: &Path,
    _classified: &ClassifiedMetadata,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(windows)]
pub(super) fn verify_windows_open_cache_regular_file_identity(
    kind: StorageCustodyKind,
    path: &Path,
    parent: &CapabilityDirectory,
    name: &OsStr,
    classified: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No);
    let file = parent.open_with(name, &options).map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not retain Windows cache file without following links: {error}"),
        )
    })?;
    let opened = file.metadata().at(path)?;
    if !opened.is_file() || !same_capability_file_identity(classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache file changed between classification and no-follow open",
        ));
    }
    Ok(())
}

non_windows_verify_stub!(verify_windows_open_cache_regular_file_identity);

#[cfg(windows)]
pub(super) fn verify_windows_open_cache_link_identity(
    kind: StorageCustodyKind,
    path: &Path,
    parent: &CapabilityDirectory,
    name: &OsStr,
    classified: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No);
    let file = parent.open_with(name, &options).map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not retain Windows cache reparse point: {error}"),
        )
    })?;
    let opened = file.metadata().at(path)?;
    if !same_capability_file_identity(classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache reparse point changed between classification and no-follow open",
        ));
    }
    Ok(())
}

non_windows_verify_stub!(verify_windows_open_cache_link_identity);

#[cfg(target_os = "macos")]
pub(super) fn verify_macos_cache_link_extended_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
) -> Result<(), SourceResolveError> {
    let has_allow_entry = platform_custody::extended_acl_has_allow_entry(
        path,
        platform_custody::SymbolicLinkBehavior::InspectLink,
    )
    .map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not inspect cache symbolic-link extended ACL custody: {error}"),
        )
    })?;
    if has_allow_entry {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache custody contains an extended ACL allow entry",
        ));
    }
    Ok(())
}

#[cfg(not(target_os = "macos"))]
pub(super) fn verify_macos_cache_link_extended_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(target_os = "macos")]
pub(crate) fn verify_macos_open_cache_extended_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
    file: &File,
) -> Result<(), SourceResolveError> {
    let has_allow_entry =
        platform_custody::open_file_extended_acl_has_allow_entry(file).map_err(|error| {
            cache_custody_invalid(
                kind,
                path,
                format!("could not inspect retained cache extended ACL custody: {error}"),
            )
        })?;
    if has_allow_entry {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache custody contains an extended ACL allow entry",
        ));
    }
    Ok(())
}

#[cfg(target_os = "macos")]
pub(crate) fn verify_macos_open_cache_directory_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
    classified: &ClassifiedMetadata,
) -> Result<(), SourceResolveError> {
    verify_macos_cache_ancestor_acl_custody(kind, path, classified, None).map(|_| ())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn verify_macos_open_cache_directory_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
    _classified: &ClassifiedMetadata,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(target_os = "macos")]
pub(crate) fn verify_macos_cache_ancestor_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
    classified: &std::fs::Metadata,
    parent: Option<&CapabilityDirectory>,
) -> Result<Option<CapabilityDirectory>, SourceResolveError> {
    let opened = match parent {
        None => open_absolute_directory_nofollow(path),
        Some(parent) => match path.file_name() {
            Some(name) => parent.open_dir_nofollow(name),
            None => Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "cache ancestry component has no name",
            )),
        },
    }
    .map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not retain cache custody directory: {error}"),
        )
    })?;
    let metadata = opened.dir_metadata().at(path)?;
    if !metadata.is_dir() || !same_classified_file_identity(classified, &metadata) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache custody directory changed between classification and no-follow open",
        ));
    }
    verify_macos_opened_cache_directory_acl_custody(kind, path, &opened)?;
    Ok(Some(opened))
}

#[cfg(all(unix, not(target_os = "macos")))]
pub(crate) fn verify_macos_cache_ancestor_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
    _classified: &std::fs::Metadata,
    _parent: Option<&CapabilityDirectory>,
) -> Result<Option<CapabilityDirectory>, SourceResolveError> {
    Ok(None)
}

#[cfg(target_os = "macos")]
pub(crate) fn verify_macos_opened_cache_directory_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
    directory: &CapabilityDirectory,
) -> Result<(), SourceResolveError> {
    let has_allow_entry = platform_custody::open_directory_extended_acl_has_allow_entry(directory)
        .map_err(|error| {
            cache_custody_invalid(
                kind,
                path,
                format!("could not inspect retained cache extended ACL custody: {error}"),
            )
        })?;
    if has_allow_entry {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache custody contains an extended ACL allow entry",
        ));
    }
    Ok(())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn verify_macos_opened_cache_directory_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
    _directory: &CapabilityDirectory,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn verify_macos_open_cache_extended_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
    _file: &File,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(target_os = "macos")]
pub(super) fn verify_macos_open_cache_regular_file_acl_custody(
    kind: StorageCustodyKind,
    path: &Path,
    parent: &CapabilityDirectory,
    name: &OsStr,
    classified: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No);
    let file = parent.open_with(name, &options).map_err(|error| {
        cache_custody_invalid(
            kind,
            path,
            format!("could not open cache file without following links: {error}"),
        )
    })?;
    let opened = file.metadata().at(path)?;
    if !opened.is_file() || !same_capability_file_identity(classified, &opened) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "cache file changed between classification and no-follow open",
        ));
    }
    verify_macos_open_cache_extended_acl_custody(kind, path, &file.into_std())
}

#[cfg(not(target_os = "macos"))]
pub(super) fn verify_macos_open_cache_regular_file_acl_custody(
    _kind: StorageCustodyKind,
    _path: &Path,
    _parent: &CapabilityDirectory,
    _name: &OsStr,
    _classified: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    Ok(())
}
