/*
Canonical snapshot modes, immutable-tree verification, and cleanup permissions.

`verify_open_snapshot_tree_modes` verifies that every directory (`0555` on Unix)
and regular file (`0444`/`0555` on Unix, `readonly` on Windows) retains its
capability file identity and canonical read-only mode. On Windows, opening a
non-readonly file requests `write(true)` when needed to update attributes, while
already-sealed files require only a read handle. `make_open_tree_owner_writable`
and `make_tree_owner_writable` clear the read-only attribute on Windows
(`#[allow(clippy::permissions_set_readonly_false)]`) or restore `0700`/`0600` on
Unix so `remove_unpublished` and test teardowns can delete sealed trees.
*/

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
use crate::source_acquisition::custody::tree::{StorageCustodyKind, cache_custody_invalid};
#[cfg(unix)]
use crate::source_acquisition::limits::CANONICAL_DIRECTORY_MODE;
use crate::source_acquisition::tree::filesystem::IoResultAt;
#[cfg(test)]
use crate::source_acquisition::tree::filesystem::is_executable;
use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
    OpenOptions as CapabilityOpenOptions,
};
use std::path::Path;

use super::construction::set_open_snapshot_file_mode;

pub(crate) fn verify_open_snapshot_tree_modes(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    display_root: &Path,
) -> Result<(), SourceResolveError> {
    let root_metadata = root.dir_metadata().at(display_root)?;
    verify_open_snapshot_tree_modes_with_metadata(kind, root, display_root, &root_metadata)
}

fn verify_open_snapshot_tree_modes_with_metadata(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    display_root: &Path,
    root_metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    verify_capability_snapshot_directory_mode(kind, display_root, root_metadata)?;
    let entries = root.entries().at(display_root)?;
    for entry in entries {
        let entry = entry.at(display_root)?;
        let name = entry.file_name();
        let path = display_root.join(&name);
        let metadata = root.symlink_metadata(&name).at(&path)?;
        if metadata.is_dir() {
            let directory = root.open_dir_nofollow(&name).map_err(|error| {
                cache_custody_invalid(
                    kind,
                    &path,
                    format!("snapshot directory changed during verification: {error}"),
                )
            })?;
            let opened = directory.dir_metadata().at(&path)?;
            if !same_capability_file_identity(&metadata, &opened) {
                return Err(cache_custody_invalid(
                    kind,
                    &path,
                    "snapshot directory changed during verification",
                ));
            }
            verify_open_snapshot_tree_modes_with_metadata(kind, &directory, &path, &opened)?;
        } else if metadata.is_file() {
            let mut options = CapabilityOpenOptions::new();
            options.read(true).follow(FollowSymlinks::No);
            #[cfg(not(unix))]
            if !metadata.permissions().readonly() {
                options.write(true);
            }
            let file = root.open_with(&name, &options).map_err(|error| {
                cache_custody_invalid(
                    kind,
                    &path,
                    format!("snapshot file changed during verification: {error}"),
                )
            })?;
            let opened = file.metadata().at(&path)?;
            if !same_capability_file_identity(&metadata, &opened) {
                return Err(cache_custody_invalid(
                    kind,
                    &path,
                    "snapshot file changed during verification",
                ));
            }
            verify_capability_snapshot_file_mode(kind, &path, &opened)?;
        } else if !metadata.file_type().is_symlink() {
            return Err(cache_custody_invalid(
                kind,
                &path,
                "snapshot contains an unsupported filesystem entry type",
            ));
        }
    }
    Ok(())
}

#[cfg(unix)]
fn verify_capability_snapshot_directory_mode(
    kind: StorageCustodyKind,
    path: &Path,
    metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    if metadata.mode() & 0o7777 != u32::from(CANONICAL_DIRECTORY_MODE) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "snapshot directory mode is not canonical 0555",
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_capability_snapshot_directory_mode(
    _kind: StorageCustodyKind,
    _path: &Path,
    _metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(unix)]
fn verify_capability_snapshot_file_mode(
    kind: StorageCustodyKind,
    path: &Path,
    metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    if !matches!(metadata.mode() & 0o7777, 0o444 | 0o555) {
        return Err(cache_custody_invalid(
            kind,
            path,
            "snapshot file mode is not canonical 0444 or 0555",
        ));
    }
    Ok(())
}

#[cfg(not(unix))]
fn verify_capability_snapshot_file_mode(
    kind: StorageCustodyKind,
    path: &Path,
    metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    if !metadata.permissions().readonly() {
        return Err(cache_custody_invalid(
            kind,
            path,
            "snapshot file is writable",
        ));
    }
    Ok(())
}

pub(crate) fn make_open_snapshot_read_only(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    display_root: &Path,
) -> Result<(), SourceResolveError> {
    let entries = root.entries().at(display_root)?;
    for entry in entries {
        let entry = entry.at(display_root)?;
        let name = entry.file_name();
        let path = display_root.join(&name);
        let metadata = root.symlink_metadata(&name).at(&path)?;
        if metadata.is_dir() {
            let directory = root.open_dir_nofollow(&name).map_err(|error| {
                cache_custody_invalid(
                    kind,
                    &path,
                    format!("snapshot directory changed during finalization: {error}"),
                )
            })?;
            let opened = directory.dir_metadata().at(&path)?;
            if !same_capability_file_identity(&metadata, &opened) {
                return Err(cache_custody_invalid(
                    kind,
                    &path,
                    "snapshot directory changed during read-only finalization",
                ));
            }
            make_open_snapshot_read_only(kind, &directory, &path)?;
        } else if metadata.is_file() {
            let mut options = CapabilityOpenOptions::new();
            options.read(true).follow(FollowSymlinks::No);
            let file = root.open_with(&name, &options).map_err(|error| {
                cache_custody_invalid(
                    kind,
                    &path,
                    format!("snapshot file changed during finalization: {error}"),
                )
            })?;
            let opened = file.metadata().at(&path)?;
            if !same_capability_file_identity(&metadata, &opened) {
                return Err(cache_custody_invalid(
                    kind,
                    &path,
                    "snapshot file changed during read-only finalization",
                ));
            }
            #[cfg(unix)]
            set_open_snapshot_file_mode(&file, &path, capability_is_executable(&metadata))?;
            #[cfg(not(unix))]
            if !opened.permissions().readonly() {
                set_open_snapshot_file_mode(&file, &path, false)?;
            }
        }
    }
    set_open_snapshot_directory_read_only(root, display_root)
}

#[cfg(unix)]
fn capability_is_executable(metadata: &CapabilityMetadata) -> bool {
    metadata.mode() & 0o111 != 0
}

#[cfg(unix)]
fn set_open_snapshot_directory_read_only(
    directory: &CapabilityDirectory,
    path: &Path,
) -> Result<(), SourceResolveError> {
    directory
        .set_permissions(
            ".",
            platform_custody::capability::fs::Permissions::from_mode(0o555),
        )
        .at(path)
}

#[cfg(not(windows))]
pub(crate) fn make_open_snapshot_root_read_only(
    root: &CapabilityDirectory,
    display_root: &Path,
) -> Result<(), SourceResolveError> {
    set_open_snapshot_directory_read_only(root, display_root)
}

#[cfg(target_os = "macos")]
pub(crate) fn make_open_snapshot_root_publishable(
    root: &CapabilityDirectory,
    display_root: &Path,
) -> Result<(), SourceResolveError> {
    use std::os::unix::fs::PermissionsExt;

    root.try_clone()
        .at(display_root)?
        .into_std_file()
        .set_permissions(std::fs::Permissions::from_mode(0o700))
        .at(display_root)
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn make_open_snapshot_root_publishable(
    _root: &CapabilityDirectory,
    _display_root: &Path,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(not(unix))]
fn set_open_snapshot_directory_read_only(
    _directory: &CapabilityDirectory,
    _path: &Path,
) -> Result<(), SourceResolveError> {
    Ok(())
}

#[cfg(all(test, unix))]
fn set_snapshot_file_mode(path: &Path, executable: bool) -> Result<(), SourceResolveError> {
    use std::os::unix::fs::PermissionsExt;

    let mode = if executable { 0o555 } else { 0o444 };
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).at(path)
}

#[cfg(all(test, not(unix)))]
fn set_snapshot_file_mode(path: &Path, _executable: bool) -> Result<(), SourceResolveError> {
    let mut permissions = std::fs::metadata(path).at(path)?.permissions();
    permissions.set_readonly(true);
    std::fs::set_permissions(path, permissions).at(path)
}

#[cfg(test)]
pub(crate) fn make_snapshot_read_only(root: &Path) -> Result<(), SourceResolveError> {
    let mut directories = vec![root.to_path_buf()];
    let mut cursor = 0;
    while cursor < directories.len() {
        let directory = directories[cursor].clone();
        cursor += 1;
        for entry in std::fs::read_dir(&directory).at(&directory)? {
            let entry = entry.at(&directory)?;
            let path = entry.path();
            let metadata = std::fs::symlink_metadata(&path).at(&path)?;
            if metadata.is_dir() {
                directories.push(path);
            } else if metadata.is_file() {
                set_snapshot_file_mode(&path, is_executable(&metadata))?;
            }
        }
    }
    for directory in directories.into_iter().rev() {
        set_snapshot_directory_read_only(&directory)?;
    }
    Ok(())
}

#[cfg(all(test, unix))]
fn set_snapshot_directory_read_only(path: &Path) -> Result<(), SourceResolveError> {
    use std::os::unix::fs::PermissionsExt;

    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o555)).at(path)
}

#[cfg(all(test, not(unix)))]
fn set_snapshot_directory_read_only(_path: &Path) -> Result<(), SourceResolveError> {
    Ok(())
}

#[allow(clippy::permissions_set_readonly_false)]
pub(crate) fn make_open_tree_owner_writable(root: &CapabilityDirectory) {
    #[cfg(unix)]
    {
        let _ = root.set_permissions(
            ".",
            platform_custody::capability::fs::Permissions::from_mode(0o700),
        );
        if let Ok(entries) = root.entries() {
            for entry in entries.flatten() {
                let name = entry.file_name();
                if let Ok(metadata) = root.symlink_metadata(&name)
                    && metadata.is_dir()
                    && let Ok(directory) = root.open_dir_nofollow(&name)
                {
                    make_open_tree_owner_writable(&directory);
                }
            }
        }
    }
    #[cfg(not(unix))]
    {
        if let Ok(directory) = root.try_clone() {
            let directory = directory.into_std_file();
            if let Ok(metadata) = directory.metadata() {
                let mut permissions = metadata.permissions();
                permissions.set_readonly(false);
                let _ = directory.set_permissions(permissions);
            }
        }
        if let Ok(entries) = root.entries() {
            for entry in entries.flatten() {
                let name = entry.file_name();
                if let Ok(metadata) = root.symlink_metadata(&name) {
                    if metadata.is_dir() {
                        if let Ok(directory) = root.open_dir_nofollow(&name) {
                            make_open_tree_owner_writable(&directory);
                        }
                    } else if metadata.is_file() {
                        let mut options = CapabilityOpenOptions::new();
                        options.read(true).follow(FollowSymlinks::No);
                        if let Ok(file) = root.open_with(&name, &options)
                            && let Ok(metadata) = file.metadata()
                        {
                            let mut permissions = metadata.permissions();
                            permissions.set_readonly(false);
                            let _ = file.set_permissions(permissions);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
#[allow(clippy::permissions_set_readonly_false)]
pub(crate) fn make_tree_owner_writable(_root: &Path) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;

        let root = _root;

        if let Ok(metadata) = std::fs::symlink_metadata(root)
            && metadata.is_dir()
        {
            let _ = std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o700));
            if let Ok(entries) = std::fs::read_dir(root) {
                for entry in entries.flatten() {
                    let path = entry.path();
                    if let Ok(metadata) = std::fs::symlink_metadata(&path) {
                        if metadata.is_dir() {
                            make_tree_owner_writable(&path);
                        } else if metadata.is_file() {
                            let _ = std::fs::set_permissions(
                                &path,
                                std::fs::Permissions::from_mode(0o600),
                            );
                        }
                    }
                }
            }
        }
    }
    #[cfg(not(unix))]
    {
        let root = _root;
        if let Ok(metadata) = std::fs::symlink_metadata(root)
            && metadata.is_dir()
        {
            let mut permissions = metadata.permissions();
            permissions.set_readonly(false);
            let _ = std::fs::set_permissions(root, permissions);
            if let Ok(entries) = std::fs::read_dir(root) {
                for entry in entries.flatten() {
                    let path = entry.path();
                    if let Ok(metadata) = std::fs::symlink_metadata(&path) {
                        if metadata.is_dir() {
                            make_tree_owner_writable(&path);
                        } else if metadata.is_file() {
                            let mut permissions = metadata.permissions();
                            permissions.set_readonly(false);
                            let _ = std::fs::set_permissions(&path, permissions);
                        }
                    }
                }
            }
        }
    }
}

pub(crate) fn remove_unpublished(
    directory: Option<CapabilityDirectory>,
    parent: &CapabilityDirectory,
    stage_name: &std::ffi::OsStr,
) {
    if let Some(directory) = directory {
        make_open_tree_owner_writable(&directory);
        let _ = directory.remove_open_dir_all();
    } else {
        let _ = parent.remove_dir_all(stage_name);
    }
}
