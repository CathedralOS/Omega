// Capability-relative snapshot directory, file, and symlink construction under
// an open staging root (`FollowSymlinks::No` and `create_new(true)`).

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::tree::{StorageCustodyKind, cache_custody_invalid};
#[cfg(not(unix))]
use crate::source_acquisition::error::git_tree_invalid;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, OpenOptions as CapabilityOpenOptions,
};
#[cfg(unix)]
use std::ffi::OsStr;
use std::io::Write;
use std::path::{Component, Path};

pub(crate) fn open_or_create_snapshot_directory(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    relative_path: &Path,
    display_root: &Path,
) -> Result<CapabilityDirectory, SourceResolveError> {
    let mut directory = root.try_clone().at(display_root)?;
    if relative_path.as_os_str().is_empty() {
        return Ok(directory);
    }
    let mut display_path = display_root.to_path_buf();
    for component in relative_path.components() {
        let Component::Normal(name) = component else {
            return Err(cache_custody_invalid(
                kind,
                &display_path,
                "snapshot materialization received a noncanonical relative directory",
            ));
        };
        display_path.push(name);
        directory = match directory.open_dir_nofollow(name) {
            Ok(opened) => opened,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                match directory.create_dir(name) {
                    Ok(()) => {}
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(error) => return Err(io_error(&display_path, error)),
                }
                directory.open_dir_nofollow(name).map_err(|error| {
                    cache_custody_invalid(
                        kind,
                        &display_path,
                        format!("snapshot directory is not a stable concrete child: {error}"),
                    )
                })?
            }
            Err(error) => {
                return Err(cache_custody_invalid(
                    kind,
                    &display_path,
                    format!("snapshot directory is not a stable concrete child: {error}"),
                ));
            }
        };
    }
    Ok(directory)
}

pub(crate) fn write_snapshot_file_from_open_root(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    relative_path: &Path,
    display_root: &Path,
    bytes: &[u8],
    executable: bool,
) -> Result<(), SourceResolveError> {
    let parent_path = relative_path.parent().unwrap_or_else(|| Path::new(""));
    let owned_parent;
    let parent = if parent_path.as_os_str().is_empty() {
        root
    } else {
        owned_parent = open_or_create_snapshot_directory(kind, root, parent_path, display_root)?;
        &owned_parent
    };
    let name = relative_path.file_name().ok_or_else(|| {
        cache_custody_invalid(
            kind,
            &display_root.join(relative_path),
            "snapshot file has no relative name",
        )
    })?;
    let display_path = display_root.join(relative_path);
    // Create exclusively with `0o600` (on Unix) and `FollowSymlinks::No` so
    // partial writes are never exposed before `sync_all` and read-only sealing.
    let mut options = CapabilityOpenOptions::new();
    options
        .write(true)
        .create_new(true)
        .follow(FollowSymlinks::No);
    #[cfg(unix)]
    options.mode(0o600);
    let mut file = parent.open_with(name, &options).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            cache_custody_invalid(
                kind,
                &display_path,
                "snapshot file destination already exists",
            )
        } else {
            io_error(&display_path, error)
        }
    })?;
    file.write_all(bytes).at(&display_path)?;
    file.sync_all().at(&display_path)?;
    set_open_snapshot_file_mode(&file, &display_path, executable)
}

#[cfg(unix)]
pub(crate) fn create_snapshot_symlink_from_open_root(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    relative_path: &Path,
    display_root: &Path,
    target: &[u8],
) -> Result<(), SourceResolveError> {
    use std::os::unix::ffi::OsStrExt;

    let parent_path = relative_path.parent().unwrap_or_else(|| Path::new(""));
    let owned_parent;
    let parent = if parent_path.as_os_str().is_empty() {
        root
    } else {
        owned_parent = open_or_create_snapshot_directory(kind, root, parent_path, display_root)?;
        &owned_parent
    };
    let name = relative_path.file_name().ok_or_else(|| {
        cache_custody_invalid(
            kind,
            &display_root.join(relative_path),
            "snapshot symlink has no relative name",
        )
    })?;
    let display_path = display_root.join(relative_path);
    parent
        .symlink_contents(OsStr::from_bytes(target), name)
        .map_err(|error| {
            if error.kind() == std::io::ErrorKind::AlreadyExists {
                cache_custody_invalid(kind, &display_path, "snapshot symlink already exists")
            } else {
                io_error(&display_path, error)
            }
        })
}

#[cfg(not(unix))]
pub(crate) fn create_snapshot_symlink_from_open_root(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    relative_path: &Path,
    display_root: &Path,
    target: &[u8],
) -> Result<(), SourceResolveError> {
    let target = std::str::from_utf8(target).map_err(|_| {
        git_tree_invalid(target, "symlink target cannot be represented on this host")
    })?;
    let parent_path = relative_path.parent().unwrap_or_else(|| Path::new(""));
    let owned_parent;
    let parent = if parent_path.as_os_str().is_empty() {
        root
    } else {
        owned_parent = open_or_create_snapshot_directory(kind, root, parent_path, display_root)?;
        &owned_parent
    };
    let name = relative_path.file_name().ok_or_else(|| {
        cache_custody_invalid(
            kind,
            &display_root.join(relative_path),
            "snapshot symlink has no relative name",
        )
    })?;
    let display_path = display_root.join(relative_path);
    parent.symlink_file(target, name).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            cache_custody_invalid(kind, &display_path, "snapshot symlink already exists")
        } else {
            io_error(&display_path, error)
        }
    })
}

#[cfg(unix)]
pub(super) fn set_open_snapshot_file_mode(
    file: &platform_custody::capability::fs::File,
    path: &Path,
    executable: bool,
) -> Result<(), SourceResolveError> {
    let mode = if executable { 0o555 } else { 0o444 };
    file.set_permissions(platform_custody::capability::fs::Permissions::from_mode(
        mode,
    ))
    .at(path)
}

#[cfg(not(unix))]
pub(super) fn set_open_snapshot_file_mode(
    file: &platform_custody::capability::fs::File,
    path: &Path,
    _executable: bool,
) -> Result<(), SourceResolveError> {
    let mut permissions = file.metadata().at(path)?.permissions();
    permissions.set_readonly(true);
    file.set_permissions(permissions).at(path)
}
