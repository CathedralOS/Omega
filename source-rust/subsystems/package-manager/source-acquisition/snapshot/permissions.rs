// Canonical read-only snapshot modes, immutable-tree verification, and owner-writable cleanup helpers.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
use crate::source_acquisition::custody::tree::{
    StorageCustodyKind, cache_custody_invalid, open_cache_custody_directory,
};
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
use std::path::{Path, PathBuf};

use super::construction::set_open_snapshot_file_mode;

pub(crate) fn verify_open_snapshot_tree_modes(
    kind: StorageCustodyKind,
    root: &CapabilityDirectory,
    display_root: &Path,
) -> Result<(), SourceResolveError> {
    let root_metadata = root.dir_metadata().at(display_root)?;
    verify_capability_snapshot_directory_mode(kind, display_root, &root_metadata)?;
    let mut pending = vec![(PathBuf::new(), display_root.to_path_buf(), root_metadata)];
    while let Some((relative_path, current_display, classified)) = pending.pop() {
        let owned_directory;
        let directory = if relative_path.as_os_str().is_empty() {
            root
        } else {
            owned_directory = open_cache_custody_directory(
                root,
                &relative_path,
                &current_display,
                &classified,
                kind,
            )?;
            let opened = owned_directory.dir_metadata().at(&current_display)?;
            verify_capability_snapshot_directory_mode(kind, &current_display, &opened)?;
            &owned_directory
        };
        let entries = directory.entries().at(&current_display)?;
        for entry in entries {
            let entry = entry.at(&current_display)?;
            let name = entry.file_name();
            let path = current_display.join(&name);
            let metadata = directory.symlink_metadata(&name).at(&path)?;
            if metadata.is_dir() {
                pending.push((relative_path.join(&name), path, metadata));
            } else if metadata.is_file() {
                let mut options = CapabilityOpenOptions::new();
                options.read(true).follow(FollowSymlinks::No).nonblock(true);
                let file = directory.open_with(&name, &options).map_err(|error| {
                    cache_custody_invalid(
                        kind,
                        &path,
                        format!("snapshot file changed during verification: {error}"),
                    )
                })?;
                let opened = file.metadata().at(&path)?;
                if !opened.is_file() || !same_capability_file_identity(&metadata, &opened) {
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
    let root_metadata = root.dir_metadata().at(display_root)?;
    let mut pending = vec![(PathBuf::new(), display_root.to_path_buf(), root_metadata)];
    let mut subdirectories = Vec::new();
    while let Some((relative_path, current_display, classified)) = pending.pop() {
        let owned_directory;
        let directory = if relative_path.as_os_str().is_empty() {
            root
        } else {
            owned_directory = open_cache_custody_directory(
                root,
                &relative_path,
                &current_display,
                &classified,
                kind,
            )?;
            &owned_directory
        };
        let entries = directory.entries().at(&current_display)?;
        for entry in entries {
            let entry = entry.at(&current_display)?;
            let name = entry.file_name();
            let path = current_display.join(&name);
            let metadata = directory.symlink_metadata(&name).at(&path)?;
            if metadata.is_dir() {
                let child_relative = relative_path.join(&name);
                subdirectories.push((child_relative.clone(), path.clone(), metadata.clone()));
                pending.push((child_relative, path, metadata));
            } else if metadata.is_file() {
                let mut options = CapabilityOpenOptions::new();
                options.read(true).follow(FollowSymlinks::No).nonblock(true);
                #[cfg(not(unix))]
                // On Windows, updating attributes on a still-writable file requires write access,
                // while already-sealed files only need a read handle.
                if !metadata.permissions().readonly() {
                    options.write(true);
                }
                let file = directory.open_with(&name, &options).map_err(|error| {
                    cache_custody_invalid(
                        kind,
                        &path,
                        format!("snapshot file changed during finalization: {error}"),
                    )
                })?;
                let opened = file.metadata().at(&path)?;
                if !opened.is_file() || !same_capability_file_identity(&metadata, &opened) {
                    return Err(cache_custody_invalid(
                        kind,
                        &path,
                        "snapshot file changed during read-only finalization",
                    ));
                }
                #[cfg(unix)]
                set_open_snapshot_file_mode(&file, &path, capability_is_executable(&opened))?;
                #[cfg(not(unix))]
                if !opened.permissions().readonly() {
                    set_open_snapshot_file_mode(&file, &path, false)?;
                }
            } else if !metadata.file_type().is_symlink() {
                return Err(cache_custody_invalid(
                    kind,
                    &path,
                    "snapshot contains an unsupported filesystem entry type",
                ));
            }
        }
    }
    // Seal child directories bottom-up so parent directories stay writable until their subtrees are sealed.
    for (relative_path, current_display, classified) in subdirectories.into_iter().rev() {
        let directory = open_cache_custody_directory(
            root,
            &relative_path,
            &current_display,
            &classified,
            kind,
        )?;
        set_open_snapshot_directory_read_only(&directory, &current_display)?;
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

// macOS refuses to rename a read-only (`0555`) directory into its final slot,
// so we temporarily restore owner write access on the stage root before renaming.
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
    // Seal directories bottom-up so we don't lock ourselves out of descending into children.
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

fn open_relative_directory_nofollow(
    root: &CapabilityDirectory,
    relative_path: &Path,
) -> Option<CapabilityDirectory> {
    let mut directory = root.try_clone().ok()?;
    for component in relative_path.components() {
        let std::path::Component::Normal(name) = component else {
            return None;
        };
        directory = directory.open_dir_nofollow(name).ok()?;
    }
    Some(directory)
}

// Restore owner write bits (or clear Windows `readonly`) so teardown can remove sealed trees.
#[allow(clippy::permissions_set_readonly_false)]
pub(crate) fn make_open_tree_owner_writable(root: &CapabilityDirectory) {
    let mut pending = vec![PathBuf::new()];
    while let Some(relative_path) = pending.pop() {
        let owned_directory;
        let directory = if relative_path.as_os_str().is_empty() {
            root
        } else {
            let Some(opened) = open_relative_directory_nofollow(root, &relative_path) else {
                continue;
            };
            owned_directory = opened;
            &owned_directory
        };
        #[cfg(unix)]
        {
            let _ = directory.set_permissions(
                ".",
                platform_custody::capability::fs::Permissions::from_mode(0o700),
            );
            if let Ok(entries) = directory.entries() {
                for entry in entries.flatten() {
                    let name = entry.file_name();
                    if let Ok(metadata) = directory.symlink_metadata(&name)
                        && metadata.is_dir()
                    {
                        pending.push(relative_path.join(&name));
                    }
                }
            }
        }
        #[cfg(not(unix))]
        {
            if let Ok(metadata) = directory.dir_metadata() {
                let mut permissions = metadata.permissions();
                permissions.set_readonly(false);
                let _ = directory.set_permissions(".", permissions);
            }
            if let Ok(entries) = directory.entries() {
                for entry in entries.flatten() {
                    let name = entry.file_name();
                    if let Ok(metadata) = directory.symlink_metadata(&name) {
                        if metadata.is_dir() {
                            pending.push(relative_path.join(&name));
                        } else if metadata.is_file() {
                            let mut permissions = metadata.permissions();
                            permissions.set_readonly(false);
                            let _ = directory.set_permissions(&name, permissions);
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
    expected_identity: Option<&CapabilityMetadata>,
) {
    if let Some(directory) = directory {
        make_open_tree_owner_writable(&directory);
        let _ = directory.remove_open_dir_all();
        return;
    }
    let Ok(opened) = parent.open_dir_nofollow(stage_name) else {
        return;
    };
    if let Some(expected) = expected_identity {
        let Ok(opened_metadata) = opened.dir_metadata() else {
            return;
        };
        if !same_capability_file_identity(expected, &opened_metadata) {
            return;
        }
    }
    make_open_tree_owner_writable(&opened);
    let _ = opened.remove_open_dir_all();
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::source_acquisition::test_support::temp_root;
    use platform_custody::capability::ambient_authority;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn open_snapshot_permission_passes_handle_deep_trees_and_reject_named_pipes() {
        let root_path = temp_root("deep-snapshot-permissions");
        std::fs::create_dir(&root_path).expect("create deep snapshot root");
        let mut current = root_path.clone();
        // 160 nested directories stay well within filesystem path limits while exceeding
        // naive recursive FD usage under default 256-FD soft limits on macOS.
        for _ in 0..160 {
            current.push("d");
            std::fs::create_dir(&current).expect("create nested snapshot directory");
        }
        let regular_path = current.join("regular.txt");
        let executable_path = current.join("tool.sh");
        std::fs::write(&regular_path, b"data").expect("write regular file");
        std::fs::write(&executable_path, b"#!/bin/sh\n").expect("write executable file");
        std::fs::set_permissions(&regular_path, std::fs::Permissions::from_mode(0o644))
            .expect("set regular mode");
        std::fs::set_permissions(&executable_path, std::fs::Permissions::from_mode(0o755))
            .expect("set executable mode");

        let root = CapabilityDirectory::open_ambient_dir(&root_path, ambient_authority())
            .expect("retain deep snapshot root");
        make_open_snapshot_read_only(StorageCustodyKind::LocalSnapshot, &root, &root_path)
            .expect("seal deep snapshot tree read-only");
        verify_open_snapshot_tree_modes(StorageCustodyKind::LocalSnapshot, &root, &root_path)
            .expect("verify deep snapshot tree modes");

        assert_eq!(
            std::fs::symlink_metadata(&current)
                .expect("leaf dir metadata")
                .permissions()
                .mode()
                & 0o7777,
            0o555
        );
        assert_eq!(
            std::fs::symlink_metadata(&regular_path)
                .expect("regular file metadata")
                .permissions()
                .mode()
                & 0o7777,
            0o444
        );
        assert_eq!(
            std::fs::symlink_metadata(&executable_path)
                .expect("executable file metadata")
                .permissions()
                .mode()
                & 0o7777,
            0o555
        );

        make_open_tree_owner_writable(&root);
        root.remove_open_dir_all()
            .expect("remove unsealed deep snapshot tree");
        let _ = std::fs::remove_dir(&root_path);

        let fifo_root_path = temp_root("fifo-snapshot-permissions");
        std::fs::create_dir(&fifo_root_path).expect("create fifo snapshot root");
        let fifo_path = fifo_root_path.join("pipe");
        let status = std::process::Command::new("mkfifo")
            .arg(&fifo_path)
            .status()
            .expect("invoke mkfifo");
        assert!(status.success(), "mkfifo failed with {status}");
        let fifo_root = CapabilityDirectory::open_ambient_dir(&fifo_root_path, ambient_authority())
            .expect("retain fifo snapshot root");

        let seal_error = make_open_snapshot_read_only(
            StorageCustodyKind::LocalSnapshot,
            &fifo_root,
            &fifo_root_path,
        )
        .expect_err("sealing must reject unsupported named pipe entries");
        assert!(matches!(
            seal_error,
            SourceResolveError::LocalSnapshotInvalid { .. }
        ));

        std::fs::set_permissions(&fifo_root_path, std::fs::Permissions::from_mode(0o555))
            .expect("seal fifo root directory for mode verification");
        let verify_error = verify_open_snapshot_tree_modes(
            StorageCustodyKind::LocalSnapshot,
            &fifo_root,
            &fifo_root_path,
        )
        .expect_err("verification must reject unsupported named pipe entries");
        assert!(matches!(
            verify_error,
            SourceResolveError::LocalSnapshotInvalid { .. }
        ));

        make_open_tree_owner_writable(&fifo_root);
        let _ = std::fs::remove_dir_all(&fifo_root_path);
    }

    #[test]
    fn remove_unpublished_without_handle_verifies_identity_and_clears_read_only_stages() {
        use std::os::unix::fs::symlink;

        let root_path = temp_root("remove-unpublished-identity");
        std::fs::create_dir(&root_path).expect("create parent root");
        let parent = CapabilityDirectory::open_ambient_dir(&root_path, ambient_authority())
            .expect("open parent");

        let stage_name = std::ffi::OsStr::new("sealed-stage");
        let sealed_stage_path = root_path.join(stage_name);
        std::fs::create_dir_all(sealed_stage_path.join("nested")).expect("create sealed stage");
        std::fs::write(sealed_stage_path.join("nested/data.txt"), b"payload")
            .expect("write stage file");
        let sealed_dir = parent
            .open_dir_nofollow(stage_name)
            .expect("open sealed stage");
        let sealed_identity = sealed_dir.dir_metadata().expect("sealed stage identity");
        make_open_snapshot_read_only(
            StorageCustodyKind::LocalSnapshot,
            &sealed_dir,
            &sealed_stage_path,
        )
        .expect("seal stage read-only");
        drop(sealed_dir);

        // Allocate both directories while the stage is live so its inode cannot be reused.
        let replacement = root_path.join("replacement");
        std::fs::create_dir(&replacement).expect("create foreign directory");
        std::fs::write(replacement.join("keep.txt"), b"keep").expect("write foreign file");
        let foreign_identity = parent
            .symlink_metadata("replacement")
            .expect("foreign identity");
        assert!(!same_capability_file_identity(
            &sealed_identity,
            &foreign_identity
        ));

        // Matching identity must clear read-only modes and remove the stage cleanly.
        remove_unpublished(None, &parent, stage_name, Some(&sealed_identity));
        assert!(!sealed_stage_path.exists());

        // A different directory now occupies the original name.
        std::fs::rename(&replacement, &sealed_stage_path).expect("replace the stage");
        remove_unpublished(None, &parent, stage_name, Some(&sealed_identity));
        assert_eq!(
            std::fs::read(sealed_stage_path.join("keep.txt")).expect("foreign directory preserved"),
            b"keep"
        );

        // A symlink at the stage name must never be followed or have its target deleted.
        let link_path = root_path.join("link-slot");
        symlink(&sealed_stage_path, &link_path).expect("create symlink");
        remove_unpublished(
            None,
            &parent,
            std::ffi::OsStr::new("link-slot"),
            Some(&foreign_identity),
        );
        assert_eq!(
            std::fs::read(sealed_stage_path.join("keep.txt")).expect("symlink target preserved"),
            b"keep"
        );

        let _ = std::fs::remove_dir_all(&root_path);
    }
}
