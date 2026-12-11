// Retained directory identity and native Git repository-tree custody checks.
//
// `verify_git_repository_tree_from_open_root` walks the bare repository tree
// within `CACHE_CUSTODY_ENTRY_LIMIT` and `CACHE_CUSTODY_DEPTH_LIMIT`, rejecting
// symlinks, special files, and multiply-linked regular files (`nlink != 1` on
// Unix and Windows). `reject_retained_git_path` proves that forbidden external indirection
// files (`objects/info/alternates`, `objects/info/http-alternates`,
// `commondir`) are absent beneath concrete directories.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
    OpenOptions as CapabilityOpenOptions,
};

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
use crate::source_acquisition::custody::tree::{StorageCustodyKind, open_cache_custody_directory};
use crate::source_acquisition::limits::{CACHE_CUSTODY_DEPTH_LIMIT, CACHE_CUSTODY_ENTRY_LIMIT};
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;

use crate::source_acquisition::error::cache_invalid;

pub(super) fn open_retained_git_directory(
    parent: &CapabilityDirectory,
    name: &OsStr,
    path: &Path,
    message: &str,
) -> Result<(CapabilityDirectory, CapabilityMetadata), SourceResolveError> {
    let classified = parent.symlink_metadata(name).at(path)?;
    if classified.file_type().is_symlink() || !classified.is_dir() {
        return Err(cache_invalid(path, message));
    }
    let directory = parent
        .open_dir_nofollow(name)
        .map_err(|error| cache_invalid(path, error.to_string()))?;
    let opened = directory.dir_metadata().at(path)?;
    if !opened.is_dir() || !same_capability_file_identity(&classified, &opened) {
        return Err(cache_invalid(
            path,
            "Git directory changed between classification and no-follow open",
        ));
    }
    Ok((directory, opened))
}

pub(super) fn verify_retained_git_directory_identity(
    parent: &CapabilityDirectory,
    name: &OsStr,
    retained: &CapabilityDirectory,
    expected: &CapabilityMetadata,
    path: &Path,
    message: &str,
) -> Result<(), SourceResolveError> {
    let named = parent.symlink_metadata(name).at(path)?;
    let opened = retained.dir_metadata().at(path)?;
    if named.file_type().is_symlink()
        || !named.is_dir()
        || !opened.is_dir()
        || !same_capability_file_identity(expected, &named)
        || !same_capability_file_identity(expected, &opened)
    {
        return Err(cache_invalid(path, message));
    }
    Ok(())
}

pub(super) fn verify_git_repository_tree_from_open_root(
    repository: &CapabilityDirectory,
    repository_path: &Path,
) -> Result<(), SourceResolveError> {
    let root_metadata = repository.dir_metadata().at(repository_path)?;
    let mut pending = vec![(
        PathBuf::new(),
        repository_path.to_path_buf(),
        root_metadata,
        0usize,
    )];
    let mut observed = 0usize;
    while let Some((relative_path, path, classified, depth)) = pending.pop() {
        observed = observed
            .checked_add(1)
            .ok_or_else(|| cache_invalid(&path, "Git repository entry count overflowed"))?;
        if observed > CACHE_CUSTODY_ENTRY_LIMIT {
            return Err(cache_invalid(
                repository_path,
                format!("Git repository exceeds its {CACHE_CUSTODY_ENTRY_LIMIT}-entry ceiling"),
            ));
        }
        let directory = open_cache_custody_directory(
            repository,
            &relative_path,
            &path,
            &classified,
            StorageCustodyKind::Git,
        )?;
        for child in directory.entries().at(&path)? {
            let child = child.at(&path)?;
            let name = child.file_name();
            let metadata = directory
                .symlink_metadata(&name)
                .map_err(|error| io_error(&path.join(&name), error))?;
            if metadata.file_type().is_symlink() {
                return Err(cache_invalid(
                    &path.join(&name),
                    "symlinks are forbidden in the native Git repository",
                ));
            }
            if metadata.is_file() {
                verify_retained_git_regular_file(&directory, &path, &name, &metadata)?;
                observed = observed.checked_add(1).ok_or_else(|| {
                    cache_invalid(&path.join(&name), "Git repository entry count overflowed")
                })?;
            } else if metadata.is_dir() {
                let child_path = path.join(&name);
                let child_depth = depth
                    .checked_add(1)
                    .ok_or_else(|| cache_invalid(&child_path, "Git repository depth overflowed"))?;
                if child_depth > CACHE_CUSTODY_DEPTH_LIMIT {
                    return Err(cache_invalid(
                        &child_path,
                        format!(
                            "Git repository exceeds its {CACHE_CUSTODY_DEPTH_LIMIT}-level depth ceiling"
                        ),
                    ));
                }
                pending.push((relative_path.join(&name), child_path, metadata, child_depth));
            } else {
                return Err(cache_invalid(
                    &path.join(&name),
                    "native Git repository contains an unsupported filesystem entry kind",
                ));
            }
            if observed
                .checked_add(pending.len())
                .is_none_or(|total| total > CACHE_CUSTODY_ENTRY_LIMIT)
            {
                return Err(cache_invalid(
                    repository_path,
                    format!("Git repository exceeds its {CACHE_CUSTODY_ENTRY_LIMIT}-entry ceiling"),
                ));
            }
        }
    }
    Ok(())
}

fn verify_retained_git_regular_file(
    parent: &CapabilityDirectory,
    parent_path: &Path,
    name: &OsStr,
    classified: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No);
    let file = parent
        .open_with(name, &options)
        .map_err(|error| cache_invalid(&parent_path.join(name), error.to_string()))?;
    let opened = file
        .metadata()
        .map_err(|error| io_error(&parent_path.join(name), error))?;
    if !opened.is_file() || !same_capability_file_identity(classified, &opened) {
        return Err(cache_invalid(
            &parent_path.join(name),
            "Git repository file changed between classification and no-follow open",
        ));
    }
    verify_git_regular_file_link_count(parent_path, name, &opened)
}

#[cfg(any(unix, windows))]
fn verify_git_regular_file_link_count(
    parent_path: &Path,
    name: &OsStr,
    metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    if metadata.nlink() != 1 {
        return Err(cache_invalid(
            &parent_path.join(name),
            "multiply-linked files are forbidden in the native Git repository",
        ));
    }
    Ok(())
}

#[cfg(not(any(unix, windows)))]
fn verify_git_regular_file_link_count(
    _parent_path: &Path,
    _name: &OsStr,
    _metadata: &CapabilityMetadata,
) -> Result<(), SourceResolveError> {
    Ok(())
}

fn join_components(root_path: &Path, components: &[&str]) -> PathBuf {
    let mut path = root_path.to_path_buf();
    for component in components {
        path.push(component);
    }
    path
}

pub(super) fn reject_retained_git_path(
    root: &CapabilityDirectory,
    root_path: &Path,
    components: &[&str],
) -> Result<(), SourceResolveError> {
    let Some((leaf, parents)) = components.split_last() else {
        return Err(cache_invalid(root_path, "forbidden Git path is empty"));
    };
    let mut owned: Option<CapabilityDirectory> = None;
    for (index, parent) in parents.iter().enumerate() {
        let current = owned.as_ref().unwrap_or(root);
        let metadata = match current.symlink_metadata(parent) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(error) => {
                return Err(io_error(
                    &join_components(root_path, &components[..=index]),
                    error,
                ));
            }
        };
        if metadata.file_type().is_symlink() || !metadata.is_dir() {
            return Err(cache_invalid(
                &join_components(root_path, &components[..=index]),
                "cannot prove forbidden Git path absent beneath a non-directory",
            ));
        }
        let opened = current.open_dir_nofollow(parent).map_err(|error| {
            cache_invalid(
                &join_components(root_path, &components[..=index]),
                error.to_string(),
            )
        })?;
        let opened_metadata = opened
            .dir_metadata()
            .map_err(|error| io_error(&join_components(root_path, &components[..=index]), error))?;
        if !same_capability_file_identity(&metadata, &opened_metadata) {
            return Err(cache_invalid(
                &join_components(root_path, &components[..=index]),
                "Git directory changed while checking forbidden indirection",
            ));
        }
        owned = Some(opened);
    }
    let current = owned.as_ref().unwrap_or(root);
    match current.symlink_metadata(leaf) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(io_error(&join_components(root_path, components), error)),
        Ok(_) => Err(cache_invalid(
            &join_components(root_path, components),
            "external Git object or directory indirection is forbidden",
        )),
    }
}
