// Materializes authenticated Git trees into read-only snapshots and verifies
// published snapshot integrity for `git`.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::lock::StorageEntryLock;
use crate::source_acquisition::custody::tree::{
    StorageCustodyKind, cache_custody_invalid, read_bounded_cache_record,
};
use crate::source_acquisition::error::{cache_invalid, git_tree_invalid};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::git_command::reconciliation::reconcile_git_cache_operation_result;
use crate::source_acquisition::git::objects::authentication::authenticate_git_tree;
use crate::source_acquisition::git::objects::{GitBlobBytes, GitTreeEntry, GitTreeEntryKind};
use crate::source_acquisition::limits::{
    CANONICAL_DIRECTORY_MODE, GIT_SNAPSHOT_METADATA, GIT_SNAPSHOT_SOURCE, LocalSourceLimits,
};
use crate::source_acquisition::storage::RetainedStorageLane;
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::capture::{
    CapturedLocalEntry, CapturedLocalEntryKind, SourceTreePolicy, capture_exact_materialized,
    capture_local_source_from_open_root,
};
use crate::source_acquisition::tree::filesystem::{
    IoResultAt, io_error, open_absolute_directory_nofollow,
};
use crate::source_acquisition::tree::identity::SourceIdentityHasher;
use platform_custody::capability::fs::Dir as CapabilityDirectory;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

use super::{GitSnapshotMetadata, git_snapshot_metadata, parse_git_snapshot_metadata};
use crate::source_acquisition::limits::LOCAL_SNAPSHOT_LOCK_TIMEOUT;
use crate::source_acquisition::snapshot::construction::{
    create_snapshot_symlink_from_open_root, open_or_create_snapshot_directory,
    write_snapshot_file_from_open_root,
};
use crate::source_acquisition::snapshot::permissions::{
    make_open_snapshot_read_only, verify_open_snapshot_tree_modes,
};
use crate::source_acquisition::snapshot::publication::PendingMaterializedSnapshot;

pub(crate) fn resolve_git_snapshot(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    tree: &str,
    entries: Vec<GitTreeEntry>,
    limits: LocalSourceLimits,
) -> Result<(PathBuf, ResolvedLocalSource), SourceResolveError> {
    let expected = preflight_git_snapshot(tree, &entries)?;
    let snapshots = repository.open_or_create_snapshots()?;
    let publication_name = tree_publication_name(tree);
    let publication = snapshots.path.join(&publication_name);
    let publication_exists = snapshots.publication_exists(&publication)?;
    let result = resolve_git_snapshot_in_collection(
        executor,
        StorageCustodyKind::Git,
        &snapshots.path,
        &snapshots.directory,
        tree,
        &publication_name,
        publication,
        entries,
        &expected,
        limits,
        Some(publication_exists),
    );
    reconcile_git_cache_operation_result(result, snapshots.verify_identity(), None)
}

pub(crate) fn publish_git_member_snapshot(
    executor: &GitExecutor,
    lane: &RetainedStorageLane,
    tree: &str,
    entries: Vec<GitTreeEntry>,
    limits: LocalSourceLimits,
) -> Result<(PathBuf, ResolvedLocalSource), SourceResolveError> {
    let expected = preflight_git_snapshot(tree, &entries)?;
    lane.verify_path_identity()?;

    let mut lock_name = String::with_capacity(5 + tree.len() + 5);
    lock_name.push_str("tree-");
    lock_name.push_str(tree);
    let publication_name_len = lock_name.len();
    lock_name.push_str(".lock");
    let entry_lock = StorageEntryLock::acquire_local_from_parent(
        lane.path(),
        lane.directory(),
        OsStr::new(&lock_name),
        LOCAL_SNAPSHOT_LOCK_TIMEOUT,
    )?;
    lane.verify_path_identity()?;

    let publication_name = &lock_name[..publication_name_len];
    let publication = lane.path().join(publication_name);
    let result = resolve_git_snapshot_in_collection(
        executor,
        StorageCustodyKind::LocalSnapshot,
        lane.path(),
        lane.directory(),
        tree,
        publication_name,
        publication,
        entries,
        &expected,
        limits,
        None,
    );
    let retained_custody = entry_lock
        .verify_path_identity()
        .and_then(|()| lane.verify_path_identity());
    match retained_custody {
        Ok(()) => result,
        Err(error) => Err(error),
    }
}

fn tree_publication_name(tree: &str) -> String {
    let mut name = String::with_capacity(5 + tree.len());
    name.push_str("tree-");
    name.push_str(tree);
    name
}

fn resolve_git_snapshot_in_collection(
    executor: &GitExecutor,
    kind: StorageCustodyKind,
    collection_path: &Path,
    collection: &CapabilityDirectory,
    tree: &str,
    publication_name: &str,
    publication: PathBuf,
    mut entries: Vec<GitTreeEntry>,
    expected: &GitSnapshotMetadata,
    limits: LocalSourceLimits,
    known_publication_exists: Option<bool>,
) -> Result<(PathBuf, ResolvedLocalSource), SourceResolveError> {
    let publication_exists = match known_publication_exists {
        Some(exists) => exists,
        None => snapshot_publication_exists(kind, collection, publication_name, &publication)?,
    };
    if publication_exists {
        // Drop in-memory blob payloads before re-reading the published tree from disk
        // so verification never retains two package-sized copies in memory at once.
        release_git_blob_payloads(&mut entries);
        return verify_git_snapshot(kind, &publication, expected, &entries, limits);
    }

    let mut pending = PendingMaterializedSnapshot::create_from_open_parent(
        kind,
        collection_path,
        collection,
        &format!(".tree-{tree}.stage"),
    )?;
    let source = pending.root.join(GIT_SNAPSHOT_SOURCE);
    pending
        .directory()?
        .create_dir(GIT_SNAPSHOT_SOURCE)
        .at(&source)?;
    let source_directory = pending
        .directory()?
        .open_dir_nofollow(GIT_SNAPSHOT_SOURCE)
        .at(&source)?;
    for entry in &entries {
        executor.verify_budget()?;
        verify_git_destination_relative(entry)?;
        entry.validate_source_entry()?;
        match &entry.kind {
            GitTreeEntryKind::Gitlink => unreachable!("source entry validation rejects gitlinks"),
            GitTreeEntryKind::Tree => {
                open_or_create_snapshot_directory(
                    kind,
                    &source_directory,
                    &entry.relative_path,
                    &source,
                )?;
            }
            GitTreeEntryKind::File { executable, bytes } => {
                write_snapshot_file_from_open_root(
                    kind,
                    &source_directory,
                    &entry.relative_path,
                    &source,
                    bytes.as_slice(),
                    *executable,
                )?;
            }
            GitTreeEntryKind::Symlink { target_bytes } => {
                create_snapshot_symlink_from_open_root(
                    kind,
                    &source_directory,
                    &entry.relative_path,
                    &source,
                    target_bytes.as_slice(),
                )?;
            }
        }
    }

    // Drop in-memory blob payloads before re-reading the staged tree from disk so
    // verification never retains two package-sized copies in memory at once.
    release_git_blob_payloads(&mut entries);
    let staged = capture_exact_materialized(&source, &source_directory, limits)?.normalized;
    if staged.file_count != expected.file_count
        || staged.byte_count != expected.byte_count
        || staged.content_identity != expected.content_identity
    {
        return Err(cache_invalid(
            &source,
            "materialized snapshot did not preserve the validated Git tree exactly",
        ));
    }
    write_snapshot_file_from_open_root(
        kind,
        pending.directory()?,
        Path::new(GIT_SNAPSHOT_METADATA),
        &pending.root,
        &git_snapshot_metadata(tree, &staged),
        false,
    )?;
    make_open_snapshot_read_only(kind, pending.directory()?, &pending.root)?;
    let finalized = capture_exact_materialized(&source, &source_directory, limits)?.normalized;
    if finalized.file_count != expected.file_count
        || finalized.byte_count != expected.byte_count
        || finalized.content_identity != expected.content_identity
    {
        return Err(cache_invalid(
            &source,
            "finalized snapshot did not preserve the authenticated Git tree exactly",
        ));
    }
    // Close the open directory handle before renaming the staging directory;
    // Windows refuses to rename a directory while a child handle remains open.
    drop(source_directory);
    pending.publish(collection_path, &publication)?;

    verify_git_snapshot(kind, &publication, expected, &entries, limits)
}

fn snapshot_publication_exists(
    kind: StorageCustodyKind,
    collection: &CapabilityDirectory,
    publication_name: &str,
    publication: &Path,
) -> Result<bool, SourceResolveError> {
    match collection.symlink_metadata(publication_name) {
        Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => {
            Err(cache_custody_invalid(
                kind,
                publication,
                "Git snapshot publication is not a concrete directory",
            ))
        }
        Ok(_) => Ok(true),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(io_error(publication, error)),
    }
}

pub(crate) fn preflight_git_snapshot(
    tree: &str,
    entries: &[GitTreeEntry],
) -> Result<GitSnapshotMetadata, SourceResolveError> {
    authenticate_git_tree(tree, entries)?;
    verify_git_destination_containment(entries)?;
    authenticated_git_snapshot_identity(tree, entries)
}

fn authenticated_git_snapshot_identity(
    tree: &str,
    entries: &[GitTreeEntry],
) -> Result<GitSnapshotMetadata, SourceResolveError> {
    let mut identity = SourceIdentityHasher::new(entries.len());
    let mut file_count = 0_usize;
    for entry in entries {
        entry.validate_source_entry()?;
        match &entry.kind {
            GitTreeEntryKind::Gitlink => unreachable!("source entry validation rejects gitlinks"),
            GitTreeEntryKind::Tree => {
                identity.add_directory(&entry.relative_bytes, CANONICAL_DIRECTORY_MODE);
            }
            GitTreeEntryKind::File { executable, bytes } => {
                identity.add_file(&entry.relative_bytes, *executable, bytes.as_slice())?;
                file_count += 1;
            }
            GitTreeEntryKind::Symlink { target_bytes } => {
                identity.add_symlink(&entry.relative_bytes, target_bytes.as_slice());
                file_count += 1;
            }
        }
    }
    let (byte_count, content_identity) = identity.finish();
    Ok(GitSnapshotMetadata {
        tree: tree.to_owned(),
        file_count,
        byte_count,
        content_identity,
    })
}

fn verify_git_destination_containment(entries: &[GitTreeEntry]) -> Result<(), SourceResolveError> {
    for entry in entries {
        verify_git_destination_relative(entry)?;
    }
    Ok(())
}

fn verify_git_destination_relative(entry: &GitTreeEntry) -> Result<(), SourceResolveError> {
    if entry.relative_path.as_os_str().is_empty()
        || entry
            .relative_path
            .components()
            .any(|component| !matches!(component, std::path::Component::Normal(_)))
    {
        return Err(git_tree_invalid(
            &entry.relative_bytes,
            "materialization path is not strictly relative",
        ));
    }
    Ok(())
}

fn release_git_blob_payloads(entries: &mut [GitTreeEntry]) {
    for entry in entries {
        match &mut entry.kind {
            GitTreeEntryKind::Tree | GitTreeEntryKind::Gitlink => {}
            GitTreeEntryKind::File { bytes, .. } => *bytes = GitBlobBytes::empty(),
            GitTreeEntryKind::Symlink { target_bytes } => {
                *target_bytes = GitBlobBytes::empty();
            }
        }
    }
}

fn verify_git_snapshot(
    kind: StorageCustodyKind,
    publication: &Path,
    expected: &GitSnapshotMetadata,
    entries: &[GitTreeEntry],
    limits: LocalSourceLimits,
) -> Result<(PathBuf, ResolvedLocalSource), SourceResolveError> {
    let source = publication.join(GIT_SNAPSHOT_SOURCE);
    let metadata_path = publication.join(GIT_SNAPSHOT_METADATA);
    let metadata =
        read_bounded_cache_record(kind, publication, Path::new(GIT_SNAPSHOT_METADATA), 1024)?;
    let metadata = parse_git_snapshot_metadata(&metadata, &metadata_path)?;
    if metadata != *expected {
        return Err(cache_invalid(
            &metadata_path,
            "snapshot metadata does not match the authenticated Git tree",
        ));
    }
    let publication_directory = open_absolute_directory_nofollow(publication)
        .map_err(|error| cache_invalid(publication, error.to_string()))?;
    verify_open_snapshot_tree_modes(kind, &publication_directory, publication)?;
    let source_directory = publication_directory
        .open_dir_nofollow(GIT_SNAPSHOT_SOURCE)
        .map_err(|error| cache_invalid(&source, error.to_string()))?;
    let captured = capture_local_source_from_open_root(
        source.clone(),
        source_directory,
        limits,
        SourceTreePolicy::ExactMaterialized,
    )?;
    verify_captured_git_snapshot_shape(&source, &captured.entries, entries)?;
    let local = captured.normalized;
    if local.file_count != expected.file_count
        || local.byte_count != expected.byte_count
        || local.content_identity != expected.content_identity
    {
        return Err(cache_invalid(
            publication,
            "published snapshot does not match the authenticated Git tree",
        ));
    }
    Ok((source, local))
}

// Cursor-assisted lookup: when disk capture arrives in the same sorted order as
// Git's tree listing, the cursor hits in O(1); otherwise we check endpoints and
// binary-search the interior.
fn find_expected_directory(
    expected_directories: &[&[u8]],
    cursor: &mut usize,
    path: &[u8],
) -> Option<usize> {
    if expected_directories
        .get(*cursor)
        .is_some_and(|&expected| expected == path)
    {
        let position = *cursor;
        *cursor = position + 1;
        return Some(position);
    }
    let first = *expected_directories.first()?;
    let position = match first.cmp(path) {
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {
            let last_index = expected_directories.len() - 1;
            if last_index == 0 {
                return None;
            }
            match expected_directories[last_index].cmp(path) {
                std::cmp::Ordering::Equal => last_index,
                std::cmp::Ordering::Less => return None,
                std::cmp::Ordering::Greater => {
                    if last_index <= 1 {
                        return None;
                    }
                    1 + expected_directories[1..last_index]
                        .binary_search(&path)
                        .ok()?
                }
            }
        }
    };
    *cursor = position + 1;
    Some(position)
}

fn find_expected_leaf(
    expected_leaves: &[(&[u8], &GitTreeEntryKind)],
    cursor: &mut usize,
    path: &[u8],
) -> Option<usize> {
    if expected_leaves
        .get(*cursor)
        .is_some_and(|&(expected, _)| expected == path)
    {
        let position = *cursor;
        *cursor = position + 1;
        return Some(position);
    }
    let &(first, _) = expected_leaves.first()?;
    let position = match first.cmp(path) {
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {
            let last_index = expected_leaves.len() - 1;
            if last_index == 0 {
                return None;
            }
            match expected_leaves[last_index].0.cmp(path) {
                std::cmp::Ordering::Equal => last_index,
                std::cmp::Ordering::Less => return None,
                std::cmp::Ordering::Greater => {
                    if last_index <= 1 {
                        return None;
                    }
                    1 + expected_leaves[1..last_index]
                        .binary_search_by(|(expected, _)| expected.cmp(&path))
                        .ok()?
                }
            }
        }
    };
    *cursor = position + 1;
    Some(position)
}

fn verify_captured_git_snapshot_shape(
    source: &Path,
    captured: &[CapturedLocalEntry],
    entries: &[GitTreeEntry],
) -> Result<(), SourceResolveError> {
    let mut expected_directories: Vec<&[u8]> = Vec::new();
    let mut expected_leaves: Vec<(&[u8], &GitTreeEntryKind)> = Vec::with_capacity(entries.len());
    for entry in entries {
        entry.validate_source_entry()?;
        match &entry.kind {
            GitTreeEntryKind::Tree => expected_directories.push(entry.relative_bytes.as_slice()),
            GitTreeEntryKind::Gitlink
            | GitTreeEntryKind::File { .. }
            | GitTreeEntryKind::Symlink { .. } => {
                expected_leaves.push((entry.relative_bytes.as_slice(), &entry.kind));
            }
        }
    }
    if !expected_directories
        .windows(2)
        .all(|pair| pair[0] < pair[1])
    {
        if !expected_directories.is_sorted() {
            expected_directories.sort_unstable();
        }
        if let Some(pair) = expected_directories
            .windows(2)
            .find(|pair| pair[0] == pair[1])
        {
            return Err(git_tree_invalid(
                pair[1],
                "expected Git tree contains duplicate directory paths",
            ));
        }
    }
    if !expected_leaves.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        if !expected_leaves.is_sorted_by_key(|(path, _)| *path) {
            expected_leaves.sort_unstable_by_key(|(path, _)| *path);
        }
        if let Some(pair) = expected_leaves
            .windows(2)
            .find(|pair| pair[0].0 == pair[1].0)
        {
            return Err(git_tree_invalid(
                pair[1].0,
                "expected Git tree contains duplicate leaf paths",
            ));
        }
    }
    let mut dir_index = 0usize;
    let mut leaf_index = 0usize;
    while dir_index < expected_directories.len() && leaf_index < expected_leaves.len() {
        match expected_directories[dir_index].cmp(expected_leaves[leaf_index].0) {
            std::cmp::Ordering::Equal => {
                return Err(git_tree_invalid(
                    expected_directories[dir_index],
                    "expected Git tree declares the same path as both directory and leaf",
                ));
            }
            std::cmp::Ordering::Less => dir_index += 1,
            std::cmp::Ordering::Greater => leaf_index += 1,
        }
    }
    let mut seen_directories = vec![false; expected_directories.len()];
    let mut matched_directories = 0usize;
    let mut next_directory_cursor = 0usize;
    let mut seen_leaves = vec![false; expected_leaves.len()];
    let mut matched_leaves = 0usize;
    let mut next_leaf_cursor = 0usize;
    for entry in captured {
        match &entry.kind {
            CapturedLocalEntryKind::Directory => {
                let Some(position) = find_expected_directory(
                    &expected_directories,
                    &mut next_directory_cursor,
                    &entry.relative_bytes,
                ) else {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared directory",
                    ));
                };
                if seen_directories[position] {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared directory",
                    ));
                }
                seen_directories[position] = true;
                matched_directories += 1;
            }
            CapturedLocalEntryKind::File { executable, .. } => {
                let Some(position) = find_expected_leaf(
                    &expected_leaves,
                    &mut next_leaf_cursor,
                    &entry.relative_bytes,
                ) else {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared file",
                    ));
                };
                if seen_leaves[position] {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared file",
                    ));
                }
                seen_leaves[position] = true;
                matched_leaves += 1;
                let expected = expected_leaves[position].1;
                if !matches!(
                    expected,
                    GitTreeEntryKind::File {
                        executable: expected_executable,
                        ..
                    } if expected_executable == executable
                ) {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot file kind or executable mode does not match Git",
                    ));
                }
            }
            CapturedLocalEntryKind::Symlink { .. } => {
                let Some(position) = find_expected_leaf(
                    &expected_leaves,
                    &mut next_leaf_cursor,
                    &entry.relative_bytes,
                ) else {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared symlink",
                    ));
                };
                if seen_leaves[position] {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot contains an undeclared symlink",
                    ));
                }
                seen_leaves[position] = true;
                matched_leaves += 1;
                let expected = expected_leaves[position].1;
                if !matches!(expected, GitTreeEntryKind::Symlink { .. }) {
                    return Err(cache_invalid(
                        &source.join(&entry.relative_path),
                        "snapshot symlink kind does not match Git",
                    ));
                }
            }
        }
    }
    if matched_directories != expected_directories.len() || matched_leaves != expected_leaves.len()
    {
        return Err(cache_invalid(
            source,
            "snapshot paths do not exactly match the validated Git tree",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn git_entry(path: &str, kind: GitTreeEntryKind) -> GitTreeEntry {
        GitTreeEntry {
            relative_bytes: path.as_bytes().to_vec(),
            relative_path: PathBuf::from(path),
            oid: "0000000000000000000000000000000000000000".to_owned(),
            size: 0,
            kind,
        }
    }

    fn captured_entry(path: &str, kind: CapturedLocalEntryKind) -> CapturedLocalEntry {
        CapturedLocalEntry {
            relative_bytes: path.as_bytes().to_vec(),
            relative_path: PathBuf::from(path),
            kind,
        }
    }

    #[test]
    fn shape_verification_handles_sorted_unsorted_duplicates_and_mode_mismatches() {
        let entries = vec![
            git_entry("dir", GitTreeEntryKind::Tree),
            git_entry(
                "dir/a.omg",
                GitTreeEntryKind::File {
                    executable: false,
                    bytes: GitBlobBytes::empty(),
                },
            ),
            git_entry(
                "dir/run.sh",
                GitTreeEntryKind::File {
                    executable: true,
                    bytes: GitBlobBytes::empty(),
                },
            ),
            git_entry("dir/sub", GitTreeEntryKind::Tree),
            git_entry(
                "link",
                GitTreeEntryKind::Symlink {
                    target_bytes: GitBlobBytes::empty(),
                },
            ),
        ];

        let make_sorted_captured = || {
            vec![
                captured_entry("dir", CapturedLocalEntryKind::Directory),
                captured_entry(
                    "dir/a.omg",
                    CapturedLocalEntryKind::File {
                        executable: false,
                        bytes: Vec::new().into(),
                    },
                ),
                captured_entry(
                    "dir/run.sh",
                    CapturedLocalEntryKind::File {
                        executable: true,
                        bytes: Vec::new().into(),
                    },
                ),
                captured_entry("dir/sub", CapturedLocalEntryKind::Directory),
                captured_entry(
                    "link",
                    CapturedLocalEntryKind::Symlink {
                        target_bytes: Vec::new(),
                    },
                ),
            ]
        };

        let sorted_captured = make_sorted_captured();
        verify_captured_git_snapshot_shape(Path::new("/snap"), &sorted_captured, &entries).unwrap();

        let mut reversed_captured = make_sorted_captured();
        reversed_captured.reverse();
        verify_captured_git_snapshot_shape(Path::new("/snap"), &reversed_captured, &entries)
            .unwrap();

        // Duplicate directory is refused even after advancing cursor.
        let dup_dir = vec![
            captured_entry("dir", CapturedLocalEntryKind::Directory),
            captured_entry("dir", CapturedLocalEntryKind::Directory),
        ];
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &dup_dir, &entries).is_err()
        );

        // Executable bit mismatch is refused.
        let mut wrong_mode = make_sorted_captured();
        wrong_mode[2].kind = CapturedLocalEntryKind::File {
            executable: false,
            bytes: Vec::new().into(),
        };
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &wrong_mode, &entries).is_err()
        );

        // Missing entry is refused.
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &sorted_captured[..4], &entries)
                .is_err()
        );
    }

    #[test]
    fn destination_relative_rejects_empty_path_and_shape_rejects_expected_collisions() {
        let empty_entry = git_entry("", GitTreeEntryKind::Tree);
        assert!(verify_git_destination_relative(&empty_entry).is_err());

        // Duplicate expected directory path is rejected.
        let dup_dirs = vec![
            git_entry("dir", GitTreeEntryKind::Tree),
            git_entry("dir", GitTreeEntryKind::Tree),
        ];
        let cap_dir = vec![captured_entry("dir", CapturedLocalEntryKind::Directory)];
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &cap_dir, &dup_dirs).is_err()
        );

        // Duplicate expected leaf path is rejected even if captured also duplicates it.
        let dup_leaves = vec![
            git_entry(
                "file.omg",
                GitTreeEntryKind::File {
                    executable: false,
                    bytes: GitBlobBytes::empty(),
                },
            ),
            git_entry(
                "file.omg",
                GitTreeEntryKind::File {
                    executable: false,
                    bytes: GitBlobBytes::empty(),
                },
            ),
        ];
        let cap_dup_leaves = vec![
            captured_entry(
                "file.omg",
                CapturedLocalEntryKind::File {
                    executable: false,
                    bytes: Vec::new().into(),
                },
            ),
            captured_entry(
                "file.omg",
                CapturedLocalEntryKind::File {
                    executable: false,
                    bytes: Vec::new().into(),
                },
            ),
        ];
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &cap_dup_leaves, &dup_leaves)
                .is_err()
        );

        // Overlapping directory and leaf path is rejected even if captured contains both.
        let overlapping = vec![
            git_entry("collide", GitTreeEntryKind::Tree),
            git_entry(
                "collide",
                GitTreeEntryKind::File {
                    executable: false,
                    bytes: GitBlobBytes::empty(),
                },
            ),
        ];
        let cap_overlapping = vec![
            captured_entry("collide", CapturedLocalEntryKind::Directory),
            captured_entry(
                "collide",
                CapturedLocalEntryKind::File {
                    executable: false,
                    bytes: Vec::new().into(),
                },
            ),
        ];
        assert!(
            verify_captured_git_snapshot_shape(Path::new("/snap"), &cap_overlapping, &overlapping)
                .is_err()
        );
    }
}
