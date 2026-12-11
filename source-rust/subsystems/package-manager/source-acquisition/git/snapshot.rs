// Authenticated Git tree materialization and immutable snapshot verification.
//
// `resolve_git_snapshot` and `publish_git_member_snapshot` preflight an
// authenticated `GitTreeEntry` list (`preflight_git_snapshot`) to compute the
// expected `GitSnapshotMetadata` before touching the snapshot collection. When
// `tree-<object_id>` already exists on disk, we release the in-memory blob
// payloads and re-verify the published snapshot's metadata, permissions,
// directory/leaf shape, and content identity (`verify_git_snapshot`). When
// materializing a new snapshot, we release the in-memory blob payloads before
// re-reading the staged tree so verification never retains two package-sized
// copies in memory, drop the open `source_directory` handle before atomic
// publication so Windows permits the directory rename, and compute the
// returned identity from the atomically published tree.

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
use crate::source_acquisition::git::objects::tree::git_directory_paths;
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

#[allow(clippy::too_many_arguments)]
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
    if entry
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

fn verify_captured_git_snapshot_shape(
    source: &Path,
    captured: &[CapturedLocalEntry],
    entries: &[GitTreeEntry],
) -> Result<(), SourceResolveError> {
    for entry in entries {
        entry.validate_source_entry()?;
    }
    let expected_directories = git_directory_paths(entries);
    let mut seen_directories = vec![false; expected_directories.len()];
    let mut matched_directories = 0usize;
    let mut expected_leaves = entries
        .iter()
        .filter(|entry| !matches!(entry.kind, GitTreeEntryKind::Tree))
        .map(|entry| (entry.relative_bytes.as_slice(), &entry.kind))
        .collect::<Vec<_>>();
    if expected_leaves.len() > 1 && !expected_leaves.is_sorted_by_key(|(path, _)| *path) {
        expected_leaves.sort_unstable_by_key(|(path, _)| *path);
    }
    let mut seen_leaves = vec![false; expected_leaves.len()];
    let mut matched_leaves = 0usize;
    for entry in captured {
        match &entry.kind {
            CapturedLocalEntryKind::Directory => {
                let Ok(position) = expected_directories
                    .binary_search_by(|expected| expected.as_slice().cmp(&entry.relative_bytes))
                else {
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
                let Ok(position) = expected_leaves.binary_search_by(|(expected, _)| {
                    expected.cmp(&entry.relative_bytes.as_slice())
                }) else {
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
                let Ok(position) = expected_leaves.binary_search_by(|(expected, _)| {
                    expected.cmp(&entry.relative_bytes.as_slice())
                }) else {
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
