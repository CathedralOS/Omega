// We stage, publish, and reuse immutable local-source snapshots inside a
// retained storage lane's `LOCAL_CACHE_SNAPSHOTS` collection.
//
// `publish_local_snapshot_in_retained_collection` derives the deterministic
// `source-v2-<custody_identity>` slot from the canonical live root and content
// digest, acquires the per-slot `StorageEntryLock`, and inspects the slot with
// `symlink_metadata` so symlinks are never followed. If a concrete publication
// already exists from an earlier run, we verify it with `verify_local_snapshot`;
// otherwise we materialize and verify a fresh one. Because both branches hash
// the published tree once, `finalize_local_tree` compares the resulting
// `ResolvedLocalSource` identity directly against the proposed tree and
// re-verifies outer custody and the requested live root without hashing the
// snapshot bytes a second time.
//
// Scope boundary: `validate_retained_local_snapshot_topology` refuses any
// overlap between the live checkout and the snapshot cache so publication never
// writes into the directory being captured or captures its own cache.
//
// Companion files:
// - `address.rs`: origin-and-content custody address and slot/lock naming.
// - `materialize.rs`: staged directory writes, read-only sealing, and atomic publish.

mod address;
mod materialize;
pub(crate) use address::LocalSnapshotAddress;
#[cfg(test)]
use materialize::materialize_local_snapshot;
use materialize::materialize_local_snapshot_from_open_parent;

use crate::source_acquisition::selection::SourceCaptureRequest;
use std::ffi::OsStr;
#[cfg(test)]
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use super::observation::issue_local_source_resolution_observation;
use super::resolution_observations::{ResolvedLocalSnapshot, ResolvedLocalSource};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::lock::StorageEntryLock;
use crate::source_acquisition::custody::tree::verify_local_cache_custody;
#[cfg(test)]
use crate::source_acquisition::custody::tree::verify_local_cache_root_custody;
use crate::source_acquisition::error::{local_snapshot_invalid, local_source_changed};
use crate::source_acquisition::identity::SourceContentDigest;
use crate::source_acquisition::limits::LOCAL_SNAPSHOT_LOCK_TIMEOUT;
use crate::source_acquisition::limits::{LOCAL_CACHE_SNAPSHOTS, LocalSourceLimits};
use crate::source_acquisition::snapshot::metadata::verify_local_snapshot;
use crate::source_acquisition::storage::RetainedStorageLane;
use crate::source_acquisition::tree::capture::CapturedLocalTree;
#[cfg(test)]
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;

#[cfg(test)]
pub(crate) fn publish_local_snapshot(
    requested_root: PathBuf,
    captured: CapturedLocalTree,
    store_dir: &Path,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSnapshot, SourceResolveError> {
    let canonical_store_dir =
        validate_local_snapshot_topology(&captured.normalized.root, store_dir)?;
    // Custody refuses a group-writable cache, so the cache must not take its
    // mode from the test host's umask.
    crate::source_acquisition::test_support::create_private_dir_all(&canonical_store_dir)
        .at(&canonical_store_dir)?;
    let snapshots = canonical_store_dir.join(LOCAL_CACHE_SNAPSHOTS);
    crate::source_acquisition::test_support::create_private_dir_all(&snapshots).at(&snapshots)?;
    verify_local_cache_root_custody(&canonical_store_dir)?;
    verify_local_cache_root_custody(&snapshots)?;

    let identity = captured.normalized.content_identity.clone();
    let content = SourceContentDigest::derive(identity.as_bytes());
    let address = LocalSnapshotAddress::new(&captured.normalized.root, &content);
    let publication = snapshots.join(address.publication_name());
    let lock_path = snapshots.join(address.lock_name());
    let entry_lock = StorageEntryLock::acquire_local(&lock_path, LOCAL_SNAPSHOT_LOCK_TIMEOUT)?;

    let normalized = if publication.exists() {
        verify_local_snapshot(&publication, &identity, limits)?
    } else {
        materialize_local_snapshot(&snapshots, &publication, &captured, limits)?
    };

    let normalized = finalize_local_tree(
        &requested_root,
        &captured.normalized,
        &captured.normalized,
        &publication,
        normalized,
        limits,
        || {
            entry_lock.verify_path_identity()?;
            verify_local_cache_root_custody(&canonical_store_dir)?;
            verify_local_cache_root_custody(&snapshots)
        },
    )?;
    Ok(issue_local_snapshot(
        requested_root,
        &captured.normalized,
        &publication,
        normalized,
        limits,
    ))
}

pub(crate) fn publish_local_snapshot_in_lane(
    requested_root: PathBuf,
    captured: CapturedLocalTree,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSnapshot, SourceResolveError> {
    let normalized = publish_local_tree_in_lane(
        &requested_root,
        &captured,
        &captured.normalized,
        lane,
        limits,
    )?;
    let publication = normalized
        .root
        .parent()
        .expect("snapshot source has a publication parent")
        .to_path_buf();
    Ok(issue_local_snapshot(
        requested_root,
        &captured.normalized,
        &publication,
        normalized,
        limits,
    ))
}

pub(super) fn publish_local_tree_in_lane(
    requested_root: &Path,
    captured: &CapturedLocalTree,
    expected_live: &ResolvedLocalSource,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    lane.verify_path_identity()?;
    let result = (|| {
        validate_retained_local_snapshot_topology(&captured.normalized.root, lane.path())?;
        let snapshots = lane.retain_child(LOCAL_CACHE_SNAPSHOTS)?;
        publish_local_snapshot_in_retained_collection(
            requested_root,
            captured,
            expected_live,
            &snapshots,
            limits,
        )
    })();
    match lane.verify_path_identity() {
        Ok(()) => result,
        Err(error) => Err(error),
    }
}

fn publish_local_snapshot_in_retained_collection(
    requested_root: &Path,
    captured: &CapturedLocalTree,
    expected_live: &ResolvedLocalSource,
    snapshots: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    snapshots.verify_path_identity()?;
    let identity = captured.normalized.content_identity.as_str();
    let content = SourceContentDigest::derive(identity.as_bytes());
    let address = LocalSnapshotAddress::new(&captured.normalized.root, &content);
    let publication_name = address.publication_name();
    let publication = snapshots.path().join(&publication_name);
    let lock_name = address.lock_name();
    let result = (|| {
        let entry_lock = StorageEntryLock::acquire_local_from_parent(
            snapshots.path(),
            snapshots.directory(),
            OsStr::new(&lock_name),
            LOCAL_SNAPSHOT_LOCK_TIMEOUT,
        )?;

        let publication_exists = match snapshots.directory().symlink_metadata(&publication_name) {
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => {
                return Err(local_snapshot_invalid(
                    &publication,
                    "local snapshot publication is not a concrete directory",
                ));
            }
            Ok(_) => true,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            Err(error) => return Err(io_error(&publication, error)),
        };
        let normalized = if publication_exists {
            verify_local_snapshot(&publication, identity, limits)?
        } else {
            materialize_local_snapshot_from_open_parent(
                snapshots.path(),
                snapshots.directory(),
                &publication,
                captured,
                expected_live,
                limits,
            )?
        };
        finalize_local_tree(
            requested_root,
            expected_live,
            &captured.normalized,
            &publication,
            normalized,
            limits,
            || {
                entry_lock.verify_path_identity()?;
                snapshots.verify_path_identity()
            },
        )
    })();

    let snapshots_result = snapshots.verify_path_identity();
    match snapshots_result {
        Ok(()) => result,
        Err(error) => Err(error),
    }
}

fn finalize_local_tree(
    requested_root: &Path,
    captured_live_source: &ResolvedLocalSource,
    proposed_source: &ResolvedLocalSource,
    publication: &Path,
    expected_snapshot: ResolvedLocalSource,
    limits: LocalSourceLimits,
    verify_outer_custody: impl Fn() -> Result<(), SourceResolveError>,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    let limits = limits.compiler_bounded();
    verify_outer_custody()?;
    verify_requested_local_root(requested_root, &captured_live_source.root)?;
    verify_local_cache_custody(publication, limits)?;

    if !same_source_identity(&expected_snapshot, proposed_source) {
        return Err(local_snapshot_invalid(
            publication,
            "published local snapshot does not match the proposed source tree",
        ));
    }

    Ok(expected_snapshot)
}

fn issue_local_snapshot(
    requested_root: PathBuf,
    captured_live_source: &ResolvedLocalSource,
    publication: &Path,
    final_snapshot: ResolvedLocalSource,
    limits: LocalSourceLimits,
) -> ResolvedLocalSnapshot {
    let observation = issue_local_source_resolution_observation(
        &requested_root,
        &captured_live_source.root,
        publication,
        &final_snapshot,
        limits,
    );
    ResolvedLocalSnapshot::from_issued_parts(
        requested_root,
        captured_live_source.root.clone(),
        final_snapshot.root.clone(),
        final_snapshot,
        observation,
    )
}

pub(super) fn verify_requested_local_root(
    requested_root: &Path,
    expected_canonical_root: &Path,
) -> Result<(), SourceResolveError> {
    let canonical = requested_root
        .canonicalize()
        .map_err(|_| local_source_changed(requested_root))?;
    if canonical != expected_canonical_root {
        return Err(local_source_changed(requested_root));
    }
    Ok(())
}

#[cfg(test)]
fn validate_local_snapshot_topology(
    canonical_live_root: &Path,
    store_dir: &Path,
) -> Result<PathBuf, SourceResolveError> {
    let canonical_store_dir = canonicalize_prospective_path(store_dir)?;
    let snapshot_collection =
        canonicalize_prospective_path(&canonical_store_dir.join(LOCAL_CACHE_SNAPSHOTS))?;
    if canonical_store_dir.starts_with(canonical_live_root)
        || canonical_live_root.starts_with(&snapshot_collection)
    {
        return Err(SourceResolveError::LocalSnapshotCacheOverlapsSource {
            canonical_live_root: canonical_live_root.to_path_buf(),
            canonical_store_dir,
        });
    }
    Ok(canonical_store_dir)
}

fn validate_retained_local_snapshot_topology(
    canonical_live_root: &Path,
    canonical_store_dir: &Path,
) -> Result<(), SourceResolveError> {
    let overlaps = canonical_store_dir.starts_with(canonical_live_root)
        || (canonical_live_root.starts_with(canonical_store_dir)
            && canonical_live_root.starts_with(canonical_store_dir.join(LOCAL_CACHE_SNAPSHOTS)));
    if overlaps {
        return Err(SourceResolveError::LocalSnapshotCacheOverlapsSource {
            canonical_live_root: canonical_live_root.to_path_buf(),
            canonical_store_dir: canonical_store_dir.to_path_buf(),
        });
    }
    Ok(())
}

#[cfg(test)]
fn canonicalize_prospective_path(path: &Path) -> Result<PathBuf, SourceResolveError> {
    let mut existing = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().at(Path::new("."))?.join(path)
    };
    let mut suffix = Vec::<OsString>::new();
    loop {
        match std::fs::symlink_metadata(&existing) {
            Ok(_) => {
                let canonical = existing.canonicalize().at(&existing)?;
                let mut result = canonical;
                for component in suffix.into_iter().rev() {
                    if component == "." {
                        continue;
                    }
                    if component == ".." {
                        result.pop();
                    } else {
                        result.push(component);
                    }
                }
                return Ok(result);
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                let Some(component) = existing.file_name().map(OsStr::to_os_string) else {
                    return Err(io_error(&existing, error));
                };
                suffix.push(component);
                existing.pop();
            }
            Err(error) => return Err(io_error(&existing, error)),
        }
    }
}

pub(super) fn verify_selected_live_source_unchanged(
    captured: &ResolvedLocalSource,
    limits: LocalSourceLimits,
    selected: &SourceCaptureRequest,
) -> Result<(), SourceResolveError> {
    let current = crate::source_acquisition::tree::capture::capture_selected_local_source(
        &captured.root,
        limits,
        crate::source_acquisition::tree::capture::SourceTreePolicy::LocalPackage,
        selected,
    )
    .map_err(|_| local_source_changed(&captured.root))?
    .normalized;
    if !same_source_identity(&current, captured) {
        return Err(local_source_changed(&captured.root));
    }
    Ok(())
}

fn same_source_identity(left: &ResolvedLocalSource, right: &ResolvedLocalSource) -> bool {
    left.file_count == right.file_count
        && left.byte_count == right.byte_count
        && left.content_identity == right.content_identity
}
