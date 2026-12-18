// We recover a previously published local snapshot directly from its canonical
// live origin and content digest (`recover_cached_local_source_in_lane`), so a
// package review can still read its baseline after the live directory moves or
// disappears.
//
// Lookup is direct-addressed via `LocalSnapshotAddress`: we open
// `LOCAL_CACHE_SNAPSHOTS` with `nofollow`, check the expected publication
// directory without following symlinks, read its routing identity, acquire the
// per-entry `StorageEntryLock`, and run the same custody and full content
// verification used for live snapshots. Before and after verification, we check
// that the lane and collection directory still refer to the same underlying
// filesystem identity so a concurrent directory swap fails closed.
//
// Scope boundary: we never fall back to scanning retired cache keys, never
// create the snapshot collection on a miss, and never repair a corrupted
// snapshot — any tampering or origin mismatch is rejected outright.
//
// Companion files:
// - `timings.rs`: opt-in `OMEGA_REVIEW_TIMINGS` phase counters and clocks.
// - `tests.rs`: historical recovery, origin isolation, corruption, and limits.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::lock::StorageEntryLock;
use crate::source_acquisition::custody::platform::same_capability_file_identity;
use crate::source_acquisition::custody::tree::verify_local_cache_custody;
use crate::source_acquisition::error::local_snapshot_invalid;
use crate::source_acquisition::identity::SourceContentDigest;
use crate::source_acquisition::limits::{LOCAL_CACHE_SNAPSHOTS, LocalSourceLimits};
use crate::source_acquisition::snapshot::metadata::{
    local_snapshot_content_identity, verify_local_snapshot,
};
use crate::source_acquisition::storage::RetainedStorageLane;
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use crate::source_acquisition::tree::filesystem::io_error;
use platform_custody::capability::fs::Dir;
use std::ffi::OsStr;
use std::path::{Component, Path};

use super::snapshot::LocalSnapshotAddress;
use crate::source_acquisition::limits::LOCAL_SNAPSHOT_LOCK_TIMEOUT;

mod timings;
use timings::RecoveryTimings;

pub fn recover_cached_local_source_in_lane(
    canonical_origin: &Path,
    expected: &SourceContentDigest,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<Option<ResolvedLocalSource>, SourceResolveError> {
    let mut timings = RecoveryTimings::requested();
    if !canonical_origin.is_absolute()
        || canonical_origin
            .components()
            .any(|part| matches!(part, Component::CurDir | Component::ParentDir))
    {
        return Err(local_snapshot_invalid(
            canonical_origin,
            "cached source origin must be canonical and absolute",
        ));
    }
    lane.verify_path_identity()?;
    let directory = match lane.directory().open_dir_nofollow(LOCAL_CACHE_SNAPSHOTS) {
        Ok(directory) => directory,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(io_error(&lane.path().join(LOCAL_CACHE_SNAPSHOTS), error)),
    };
    let collection = lane.path().join(LOCAL_CACHE_SNAPSHOTS);
    let result = (|| {
        let address = LocalSnapshotAddress::new(canonical_origin, expected);
        let publication_name = address.publication_name();
        let publication = collection.join(&publication_name);
        if let Some(timings) = &mut timings {
            timings.direct_lookup_started();
        }
        match directory.symlink_metadata(&publication_name) {
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_dir() => {
                return Err(local_snapshot_invalid(
                    &publication,
                    "direct local snapshot publication is not a concrete directory",
                ));
            }
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                if let Some(timings) = &mut timings {
                    timings.direct_miss();
                }
                return Ok(None);
            }
            Err(error) => return Err(io_error(&publication, error)),
        }
        let identity = read_routing_identity(&publication, &mut timings)?;
        if SourceContentDigest::derive(identity.as_bytes()) != *expected {
            return Err(local_snapshot_invalid(
                &publication,
                "direct local snapshot metadata does not match its origin and content pin",
            ));
        }
        let source = verify_selected_snapshot(
            lane,
            &collection,
            &directory,
            &address,
            &publication,
            &identity,
            limits,
            &mut timings,
        )?;
        if let Some(timings) = &mut timings {
            timings.direct_hit();
        }
        Ok(Some(source))
    })();
    verify_collection(lane, &collection, &directory)?;
    result
}

fn read_routing_identity(
    publication: &Path,
    timings: &mut Option<RecoveryTimings>,
) -> Result<String, SourceResolveError> {
    let started = timings.as_mut().map(RecoveryTimings::routing_started);
    let identity = local_snapshot_content_identity(publication);
    if let (Some(timings), Some(started)) = (timings, started) {
        timings.routing_finished(started);
    }
    identity
}

fn verify_selected_snapshot(
    lane: &RetainedStorageLane,
    collection: &Path,
    directory: &Dir,
    address: &LocalSnapshotAddress,
    publication: &Path,
    identity: &str,
    limits: LocalSourceLimits,
    timings: &mut Option<RecoveryTimings>,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    if let Some(timings) = &mut *timings {
        timings.candidate_matched();
    }
    let lock_name = address.lock_name();
    let lock_started = timings.as_ref().map(|_| std::time::Instant::now());
    let lock = StorageEntryLock::acquire_local_from_parent(
        collection,
        directory,
        OsStr::new(&lock_name),
        LOCAL_SNAPSHOT_LOCK_TIMEOUT,
    );
    if let (Some(timings), Some(started)) = (&mut *timings, lock_started) {
        timings.lock_finished(started);
    }
    let lock = lock?;
    let verification_started = timings.as_ref().map(|_| std::time::Instant::now());
    let source = (|| {
        verify_collection(lane, collection, directory)?;
        let limits = limits.compiler_bounded();
        verify_local_cache_custody(publication, limits)?;
        let source = verify_local_snapshot(publication, identity, limits)?;
        lock.verify_path_identity()?;
        verify_collection(lane, collection, directory)?;
        Ok(source)
    })();
    if let (Some(timings), Some(started)) = (timings, verification_started) {
        timings.verification_finished(started);
    }
    source
}

// Re-opens the collection with `nofollow` and compares capability file identity
// against the retained `Dir` handle to catch directory swaps during lookup.
fn verify_collection(
    lane: &RetainedStorageLane,
    collection: &Path,
    retained: &Dir,
) -> Result<(), SourceResolveError> {
    lane.verify_path_identity()?;
    let named = lane
        .directory()
        .open_dir_nofollow(LOCAL_CACHE_SNAPSHOTS)
        .at(collection)?;
    let first = retained.dir_metadata().at(collection)?;
    let second = named.dir_metadata().at(collection)?;
    if !same_capability_file_identity(&first, &second) {
        return Err(local_snapshot_invalid(
            collection,
            "cached snapshot collection changed during lookup",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
