// We acquire local package sources either as invocation-owned in-memory trees
// (`capture_local_source_input`, `capture_selected_local_source_input`) or as
// published read-only snapshots inside a retained storage lane
// (`resolve_local_source_snapshot_in_lane`). Every entry point clamps caller
// limits through `compiler_bounded()` before touching the filesystem.
//
// In-memory capture preserves the caller's authorized selection via
// `selection_identity` so downstream workspace-member projections can only read
// paths that were actually captured. Published snapshots bind both the
// canonical live root and the content digest so byte-identical checkouts at
// different origins diverge independently; `verify_package_source_snapshot` and
// `capture_verified_package_source_snapshot` re-open the published root with
// `nofollow`, check custody permissions, and rehash under `ExactMaterialized`.
//
// Scope boundary: in-memory capture never writes to disk, lane publication
// owns immutable on-disk custody (verifying lane identity before and after
// publication), recovery reads historical snapshots without consulting the live
// directory, and `staging` materializes edited candidates separately without
// mutating the original source identity.
//
// Module layout:
// - `frozen_package`: project workspace members from a captured in-memory tree.
// - `observation`, `resolution_observations`: value types and provenance hashes.
// - `recovery`: direct-addressed historical snapshot recovery and timings.
// - `snapshot`: snapshot addressing, atomic publication, and materialization.
// - `staging`: isolated candidate materialization for edits.
// - `tests`: capture, limit, path-policy, observation, snapshot, and staging tests.

pub mod operations {
    pub use super::{
        capture_bundled_library_for_member, capture_local_source_input,
        capture_selected_local_source_input, capture_verified_package_source_snapshot,
        recover_cached_local_source_in_lane, resolve_local_source,
        resolve_local_source_snapshot_in_lane, verify_package_source_snapshot,
    };
}

mod frozen_package;
pub(crate) mod observation;

#[path = "recovery/recovery.rs"]
mod recovery;
pub mod resolution_observations;
#[path = "snapshot/snapshot.rs"]
pub(crate) mod snapshot;
pub mod staging;

#[cfg(test)]
mod tests;

pub use recovery::recover_cached_local_source_in_lane;

use crate::source_acquisition::selection::{SourceCaptureObligation, SourceCaptureRequest};
use std::path::Path;
use std::sync::{Arc, OnceLock};

use crate::source_acquisition::SourceResolveError;
#[cfg(test)]
use crate::source_acquisition::SourceResolver;
use crate::source_acquisition::custody::tree::StorageCustodyKind;
use crate::source_acquisition::error::local_snapshot_invalid;
use crate::source_acquisition::identity::SourceContentDigest;
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::snapshot::permissions::verify_open_snapshot_tree_modes;
use crate::source_acquisition::storage::RetainedStorageLane;

use crate::source_acquisition::tree::capture::{
    CapturedLocalEntryKind, SourceTreePolicy, capture_local_source,
    capture_local_source_from_open_root, capture_selected_local_source,
};
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use resolution_observations::{
    CapturedLocalSource, ResolvedLocalSnapshot, ResolvedLocalSource, VerifiedPackageSourceEntry,
    VerifiedPackageSourceEntryKind,
};
use snapshot::publish_local_snapshot_in_lane;

pub fn resolve_local_source(
    root: impl AsRef<Path>,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    let limits = limits.compiler_bounded();
    Ok(capture_local_source(root.as_ref(), limits, SourceTreePolicy::LocalPackage)?.normalized)
}

pub fn capture_local_source_input(
    root: impl AsRef<Path>,
    limits: LocalSourceLimits,
) -> Result<CapturedLocalSource, SourceResolveError> {
    capture_selected_local_source_input(root, limits, &SourceCaptureRequest::entire_tree())
}

/// Capture caller-authorized source membership before any source consumer can
/// discover declarations or request Build reads from the immutable namespace.
pub fn capture_selected_local_source_input(
    root: impl AsRef<Path>,
    limits: LocalSourceLimits,
    selected: &SourceCaptureRequest,
) -> Result<CapturedLocalSource, SourceResolveError> {
    let requested_root = root.as_ref().to_path_buf();
    let captured = capture_selected_local_source(
        &requested_root,
        limits.compiler_bounded(),
        SourceTreePolicy::LocalPackage,
        selected,
    )?;
    use crate::source_acquisition::tree::capture::FileBytes;
    let mut observed_entries = Vec::with_capacity(captured.entries.len());
    for entry in captured.entries {
        let (node, text_view, shared_digest) = match entry.kind {
            CapturedLocalEntryKind::Directory => (
                crate::source_acquisition::capture::CapturedSourceNode::Directory,
                None,
                None,
            ),
            CapturedLocalEntryKind::File { bytes, executable } => {
                let (bytes, text_view, shared_digest) = match bytes {
                    FileBytes::Owned(bytes) => (bytes.into(), None, None),
                    FileBytes::Shared { bytes, digest } => (bytes, None, Some(digest)),
                    FileBytes::Text { text, digest } => {
                        let shared_text = Arc::clone(&text);
                        (text.into(), Some(shared_text), Some(digest))
                    }
                };
                (
                    crate::source_acquisition::capture::CapturedSourceNode::File {
                        bytes,
                        executable,
                    },
                    text_view,
                    shared_digest,
                )
            }
            CapturedLocalEntryKind::Symlink { target_bytes } => (
                crate::source_acquisition::capture::CapturedSourceNode::Symlink {
                    target: captured_link_path(target_bytes, &requested_root)?,
                },
                None,
                None,
            ),
        };
        observed_entries.push((entry.relative_path, node, text_view, shared_digest));
    }
    let tree =
        crate::source_acquisition::capture::CapturedSourceTree::from_observed_entries_with_digest(
            observed_entries,
            Some(captured.tree_digest),
        )
        .map_err(|error| {
            crate::source_acquisition::tree::filesystem::io_error(&requested_root, error)
        })?;
    Ok(CapturedLocalSource {
        requested_root,
        normalized: captured.normalized,
        tree: Arc::new(tree),
        selection_identity: selection_identity(&captured.selected),
    })
}

pub fn capture_bundled_library_for_member(
    library_root: &Path,
    initial_package_name: Option<&str>,
    limits: LocalSourceLimits,
    already_verified_identity: Option<&str>,
) -> Result<resolution_observations::BundledLibrarySnapshot, String> {
    crate::source_acquisition::tree::capture::workspace_arena::capture_bundled_library_for_member(
        library_root,
        initial_package_name,
        limits.compiler_bounded(),
        already_verified_identity,
    )
}

pub(crate) fn entire_tree_selection_identity() -> [u8; 32] {
    static IDENTITY: OnceLock<[u8; 32]> = OnceLock::new();
    *IDENTITY.get_or_init(|| selection_identity(&SourceCaptureRequest::entire_tree()))
}

// Binds the exact ordered selection entries and required/optional obligations
// so frozen workspace-member projections can verify they stay within what was captured.
pub(crate) fn selection_identity(selected: &SourceCaptureRequest) -> [u8; 32] {
    let mut digest = crate::source_acquisition::digest_encoder::DomainDigestEncoder::new(
        b"omega-source-selection-v1\0",
    );
    digest.u64(selected.entries().count() as u64);
    for (path, obligation) in selected.entries() {
        digest.bytes(path);
        digest.byte(match obligation {
            SourceCaptureObligation::Required => 0,
            SourceCaptureObligation::Optional => 1,
        });
    }
    digest.finish()
}

#[cfg(unix)]
fn captured_link_path(
    bytes: Vec<u8>,
    _root: &Path,
) -> Result<std::path::PathBuf, SourceResolveError> {
    use std::os::unix::ffi::OsStringExt;
    Ok(std::ffi::OsString::from_vec(bytes).into())
}

#[cfg(not(unix))]
fn captured_link_path(
    bytes: Vec<u8>,
    root: &Path,
) -> Result<std::path::PathBuf, SourceResolveError> {
    String::from_utf8(bytes)
        .map(std::path::PathBuf::from)
        .map_err(|error| SourceResolveError::Io {
            path: root.to_path_buf(),
            message: error.to_string(),
        })
}

pub fn verify_package_source_snapshot(
    root: &Path,
    expected: &SourceContentDigest,
    limits: LocalSourceLimits,
) -> Result<(), SourceResolveError> {
    capture_verified_package_source_snapshot(root, expected, limits).map(|_| ())
}

pub fn capture_verified_package_source_snapshot(
    root: &Path,
    expected: &SourceContentDigest,
    limits: LocalSourceLimits,
) -> Result<Vec<VerifiedPackageSourceEntry>, SourceResolveError> {
    let directory = open_absolute_directory_nofollow(root)
        .map_err(|error| local_snapshot_invalid(root, error.to_string()))?;
    verify_open_snapshot_tree_modes(StorageCustodyKind::LocalSnapshot, &directory, root)?;
    let captured = capture_local_source_from_open_root(
        root.to_path_buf(),
        directory,
        limits,
        SourceTreePolicy::ExactMaterialized,
    )?;
    let actual = SourceContentDigest::derive(captured.normalized.content_identity.as_bytes());
    if &actual != expected {
        return Err(SourceResolveError::SourceSnapshotContentMismatch {
            path: root.to_path_buf(),
            expected: expected.clone(),
            actual,
        });
    }
    Ok(captured
        .entries
        .into_iter()
        .map(|entry| VerifiedPackageSourceEntry {
            relative_path: entry.relative_bytes,
            kind: match entry.kind {
                CapturedLocalEntryKind::Directory => VerifiedPackageSourceEntryKind::Directory,
                CapturedLocalEntryKind::File { bytes, executable } => {
                    VerifiedPackageSourceEntryKind::File {
                        bytes: match bytes {
                            crate::source_acquisition::tree::capture::FileBytes::Owned(bytes) => {
                                bytes
                            }
                            crate::source_acquisition::tree::capture::FileBytes::Shared {
                                bytes,
                                ..
                            } => bytes.to_vec(),
                            crate::source_acquisition::tree::capture::FileBytes::Text {
                                text,
                                ..
                            } => text.as_bytes().to_vec(),
                        },
                        executable,
                    }
                }
                CapturedLocalEntryKind::Symlink { target_bytes } => {
                    VerifiedPackageSourceEntryKind::Symlink { target_bytes }
                }
            },
        })
        .collect())
}

pub fn resolve_local_source_snapshot_in_lane(
    root: impl AsRef<Path>,
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSnapshot, SourceResolveError> {
    let limits = limits.compiler_bounded();
    lane.verify_path_identity()?;
    let requested_root = root.as_ref().to_path_buf();
    let result = capture_local_source(&requested_root, limits, SourceTreePolicy::LocalPackage)
        .and_then(|captured| {
            publish_local_snapshot_in_lane(requested_root, captured, lane, limits)
        });
    // Re-check lane identity after publication so a directory swap during
    // capture fails closed even when `result` is `Ok`.
    match lane.verify_path_identity() {
        Ok(()) => result,
        Err(error) => Err(error),
    }
}

#[cfg(test)]
pub(crate) fn resolve_local_source_snapshot(
    root: impl AsRef<Path>,
    resolver: &SourceResolver,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSnapshot, SourceResolveError> {
    resolver.verify_path_identity()?;
    let result =
        resolve_local_source_snapshot_in_lane(root, resolver.external_local_sources(), limits);
    resolver.verify_path_identity()?;
    result
}
