// Stages a proposed single-file replacement into an isolated snapshot inside a
// retained storage lane without modifying the live checkout for the `local` module.

use crate::source_acquisition::selection::SourceCaptureRequest;
use std::path::{Path, PathBuf};

use super::resolution_observations::ResolvedLocalSource;
use super::snapshot::{
    publish_local_tree_in_lane, verify_requested_local_root, verify_selected_live_source_unchanged,
};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::error::{local_source_changed, too_many_bytes};
use crate::source_acquisition::identity::SourceRelativePath;
use crate::source_acquisition::limits::{CANONICAL_DIRECTORY_MODE, LocalSourceLimits};
use crate::source_acquisition::storage::RetainedStorageLane;
use crate::source_acquisition::tree::capture::{
    CapturedLocalEntryKind, CapturedLocalTree, SourceTreePolicy, capture_selected_local_source,
};
use crate::source_acquisition::tree::identity::SourceIdentityHasher;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedLocalSnapshot {
    requested_root: PathBuf, // Caller-supplied root spelling before canonicalization.
    original: ResolvedLocalSource, // Live checkout identity before the replacement was applied.
    normalized: ResolvedLocalSource, // Published candidate snapshot root and post-replacement identity.
    limits: LocalSourceLimits,       // Clamped limits reused by `verify_live_source_unchanged`.
    replacement_path: SourceRelativePath, // Regular file replaced inside the candidate tree.
    expected_sha256: [u8; 32],       // Required pre-edit digest of `replacement_path`.
    replacement_sha256: [u8; 32],    // Digest of the staged replacement bytes.
    selected: SourceCaptureRequest, // Selection scope captured and re-checked against the live root.
}

impl StagedLocalSnapshot {
    pub const fn selection(&self) -> &SourceCaptureRequest {
        &self.selected
    }

    pub fn requested_root(&self) -> &Path {
        &self.requested_root
    }

    pub fn canonical_live_root(&self) -> &Path {
        &self.original.root
    }

    pub const fn original(&self) -> &ResolvedLocalSource {
        &self.original
    }

    pub const fn normalized(&self) -> &ResolvedLocalSource {
        &self.normalized
    }

    pub fn snapshot_root(&self) -> &Path {
        &self.normalized.root
    }

    pub fn replacement_path(&self) -> &SourceRelativePath {
        &self.replacement_path
    }

    pub const fn expected_sha256(&self) -> &[u8; 32] {
        &self.expected_sha256
    }

    pub const fn replacement_sha256(&self) -> &[u8; 32] {
        &self.replacement_sha256
    }

    pub fn verify_live_source_unchanged(&self) -> Result<(), SourceResolveError> {
        verify_requested_local_root(&self.requested_root, &self.original.root)?;
        verify_selected_live_source_unchanged(&self.original, self.limits, &self.selected)
    }
}

#[cfg(test)]
pub fn stage_local_source_replacement_in_lane(
    root: &Path,
    relative_path: &SourceRelativePath,
    expected_sha256: &[u8; 32],
    replacement: &[u8],
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
) -> Result<StagedLocalSnapshot, SourceResolveError> {
    stage_selected_local_source_replacement_in_lane(
        root,
        relative_path,
        expected_sha256,
        replacement,
        lane,
        limits,
        &SourceCaptureRequest::entire_tree(),
    )
}

pub fn stage_selected_local_source_replacement_in_lane(
    root: &Path,
    relative_path: &SourceRelativePath,
    expected_sha256: &[u8; 32],
    replacement: &[u8],
    lane: &RetainedStorageLane,
    limits: LocalSourceLimits,
    selected: &SourceCaptureRequest,
) -> Result<StagedLocalSnapshot, SourceResolveError> {
    let limits = limits.compiler_bounded();
    lane.verify_path_identity()?;
    let mut captured =
        capture_selected_local_source(root, limits, SourceTreePolicy::LocalPackage, selected)?;
    let original = captured.normalized.clone();
    let replacement_sha256 = replace_file(
        &mut captured,
        relative_path,
        expected_sha256,
        replacement,
        limits,
    )?;
    let normalized = publish_local_tree_in_lane(root, &captured, &original, lane, limits)?;
    Ok(StagedLocalSnapshot {
        requested_root: root.to_path_buf(),
        original,
        normalized,
        limits,
        replacement_path: relative_path.clone(),
        expected_sha256: *expected_sha256,
        replacement_sha256,
        selected: selected.clone(),
    })
}

fn lookup_captured_entry_index(
    entries: &[crate::source_acquisition::tree::capture::CapturedLocalEntry],
    target_bytes: &[u8],
) -> Option<usize> {
    let first = entries.first()?;
    match first.relative_bytes.as_slice().cmp(target_bytes) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match entries[last_index]
        .relative_bytes
        .as_slice()
        .cmp(target_bytes)
    {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(|entry| entry.relative_bytes.as_slice().cmp(target_bytes))
        .ok()
        .map(|offset| offset + 1)
}

fn replace_file(
    captured: &mut CapturedLocalTree,
    relative_path: &SourceRelativePath,
    expected_sha256: &[u8; 32],
    replacement: &[u8],
    limits: LocalSourceLimits,
) -> Result<[u8; 32], SourceResolveError> {
    let target_bytes = relative_path.as_str().as_bytes();
    let entry_index = lookup_captured_entry_index(&captured.entries, target_bytes);
    let entry = entry_index.map(|index| &mut captured.entries[index]);
    let Some(crate::source_acquisition::tree::capture::CapturedLocalEntry {
        kind: CapturedLocalEntryKind::File { bytes, .. },
        ..
    }) = entry
    else {
        return Err(SourceResolveError::LocalSourceReplacementInvalid {
            path: captured.normalized.root.join(relative_path.as_str()),
            message: "replacement requires an existing regular captured source file".to_owned(),
        });
    };
    let actual: [u8; 32] = crate::source_acquisition::digest_encoder::content_identity(bytes);
    if &actual != expected_sha256 {
        return Err(local_source_changed(
            &captured.normalized.root.join(relative_path.as_str()),
        ));
    }
    let proposed_bytes = captured
        .normalized
        .byte_count
        .checked_sub(bytes.len() as u64)
        .and_then(|remaining| remaining.checked_add(replacement.len() as u64))
        .filter(|total| *total <= limits.max_bytes)
        .ok_or(too_many_bytes(limits.max_bytes))?;
    if &**bytes == replacement {
        return Ok(*expected_sha256);
    }
    let mut proposed = Vec::new();
    proposed.try_reserve_exact(replacement.len()).map_err(|_| {
        SourceResolveError::LocalSourceReplacementInvalid {
            path: captured.normalized.root.join(relative_path.as_str()),
            message: "replacement bytes could not be allocated".to_owned(),
        }
    })?;
    proposed.extend_from_slice(replacement);
    *bytes = proposed.into();

    // Rehash in-place while preserving entry order and executable bits so
    // landing the edit on disk yields the exact same content pin.
    let mut identity = SourceIdentityHasher::new(captured.entries.len());
    for entry in &captured.entries {
        match &entry.kind {
            CapturedLocalEntryKind::Directory => {
                identity.add_directory(&entry.relative_bytes, CANONICAL_DIRECTORY_MODE);
            }
            CapturedLocalEntryKind::File { bytes, executable } => {
                identity.add_file(&entry.relative_bytes, *executable, bytes)?;
            }
            CapturedLocalEntryKind::Symlink { target_bytes } => {
                identity.add_symlink(&entry.relative_bytes, target_bytes);
            }
        }
    }
    let (byte_count, content_identity) = identity.finish();
    debug_assert_eq!(byte_count, proposed_bytes);
    captured.normalized.byte_count = byte_count;
    captured.normalized.content_identity = content_identity;
    Ok(crate::source_acquisition::digest_encoder::content_identity(
        replacement,
    ))
}
