// Local snapshot identity metadata (`snapshot.identity`) encoding, parsing,
// full published-snapshot verification (`verify_local_snapshot`), and bounded
// routing-key inspection (`local_snapshot_content_identity`).

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::custody::tree::{StorageCustodyKind, read_bounded_cache_record};
use crate::source_acquisition::error::local_snapshot_invalid;
use crate::source_acquisition::identity::digest::append_framed_bytes;
use crate::source_acquisition::limits::{
    LOCAL_SNAPSHOT_METADATA, LOCAL_SNAPSHOT_POLICY, LOCAL_SNAPSHOT_SOURCE, LocalSourceLimits,
};
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::capture::{
    SourceTreePolicy, capture_local_source_from_open_root,
};
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use crate::source_acquisition::{take_framed_bytes, take_u64};
use std::path::Path;

use super::permissions::verify_open_snapshot_tree_modes;

#[derive(Debug, PartialEq, Eq)]
struct LocalSnapshotMetadata {
    file_count: usize,
    byte_count: u64,
    content_identity: String,
}

pub(crate) fn local_snapshot_metadata(local: &ResolvedLocalSource) -> Vec<u8> {
    let mut metadata =
        Vec::with_capacity(LOCAL_SNAPSHOT_POLICY.len() + 24 + local.content_identity.len());
    metadata.extend_from_slice(LOCAL_SNAPSHOT_POLICY);
    metadata.extend_from_slice(&(local.file_count as u64).to_le_bytes());
    metadata.extend_from_slice(&local.byte_count.to_le_bytes());
    append_framed_bytes(&mut metadata, local.content_identity.as_bytes());
    metadata
}

fn parse_local_snapshot_metadata(
    bytes: &[u8],
    path: &Path,
) -> Result<LocalSnapshotMetadata, SourceResolveError> {
    let Some(mut remaining) = bytes.strip_prefix(LOCAL_SNAPSHOT_POLICY) else {
        return Err(local_snapshot_invalid(
            path,
            "snapshot metadata policy does not match",
        ));
    };
    let file_count = take_u64(&mut remaining)
        .and_then(|count| usize::try_from(count).ok())
        .ok_or_else(|| local_snapshot_invalid(path, "snapshot file count is invalid"))?;
    let byte_count = take_u64(&mut remaining)
        .ok_or_else(|| local_snapshot_invalid(path, "snapshot byte count is invalid"))?;
    let content_identity = take_framed_bytes(&mut remaining)
        .and_then(|bytes| std::str::from_utf8(bytes).ok())
        .filter(|identity| {
            identity.len() == 64 && identity.bytes().all(|byte| byte.is_ascii_hexdigit())
        })
        .ok_or_else(|| local_snapshot_invalid(path, "snapshot content identity is invalid"))?;
    if !remaining.is_empty() {
        return Err(local_snapshot_invalid(
            path,
            "snapshot metadata has trailing bytes",
        ));
    }
    Ok(LocalSnapshotMetadata {
        file_count,
        byte_count,
        content_identity: content_identity.to_owned(),
    })
}

pub(crate) fn verify_local_snapshot(
    publication: &Path,
    content_identity: &str,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    let source = publication.join(LOCAL_SNAPSHOT_SOURCE);
    let metadata_path = publication.join(LOCAL_SNAPSHOT_METADATA);
    // `snapshot.identity` is a fixed-layout record (policy tag + two little-endian
    // `u64` counts + framed 64-byte hex digest), so 512 bytes strictly bounds it.
    let metadata = read_bounded_cache_record(
        StorageCustodyKind::LocalSnapshot,
        publication,
        Path::new(LOCAL_SNAPSHOT_METADATA),
        512,
    )?;
    let expected = parse_local_snapshot_metadata(&metadata, &metadata_path)?;
    if expected.content_identity != content_identity {
        return Err(local_snapshot_invalid(
            &metadata_path,
            "snapshot content identity does not match its cache key",
        ));
    }
    let publication_directory = open_absolute_directory_nofollow(publication)
        .map_err(|error| local_snapshot_invalid(publication, error.to_string()))?;
    verify_open_snapshot_tree_modes(
        StorageCustodyKind::LocalSnapshot,
        &publication_directory,
        publication,
    )?;
    let source_directory = publication_directory
        .open_dir_nofollow(LOCAL_SNAPSHOT_SOURCE)
        .map_err(|error| local_snapshot_invalid(&source, error.to_string()))?;
    let normalized = capture_local_source_from_open_root(
        source.clone(),
        source_directory,
        limits,
        SourceTreePolicy::ExactMaterialized,
    )?
    .normalized;
    if normalized.file_count != expected.file_count
        || normalized.byte_count != expected.byte_count
        || normalized.content_identity != expected.content_identity
    {
        return Err(local_snapshot_invalid(
            publication,
            "published snapshot does not match resolver metadata",
        ));
    }
    Ok(normalized)
}

pub(crate) fn local_snapshot_content_identity(
    publication: &Path,
) -> Result<String, SourceResolveError> {
    let metadata_path = publication.join(LOCAL_SNAPSHOT_METADATA);
    let bytes = read_bounded_cache_record(
        StorageCustodyKind::LocalSnapshot,
        publication,
        Path::new(LOCAL_SNAPSHOT_METADATA),
        512,
    )?;
    Ok(parse_local_snapshot_metadata(&bytes, &metadata_path)?.content_identity)
}
