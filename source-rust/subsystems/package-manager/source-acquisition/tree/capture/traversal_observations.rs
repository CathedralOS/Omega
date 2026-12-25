// Internal tree-capture entry records (`CapturedLocalTree`, `CapturedLocalEntry`, `FileBytes`) and exclusion policy (`SourceTreePolicy`).

use std::path::PathBuf;

use crate::source_acquisition::tree::ResolvedLocalSource;

pub(super) type SourceEntry = CapturedLocalEntry;
pub(super) type SourceEntryKind = CapturedLocalEntryKind;

#[derive(Debug)]
pub(crate) struct CapturedLocalTree {
    pub(crate) normalized: ResolvedLocalSource,
    pub(crate) selected: crate::source_acquisition::selection::SourceCaptureRequest,
    pub(crate) entries: Vec<CapturedLocalEntry>, // Sorted by `relative_bytes` before hashing.
    pub(crate) tree_digest: [u8; 32],
}

#[derive(Debug)]
pub(crate) struct CapturedLocalEntry {
    pub(crate) relative_path: PathBuf,
    pub(crate) relative_bytes: Vec<u8>, // Canonical `/`-separated relative path bytes used for sorting and hashing.
    pub(crate) kind: CapturedLocalEntryKind,
}

#[derive(Debug)]
pub(crate) enum FileBytes {
    Owned(Vec<u8>),
    Shared {
        bytes: std::sync::Arc<[u8]>, // Shared verified file bytes reused with `SourceReads`.
        digest: std::sync::Arc<std::sync::OnceLock<[u8; 32]>>, // Lazily populated BLAKE3 content digest of `bytes`.
    },
    Text {
        text: std::sync::Arc<str>, // Shared UTF-8 `.omg` buffer reused with `SourceReads` to avoid re-reading.
        digest: std::sync::Arc<std::sync::OnceLock<[u8; 32]>>, // Lazily populated BLAKE3 content digest of `text`.
    },
}

impl std::ops::Deref for FileBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Shared { bytes, .. } => bytes,
            Self::Text { text, .. } => text.as_bytes(),
        }
    }
}

impl From<Vec<u8>> for FileBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self::Owned(bytes)
    }
}

#[derive(Debug)]
pub(crate) enum CapturedLocalEntryKind {
    Directory,
    File { bytes: FileBytes, executable: bool },
    Symlink { target_bytes: Vec<u8> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SourceTreePolicy {
    LocalPackage, // Mutable local package roots omit paths reserved for resolver/compiler output.
    ExactMaterialized, // Resolver-owned materializations must be hashed exactly as published.
}

impl SourceTreePolicy {
    pub(super) fn verify_entry(
        self,
        opening: &platform_custody::capability::fs::Metadata,
        closing: &platform_custody::capability::fs::Metadata,
        path: &std::path::Path,
    ) -> Result<(), crate::source_acquisition::SourceResolveError> {
        // Local directory timestamps and length can change when an excluded
        // name appears. Enumeration checks the selected names separately.
        if self == Self::LocalPackage && opening.is_dir() {
            crate::source_acquisition::tree::filesystem::require_same_entry(opening, closing, path)
        } else {
            crate::source_acquisition::tree::filesystem::require_unchanged_entry(
                opening, closing, path,
            )
        }
    }
}
