// Internal entry and tree observations (`SourceEntry`, `CapturedLocalTree`,
// `CapturedLocalEntry`) and capture exclusion policy (`SourceTreePolicy`)
// produced while traversing a source tree.

use std::path::PathBuf;

use crate::source_acquisition::tree::ResolvedLocalSource;

#[derive(Debug)]
pub(super) struct SourceEntry {
    pub(super) relative_bytes: Vec<u8>,
    pub(super) relative_path: PathBuf,
    pub(super) kind: SourceEntryKind,
}

#[derive(Debug)]
pub(super) enum SourceEntryKind {
    Directory,
    File { bytes: Vec<u8>, executable: bool },
    Symlink { target_bytes: Vec<u8> },
}

#[derive(Debug)]
pub(crate) struct CapturedLocalTree {
    pub(crate) normalized: ResolvedLocalSource,
    pub(crate) selected: crate::source_acquisition::selection::SourceCaptureRequest,
    pub(crate) entries: Vec<CapturedLocalEntry>,
}

#[derive(Debug)]
pub(crate) struct CapturedLocalEntry {
    pub(crate) relative_path: PathBuf,
    pub(crate) relative_bytes: Vec<u8>,
    pub(crate) kind: CapturedLocalEntryKind,
}

#[derive(Debug)]
pub(crate) enum CapturedLocalEntryKind {
    Directory,
    File { bytes: Vec<u8>, executable: bool },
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
