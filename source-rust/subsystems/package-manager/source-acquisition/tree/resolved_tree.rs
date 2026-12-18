// Source-neutral tree results (`ResolvedSourceTree` / `ResolvedLocalSource`) and verified package source entries.

use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedSourceTree {
    pub root: PathBuf, // Canonical root path where the tree was observed or materialized.
    pub file_count: usize, // File and symlink leaves (directories participate in identity/limits only).
    pub byte_count: u64,   // Sum of regular-file payload lengths.
    pub content_identity: String, // Formatted `omega-source-tree-v4` SHA-256 digest.
}

pub type ResolvedLocalSource = ResolvedSourceTree;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPackageSourceEntry {
    pub relative_path: Vec<u8>, // Canonical `/`-separated relative path bytes.
    pub kind: VerifiedPackageSourceEntryKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifiedPackageSourceEntryKind {
    Directory,
    File { bytes: Vec<u8>, executable: bool },
    Symlink { target_bytes: Vec<u8> },
}
