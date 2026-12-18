// Value types for captured local sources, published local snapshots, and
// resolver-issued resolution observations in the `local` module.

use crate::source_acquisition::tree::ResolvedSourceTree;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CapturedLocalSource {
    pub(crate) requested_root: PathBuf, // Provenance and routing spelling only; never permission to reopen the live checkout.
    pub(crate) normalized: ResolvedSourceTree, // Canonical root, counts, and content identity of the captured tree.
    pub(crate) tree: Arc<crate::source_acquisition::capture::CapturedSourceTree>, // Invocation-owned in-memory source tree.
    pub(crate) selection_identity: [u8; 32], // Caller inventory commitment, independent of physical root lineage.
}

impl CapturedLocalSource {
    pub const fn selection_identity(&self) -> &[u8; 32] {
        &self.selection_identity
    }

    pub fn requested_root(&self) -> &Path {
        &self.requested_root
    }
    pub fn canonical_live_root(&self) -> &Path {
        &self.normalized.root
    }
    pub fn normalized(&self) -> &ResolvedSourceTree {
        &self.normalized
    }
    pub fn tree(&self) -> &Arc<crate::source_acquisition::capture::CapturedSourceTree> {
        &self.tree
    }
}

pub use crate::source_acquisition::tree::{
    ResolvedLocalSource, VerifiedPackageSourceEntry, VerifiedPackageSourceEntryKind,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalSourceResolutionObservation {
    pub(super) schema_version: u32, // Matches `LOCAL_RESOLUTION_OBSERVATION_SCHEMA_VERSION`.
    pub(super) identity: String, // Hex digest binding request, canonical root, publication, limits, custody, and rehash.
    pub(super) custody_identity: String, // Origin-and-content custody address from `LocalSnapshotAddress`.
}

impl LocalSourceResolutionObservation {
    pub const fn schema_version(&self) -> u32 {
        self.schema_version
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }

    #[cfg(test)]
    pub(crate) fn custody_identity(&self) -> &str {
        &self.custody_identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLocalSnapshot {
    requested_root: PathBuf, // Caller-supplied path spelling before canonicalization.
    canonical_live_root: PathBuf, // Canonical live checkout root bound into the snapshot address.
    snapshot_root: PathBuf, // Read-only materialized `source/` root inside the publication directory.
    normalized: ResolvedSourceTree, // Final exact-tree rehash and counts of `snapshot_root`.
    resolution_observation: LocalSourceResolutionObservation, // Resolver-issued provenance binding all paths and checks.
}

impl ResolvedLocalSnapshot {
    pub(super) fn from_issued_parts(
        requested_root: PathBuf,
        canonical_live_root: PathBuf,
        snapshot_root: PathBuf,
        normalized: ResolvedSourceTree,
        resolution_observation: LocalSourceResolutionObservation,
    ) -> Self {
        Self {
            requested_root,
            canonical_live_root,
            snapshot_root,
            normalized,
            resolution_observation,
        }
    }

    pub fn requested_root(&self) -> &Path {
        &self.requested_root
    }

    pub fn canonical_live_root(&self) -> &Path {
        &self.canonical_live_root
    }

    pub fn snapshot_root(&self) -> &Path {
        &self.snapshot_root
    }

    pub const fn normalized(&self) -> &ResolvedSourceTree {
        &self.normalized
    }

    pub const fn resolution_observation(&self) -> &LocalSourceResolutionObservation {
        &self.resolution_observation
    }
}
