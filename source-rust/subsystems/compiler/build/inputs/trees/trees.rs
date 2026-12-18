// Retained build-output custody, canonical tree identity, and immutable source
// snapshots.
//
// We capture what a sponsored build wrote into its private output directory,
// commit to a canonical tree identity (`BuildStagedOutputTreeCommitment`),
// select completed outputs, and materialize retained trees onto an empty host
// directory on request. `captured_source` applies the same retained-custody
// discipline to immutable source trees before a build runs, bound to the
// canonical source metadata index that narrows the build's filesystem reads.
//
// Module layout:
// - `staged_output_tree`: canonical tree carrier, domain-separated commitment,
//   and completed-output selection (`select_files`, `select_directory`).
// - `capture`: physical host-tree acquisition with open-file identity and
//   link-count custody checks.
// - `materialization`: deterministic host-directory materialization and retained
//   tree validation.
// - `portable_paths`: portable path component, device-name, and relative symlink
//   rules shared by capture and materialization.
// - `captured_source`: immutable `CapturedBuildSourceInput` inventory verified
//   against `CanonicalFilesystemMetadataIndex`.
// - `tree_from_entries`: test-only constructor for canonical output trees without
//   touching the host filesystem.

// We never carry physical host roots, inodes, timestamps, or hard-link topology
// into retained trees, and materialization recomputes the tree commitment before
// exporting bytes so host-specific state or tampering cannot leak across builds.

#![forbid(unsafe_code)]

pub(crate) use ::wire::digest_encoder;
mod capture;
mod captured_source;
mod materialization;
mod portable_paths;
#[path = "staged_output_tree/staged_output_tree.rs"]
mod staged_output_tree;
#[cfg(test)]
mod tree_from_entries;

pub use capture::capture;
pub use captured_source::{
    BuildCanonicalSourceMetadataIdentity, BuildCapturedSourceInventory, CapturedBuildSourceInput,
    CapturedSourceEntry, CapturedSourceEntryKind, SourceSnapshotEntry, SourceSnapshotError,
    SourceSnapshotMetadata,
};
pub(crate) use staged_output_tree::BuildStagedOutputMaterializationError;
pub use staged_output_tree::{
    BuildStagedOutputEntryInput, BuildStagedOutputEntryKind, BuildStagedOutputTree,
    BuildStagedOutputTreeCommitment, PackageGeneratedSource, empty,
};
