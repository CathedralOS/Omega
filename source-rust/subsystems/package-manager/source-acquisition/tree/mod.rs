// We traverse source trees under capability-rooted no-follow handles and derive
// their canonical content identity (`ResolvedSourceTree` / `ResolvedLocalSource`).
//
// `capture` performs bounded, drift-checked traversal under `SourceTreePolicy`,
// `filesystem` provides the underlying capability-relative directory and file
// primitives, `identity` computes the `omega-source-tree-v4` domain digest, and
// `resolved_tree` defines the source-neutral tree and entry records shared by
// local and Git acquisition.

// Local working directories and materialized cache snapshots must hash to the
// exact same content identity across platforms. We therefore hash only sorted
// `/`-separated relative path bytes, normalized directory modes (`0555`), file
// executable bits and contents, and raw symlink target bytes, keeping host
// device/inode/ctime/mtime observations strictly inside the capture drift guard.

// Module map:
// - Bounded no-follow traversal and drift sweeps: `capture`
// - Capability-relative open/read and drift comparison: `filesystem`
// - Canonical `omega-source-tree-v4` hashing: `identity`
// - Resolved tree and verified entry records: `resolved_tree`

#[path = "capture/capture.rs"]
pub(crate) mod capture;
pub(crate) mod filesystem;
pub(crate) mod identity;
mod resolved_tree;

pub(crate) use resolved_tree::ResolvedSourceTree;
pub use resolved_tree::{
    ResolvedLocalSource, VerifiedPackageSourceEntry, VerifiedPackageSourceEntryKind,
};
