// We hold immutable in-memory source snapshots (`CapturedSourceTree`) and mount
// them under canonical absolute roots (`SourceFileSystem`) so package
// compilation reads captured bytes instead of re-reading the live filesystem.
// `reads` shares invocation-scoped file observations across overlapping local
// captures (re-verifying file identity and metadata before reuse), and
// `read_accounting` counts physical disk reads for diagnostics and tests.
//
// We intentionally stop at representing and routing already-captured trees;
// walking live directories, enforcing filesystem custody, and fetching Git
// revisions belong to `tree`, `custody`, and `git`.

mod filesystem;
pub mod read_accounting;
pub mod reads;
mod tree;

pub use crate::source_acquisition::tree::capture::workspace_arena::{
    canonicalize_in_workspace, verify_current_workspace_tree, with_workspace_tree_or_current,
};
pub use filesystem::SourceFileSystem;
pub use platform_custody::source_slab::{SlabBytes, SlabStr};
pub use tree::{CapturedSourceNode, CapturedSourceTree, VerifiedContentDigest};

/// Whether a local package's capture leaves out the root entry `name`: its
/// `.git` metadata, its `omega.lock` control file and its `build/` output
/// directory. A containing package's capture still holds those entries of a
/// nested package, so comparing the two captures must set them aside.
pub fn local_package_root_excludes(name: &std::ffi::OsStr) -> bool {
    crate::source_acquisition::tree::capture::excluded_from_capture(
        crate::source_acquisition::tree::capture::SourceTreePolicy::LocalPackage,
        std::path::Path::new(""),
        name,
    )
}

#[cfg(test)]
mod tests;
