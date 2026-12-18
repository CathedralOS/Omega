//! The immutable trees that local and Git acquisition supply to package compilation.

mod filesystem;
pub mod read_accounting;
pub mod reads;
mod tree;

pub use filesystem::SourceFileSystem;
pub use tree::{CapturedSourceNode, CapturedSourceTree};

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
