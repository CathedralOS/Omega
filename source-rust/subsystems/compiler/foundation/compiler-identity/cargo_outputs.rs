// Identifies Cargo output directories located inside the source tree so `build.rs` omits them from the compiler fingerprint.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::sync::Arc;

// A nonempty `--target-dir` has no `CACHEDIR.TAG` and Cargo does not export the
// CLI flag as an env var, so we fall back to the locked profile directory.
pub(crate) struct CargoOutputs<'a> {
    dedicated: Option<Arc<Path>>, // Configured `CARGO_TARGET_DIR` or `CACHEDIR.TAG` ancestor, never a package root.
    profile: Option<&'a Path>, // Active `<profile>` directory holding `.cargo-lock` above `build/`.
    target_root: Option<&'a Path>, // Shared target root derived from `profile` (stripping `<TARGET>` when cross-compiling).
}

impl<'a> CargoOutputs<'a> {
    pub(crate) fn new(
        output: &'a Path,
        configured: Option<PathBuf>,
        target: Option<&OsStr>,
    ) -> Self {
        let dedicated = configured
            .filter(|path| output.starts_with(path) && !path.join("Cargo.toml").is_file())
            .map(Arc::<Path>::from)
            .or_else(|| {
                output
                    .ancestors()
                    .find(|path| {
                        path.join("CACHEDIR.TAG").is_file() && !path.join("Cargo.toml").is_file()
                    })
                    .map(Arc::<Path>::from)
            });
        let profile = output
            .ancestors()
            .filter(|path| path.file_name() == Some(OsStr::new("build")))
            .filter_map(Path::parent)
            .find(|path| path.join(".cargo-lock").is_file());
        let target_root = profile.and_then(Path::parent).and_then(|parent| {
            if target.is_some() && parent.file_name() == target {
                parent.parent()
            } else {
                Some(parent)
            }
        });
        Self {
            dedicated,
            profile,
            target_root,
        }
    }

    pub(crate) fn contains(&self, path: &Path) -> bool {
        if self.dedicated.as_deref() == Some(path) || self.profile == Some(path) {
            return true;
        }
        let Some(relative) = self
            .target_root
            .and_then(|root| path.strip_prefix(root).ok())
        else {
            return false;
        };
        // An unmarked target may share a directory with authored inputs. Omit
        // Cargo's own runtime metadata and other locked profiles, keeping
        // source files beside them in the fingerprint.
        let mut components = relative.components();
        let depth_is_one_or_two = components.next().is_some() && {
            let _ = components.next();
            components.next().is_none()
        };
        relative == Path::new(".rustc_info.json")
            || depth_is_one_or_two
                && path.join(".cargo-lock").is_file()
                && path.join("build").is_dir()
    }
}
