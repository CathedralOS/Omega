//! Install a single raw tape. The seed is supplied separately by the runner.

// Support module for `publication`: atomically stages and installs an
// `AlphaTape` binary under the target build directory.

use native_artifact::AlphaTape;
use platform_custody::file_publication::{install_staged_files, stage_exact_bytes};
use std::path::{Path, PathBuf};

pub(super) fn publish_alpha_tape(tape: &AlphaTape, build_dir: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let path = build_dir.join(AlphaTape::FILE_NAME);
    let staged = [stage_exact_bytes(&path, tape.bytes(), false)?];
    install_staged_files(&staged)?;
    Ok(path)
}
