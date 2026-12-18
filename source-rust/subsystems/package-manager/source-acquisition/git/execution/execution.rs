// Process custody for compiler-owned package-source resolution.
//
// We freeze one absolute, lexically canonical resolver executable path outside
// all package-controlled roots before any package input can influence command
// construction, checking both the authored path and its canonical target so a
// symlink in a host directory cannot redirect execution into a package tree.
// Each `ResolverExecutionPhase` is then prepared as a `BoundedProcessPrepared`
// invocation bound to one validated working root with fixed resource limits.

// Why we delegate child lifecycle and resource ceilings to `bounded-process`:
//
// Resolver execution needs the exact same process-group / Windows Job Object
// containment, descriptor hygiene, and CPU/memory/file ceilings as other
// bounded helper processes, while keeping executable custody and working-root
// separation specific to source-resolution phases (`TransportDiscovery`,
// `RepositoryInitialization`, `Fetch`, `RepositoryInspection`).

// Scope boundary:
//
// Nothing in this module produces canonical package evidence or sets Git `-c`
// flags; sealed Git command policy and error projection belong to
// `git_command`.

mod path_custody;
pub use path_custody::canonicalize_exclusion_root;

use bounded_process::BoundedProcessLimits;
use bounded_process::BoundedProcessPrepared;
use path_custody::{
    require_absolute, require_lexically_canonical_bounded_path, require_outside_roots,
    require_regular_file,
};
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolverExecutionPhase {
    TransportDiscovery, // Remote object-format and selector discovery through host Git.
    RepositoryInitialization, // Creation of a new local bare repository.
    Fetch,              // Fetch into an existing quarantine through host Git.
    RepositoryInspection, // Read-only object and tree inspection.
}

#[derive(Debug)]
pub struct ResolverExecutionBackend {
    executable: PathBuf, // Canonical absolute path verified outside all package-controlled roots.
}

impl ResolverExecutionBackend {
    pub fn open(executable: &Path, package_controlled_roots: &[PathBuf]) -> io::Result<Self> {
        require_absolute(executable, "resolver executable")?;
        require_lexically_canonical_bounded_path(executable, "resolver executable")?;
        require_outside_roots(executable, package_controlled_roots, "resolver executable")?;
        let canonical = executable.canonicalize().map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("cannot resolve resolver executable: {error}"),
            )
        })?;
        require_regular_file(&canonical, "resolver executable")?;
        if canonical != executable {
            require_lexically_canonical_bounded_path(&canonical, "resolver executable")?;
            require_outside_roots(&canonical, package_controlled_roots, "resolver executable")?;
        }
        Ok(Self {
            executable: canonical,
        })
    }

    pub fn executable(&self) -> &Path {
        &self.executable
    }

    /// ```compile_fail
    /// use source_acquisition::git::execution::{ResolverExecutionBackend, ResolverExecutionPhase};
    /// fn missing_root(backend: &ResolverExecutionBackend) {
    ///     backend.prepare(ResolverExecutionPhase::Fetch, None);
    /// }
    /// ```
    pub fn prepare(
        &self,
        phase: ResolverExecutionPhase,
        working_root: &Path,
    ) -> io::Result<BoundedProcessPrepared> {
        let root_name = match phase {
            ResolverExecutionPhase::RepositoryInitialization | ResolverExecutionPhase::Fetch => {
                "resolver mutable root"
            }
            ResolverExecutionPhase::RepositoryInspection => "resolver inspection read root",
            ResolverExecutionPhase::TransportDiscovery => "resolver discovery read root",
        };
        require_absolute(working_root, root_name)?;
        require_lexically_canonical_bounded_path(working_root, root_name)?;
        require_outside_roots(&self.executable, &[working_root], "resolver executable")?;
        let mut command = Command::new(&self.executable);
        command.current_dir(working_root);
        let mut prepared =
            BoundedProcessPrepared::new(command, resolver_process_limits(), "resolver")?;
        // Git creates the cache's repository files with the inherited umask,
        // and cache custody refuses group-writable entries.
        prepared.create_private_files();
        Ok(prepared)
    }
}

fn resolver_process_limits() -> BoundedProcessLimits {
    BoundedProcessLimits::new(
        120,                    // CPU seconds
        8 * 1024 * 1024 * 1024, // 8 GiB address space
        1024 * 1024 * 1024,     // 1 GiB file size
        256,                    // open files
        16,                     // active processes
        2 * 1024 * 1024 * 1024, // 2 GiB per-process memory
        4 * 1024 * 1024 * 1024, // 4 GiB aggregate memory
    )
}

#[cfg(test)]
mod tests;
