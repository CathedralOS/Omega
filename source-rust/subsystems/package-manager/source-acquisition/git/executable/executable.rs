// Primary Git executable selection, launchability validation, and
// whole-resolution execution budgets.
//
// Before any package-controlled input is inspected, `selection` freezes one
// canonical host `git` executable outside all package-controlled roots and
// `validation` checks that it is directly launchable. `GitExecutor` binds that
// frozen selection to a `ResolverExecutionBackend` and enforces three
// whole-resolution ceilings across every child command: a fixed launch count
// (`maximum_launches`), a wall-clock deadline (`timeout`), and a cumulative
// captured-output byte budget (`captured_output_budget`). Each child launch
// claims one slot via `begin_launch` and receives a `GitCommandDeadline` that
// records whether `GIT_COMMAND_TIMEOUT` or the remaining whole-resolution
// budget capped the child so timeouts project to the right error variant.

// Scope boundary:
//
// We verify that the chosen binary is launchable and lives outside
// package-controlled roots, but we do not treat Unix ownership, writable mode
// bits, or set-id bits on a host-selected `git` binary as source admission
// proofs. Host binary integrity belongs to operator trust; command policy and
// sealed environments belong to `git_command`.

pub mod selection;
pub(crate) mod validation;

use self::selection::PrimaryGitSelection;
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::git::execution::ResolverExecutionBackend;
use crate::source_acquisition::git::git_command::duration_millis;
use crate::source_acquisition::git::request::GitExecutionTransport;
use crate::source_acquisition::limits::{
    GIT_COMMAND_TIMEOUT, GIT_FIXED_COMMAND_ALLOWANCE, GIT_RESOLUTION_TIMEOUT, LocalSourceLimits,
};
pub(crate) use bounded_process::BoundedCaptureBudget as GitCapturedOutputBudget;
use std::cell::Cell;
use std::path::PathBuf;
use std::time::{Duration, Instant};

#[cfg(all(test, unix))]
use std::path::Path;

#[derive(Debug, Clone, Copy)]
pub(crate) struct GitCommandDeadline {
    timeout: Duration, // Effective timeout for this single child launch.
    resolution_timeout: Option<Duration>, // `Some` when the whole-resolution deadline capped `timeout`.
}

impl GitCommandDeadline {
    pub(crate) fn new(remaining: Duration, resolution_timeout: Duration) -> Self {
        Self {
            timeout: GIT_COMMAND_TIMEOUT.min(remaining),
            resolution_timeout: (remaining <= GIT_COMMAND_TIMEOUT).then_some(resolution_timeout),
        }
    }

    pub(crate) fn duration(self) -> Duration {
        self.timeout
    }

    pub(crate) fn project_error(self, error: SourceResolveError) -> SourceResolveError {
        match (error, self.resolution_timeout) {
            (SourceResolveError::GitTimedOut { .. }, Some(timeout)) => {
                SourceResolveError::GitResolutionTimedOut {
                    timeout_millis: duration_millis(timeout),
                }
            }
            (error, _) => error,
        }
    }
}

#[derive(Debug)]
pub(crate) struct GitExecutor {
    pub(crate) execution_transport: GitExecutionTransport,
    pub(crate) started: Instant,
    pub(crate) timeout: Duration, // Whole-resolution wall-clock ceiling across all child launches.
    pub(crate) launches: Cell<usize>,
    pub(crate) captured_output_budget: GitCapturedOutputBudget, // Shared byte ceiling across all captured streams.
    pub(crate) maximum_launches: usize,
    pub(crate) execution_backend: ResolverExecutionBackend, // Frozen host `git` executable boundary.
}

impl GitExecutor {
    pub(crate) fn selected(
        primary_git: &PrimaryGitSelection,
        execution_transport: GitExecutionTransport,
        limits: LocalSourceLimits,
        package_controlled_roots: &[PathBuf],
    ) -> Result<Self, SourceResolveError> {
        Self::from_primary_git(
            primary_git,
            GIT_FIXED_COMMAND_ALLOWANCE,
            GIT_RESOLUTION_TIMEOUT,
            git_resolution_captured_output_ceiling(limits),
            execution_transport,
            package_controlled_roots,
        )
    }

    #[cfg(all(test, unix))]
    pub(crate) fn open(path: &Path) -> Result<Self, SourceResolveError> {
        Self::open_with_budget_for_transport(
            path,
            GIT_FIXED_COMMAND_ALLOWANCE,
            GIT_RESOLUTION_TIMEOUT,
            git_resolution_captured_output_ceiling(LocalSourceLimits::default()),
            GitExecutionTransport::File,
        )
    }

    #[cfg(all(test, unix))]
    pub(crate) fn open_with_budget(
        path: &Path,
        maximum_launches: usize,
        timeout: Duration,
    ) -> Result<Self, SourceResolveError> {
        Self::open_with_budget_for_transport(
            path,
            maximum_launches,
            timeout,
            git_resolution_captured_output_ceiling(LocalSourceLimits::default()),
            GitExecutionTransport::File,
        )
    }

    #[cfg(all(test, unix))]
    pub(crate) fn open_with_resource_budgets(
        path: &Path,
        maximum_launches: usize,
        timeout: Duration,
        captured_output_ceiling: u64,
    ) -> Result<Self, SourceResolveError> {
        Self::open_with_budget_for_transport(
            path,
            maximum_launches,
            timeout,
            captured_output_ceiling,
            GitExecutionTransport::File,
        )
    }

    #[cfg(all(test, unix))]
    pub(crate) fn open_with_budget_for_transport(
        path: &Path,
        maximum_launches: usize,
        timeout: Duration,
        captured_output_ceiling: u64,
        execution_transport: GitExecutionTransport,
    ) -> Result<Self, SourceResolveError> {
        let primary_git = PrimaryGitSelection::capture(Some(path), &[])?;
        Self::from_primary_git(
            &primary_git,
            maximum_launches,
            timeout,
            captured_output_ceiling,
            execution_transport,
            &[],
        )
    }

    fn from_primary_git(
        primary_git: &PrimaryGitSelection,
        maximum_launches: usize,
        timeout: Duration,
        captured_output_ceiling: u64,
        execution_transport: GitExecutionTransport,
        package_controlled_roots: &[PathBuf],
    ) -> Result<Self, SourceResolveError> {
        primary_git.verify_outside(package_controlled_roots)?;
        let execution_backend =
            ResolverExecutionBackend::open(primary_git.path(), package_controlled_roots).map_err(
                |error| SourceResolveError::GitExecutionBoundaryInvalid {
                    message: error.to_string(),
                },
            )?;
        Ok(Self {
            execution_transport,
            started: Instant::now(),
            timeout,
            launches: Cell::new(0),
            captured_output_budget: GitCapturedOutputBudget::new(captured_output_ceiling),
            maximum_launches,
            execution_backend,
        })
    }

    pub(crate) fn begin_launch(&self) -> Result<GitCommandDeadline, SourceResolveError> {
        let remaining = self.remaining_time()?;
        let launches = self.launches.get();
        if launches >= self.maximum_launches {
            return Err(SourceResolveError::GitResolutionCommandLimit {
                limit: self.maximum_launches,
            });
        }
        self.launches.set(launches + 1);
        Ok(GitCommandDeadline::new(remaining, self.timeout))
    }

    pub(crate) fn verify_budget(&self) -> Result<(), SourceResolveError> {
        self.remaining_time().map(|_| ())
    }

    pub(crate) fn remaining_time(&self) -> Result<Duration, SourceResolveError> {
        let elapsed = self.started.elapsed();
        if elapsed >= self.timeout {
            Err(SourceResolveError::GitResolutionTimedOut {
                timeout_millis: duration_millis(self.timeout),
            })
        } else {
            Ok(self.timeout - elapsed)
        }
    }
}

impl crate::source_acquisition::custody::lock::CacheLockBudget for GitExecutor {
    fn verify_cache_lock_budget(&self) -> Result<(), SourceResolveError> {
        self.verify_budget()
    }

    fn remaining_cache_lock_time(&self) -> Result<Duration, SourceResolveError> {
        self.remaining_time()
    }
}

pub(crate) fn git_resolution_captured_output_ceiling(limits: LocalSourceLimits) -> u64 {
    limits
        .max_bytes
        .saturating_add(crate::source_acquisition::limits::GIT_CAPTURED_OUTPUT_FIXED_ALLOWANCE)
        .min(crate::source_acquisition::limits::GIT_CAPTURED_OUTPUT_ABSOLUTE_LIMIT)
}

#[cfg(test)]
pub(crate) fn test_system_git_executor(
    transport: GitExecutionTransport,
) -> Result<GitExecutor, SourceResolveError> {
    let primary_git = PrimaryGitSelection::capture(None, &[])?;
    GitExecutor::selected(&primary_git, transport, LocalSourceLimits::default(), &[])
}
