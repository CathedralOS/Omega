// Mechanism (Notes Last Updated: 2026-12-17)
//
// We own one invocation's private staging directory and aggregate Build
// resource grants (`PackageBuildSession`). Callers borrow the same session
// across review targets and passes without replenishing its grants. Every fresh
// Build attempt receives an explicitly sponsored empty subdirectory via
// `source_build_inputs`, and checked results retain immutable output custody
// after session disposal.
//
// The invocation ceilings bound retained compiler resources (deterministic
// Terminal work, BuildLog bytes, canonical filesystem operation attempts, live
// filesystem handles, live interpreter storage cells, live Text backing bytes,
// and retained result cells/bytes) without claiming to bound host CPU time or
// process memory. Fresh invocations choose Terminal measurement units
// explicitly so old tree-measured records remain distinct and cannot pay for
// new runs. A failed accounting commit during directory creation aborts the
// invocation so session disposal removes the private directory before any
// checked result can escape.

// Scope Boundary
//
// This module manages staging directory sponsorship, aggregate Build resource
// ceilings, source-binding storage (`bindings.rs`), and dependency-first
// scheduling order (`order.rs`). It does not execute Builds or interpret review
// policies; callers dispose the session via `dispose` so cleanup errors never
// mask a primary typed review failure.

use source_completion_accounting::SourceCompletionAccounting;
use std::process::id;
mod bindings;
mod order;
pub use bindings::PackageSourceBindings;
pub(crate) use order::dependency_first_package_order;

use crate::review::CompileResolvedPackageReviewsError;
use build_consent::filesystem_authority::FilesystemSponsor;
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity, TerminalStorageScheduleIdentity,
};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static PACKAGE_BUILD_SESSION_SEQUENCE: AtomicU64 = AtomicU64::new(0);

const PACKAGE_BUILD_WORK_CEILING: u64 = 100_000_000;
const PACKAGE_BUILD_LOG_CEILING: u64 = 16 * 1024 * 1024;
const PACKAGE_FILESYSTEM_ATTEMPT_CEILING: u64 = 65_536;
const PACKAGE_LIVE_FILESYSTEM_HANDLE_CEILING: u64 = 4_096;
const PACKAGE_LIVE_CELL_CEILING: u64 = 1_048_576;
const PACKAGE_LIVE_TEXT_BYTE_CEILING: u64 = 64 * 1024 * 1024;
const PACKAGE_RESULT_CELL_CEILING: u64 = 1_048_576;
const PACKAGE_RESULT_TEXT_BYTE_CEILING: u64 = 64 * 1024 * 1024;

pub struct PackageBuildSession {
    root: PathBuf, // Canonical private staging root under the caller's build workspace.
    filesystem_sponsor: FilesystemSponsor,
    evaluation_sponsor: BuildEvaluationSponsor, // Shared across all Build activations in this invocation; never replenished.
    next_occurrence: u64, // Monotonic suffix for per-activation empty staging directories.
    active: bool, // Cleared by `close`; checked before creating new directories and on `Drop`.
    source_completion_accounting: SourceCompletionAccounting,
}

impl std::fmt::Debug for PackageBuildSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PackageBuildSession")
            .field("root", &self.root)
            .field("active", &self.active)
            .finish_non_exhaustive()
    }
}

impl PackageBuildSession {
    pub fn create(build_workspace: &Path) -> Result<Self, CompileResolvedPackageReviewsError> {
        fs::create_dir_all(build_workspace)
            .map_err(|error| staging_create(build_workspace.to_path_buf(), error))?;
        let canonical_workspace = fs::canonicalize(build_workspace)
            .map_err(|error| staging_create(build_workspace.to_path_buf(), error))?;

        for _ in 0..128 {
            let sequence = PACKAGE_BUILD_SESSION_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let root =
                canonical_workspace.join(format!(".omega-package-build-{}-{sequence}", id()));
            match FilesystemSponsor::create_private(
                &root,
                build_consent::filesystem_authority::FilesystemSponsorLimits::COMPILER_DEFAULT,
            ) {
                Ok(filesystem_sponsor) => {
                    let canonical_root = filesystem_sponsor
                        .session_root()
                        .map_err(|error| staging_sponsor(root.clone(), error))?;
                    let evaluation_limits = BuildEvaluationSponsorLimits::new(
                        PACKAGE_BUILD_WORK_CEILING,
                        PACKAGE_BUILD_LOG_CEILING,
                        PACKAGE_FILESYSTEM_ATTEMPT_CEILING,
                        PACKAGE_LIVE_FILESYSTEM_HANDLE_CEILING,
                        PACKAGE_LIVE_CELL_CEILING,
                        PACKAGE_LIVE_TEXT_BYTE_CEILING,
                        PACKAGE_RESULT_CELL_CEILING,
                        PACKAGE_RESULT_TEXT_BYTE_CEILING,
                    )
                    .expect("package build ceilings are nonzero");
                    let evaluation_sponsor = BuildEvaluationSponsor::new_with_measurement(
                        evaluation_limits,
                        EvaluationMeasurementIdentity::TerminalPsi {
                            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
                        },
                    )
                    .map_err(|error| staging_create(root.clone(), io::Error::other(error)))?;
                    return Ok(Self {
                        root: canonical_root,
                        filesystem_sponsor,
                        evaluation_sponsor,
                        next_occurrence: 0,
                        active: true,
                        source_completion_accounting: Default::default(),
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    return Err(staging_create(root, error));
                }
            }
        }

        Err(staging_create(
            canonical_workspace,
            io::Error::new(
                io::ErrorKind::AlreadyExists,
                "could not reserve a unique package build session after 128 attempts",
            ),
        ))
    }

    /// Reserve a unique staging occurrence path under this session without
    /// touching the filesystem yet, allowing worker threads to create the
    /// sponsored empty directory in parallel.
    pub(crate) fn reserve_build_occurrence(
        &mut self,
    ) -> Result<ReservedBuildOccurrence, CompileResolvedPackageReviewsError> {
        self.require_open()?;
        let sequence = self.next_occurrence;
        self.next_occurrence = sequence.checked_add(1).ok_or_else(|| {
            staging_create(
                self.root.clone(),
                io::Error::other("package build occurrence sequence exhausted"),
            )
        })?;
        let directory = self
            .root
            .join("source")
            .with_extension(sequence.to_string());
        Ok(ReservedBuildOccurrence {
            directory,
            filesystem_sponsor: self.filesystem_sponsor.clone(),
            evaluation_sponsor: self.evaluation_sponsor.clone(),
        })
    }

    /// Clone this session's sponsor handles into a thread-safe reserver that
    /// allocates strictly disjoint `speculative.<seq>` paths so speculative
    /// pre-execution can overlap with live successor Build execution.
    pub(crate) fn spawn_speculative_reserver(
        &self,
    ) -> Result<SpeculativeOccurrenceReserver, CompileResolvedPackageReviewsError> {
        self.require_open()?;
        Ok(SpeculativeOccurrenceReserver {
            root: self.root.clone(),
            filesystem_sponsor: self.filesystem_sponsor.clone(),
            evaluation_sponsor: self.evaluation_sponsor.clone(),
            next_sequence: AtomicU64::new(0),
        })
    }

    /// Run an acquired Build under this command's retained resource grants.
    pub fn source_build_inputs(
        &mut self,
        profile: target::TargetProfile,
        snapshot: Option<package_compilation::BuildSnapshotRequest>,
        dependency_activation: bool,
    ) -> Result<package_compilation::BuildExecutionInputs, CompileResolvedPackageReviewsError> {
        self.reserve_build_occurrence()?
            .materialize_source_build_inputs(profile, snapshot, dependency_activation)
    }

    pub(crate) fn require_open(&self) -> Result<(), CompileResolvedPackageReviewsError> {
        if self.active {
            return Ok(());
        }
        Err(staging_create(
            self.root.clone(),
            io::Error::other("package build invocation is already closed"),
        ))
    }

    /// Retain actual occurrences before a coordinator drops its source/result.
    /// Shared histories join once; independent invocations remain separate costs.
    pub fn record_source_completion(&mut self, accounting: SourceCompletionAccounting) {
        self.source_completion_accounting.append(accounting);
    }

    pub fn source_completion_accounting(&self) -> &SourceCompletionAccounting {
        &self.source_completion_accounting
    }

    pub fn close(&mut self) -> Result<(), CompileResolvedPackageReviewsError> {
        if !self.active {
            return Ok(());
        }
        self.filesystem_sponsor
            .dispose_private_staging()
            .map_err(|error| {
                CompileResolvedPackageReviewsError::new(
                    crate::review::CompileResolvedPackageReviewCause::BuildStagingCleanup {
                        path: self.root.clone(),
                        error: std::sync::Arc::new(error),
                    },
                )
                .with_source_completion_accounting(self.source_completion_accounting.clone())
            })?;
        self.active = false;
        Ok(())
    }

    pub fn dispose<T, Error>(mut self, result: Result<T, Error>) -> Result<T, Error>
    where
        Error: std::fmt::Display + From<CompileResolvedPackageReviewsError>,
    {
        let cleanup = self.close();
        match result {
            // Cleanup must not replace the primary typed cause, pending consent
            // or its retained evaluation history with a diagnostic string.
            Err(error) => Err(error),
            Ok(value) => cleanup.map(|()| value).map_err(Error::from),
        }
    }
}

impl Drop for PackageBuildSession {
    fn drop(&mut self) {
        if self.active {
            let _ = self.filesystem_sponsor.dispose_private_staging();
        }
    }
}

fn staging_create(path: PathBuf, error: io::Error) -> CompileResolvedPackageReviewsError {
    CompileResolvedPackageReviewsError::new(
        crate::review::CompileResolvedPackageReviewCause::BuildStagingCreate { path, error },
    )
}

fn staging_sponsor(
    path: PathBuf,
    error: build_consent::filesystem_authority::FilesystemSponsorError,
) -> CompileResolvedPackageReviewsError {
    CompileResolvedPackageReviewsError::new(
        crate::review::CompileResolvedPackageReviewCause::BuildStagingSponsor { path, error },
    )
}

/// Reserved per-Build staging directory slot whose sponsored directory creation
/// can execute concurrently on worker threads under the session's shared grants.
pub(crate) struct SpeculativeOccurrenceReserver {
    root: PathBuf,
    filesystem_sponsor: FilesystemSponsor,
    evaluation_sponsor: BuildEvaluationSponsor,
    next_sequence: AtomicU64,
}

impl SpeculativeOccurrenceReserver {
    pub(crate) fn reserve(
        &self,
    ) -> Result<ReservedBuildOccurrence, CompileResolvedPackageReviewsError> {
        let sequence = self.next_sequence.fetch_add(1, Ordering::Relaxed);
        let directory = self
            .root
            .join("speculative")
            .with_extension(sequence.to_string());
        Ok(ReservedBuildOccurrence {
            directory,
            filesystem_sponsor: self.filesystem_sponsor.clone(),
            evaluation_sponsor: self.evaluation_sponsor.clone(),
        })
    }
}

pub(crate) struct ReservedBuildOccurrence {
    directory: PathBuf,
    filesystem_sponsor: FilesystemSponsor,
    evaluation_sponsor: BuildEvaluationSponsor,
}

impl ReservedBuildOccurrence {
    pub(crate) fn materialize_source_build_inputs(
        self,
        profile: target::TargetProfile,
        snapshot: Option<package_compilation::BuildSnapshotRequest>,
        dependency_activation: bool,
    ) -> Result<package_compilation::BuildExecutionInputs, CompileResolvedPackageReviewsError> {
        // Reserve a unique sponsored path without eagerly creating an empty directory on disk;
        // `BuildMachineFilesystemScope::admit_write_roots` materializes and accounts for the
        // directory through `self.filesystem_sponsor` if this activation starts filesystem work.
        let sponsor_error = |error| staging_sponsor(self.directory.clone(), error);
        let _ = self
            .filesystem_sponsor
            .bind_path(&self.directory)
            .map_err(sponsor_error)?;
        Ok(package_compilation::BuildExecutionInputs {
            diagnostic_output_bytes: Some(PACKAGE_BUILD_LOG_CEILING),
            profile: Some(profile),
            directory: Some(self.directory),
            filesystem_sponsor: Some(self.filesystem_sponsor),
            evaluation_sponsor: Some(self.evaluation_sponsor),
            snapshot: Some(snapshot.unwrap_or_else(|| {
                package_compilation::BuildSnapshotRequest::for_activation(dependency_activation)
            })),
            dependency_activation,
            ..Default::default()
        })
    }
}

#[cfg(test)]
mod build_occurrence_reservation_tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn reserved_occurrences_materialize_unique_sponsored_directories_in_parallel() {
        let workspace = TemporaryDirectory::create("reserved-build-occurrences", false).unwrap();
        let mut session = PackageBuildSession::create(workspace.path()).unwrap();
        let reservations: Vec<ReservedBuildOccurrence> = (0..8)
            .map(|_| session.reserve_build_occurrence().unwrap())
            .collect();
        let mut created_directories: Vec<PathBuf> = std::thread::scope(|scope| {
            let handles: Vec<_> = reservations
                .into_iter()
                .map(|reservation| {
                    scope.spawn(move || {
                        let inputs = reservation
                            .materialize_source_build_inputs(
                                target::TargetProfile::LinuxX64,
                                None,
                                true,
                            )
                            .unwrap();
                        inputs.directory.unwrap()
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .collect()
        });
        for directory in &created_directories {
            assert!(directory.starts_with(&session.root));
            assert!(!directory.exists());
            assert!(session.filesystem_sponsor.bind_path(directory).is_ok());
        }
        created_directories.sort();
        created_directories.dedup();
        assert_eq!(created_directories.len(), 8);
        session
            .dispose::<(), CompileResolvedPackageReviewsError>(Ok(()))
            .unwrap();
    }
}
