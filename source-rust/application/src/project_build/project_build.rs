// Project build runner shared by the `omega` CLI and Rust release callers.
//
// `execute_project_build` drives the full lifecycle for both entry points:
// resolve target profiles, acquire
// per-target leases on shared output directories. Checks and Psi exports
// use private scratch space unless `--build-dir` was pinned. Pin Build
// program bindings, open check subjects or products via `package_manager`,
// deduplicate `ProductStage` preparation across targets (`preparation.rs`),
// compile each target, settle dependency Build rechecks ahead of Product errors,
// optionally save a shared portable `.psi` artifact, and release leases on
// teardown. `build_project` wraps this with `CollectingObserver` inside
// `worker_budget::within_budget` for Rust callers; the CLI supplies its own
// streaming `BuildObserver`.

// Scope boundary: this module owns build orchestration and publication
// guarantees, not CLI presentation. Release callers receive `Ok(BuiltProject)`
// only after every target succeeds, rechecks settle, and staged outputs commit
// (`wiki/spec/build/declarations.md#releases-with-independent-products`);
// terminal formatting, exit-code mapping, and interactive review prompts live
// in `commands::compile`.

mod memory;
mod preparation;

use artifacts::compile_timings::CompileTimings;
use compiler::stage_validators::{
    NativeValidationError, StageValidationRow, StageValidatorRequest,
};
use compiler::{Artifact, CompileRequest, CompilerRequestOutcome};
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use package_compilation::BuildSourceCaptureRequest;
use package_compilation::build_execution::{
    BuildNetworkInvocation, BuildProgramInvocation, BuildSnapshotRequest, RetainedBuildOutputs,
};
use package_compilation::optimization_requests::{
    OptimizationReportRequest, OptimizationSelections,
};
use platform_custody::directory_mappings::DirectoryMappings;
use preparation::{PreparedProduct, PreparedTarget};
use product_publication::CompletedProduct;
use project_build::{DeclarationUsageAdvisories, FileImportAdvisories, PlannedProduct};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use target::TargetProfile;

/// Requested deployment targets for a project build.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum TargetSelection {
    /// Build for the current host's target profile.
    #[default]
    Host,
    /// Build for one explicit target profile.
    Single(TargetProfile),
    /// Build for an ordered set of explicit target profiles (duplicates removed).
    Batch(Vec<TargetProfile>),
    /// Resolve caller-supplied target names (empty selects the host default).
    Named(Vec<String>),
}

/// Output mode for one project-build request.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ProjectBuildMode {
    /// Produce the project's normal outputs (native executable, checked package,
    /// or finished outputs for an artifact-only build).
    #[default]
    Build,
    /// Check sources without writing build outputs.
    Check { floor_only: bool, verify: bool },
    /// Publish a portable `.psi` artifact at `path`.
    EmitPsi {
        path: PathBuf,
        max_bytes: Option<u64>,
        /// Skip the prior product and the trailing Section 6 ledger for a one-shot script.
        omit_proof_certificates: bool,
    },
}

/// Inputs for one ordinary project-build operation.
#[derive(Clone)]
pub struct ProjectBuildRequest {
    pub root_path: PathBuf,
    pub staged_build: bool,
    pub build_dir: Option<PathBuf>,
    pub targets: TargetSelection,
    pub mode: ProjectBuildMode,
    pub offline: bool,
    pub compare_tests: bool,
    /// Optional work limit per interpreted test. Native execution keeps its own limits.
    pub test_psi_work_budget: Option<std::num::NonZeroU64>,
    pub test_selection: Option<compiler::TestSelection>,
    pub programs: BuildProgramInvocation,
    pub network: BuildNetworkInvocation,
    pub profile_name: Option<String>,
    pub build_arguments: Vec<String>,
    pub build_inputs: Option<BuildSourceCaptureRequest>,
    pub build_directories: DirectoryMappings,
    pub stage_validators: StageValidatorRequest,
    pub installation_assumptions: Vec<InstallationEnvironmentAssumption>,
    pub stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy,
}

impl ProjectBuildRequest {
    /// Start an ordinary build request for `root_path` on the host target.
    pub fn new(root_path: impl Into<PathBuf>) -> Self {
        Self {
            root_path: root_path.into(),
            staged_build: false,
            build_dir: None,
            targets: TargetSelection::Host,
            mode: ProjectBuildMode::Build,
            offline: false,
            compare_tests: false,
            test_psi_work_budget: None,
            test_selection: None,
            programs: BuildProgramInvocation::default(),
            network: BuildNetworkInvocation::Offline,
            profile_name: None,
            build_arguments: Vec::new(),
            build_inputs: None,
            build_directories: DirectoryMappings::default(),
            stage_validators: StageValidatorRequest::default(),
            installation_assumptions: Vec::new(),
            stdlib_reuse: package_compilation::stdlib_bundle::StdlibReusePolicy::Enabled,
        }
    }

    /// Evaluate the project through the staged Build entry (matching `omega build`).
    pub fn staged_build(mut self, staged: bool) -> Self {
        self.staged_build = staged;
        self
    }

    /// Publish committed outputs under `directory`.
    pub fn build_dir(mut self, directory: impl Into<PathBuf>) -> Self {
        self.build_dir = Some(directory.into());
        self
    }

    /// Build for one explicit target profile.
    pub fn target(mut self, profile: TargetProfile) -> Self {
        self.targets = TargetSelection::Single(profile);
        self
    }

    /// Build for multiple explicit target profiles.
    pub fn targets(mut self, profiles: impl IntoIterator<Item = TargetProfile>) -> Self {
        self.targets = TargetSelection::Batch(profiles.into_iter().collect());
        self
    }

    /// Disable network downloads for package sources during this build.
    pub fn offline(mut self, offline: bool) -> Self {
        self.offline = offline;
        self
    }

    /// Check sources without publishing build outputs.
    pub fn check_only(mut self, floor_only: bool) -> Self {
        self.mode = ProjectBuildMode::Check {
            floor_only,
            verify: false,
        };
        self
    }

    /// Emit a portable `.psi` artifact at `path`.
    pub fn emit_psi(mut self, path: impl Into<PathBuf>, max_bytes: Option<u64>) -> Self {
        self.mode = ProjectBuildMode::EmitPsi {
            path: path.into(),
            max_bytes,
            omit_proof_certificates: false,
        };
        self
    }

    /// Pass explicit runtime directory mappings to the root Build.
    pub fn build_directories(mut self, directories: DirectoryMappings) -> Self {
        self.build_directories = directories;
        self
    }

    /// Restrict the root source capture to explicit build inputs.
    pub fn build_inputs(mut self, inputs: BuildSourceCaptureRequest) -> Self {
        self.build_inputs = Some(inputs);
        self
    }

    /// Pass explicit program launch permissions to the root Build.
    pub fn programs(mut self, programs: BuildProgramInvocation) -> Self {
        self.programs = programs;
        self
    }

    /// Pass explicit network permissions to the root Build.
    pub fn network(mut self, network: BuildNetworkInvocation) -> Self {
        self.network = network;
        self
    }

    /// Control whether shipped stdlib `.psi` artifacts may be reused during this build.
    pub fn stdlib_reuse(
        mut self,
        policy: package_compilation::stdlib_bundle::StdlibReusePolicy,
    ) -> Self {
        self.stdlib_reuse = policy;
        self
    }

    pub(super) fn effective_stdlib_reuse(
        &self,
    ) -> package_compilation::stdlib_bundle::StdlibReusePolicy {
        if matches!(
            self.mode,
            ProjectBuildMode::Check { verify: true, .. }
                | ProjectBuildMode::Check {
                    floor_only: true,
                    ..
                }
        ) {
            package_compilation::stdlib_bundle::StdlibReusePolicy::Disabled
        } else {
            self.stdlib_reuse
        }
    }
}

/// What kind of product a target build committed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommittedProductKind {
    NativeExecutable,
    BuildOutputs,
    Psi,
    Package,
    Check,
}

impl CommittedProductKind {
    pub const fn report_label(self) -> &'static str {
        match self {
            Self::NativeExecutable => "native artifact",
            Self::BuildOutputs => "build outputs",
            Self::Psi => "Psi",
            Self::Package => "package",
            Self::Check => "check",
        }
    }
}

/// Summary of one dependency package validated during a target build.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedDependencySummary {
    pub package_name: String,
    pub purpose: &'static str,
    pub target_name: &'static str,
}

/// One target's committed output from a successful project build.
///
/// Constructed only after compilation, dependency Build rechecks, and staged
/// artifact publication have all succeeded.
#[derive(Clone, Debug)]
pub struct CommittedTarget {
    pub profile: TargetProfile,
    pub kind: CommittedProductKind,
    pub output_directory: PathBuf,
    pub executable_path: Option<PathBuf>,
    pub macos_package_path: Option<PathBuf>,
    pub completed_outputs_dir: Option<PathBuf>,
    pub psi_manifest: Option<String>,
    pub psi_output_path: Option<PathBuf>,
    pub file_count: usize,
    pub wrote_output: bool,
    pub test_roster: Vec<String>,
    pub validations: Vec<StageValidationRow>,
    pub optimization_report: Option<String>,
    pub validated_dependencies: Vec<ValidatedDependencySummary>,
    pub process_evidence: String,
}

/// Committed outputs from a successful project build.
///
/// [`build_project`] returns this only when preparation, Build checks,
/// compilation, rechecks, and publication succeed for every target.
#[derive(Clone, Debug)]
pub struct BuiltProject {
    pub root_path: PathBuf,
    pub targets: Vec<CommittedTarget>,
    pub psi_manifest: Option<String>,
}

impl BuiltProject {
    /// Return the committed output for `profile`, if built.
    pub fn target(&self, profile: TargetProfile) -> Option<&CommittedTarget> {
        self.targets.iter().find(|target| target.profile == profile)
    }

    /// Return the single committed target when exactly one target was built.
    pub fn single_target(&self) -> Option<&CommittedTarget> {
        match self.targets.as_slice() {
            [only] => Some(only),
            _ => None,
        }
    }
}

/// Failure from one target within a project build.
#[derive(Debug)]
pub struct TargetBuildFailure {
    pub profile: TargetProfile,
    pub error: NativeValidationError,
}

/// Failure from a project build, returned before callers see uncommitted outputs.
#[derive(Debug)]
pub struct ProjectBuildFailure {
    pub root_path: PathBuf,
    pub outcome: CompilerRequestOutcome,
    pub preparation_diagnostics: Vec<Diagnostic>,
    pub target_failures: Vec<TargetBuildFailure>,
}

impl ProjectBuildFailure {
    /// Stream every diagnostic or validation error reported by the failed build.
    fn write_diagnostics(&self, formatter: &mut impl std::fmt::Write) -> std::fmt::Result {
        let mut wrote_any = false;
        if !self.preparation_diagnostics.is_empty() {
            diagnostics::write_diagnostics(formatter, &self.preparation_diagnostics)?;
            wrote_any = true;
        }
        for failure in &self.target_failures {
            if wrote_any {
                formatter.write_char('\n')?;
            }
            writeln!(formatter, "target {}:", failure.profile.target_name())?;
            match &failure.error {
                NativeValidationError::Compilation(rows) => {
                    diagnostics::write_diagnostics(formatter, rows)?;
                }
                NativeValidationError::Unavailable(row) => {
                    diagnostics::write_diagnostics(formatter, std::slice::from_ref(row))?;
                }
                NativeValidationError::Failed(rows) => {
                    for row in rows {
                        writeln!(formatter, "{row}")?;
                    }
                }
            }
            wrote_any = true;
        }
        Ok(())
    }

    /// Format every diagnostic or validation error reported by the failed build.
    pub fn format_diagnostics(&self) -> String {
        let mut message = String::new();
        let _ = self.write_diagnostics(&mut message);
        message
    }
}

impl std::fmt::Display for ProjectBuildFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "project build failed for {}: ",
            self.root_path.display()
        )?;
        self.write_diagnostics(formatter)
    }
}

impl std::error::Error for ProjectBuildFailure {}

/// Execution controls used by the CLI adapter and lower-level callers.
#[derive(Clone, Copy, Debug, Default)]
pub struct ExecutionOptions {
    pub timings: bool,
    pub capture_process_evidence: bool, // Computes exit-site and float-realization reports; off for ordinary builds.
    pub log_check_subjects_to_stderr: bool,
}

/// Result of [`execute_project_build`], including the combined exit outcome.
pub struct ProjectExecutionSummary {
    pub outcome: CompilerRequestOutcome,
    pub file_imports: FileImportAdvisories,
    pub declaration_usage: DeclarationUsageAdvisories,
}

/// Callbacks invoked in deterministic order during a project build.
///
/// The CLI uses this to stream target reports, timings, and diagnostics
/// without duplicating preparation, validation, or publication.
pub trait BuildObserver {
    fn record_timeline<T>(&mut self, _label: &'static str, work: impl FnOnce() -> T) -> T {
        work()
    }

    /// Close the interval since the last timed operation, including observer
    /// callbacks that cannot borrow the observer inside record_timeline.
    fn finish_interval(&mut self, _label: &'static str) {}

    fn on_subject_start(&mut self, _root: &Path) {}

    fn on_disabled_default_optimizations(&mut self, _disabled: &OptimizationSelections) {}

    fn on_test_plan_rows(&mut self, _rows: &[String]) {}

    fn on_phase_timings(&mut self, _scope: &str, _timings: &CompileTimings) {}

    fn on_published_psi(
        &mut self,
        _scope: &str,
        _artifact: &terminal_codec::CanonicalTerminalArtifact,
    ) {
    }

    fn on_proof_reuse_summary(
        &mut self,
        _scope: &str,
        _reused_machines: usize,
        _verified_certificates: usize,
    ) {
    }

    fn on_target_advisories(&mut self, _advisories: &[Diagnostic]) {}

    fn on_target_start(&mut self, _profile: TargetProfile, _batch: bool) {}

    fn on_target_complete(&mut self, _root: &Path, _target: CommittedTarget, _batch: bool) {}

    fn on_target_failed(
        &mut self,
        _profile: TargetProfile,
        _error: NativeValidationError,
        _batch: bool,
    ) {
    }

    fn on_psi_saved(&mut self, _profiles: &[TargetProfile], _identity: &str, _path: &Path) {}

    fn on_batch_failures(&mut self, _total_targets: usize, _failed_targets: &[&'static str]) {}

    fn on_preparation_failed(&mut self, _diagnostics: &[Diagnostic]) {}
}

/// Build the snapshot request shared by Build and Product from optional
/// explicit build inputs and runtime directory mappings.
pub fn build_snapshot(
    capture: Option<BuildSourceCaptureRequest>,
    directories: DirectoryMappings,
) -> Option<BuildSnapshotRequest> {
    build_snapshot_with_invocation(capture, directories, None, Vec::new())
}

pub fn build_snapshot_with_invocation(
    capture: Option<BuildSourceCaptureRequest>,
    directories: DirectoryMappings,
    profile_name: Option<String>,
    arguments: Vec<String>,
) -> Option<BuildSnapshotRequest> {
    let snapshot = match capture {
        Some(selection) => BuildSnapshotRequest::scoped(Vec::new(), selection),
        None if directories.is_empty() && arguments.is_empty() && profile_name.is_none() => {
            return None;
        }
        None => BuildSnapshotRequest::for_activation(false),
    };
    Some(
        snapshot
            .with_directories(directories)
            .with_invocation(profile_name, arguments),
    )
}

/// Opens explicitly supplied `.psi` artifact paths via zero-copy `mmap` and
/// returns verified [`MappedProofLedger`] handles matching the active compiler.
/// Missing, damaged, unsupported, or foreign-compiler files fail closed and
/// are omitted. Never consults implicit disk caches.
pub fn open_verified_proof_ledgers_from_paths(
    paths: &[impl AsRef<Path>],
) -> Vec<std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>> {
    let compiler_id = compiler_identity::compiler_identity();
    paths
        .iter()
        .filter_map(|path| {
            let mapped = terminal_codec::MappedPsiFile::open(path.as_ref()).ok()?;
            terminal_codec::CanonicalTerminalArtifact::open_verified_proof_ledger(
                std::sync::Arc::new(mapped),
                compiler_id,
                None,
            )
        })
        .collect()
}

#[cfg(test)]
/// Extracts verified [`MappedProofLedger`] handles from explicitly supplied
/// [`CanonicalTerminalArtifact`]s (such as authorized `ComponentSuppliers`
/// publications) matching the active compiler.
fn verified_proof_ledgers_from_artifacts<'artifact>(
    artifacts: impl IntoIterator<Item = &'artifact terminal_codec::CanonicalTerminalArtifact>,
) -> Vec<std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>> {
    let compiler_id = compiler_identity::compiler_identity();
    artifacts
        .into_iter()
        .filter_map(|artifact| artifact.verified_proof_ledger(compiler_id))
        .collect()
}

/// Run a project build for a release caller.
///
/// Resolves and reviews packages, validates the Build, selects targets,
/// compiles products, settles dependency rechecks, and publishes staged outputs.
/// Returns `Ok(BuiltProject)` only when every target succeeds; otherwise returns
/// `Err(ProjectBuildFailure)` with the build's diagnostics.
pub fn build_project(request: &ProjectBuildRequest) -> Result<BuiltProject, ProjectBuildFailure> {
    let owned = request.clone();
    worker_budget::within_budget(move || {
        let mut collector = CollectingObserver::default();
        let summary = execute_project_build(&owned, &ExecutionOptions::default(), &mut collector);
        if summary.outcome == CompilerRequestOutcome::Complete
            && collector.preparation_diagnostics.is_empty()
            && collector.target_failures.is_empty()
        {
            Ok(BuiltProject {
                root_path: owned.root_path,
                targets: collector.targets,
                psi_manifest: collector.psi_manifest,
            })
        } else {
            Err(ProjectBuildFailure {
                root_path: owned.root_path,
                outcome: summary.outcome,
                preparation_diagnostics: collector.preparation_diagnostics,
                target_failures: collector.target_failures,
            })
        }
    })
}

/// Shared execution core used by both [`build_project`] and the `omega` CLI.
pub fn execute_project_build(
    request: &ProjectBuildRequest,
    options: &ExecutionOptions,
    observer: &mut impl BuildObserver,
) -> ProjectExecutionSummary {
    execute_project_build_with_proof_ledgers(request, options, &[], observer)
}

/// Shared execution core with explicitly supplied verified `.psi` dependency
/// proof ledgers for kernel-checked workspace-wide Tier 6A certificate reuse.
pub fn execute_project_build_with_proof_ledgers(
    request: &ProjectBuildRequest,
    options: &ExecutionOptions,
    dependency_ledgers: &[std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>],
    observer: &mut impl BuildObserver,
) -> ProjectExecutionSummary {
    let mut file_imports = FileImportAdvisories::default();
    let mut declaration_usage = DeclarationUsageAdvisories::default();
    let result = execute_targets(
        request,
        options,
        dependency_ledgers,
        observer,
        &mut file_imports,
        &mut declaration_usage,
    );
    match result {
        Ok(refusals) => ProjectExecutionSummary {
            outcome: batch_outcome(refusals),
            file_imports,
            declaration_usage,
        },
        Err(diagnostics) => {
            observer.on_preparation_failed(&diagnostics);
            ProjectExecutionSummary {
                outcome: CompilerRequestOutcome::of_refusal(&diagnostics),
                file_imports,
                declaration_usage,
            }
        }
    }
}

/// Combine target outcomes so compiler defects outrank source errors and
/// incomplete provisions.
pub fn batch_outcome(
    outcomes: impl IntoIterator<Item = CompilerRequestOutcome>,
) -> CompilerRequestOutcome {
    use CompilerRequestOutcome::{Complete, Incomplete, InternalFailure, Reject};
    outcomes
        .into_iter()
        .fold(Complete, |combined, outcome| match (combined, outcome) {
            (InternalFailure, _) | (_, InternalFailure) => InternalFailure,
            (Reject, _) | (_, Reject) => Reject,
            (Incomplete(_), _) => combined,
            (Complete, _) => outcome,
        })
}

#[derive(Default)]
struct CollectingObserver {
    targets: Vec<CommittedTarget>,
    psi_manifest: Option<String>,
    preparation_diagnostics: Vec<Diagnostic>,
    target_failures: Vec<TargetBuildFailure>,
}

impl BuildObserver for CollectingObserver {
    fn on_target_complete(&mut self, _root: &Path, target: CommittedTarget, _batch: bool) {
        self.targets.push(target);
    }

    fn on_target_failed(
        &mut self,
        profile: TargetProfile,
        error: NativeValidationError,
        _batch: bool,
    ) {
        self.target_failures
            .push(TargetBuildFailure { profile, error });
    }

    fn on_psi_saved(&mut self, _profiles: &[TargetProfile], identity: &str, path: &Path) {
        self.psi_manifest = Some(identity.to_owned());
        for target in &mut self.targets {
            target.psi_manifest = Some(identity.to_owned());
            target.psi_output_path = Some(path.to_path_buf());
        }
    }

    fn on_preparation_failed(&mut self, diagnostics: &[Diagnostic]) {
        self.preparation_diagnostics
            .extend(diagnostics.iter().cloned());
    }
}

type OpenedProduct = Result<package_manager::project::ProjectProducts, Vec<Diagnostic>>;

// A fresh invocation-owned workspace already excludes other publishers.
// Only persistent output directories need ownership and occupancy files.
enum TargetDirectory {
    Private(PathBuf),
    Shared(product_publication::output_directory::BuildDirOccupancy),
}

impl TargetDirectory {
    fn directory(&self) -> &Path {
        match self {
            Self::Private(path) => path,
            Self::Shared(lease) => lease.directory(),
        }
    }
}

struct CompilationTargets<'a> {
    profiles: &'a [TargetProfile],
    leases:
        &'a [Result<TargetDirectory, product_publication::output_directory::BuildDirConflict>],
    batch: bool,
}

fn execute_targets<Observer: BuildObserver>(
    request: &ProjectBuildRequest,
    options: &ExecutionOptions,
    dependency_ledgers: &[std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>],
    observer: &mut Observer,
    file_imports: &mut FileImportAdvisories,
    declaration_usage: &mut DeclarationUsageAdvisories,
) -> Result<Vec<CompilerRequestOutcome>, Vec<Diagnostic>> {
    let targets = resolve_targets(&request.targets)?;
    let profiles = targets.profiles()?;
    let batch = matches!(targets, RequestedTargets::Batch(_));
    let check_only = matches!(request.mode, ProjectBuildMode::Check { .. });
    let emit_psi = matches!(request.mode, ProjectBuildMode::EmitPsi { .. });

    // Isolate checks and Psi exports from the project's persistent build directory
    // unless the caller explicitly pinned `--build-dir`.
    let scratch = if (check_only || emit_psi) && request.build_dir.is_none() {
        Some(
            platform_custody::temporary_directory::TemporaryDirectory::create("check", false)
                .map_err(|error| {
                    vec![
                        Diagnostic::error(format!("cannot prepare check workspace: {error}"))
                            .with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed),
                    ]
                })?,
        )
    } else {
        None
    };
    let base = product_publication::output_directory::base(
        &request.root_path,
        scratch
            .as_ref()
            .map(|directory| directory.path())
            .or(request.build_dir.as_deref()),
    );
    let leases: Vec<_> = profiles
        .iter()
        .map(|profile| {
            let directory = if batch {
                base.join(profile.target_name())
            } else {
                base.clone()
            };
            if scratch.is_some() {
                Ok(TargetDirectory::Private(directory))
            } else {
                product_publication::output_directory::acquire(&directory, &request.root_path)
                    .map(TargetDirectory::Shared)
            }
        })
        .collect();
    let active: Vec<_> = profiles
        .iter()
        .zip(&leases)
        .filter_map(|(profile, lease)| lease.is_ok().then_some(*profile))
        .collect();
    let snapshot = build_snapshot_with_invocation(
        request.build_inputs.clone(),
        request.build_directories.clone(),
        request.profile_name.clone(),
        request.build_arguments.clone(),
    );
    let root = request.root_path.clone();
    let root_inputs = package_manager::project::RootBuildInputs {
        snapshot,
        programs: request.programs.clone(),
        network: request.network,
        stdlib_reuse: request.effective_stdlib_reuse(),
        ..Default::default()
    };

    let targets_view = CompilationTargets {
        profiles: &profiles,
        leases: &leases,
        batch,
    };
    let mut failures = Vec::new();
    let mut run_subject = |subject_root: PathBuf,
                           plans: Option<OpenedProduct>,
                           observer: &mut Observer|
     -> Result<(), Vec<Diagnostic>> {
        observer.on_subject_start(&subject_root);
        let subject_request = ProjectBuildRequest {
            root_path: subject_root,
            ..request.clone()
        };
        if let Some(Ok(plans)) = &plans {
            for profile in &active {
                if let Ok(planned) = plans.select(*profile) {
                    planned.collect_file_imports(file_imports);
                    planned.collect_declaration_usage(declaration_usage);
                }
            }
        }
        failures.extend(compile_subject(
            &subject_request,
            options,
            dependency_ledgers,
            plans,
            &targets_view,
            observer,
            declaration_usage,
        )?);
        Ok(())
    };

    if active.is_empty() {
        run_subject(root, None, observer)?;
    } else if check_only {
        use std::io::Write as _;
        let log_to_stderr = options.log_check_subjects_to_stderr;
        let log = move |bytes: &[u8]| {
            if log_to_stderr {
                std::io::stderr().lock().write_all(bytes)
            } else {
                Ok(())
            }
        };
        let opened = observer.record_timeline("open_check_subjects", || {
            package_manager::project::open_check_subjects(
                &request.root_path,
                &active,
                request.offline,
                options.timings,
                &base,
                root_inputs,
                &log,
            )
        });
        match opened {
            Ok(subjects) => {
                for subject in subjects {
                    run_subject(subject.entry, Some(subject.products), observer)?;
                }
            }
            Err(diagnostics) => run_subject(root, Some(Err(diagnostics)), observer)?,
        }
    } else {
        let products = observer.record_timeline("open_products", || {
            package_manager::project::open_products(
                if request.staged_build {
                    package_manager::project::ProjectInput::Staged(&request.root_path)
                } else {
                    package_manager::project::ProjectInput::File(&request.root_path)
                },
                &active,
                request.offline,
                options.timings,
                &base,
                root_inputs,
            )
        });
        run_subject(root, Some(products), observer)?;
    }
    observer.record_timeline("teardown", || {
        drop(leases);
        drop(scratch);
    });
    Ok(failures)
}

fn compile_subject(
    request: &ProjectBuildRequest,
    options: &ExecutionOptions,
    dependency_ledgers: &[std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>],
    mut plans: Option<OpenedProduct>,
    targets: &CompilationTargets<'_>,
    observer: &mut impl BuildObserver,
    declaration_usage: &mut DeclarationUsageAdvisories,
) -> Result<Vec<CompilerRequestOutcome>, Vec<Diagnostic>> {
    let CompilationTargets {
        profiles, batch, ..
    } = *targets;

    let mut test_timings = if options.timings {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    };
    let tests_requested = request.test_selection.is_some() || request.compare_tests;
    let drop_suppliers =
        matches!(request.mode, ProjectBuildMode::EmitPsi { .. }) && !tests_requested;
    let owned_syntax = if let Some(Ok(products)) = plans.as_mut() {
        products.release_unique_build_state(drop_suppliers);
        if !tests_requested {
            products.take_unique_source_syntax()
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    };
    let prepared = observer.record_timeline("prepare_targets", || {
        preparation::prepare_targets(
            request,
            plans.as_ref(),
            owned_syntax,
            targets,
            &mut test_timings,
        )
    });
    if !test_timings.phases().is_empty() {
        observer.on_phase_timings("Registered tests", &test_timings);
    }
    if !matches!(request.mode, ProjectBuildMode::Check { .. })
        && let Some(target) = prepared.iter().find_map(|(_, result)| result.as_ref().ok())
    {
        let (_, disabled_defaults) = OptimizationSelections::default_enabled().partition_subtract(
            &target
                .planned
                .evaluated()
                .configuration
                .settings
                .optimizations,
        );
        if !disabled_defaults.is_empty() {
            observer.on_disabled_default_optimizations(&disabled_defaults);
        }
    }
    for target in prepared
        .iter()
        .filter_map(|(_, result)| result.as_ref().ok())
    {
        let mut rows = target.tests.rows().peekable();
        if rows.peek().is_some() {
            let rows: Vec<String> = rows.collect();
            observer.on_test_plan_rows(&rows);
        }
    }
    if options.timings {
        if let Some(Ok(plans)) = plans.as_ref() {
            observer.on_phase_timings("Open", plans.open_timings());
        }
        if let Some(target) = prepared.iter().find_map(|(_, result)| result.as_ref().ok()) {
            observer.on_phase_timings("Build", target.planned.timings());
            observer.on_phase_timings("Dependency Builds", target.planned.dependency_timings());
            observer.on_phase_timings("Dependency Handoff", target.planned.handoff_timings());
        }
    }

    if let Some(Ok(products)) = plans.as_ref() {
        products.release_catalogues();
    }
    worker_budget::purge_phase_memory();

    let mut failures = Vec::new();
    let mut failed_targets = Vec::new();
    let mut portable = Vec::new();
    for (profile, target) in prepared {
        let name = profile.target_name();
        observer.on_target_start(profile, batch);
        observer.finish_interval("target_setup");

        let result = target.and_then(|target| {
            let planned = target.planned;
            let mut compiled = compile_target(
                request,
                options,
                dependency_ledgers,
                target,
                plans.as_ref(),
                observer,
                declaration_usage,
            )
            .map_err(|error| {
                observer.finish_interval("finish_failed_target");
                observer.record_timeline("attribute_product_errors", || {
                    attribute_error(planned, error)
                })
            })?;
            if let Some(candidate) = compiled.portable.take() {
                portable.push(candidate);
            }
            Ok(compiled.committed)
        });

        // Report a failed dependency Build recheck ahead of any Product error.
        observer.finish_interval("finish_target");
        let result =
            settle_rechecks(plans.as_ref(), profile, options.timings, observer).and(result);
        match result {
            Ok(committed) => {
                observer.on_target_complete(&request.root_path, committed, batch);
            }
            Err(error) => {
                failures.push(CompilerRequestOutcome::of_stage_validation(&error));
                failed_targets.push(name);
                observer.on_target_failed(profile, error, batch);
            }
        }
    }

    if failures.is_empty()
        && let ProjectBuildMode::EmitPsi {
            path, max_bytes, ..
        } = &request.mode
    {
        let is_math_only_export_package = portable
            .first()
            .and_then(CompletedProduct::artifact)
            .is_some_and(|artifact| {
                artifact.named_mathematical_exports().is_some()
                    && artifact.semantic_module().machines.is_empty()
                    && artifact.semantic_module().entry.is_none()
            });
        let save_result = if is_math_only_export_package {
            save_math_only_shared_psi_with_quota(&portable, path, *max_bytes)
        } else {
            let mut products: Vec<_> = portable.iter_mut().collect();
            CompletedProduct::save_shared_psi_with_quota(&mut products, path, *max_bytes)
        };
        save_result.map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed),
            ]
        })?;
        let identity = portable[0]
            .artifact()
            .expect("saved Psi retains its artifact")
            .manifest()
            .identity()
            .to_string();
        observer.on_psi_saved(profiles, &identity, path);
    }

    if batch && !failed_targets.is_empty() {
        observer.on_batch_failures(profiles.len(), &failed_targets);
    }
    observer.record_timeline("teardown", || {
        drop(portable);
        if let Some(Ok(products)) = plans {
            products.parallel_drop();
        } else {
            drop(plans);
        }
    });
    Ok(failures)
}

fn save_math_only_shared_psi_with_quota(
    products: &[CompletedProduct],
    path: &Path,
    maximum_bytes: Option<u64>,
) -> Result<(), String> {
    use platform_custody::record_file::RecordFileRoot;

    let (first, rest) = products
        .split_first()
        .ok_or("saving requires a portable program")?;
    let artifact = first
        .artifact()
        .ok_or("saving requires an unpublished portable program")?;
    artifact.admit_psi_publication()?;
    if !path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"))
    {
        return Err("saving requires an unpublished program and a .psi output file".into());
    }
    let bytes = artifact.to_bytes();
    if let Some(limit) = maximum_bytes
        && bytes.len() as u64 > limit
    {
        return Err(format!(
            "Psi artifact requires {} bytes, exceeding the {limit}-byte output quota",
            bytes.len()
        ));
    }
    let expected_manifest = artifact.manifest();
    let expected_identity = artifact.view().identity();
    for other in rest {
        let other = other
            .artifact()
            .ok_or("saving requires an unpublished portable program")?;
        if !std::ptr::eq(artifact, other) {
            let sections_match = other.with_encoded_sections(|sections| {
                let mut offset = 0usize;
                for section in sections {
                    let Some(end) = offset.checked_add(section.len()) else {
                        return false;
                    };
                    if bytes.get(offset..end) != Some(*section) {
                        return false;
                    }
                    offset = end;
                }
                offset == bytes.len()
            });
            if other.manifest() != expected_manifest
                || other.view().identity() != expected_identity
                || !sections_match
            {
                return Err(
                    "the requested targets produce different Psi programs and cannot share one output file"
                        .into(),
                );
            }
        }
    }
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let file = Path::new(path.file_name().ok_or("missing Psi output file name")?);
    std::fs::create_dir_all(parent)
        .map_err(|error| format!("cannot open output directory {}: {error}", parent.display()))?;
    let refuse = |error| format!("cannot save {}: {error:?}", path.display());
    let directory = RecordFileRoot::open_directory(parent).map_err(refuse)?;
    directory.publish_output(file, &bytes).map_err(refuse)?;
    Ok(())
}

fn settle_rechecks(
    plans: Option<&OpenedProduct>,
    profile: TargetProfile,
    timings_enabled: bool,
    observer: &mut impl BuildObserver,
) -> Result<(), NativeValidationError> {
    let Some(Ok(plans)) = plans else {
        return Ok(());
    };
    let timings = observer.record_timeline("settle_rechecks", || plans.settle_rechecks(profile))?;
    if timings_enabled && timings.is_enabled() {
        observer.on_phase_timings("Build rechecks (finished alongside the Product)", &timings);
    }
    Ok(())
}

struct CompiledTarget {
    portable: Option<CompletedProduct>,
    committed: CommittedTarget,
}

fn compile_target(
    request: &ProjectBuildRequest,
    options: &ExecutionOptions,
    dependency_ledgers: &[std::sync::Arc<terminal_codec::proof_ledger::MappedProofLedger>],
    target: PreparedTarget<'_>,
    plans: Option<&OpenedProduct>,
    observer: &mut impl BuildObserver,
    declaration_usage: &mut DeclarationUsageAdvisories,
) -> Result<CompiledTarget, NativeValidationError> {
    let PreparedTarget {
        planned,
        product,
        profile,
        directory,
        tests,
    } = target;
    let configuration = &planned.evaluated().configuration;
    let mut completed = observer
        .record_timeline("retain_build_outputs", || {
            configuration
                .observation_summary
                .as_ref()
                .map(RetainedBuildOutputs::from_observation)
                .transpose()
        })
        .map_err(output_error)?
        .flatten();

    let mut process_evidence = String::new();
    let mut portable = None;
    let mut advisories = Vec::new();
    let mut test_roster = Vec::new();
    let mut wrote_output = false;
    let mut executable_path = None;
    let mut macos_package_path = None;
    let mut completed_outputs_directory = None;
    let mut psi_manifest = None;
    let report_requested =
        configuration.optimization_report_request == OptimizationReportRequest::EmitHumanText;
    let mut optimization_report = None;
    let kind;
    let rows;

    let mut timings = if options.timings {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    };

    match product {
        PreparedProduct::BuildOutputs(_) => {
            kind = CommittedProductKind::BuildOutputs;
            if completed.is_none() || matches!(request.mode, ProjectBuildMode::EmitPsi { .. }) {
                return Err(output_error(
                    "an artifact-only Build requires completed outputs and cannot publish executable Psi",
                ));
            }
            test_roster = tests.execute()?;
            rows = request.stage_validators.stages_not_produced(
                &[profile.target_name()],
                |_| "the Build produces only completed files",
            )?;
        }
        PreparedProduct::Psi(stage) => {
            kind = CommittedProductKind::Psi;
            rows = request.stage_validators.stages_not_produced(
                stage.deployment_targets(),
                |_| "a portable Psi publication produces no native target operations",
            )?;
            let ProjectBuildMode::EmitPsi {
                path,
                omit_proof_certificates,
                ..
            } = &request.mode
            else {
                return Err(output_error(
                    "portable publication requires a Psi destination",
                ));
            };
            let stdlib_ledgers = stage.stdlib_proof_ledgers(profile.target_name());
            let compiler_id = compiler_identity::compiler_identity();
            let session = if *omit_proof_certificates {
                // Keep verified library/dependency inputs without indexing or recording this product.
                (!stdlib_ledgers.is_empty() || !dependency_ledgers.is_empty()).then(|| {
                    compiler::ProofSession::for_stdlib_reuse(compiler_id, stdlib_ledgers)
                        .with_dependency_ledgers(dependency_ledgers.to_vec())
                })
            } else {
                let prior = terminal_codec::MappedPsiFile::open(path)
                    .ok()
                    .and_then(|mapped| {
                        terminal_codec::CanonicalTerminalArtifact::decode_proof_ledger_mapped(
                            std::sync::Arc::new(mapped),
                        )
                    });
                Some(
                    compiler::ProofSession::new(compiler_id, prior)
                        .with_stdlib_ledgers(stdlib_ledgers)
                        .with_dependency_ledgers(dependency_ledgers.to_vec()),
                )
            };
            let compiled = observer.record_timeline("compile_psi", || {
                stage.release_frontend_caches();
                compiler::compile_with_timings(
                    CompileRequest::Psi(stage.source_consuming()),
                    compiler::CompileOptions {
                        proof_session: session.as_ref(),
                        advisories: Some(&mut advisories),
                        declaration_usage: Some(declaration_usage),
                        ..Default::default()
                    },
                    &mut timings,
                )
            });
            if let Some(active_session) = session.as_ref() {
                let (reused_machines, verified_certificates) =
                    active_session.pass_one_reuse_stats();
                observer.on_proof_reuse_summary(
                    &format!("Product ({})", profile.target_name()),
                    reused_machines,
                    verified_certificates,
                );
            }
            if timings.is_enabled() {
                observer
                    .on_phase_timings(&format!("Product ({})", profile.target_name()), &timings);
            }
            let Artifact::Psi(artifact) = compiled?.artifact else {
                return Err(output_error(
                    "source compilation returned an unexpected product",
                ));
            };
            observer.on_published_psi(&format!("Product ({})", profile.target_name()), &artifact);
            if report_requested {
                optimization_report = Some(psi_statistics(&artifact));
            }
            portable = Some(CompletedProduct::from_published_psi(artifact).map_err(output_error)?);
        }
        PreparedProduct::Check(shared) => {
            let reason;
            (kind, reason) = if matches!(request.mode, ProjectBuildMode::Check { .. }) {
                (
                    CommittedProductKind::Check,
                    "--check produces no native target operations",
                )
            } else {
                (
                    CommittedProductKind::Package,
                    "a source package produces no native target operations",
                )
            };
            rows = request
                .stage_validators
                .stages_not_produced(&[profile.target_name()], |_| reason)?;
            let (checked, wire_report) =
                source_compiler::compile_product::capture_wire_protocol_report(|| {
                    shared.checked.get_or_init(|| {
                        let result = observer.record_timeline("product_check", || {
                            if let ProjectBuildMode::Check { verify, .. } = request.mode {
                                shared.stage.check_targets_source_only(
                                    &shared.deployments,
                                    Some(declaration_usage),
                                    &mut timings,
                                    verify,
                                )
                            } else {
                                shared.stage.check_targets(
                                    &shared.deployments,
                                    Some(declaration_usage),
                                    &mut timings,
                                )
                            }
                        });
                        if options.timings {
                            observer.on_phase_timings("Product (source)", &timings);
                        }
                        result
                    })
                });
            // Spec: `04_wire_protocols.txt` outputs every directional fact and
            // explanation before unmet demands fail the build.
            publish_wire_protocol_report_if_present(directory, wire_report.as_ref())?;
            settle_rechecks(plans, profile, options.timings, observer)?;
            let checked = checked.as_ref().map_err(Clone::clone)?;
            if !shared.shared_advisories_reported.replace(true) {
                if let Some(artifact) = checked.published_psi() {
                    observer.on_published_psi("Product (source)", artifact);
                }
                let mut shared_advisories = checked.shared_advisories();
                planned.attribute_diagnostics(&mut shared_advisories);
                observer.on_target_advisories(&shared_advisories);
            }
            advisories = checked.for_target(profile)?;
            test_roster = tests.execute()?;
        }
        PreparedProduct::Native(shared) => {
            kind = CommittedProductKind::NativeExecutable;
            let (deployment, wire_report) =
                source_compiler::compile_product::capture_wire_protocol_report(|| {
                    shared.take_deployment(
                        options.timings,
                        planned,
                        profile,
                        declaration_usage,
                        observer,
                    )
                });
            // Spec: `04_wire_protocols.txt` outputs every directional fact and
            // explanation before unmet demands fail the build.
            publish_wire_protocol_report_if_present(directory, wire_report.as_ref())?;
            let deployment = deployment?;
            let assumptions = request
                .installation_assumptions
                .iter()
                .filter(|row| row.profile() == profile)
                .cloned()
                .collect();
            let events = report_requested
                .then(worker_budget::begin_event_report)
                .flatten();
            let native_rules = report_requested
                .then(|| deployment.stage().optimizations().project_post_terminal());
            observer.finish_interval("configure_native");
            let compiled = observer.record_timeline("compile_native", || {
                product_publication::in_image_directory(directory, || {
                    deployment.with_program(assumptions, |program| {
                        compiler::compile_with_timings(
                            CompileRequest::Native {
                                program,
                                entry_memory: &[],
                            },
                            compiler::CompileOptions {
                                proof_session: None,
                                validators: Some(&request.stage_validators),
                                advisories: Some(&mut advisories),
                                declaration_usage: Some(declaration_usage),
                                retain_object_readback: report_requested,
                            },
                            &mut timings,
                        )
                    })
                })
            })?;
            if timings.is_enabled() {
                observer
                    .on_phase_timings(&format!("Product ({})", profile.target_name()), &timings);
            }
            let compiled = compiled?;
            rows = compiled.validations;
            let Artifact::Native(product) = compiled.artifact else {
                return Err(output_error(
                    "native compilation returned an unexpected product",
                ));
            };
            if let Some(program) = product.retained_native_program() {
                if let Some(projection) = native_rules {
                    let rules = projection.selections().as_slice();
                    let names = rules
                        .iter()
                        .map(|rule| rule.build_case_name())
                        .collect::<Vec<_>>()
                        .join(", ");
                    let mut report = format!(
                        "{} native_selected={} native_rules=[{names}]",
                        psi_statistics(program.psi_artifact()),
                        rules.len()
                    );
                    if let Some(events) = &events {
                        use std::fmt::Write as _;
                        for ((machine, event), count) in events.counts() {
                            let _ = write!(
                                report,
                                "\noptimizer: machine={machine} {event} count={count}"
                            );
                        }
                    }
                    if report_requested {
                        memory::append(&mut report, &product);
                    }
                    optimization_report = Some(report);
                }
                observer.on_published_psi(
                    &format!("Product ({})", profile.target_name()),
                    program.psi_artifact(),
                );
            }
            test_roster = tests.execute()?;

            let mut float_realizations = Vec::new();
            let mut unit_return_excluded = false;
            let mut zero_exit_excluded = false;
            let can_exit = if options.capture_process_evidence {
                product.retained_native_program().map(|program| {
                    let module = program.psi_artifact().semantic_module();
                    if let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry
                    {
                        // Reports describe the checked executable, whose direct callees
                        // can exclude a return even when their contracts admit one.
                        unit_return_excluded = matches!(
                            terminal_semantics::control_graph::normal_return_possible_through_direct_calls(
                                module, entry
                            ),
                            Ok(false)
                        );
                    }
                    for boundary in &module.interfaces.boundary_machines {
                        if !boundary.declaration.as_ref().is_some_and(|declaration| {
                            declaration.execution
                                == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                        }) {
                            continue;
                        }
                        let Some(requirement) = module.identities.text(boundary.identity) else {
                            continue;
                        };
                        if let Some(realization) = profile.canonical_float_realization(requirement)
                        {
                            let label = target::canonical_float_operation_name(requirement)
                                .map(|name| {
                                    if name.starts_with("Float::") {
                                        match boundary.scalar_parameters.first() {
                                            Some(semantic_vocabulary::ScalarType::IeeeFloat(
                                                semantic_vocabulary::IeeeFloatFormat::Binary32,
                                            )) => format!("{name}(f32)"),
                                            Some(semantic_vocabulary::ScalarType::IeeeFloat(
                                                semantic_vocabulary::IeeeFloatFormat::Binary64,
                                            )) => format!("{name}(f64)"),
                                            _ => name.to_owned(),
                                        }
                                    } else {
                                        name.to_owned()
                                    }
                                })
                                .unwrap_or_else(|| requirement.to_owned());
                            float_realizations.push((label, realization.report_summary()));
                        }
                    }
                    float_realizations.sort();
                    float_realizations.dedup();
                    let can_exit = module.can_end_the_process();
                    zero_exit_excluded = can_exit && excludes_zero_exit_status(module);
                    can_exit
                })
            } else {
                None
            };
            if options.capture_process_evidence
                && let Some(artifact) = product.retained_native_artifact()
            {
                for site in artifact.image().linux_process_exit_sites() {
                    writeln!(
                        process_evidence,
                        "linux-exit-site {:#x}..{:#x}",
                        site.start, site.end
                    )
                    .unwrap();
                }
                for address in artifact.image().linux_process_exit_returns() {
                    writeln!(process_evidence, "linux-exit-return {address:#x}").unwrap();
                }
            }
            // A dynamically linked program exits inside libc; its report names
            // the program calls that can reach that exit.
            if options.capture_process_evidence
                && let Some(artifact) = product.retained_dynamic_elf_artifact()
            {
                for site in artifact.image().linux_process_exit_sites() {
                    writeln!(
                        process_evidence,
                        "linux-exit-site {:#x}..{:#x}",
                        site.start, site.end
                    )
                    .unwrap();
                }
                for address in artifact.image().linux_process_exit_returns() {
                    writeln!(process_evidence, "linux-exit-return {address:#x}").unwrap();
                }
            }
            observer.finish_interval("report_native");
            let published = observer
                .record_timeline("publish_native", || {
                    product.publish(&request.root_path, directory)
                })
                .map_err(output_error)?;
            psi_manifest = published
                .artifact()
                .map(|artifact| artifact.manifest().identity().to_string());
            let executable = published
                .checked_native_executable_path()
                .ok_or_else(|| output_error("native publication produced no executable"))?;
            published
                .validate_component_process_inputs(executable)
                .map_err(output_error)?;
            executable_path = Some(executable.to_path_buf());
            macos_package_path = published
                .checked_native_package_path()
                .map(Path::to_path_buf);
            if options.capture_process_evidence {
                let admission = match can_exit {
                    Some(false) => "process-exit-excluded",
                    Some(true) => "process-exit-possible",
                    None => "process-exit-unknown",
                };
                let trap = project_build::observations::trap_presentation(profile)
                    .map_or_else(|| "unknown".into(), |status| status.describe());
                writeln!(process_evidence, "{admission}\ntrap-presentation: {trap}").unwrap();
                if unit_return_excluded {
                    writeln!(process_evidence, "unit-return-excluded").unwrap();
                }
                if zero_exit_excluded {
                    writeln!(process_evidence, "zero-exit-status-excluded").unwrap();
                }
                for (operation, summary) in &float_realizations {
                    writeln!(process_evidence, "float-realization {operation}: {summary}").unwrap();
                }
                if macos_package_path.is_some() {
                    writeln!(
                        process_evidence,
                        "published native output to {}",
                        executable.display()
                    )
                    .unwrap();
                }
            }
            completed_outputs_directory = publish_outputs(completed.take(), directory)?;
            wrote_output = true;
        }
    }

    if let Some(outputs) = completed
        && matches!(request.mode, ProjectBuildMode::Build)
    {
        completed_outputs_directory = publish_outputs(Some(outputs), directory)?;
        wrote_output = true;
    }

    planned.attribute_diagnostics(&mut advisories);
    observer.on_target_advisories(&advisories);

    let sources = &planned.source().parsed.files;
    let file_count = sources
        .files()
        .filter(|file| sources.source_is_selected(file.source_id))
        .count();
    let validated_dependencies = planned
        .evaluated()
        .dependency_validation
        .iter()
        .map(|subject| {
            let package_name = subject
                .inputs
                .package_name(subject.inputs.root())
                .unwrap_or("<unnamed>")
                .to_owned();
            let target_profile = if subject.purpose.is_product() {
                profile
            } else {
                planned.build_profile()
            };
            ValidatedDependencySummary {
                package_name,
                purpose: subject.purpose.name(),
                target_name: target_profile.target_name(),
            }
        })
        .collect();

    Ok(CompiledTarget {
        portable,
        committed: CommittedTarget {
            profile,
            kind,
            output_directory: directory.to_path_buf(),
            executable_path,
            macos_package_path,
            completed_outputs_dir: completed_outputs_directory,
            psi_manifest,
            psi_output_path: None,
            file_count,
            wrote_output,
            test_roster,
            validations: rows,
            optimization_report,
            validated_dependencies,
            process_evidence,
        },
    })
}

fn psi_statistics(artifact: &terminal_codec::CanonicalTerminalArtifact) -> String {
    let execution = artifact.optimization();
    let passes = execution.selections().as_slice();
    let names = passes
        .iter()
        .map(|pass| pass.name())
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "optimizer: psi_passes={} psi_rules=[{names}] psi_changed={} record_bytes={}",
        passes.len(),
        execution.input_semantic() != execution.output_semantic(),
        artifact.optimization_bytes().len()
    )
}

fn publish_wire_protocol_report_if_present(
    directory: &Path,
    report: Option<&source_compiler::compile_product::WireProtocolReport>,
) -> Result<(), NativeValidationError> {
    let Some(report) = report.filter(|report| !report.is_empty()) else {
        return Ok(());
    };
    product_publication::publish_wire_protocol_report(
        directory,
        &report.render_04_wire_protocols_txt(),
    )
    .map_err(output_error)?;
    Ok(())
}

fn publish_outputs(
    outputs: Option<RetainedBuildOutputs>,
    directory: &Path,
) -> Result<Option<PathBuf>, NativeValidationError> {
    let Some(mut outputs) = outputs else {
        return Ok(None);
    };
    outputs.publish(directory).map_err(output_error)?;
    Ok(outputs.published_directory().map(Path::to_path_buf))
}

fn output_error(message: impl ToString) -> NativeValidationError {
    NativeValidationError::Compilation(vec![
        Diagnostic::error(message.to_string())
            .with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed),
    ])
}

fn attribute_error(
    planned: &PlannedProduct,
    mut error: NativeValidationError,
) -> NativeValidationError {
    match &mut error {
        NativeValidationError::Compilation(rows) => planned.attribute_diagnostics(rows),
        NativeValidationError::Unavailable(row) => {
            planned.attribute_diagnostics(std::slice::from_mut(row))
        }
        NativeValidationError::Failed(_) => {}
    }
    error
}

impl TargetSelection {
    /// Resolve this selection to its ordered list of concrete target profiles.
    pub fn resolve_profiles(&self) -> Result<Vec<TargetProfile>, Vec<Diagnostic>> {
        resolve_targets(self)?.profiles()
    }
}

enum RequestedTargets {
    Host,
    Single(TargetProfile),
    Batch(Vec<TargetProfile>),
}

impl RequestedTargets {
    fn profiles(&self) -> Result<Vec<TargetProfile>, Vec<Diagnostic>> {
        match self {
            Self::Host => TargetProfile::host_if_supported()
                .map(|profile| vec![profile])
                .ok_or_else(|| {
                    let names = TargetProfile::ALL.map(TargetProfile::target_name);
                    vec![Diagnostic::error(format!(
                        "no target was named and this host has no catalogued Omega deployment profile; name an exact target ({})",
                        names.join(", ")
                    )).with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed)]
                }),
            Self::Single(profile) => Ok(vec![*profile]),
            Self::Batch(profiles) => Ok(profiles.clone()),
        }
    }
}

fn resolve_targets(selection: &TargetSelection) -> Result<RequestedTargets, Vec<Diagnostic>> {
    match selection {
        TargetSelection::Host => Ok(RequestedTargets::Host),
        TargetSelection::Single(profile) => Ok(RequestedTargets::Single(*profile)),
        TargetSelection::Batch(profiles) => {
            let mut unique = Vec::with_capacity(profiles.len());
            for &profile in profiles {
                if !unique.contains(&profile) {
                    unique.push(profile);
                }
            }
            match unique.as_slice() {
                [] => Err(vec![
                    Diagnostic::error("a batch target selection must name at least one target")
                        .with_refusal_kind(diagnostics::CliRefusalKind::BuildCommandFailed),
                ]),
                [only] => Ok(RequestedTargets::Single(*only)),
                _ => Ok(RequestedTargets::Batch(unique)),
            }
        }
        TargetSelection::Named(names) => match names.as_slice() {
            [] => Ok(RequestedTargets::Host),
            [name] => TargetProfile::from_omega_target_name(Some(name))
                .map(RequestedTargets::Single)
                .map_err(|diagnostic| vec![diagnostic]),
            names => target::ExplicitTargetSet::from_caller_names(names)
                .map(|set| RequestedTargets::Batch(set.profiles().to_vec())),
        },
    }
}

/// Use the low byte so the evidence also holds on hosts that truncate status.
fn literal_excludes_zero_status(operation: &terminal_psi::OperationKind) -> bool {
    matches!(operation, terminal_psi::OperationKind::IntegerConstant {
        value: semantic_vocabulary::IntegerValue::Signed(value)
    } if value & 255 != 0)
}

/// Check all completions, including dormant bodies. An unknown code leaves
/// the distinction between explicit exit and normal return unresolved.
fn excludes_zero_exit_status(module: &terminal_psi::Psi) -> bool {
    use terminal_psi::{OperationKind, TargetMachineCallable, Terminator};
    let mut saw_nonzero_exit_literal = false;
    for machine in &module.machines {
        for block in &machine.blocks {
            let Terminator::ExternalCompletion {
                boundary,
                kind,
                arguments,
                ..
            } = &block.terminator
            else {
                continue;
            };
            let (semantic_vocabulary::ExternalCompletionKind::ProcessExit, [exit_code_id]) =
                (kind, arguments.as_slice())
            else {
                return false;
            };
            if block.operations.iter().any(|operation| {
                operation
                    .result
                    .scalar_ref()
                    .is_some_and(|result| result.id == *exit_code_id)
                    && literal_excludes_zero_status(&operation.kind)
            }) {
                saw_nonzero_exit_literal = true;
                continue;
            }
            // A sealed primitive can receive the public exit's code through
            // an identity provider. Require its sole parameter unchanged and
            // rule out any entry other than that exact public requirement.
            let Some(site) = module.boundary_machine(*boundary) else {
                return false;
            };
            let public_requirement = site.external_completion_requirement();
            if public_requirement == *boundary
                || !matches!(machine.parameters.as_slice(), [parameter] if parameter.id == *exit_code_id)
                || machine.blocks.len() != 1
                || !block.operations.is_empty()
                || !matches!(module.entry, Some(TargetMachineCallable::Machine(entry)) if entry != machine.id)
                || module
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::CallMachine { .. }))
                || module.machines.iter().any(|caller| {
                    caller
                        .module_invocations()
                        .any(|call| call.inputs.callee == machine.id)
                })
                || module.types.structural_types.iter().any(|structural_type| {
                    structural_type
                        .nominal_cleanup
                        .as_ref()
                        .is_some_and(|cleanup| {
                            cleanup.cleanup_machine == Some(machine.id)
                                || cleanup.authorized_consumers.contains(&machine.id)
                        })
                })
            {
                return false;
            }
            let mut matched_provider = false;
            for provider in &module.interfaces.provider_candidates {
                if provider.candidate == machine.id {
                    if provider.boundary != public_requirement {
                        return false;
                    }
                    matched_provider = true;
                }
            }
            if !matched_provider {
                return false;
            }
        }
    }
    saw_nonzero_exit_literal
}

#[cfg(test)]
mod tests {
    use super::batch_outcome;
    use compiler::CompilerRequestOutcome;
    use compiler::CompilerRequestOutcome::{Complete, Incomplete, InternalFailure, Reject};
    use diagnostics::{Diagnostic, ExceededProvision};

    #[test]
    fn zero_exit_status_includes_truncated_values() {
        use terminal_psi::OperationKind;
        let excludes_zero = |exit_code| {
            super::literal_excludes_zero_status(&OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Signed(exit_code),
            })
        };
        for exit_code in [0, 256, -256] {
            assert!(!excludes_zero(exit_code));
        }
        for exit_code in [1, -1, 257] {
            assert!(excludes_zero(exit_code));
        }
    }

    const PROVISION: ExceededProvision = ExceededProvision {
        resource: "proof steps",
        limit: 1,
        requested: 2,
        coordinate: 0,
    };

    #[test]
    fn a_source_rejection_exits_1_and_a_compiler_defect_exits_3() {
        let rejected = CompilerRequestOutcome::of_refusal(&[Diagnostic::error("bad source")]);
        assert_eq!(batch_outcome([rejected]).halt_value(), 1);
        assert_eq!(batch_outcome([InternalFailure]).halt_value(), 3);
    }

    #[test]
    fn successful_targets_preserve_the_other_targets_outcomes() {
        assert_eq!(batch_outcome([]), Complete);
        assert_eq!(batch_outcome([Complete, Complete]), Complete);
        assert_eq!(
            batch_outcome([Complete, Incomplete(PROVISION), Complete]),
            Incomplete(PROVISION)
        );
    }

    #[test]
    fn a_compiler_defect_outranks_every_other_refusal_in_a_batch() {
        assert_eq!(batch_outcome([Reject, InternalFailure]), InternalFailure);
        assert_eq!(
            batch_outcome([InternalFailure, Incomplete(PROVISION)]),
            InternalFailure
        );
        assert_eq!(batch_outcome([Incomplete(PROVISION), Reject]), Reject);
        assert_eq!(
            batch_outcome([Incomplete(PROVISION), Incomplete(PROVISION)]),
            Incomplete(PROVISION)
        );
    }

    #[test]
    fn workspace_user_dependency_psi_reuses_proofs_bit_identically_and_fails_closed() {
        use super::{
            BuildObserver, ExecutionOptions, ProjectBuildRequest,
            execute_project_build_with_proof_ledgers, open_verified_proof_ledgers_from_paths,
            verified_proof_ledgers_from_artifacts,
        };
        use platform_custody::temporary_directory::TemporaryDirectory;
        use std::fs;
        use std::sync::Arc;
        use terminal_codec::{CanonicalTerminalArtifact, MappedPsiFile};

        #[derive(Default)]
        struct ReuseProbeObserver {
            reused_machines: usize,
            verified_certificates: usize,
        }

        impl BuildObserver for ReuseProbeObserver {
            fn on_proof_reuse_summary(
                &mut self,
                _scope: &str,
                reused_machines: usize,
                verified_certificates: usize,
            ) {
                self.reused_machines += reused_machines;
                self.verified_certificates += verified_certificates;
            }
        }

        let workspace = TemporaryDirectory::create("workspace-tier6a-reuse", false).unwrap();
        let lib_dir = workspace.path().join("math_lib");
        let app_dir = workspace.path().join("app");
        fs::create_dir_all(&lib_dir).unwrap();
        fs::create_dir_all(&app_dir).unwrap();

        let lib_source = |bound_delta: u64| {
            format!(
                r#"public machine bounded_add(value: u64) -> u64
    requires value <= 10u64
    ensures result <= {limit}u64
{{
    value + {bound_delta}u64
}}

public machine bounded_double(value: u64) -> u64
    requires value <= 20u64
    ensures result <= 40u64
{{
    value + value
}}

machine main() {{
    let first: u64 = bounded_add(4u64);
    let _second: u64 = bounded_double(first);
}}
"#,
                limit = 10u64 + bound_delta,
            )
        };

        fs::write(
            lib_dir.join("build.omg"),
            r#"use main.omg as lib_main;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "math_lib" };
}"#,
        )
        .unwrap();
        fs::write(lib_dir.join("main.omg"), lib_source(2)).unwrap();

        let app_build = r#"use {omega}/build/dependency.omg;
use main.omg as app_main;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../math_lib" }));
}"#;
        let app_main = r#"use {math_lib}/main.omg as math_lib;

public machine app_extra(value: u64) -> u64
    requires value <= 5u64
    ensures result <= 8u64
{
    value + 3u64
}

public machine main() {
    let first: u64 = |math_lib|::bounded_add(4u64);
    let _second: u64 = |math_lib|::bounded_double(first);
    let _third: u64 = app_extra(2u64);
}
"#;
        fs::write(app_dir.join("build.omg"), app_build).unwrap();
        fs::write(app_dir.join("main.omg"), app_main).unwrap();

        let lib_psi = workspace.path().join("math_lib.psi");
        let app_cold_psi = workspace.path().join("app_cold.psi");
        let app_warm_path_psi = workspace.path().join("app_warm_path.psi");
        let app_warm_artifact_psi = workspace.path().join("app_warm_artifact.psi");
        let app_tampered_psi = workspace.path().join("app_tampered.psi");

        worker_budget::within_budget(move || {
            let disable_stdlib = package_compilation::stdlib_bundle::StdlibReusePolicy::Disabled;
            let target = target::TargetProfile::host();
            let options = ExecutionOptions::default();

            // 1. Emit user library `math_lib.psi` directly as an ordinary Mode A artifact.
            let lib_request = ProjectBuildRequest::new(lib_dir.join("build.omg"))
                .target(target)
                .stdlib_reuse(disable_stdlib)
                .emit_psi(&lib_psi, None);
            let mut lib_observer = ReuseProbeObserver::default();
            let lib_summary = execute_project_build_with_proof_ledgers(
                &lib_request,
                &options,
                &[],
                &mut lib_observer,
            );
            assert_eq!(lib_summary.outcome, Complete);
            assert_eq!(lib_observer.reused_machines, 0);

            // Verify `math_lib.psi` opens cleanly via generalized `MappedProofLedger`
            // and carries non-zero canonical `identity_hash` + `abi_hash` + `content_sha256`.
            let mapped_lib = MappedPsiFile::open(&lib_psi).unwrap();
            let compiler_id = compiler_identity::compiler_identity();
            let verified_lib = CanonicalTerminalArtifact::open_verified_proof_ledger(
                Arc::new(mapped_lib),
                compiler_id,
                None,
            )
            .expect("user dependency .psi must open as verified MappedProofLedger");
            assert_eq!(verified_lib.source_digest(), [0; 32]);
            assert!(
                verified_lib
                    .machines()
                    .iter()
                    .any(|span| span.identity_hash != [0; 32] && span.seal_count > 0),
                "user library ledger must retain nominal identity hashes and proof seals"
            );

            // 2. Cold build of `app` (separate user package, different machine roster & declarations).
            let mut cold_observer = ReuseProbeObserver::default();
            let cold_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(app_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&app_cold_psi, None),
                &options,
                &[],
                &mut cold_observer,
            );
            assert_eq!(cold_summary.outcome, Complete);
            assert_eq!(cold_observer.reused_machines, 0);
            let cold_bytes = fs::read(&app_cold_psi).unwrap();

            // 3. Warm build of `app` reusing `math_lib.psi` via explicit path (`open_verified_proof_ledgers_from_paths`).
            let path_ledgers = open_verified_proof_ledgers_from_paths(&[&lib_psi]);
            assert_eq!(path_ledgers.len(), 1);
            let mut warm_path_observer = ReuseProbeObserver::default();
            let warm_path_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(app_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&app_warm_path_psi, None),
                &options,
                &path_ledgers,
                &mut warm_path_observer,
            );
            assert_eq!(warm_path_summary.outcome, Complete);
            assert!(
                warm_path_observer.reused_machines > 0
                    && warm_path_observer.verified_certificates > 0,
                "expected workspace dependency reuse from math_lib.psi, got reused={} certs={}",
                warm_path_observer.reused_machines,
                warm_path_observer.verified_certificates
            );
            assert_eq!(
                fs::read(&app_warm_path_psi).unwrap(),
                cold_bytes,
                "dependency-reused .psi must be bit-for-bit identical to cold .psi"
            );

            // 4. Warm build of `app` reusing an already-decoded `CanonicalTerminalArtifact`
            // (mirroring authorized `ComponentSuppliers` publication).
            let lib_bytes = fs::read(&lib_psi).unwrap();
            let lib_artifact = CanonicalTerminalArtifact::from_bytes(&lib_bytes).unwrap();
            let artifact_ledgers = verified_proof_ledgers_from_artifacts([&lib_artifact]);
            assert_eq!(artifact_ledgers.len(), 1);
            let mut warm_artifact_observer = ReuseProbeObserver::default();
            let warm_artifact_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(app_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&app_warm_artifact_psi, None),
                &options,
                &artifact_ledgers,
                &mut warm_artifact_observer,
            );
            assert_eq!(warm_artifact_summary.outcome, Complete);
            assert_eq!(
                warm_artifact_observer.reused_machines,
                warm_path_observer.reused_machines
            );
            assert_eq!(
                warm_artifact_observer.verified_certificates,
                warm_path_observer.verified_certificates
            );
            assert_eq!(fs::read(&app_warm_artifact_psi).unwrap(), cold_bytes);

            // 5. Fail-closed negative twin: tampered `math_lib.psi` yields zero ledgers and zero reuse.
            let tampered_lib_psi = workspace.path().join("math_lib_tampered.psi");
            let mut tampered_bytes = lib_bytes;
            *tampered_bytes.last_mut().unwrap() ^= 0x01;
            fs::write(&tampered_lib_psi, &tampered_bytes).unwrap();
            let tampered_ledgers = open_verified_proof_ledgers_from_paths(&[&tampered_lib_psi]);
            assert!(tampered_ledgers.is_empty());
            let mut tampered_observer = ReuseProbeObserver::default();
            let tampered_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(app_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&app_tampered_psi, None),
                &options,
                &tampered_ledgers,
                &mut tampered_observer,
            );
            assert_eq!(tampered_summary.outcome, Complete);
            assert_eq!(tampered_observer.reused_machines, 0);
            assert_eq!(fs::read(&app_tampered_psi).unwrap(), cold_bytes);

            // 6. Fail-closed negative twin: breaking an ensures obligation in `math_lib`
            // must still be refused even when stale valid `math_lib.psi` ledgers are passed.
            fs::write(
                lib_dir.join("main.omg"),
                lib_source(2).replace("ensures result <= 12u64", "ensures result <= 11u64"),
            )
            .unwrap();
            let mut broken_observer = ReuseProbeObserver::default();
            let broken_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(app_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(workspace.path().join("app_broken.psi"), None),
                &options,
                &path_ledgers,
                &mut broken_observer,
            );
            assert_eq!(broken_summary.outcome, Reject);
        });
    }

    #[test]
    fn emit_psi_publishes_named_mathematical_exports_for_math_only_package_and_survives_omit_proof_certificates()
     {
        use super::{
            BuildObserver, ExecutionOptions, ProjectBuildMode, ProjectBuildRequest,
            execute_project_build_with_proof_ledgers,
        };
        use platform_custody::temporary_directory::TemporaryDirectory;
        use std::fs;
        use terminal_codec::{CanonicalTerminalArtifact, EncodedPsiSections};

        #[derive(Default)]
        struct NoopObserver {
            errors: Vec<String>,
        }
        impl BuildObserver for NoopObserver {
            fn on_preparation_failed(&mut self, diagnostics: &[Diagnostic]) {
                for diagnostic in diagnostics {
                    self.errors.push(diagnostic.to_string());
                }
            }
            fn on_target_failed(
                &mut self,
                _profile: target::TargetProfile,
                error: compiler::stage_validators::NativeValidationError,
                _batch: bool,
            ) {
                self.errors.push(format!("{error:?}"));
            }
        }

        let workspace = TemporaryDirectory::create("emit-psi-math-exports", false).unwrap();
        let pkg_dir = workspace.path().join("cantor");
        fs::create_dir_all(&pkg_dir).unwrap();
        fs::write(
            pkg_dir.join("build.omg"),
            r#"use cantor.omg as cantor;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "cantor" };
    Build::export_mathematics::<|cantor|::diagonal>(builder);
}
"#,
        )
        .unwrap();
        fs::write(
            pkg_dir.join("cantor.omg"),
            r#"use {omega}/language/core/proof/foundation.omg as proof;

let private_step<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;

public let diagonal<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A =
    private_step::<u, A>(value);
"#,
        )
        .unwrap();

        let full_psi = workspace.path().join("cantor_full.psi");
        let stripped_psi = workspace.path().join("cantor_stripped.psi");
        let tiny_psi = workspace.path().join("cantor_tiny.psi");

        worker_budget::within_budget(move || {
            let disable_stdlib = package_compilation::stdlib_bundle::StdlibReusePolicy::Disabled;
            let target = target::TargetProfile::host();
            let options = ExecutionOptions::default();

            // 1. Default --emit-psi on mathematics-only BuildProduct::Package.
            let mut full_observer = NoopObserver::default();
            let full_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(pkg_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&full_psi, None),
                &options,
                &[],
                &mut full_observer,
            );
            assert_eq!(
                full_summary.outcome, Complete,
                "errors: {:?}",
                full_observer.errors
            );
            let full_bytes = fs::read(&full_psi).unwrap();
            let full_artifact = CanonicalTerminalArtifact::from_bytes(&full_bytes).unwrap();
            let full_exports = full_artifact
                .named_mathematical_exports()
                .expect("math-only package must emit PSIMEX named mathematical exports");
            assert_eq!(full_exports.declarations.len(), 2);
            assert_eq!(full_exports.roots.len(), 1);
            assert_eq!(full_exports.roots[0].canonical_name.as_ref(), "diagonal");
            assert!(
                full_artifact
                    .manifest()
                    .named_mathematical_exports()
                    .is_some()
            );

            // 2. --emit-psi --omit-proof-certificates strips Section 6 while preserving PSIMEX.
            let mut stripped_request = ProjectBuildRequest::new(pkg_dir.join("build.omg"))
                .target(target)
                .stdlib_reuse(disable_stdlib);
            stripped_request.mode = ProjectBuildMode::EmitPsi {
                path: stripped_psi.clone(),
                max_bytes: None,
                omit_proof_certificates: true,
            };
            let mut stripped_observer = NoopObserver::default();
            let stripped_summary = execute_project_build_with_proof_ledgers(
                &stripped_request,
                &options,
                &[],
                &mut stripped_observer,
            );
            assert_eq!(
                stripped_summary.outcome, Complete,
                "errors: {:?}",
                stripped_observer.errors
            );
            let stripped_bytes = fs::read(&stripped_psi).unwrap();
            let sections = EncodedPsiSections::parse(&stripped_bytes, Default::default()).unwrap();
            assert!(sections.ledger().is_empty());
            assert!(sections.named_mathematical_exports().is_some());
            let stripped_artifact = CanonicalTerminalArtifact::from_bytes(&stripped_bytes).unwrap();
            assert_eq!(stripped_artifact.manifest(), full_artifact.manifest());
            assert_eq!(
                stripped_artifact.named_mathematical_exports_bytes(),
                full_artifact.named_mathematical_exports_bytes()
            );

            // 3. Negative twin: --max-psi-output-bytes smaller than encoded bytes fails closed.
            let mut quota_observer = NoopObserver::default();
            let quota_summary = execute_project_build_with_proof_ledgers(
                &ProjectBuildRequest::new(pkg_dir.join("build.omg"))
                    .target(target)
                    .stdlib_reuse(disable_stdlib)
                    .emit_psi(&tiny_psi, Some((stripped_bytes.len() - 1) as u64)),
                &options,
                &[],
                &mut quota_observer,
            );
            assert_eq!(quota_summary.outcome, Reject);
            assert!(!tiny_psi.exists());
        });
    }
}
