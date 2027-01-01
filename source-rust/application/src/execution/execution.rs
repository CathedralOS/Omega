// Project preparation and Psi interpretation orchestration for `omega run`.
//
// Execution is split into two phases — `prepare_project` and
// `execute_prepared_project` — so callers can run compilation on the worker
// pool and then interpret the prepared product on the OS main thread (required
// by GUI hosts such as macOS AppKit).
//
// Trusted source runs default to an unbounded work budget (`u64::MAX`), while
// saved `.psi` runs default to `DEFAULT_PSI_WORK_ALLOWANCE` (10,000,000 units)
// unless `--psi-work-budget` overrides it. Scratch directories try the system
// temp dir first and fall back to a private per-invocation directory in the
// current working directory when confined environments (such as Windows
// `ProgramLaunch`) deny access to `C:\Windows`.
mod compilation;
pub(crate) mod compiler_invocation;
mod contained;
mod psi;
mod retained_artifacts;

pub(crate) use omega::observation::{PsiTermination, TerminalOutcome};
pub(crate) use omega::provider_loader;

use diagnostics::Diagnostic;
use package_compilation::build_execution::BuildSnapshotRequest;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
const DEFAULT_PSI_WORK_ALLOWANCE: u64 = 10_000_000;
static NEXT_LOCAL_RUN_SCRATCH: AtomicU64 = AtomicU64::new(0);

enum RunScratchDirectory {
    Temp(TemporaryDirectory),
    Local { path: PathBuf, keep: bool }, // Fallback inside cwd when `TemporaryDirectory::create` hits `PermissionDenied`; removed on drop unless `keep` is true.
}

impl RunScratchDirectory {
    // Under empty-environment confinement (such as `ProgramLaunch` on Windows),
    // `std::env::temp_dir()` falls back to `C:\Windows` and rejects directory
    // creation with `PermissionDenied`. Fall back to a private per-invocation
    // directory inside the caller's own writable working directory.
    fn create(purpose: &str, keep: bool) -> io::Result<Self> {
        match TemporaryDirectory::create(purpose, keep) {
            Ok(temporary_directory) => Ok(Self::Temp(temporary_directory)),
            Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
                let working_directory = std::env::current_dir()?;
                let builder = &mut std::fs::DirBuilder::new();
                #[cfg(unix)]
                std::os::unix::fs::DirBuilderExt::mode(builder, 0o700);
                loop {
                    let scratch_sequence = NEXT_LOCAL_RUN_SCRATCH.fetch_add(1, Ordering::Relaxed);
                    let path = working_directory.join(format!(
                        "omega-{purpose}-{}-{scratch_sequence}",
                        std::process::id()
                    ));
                    match builder.create(&path) {
                        Ok(()) => return Ok(Self::Local { path, keep }),
                        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                        Err(error) => return Err(error),
                    }
                }
            }
            Err(error) => Err(error),
        }
    }

    fn path(&self) -> &Path {
        match self {
            Self::Temp(temporary_directory) => temporary_directory.path(),
            Self::Local { path, .. } => path,
        }
    }
}

impl Drop for RunScratchDirectory {
    fn drop(&mut self) {
        if let Self::Local { path, keep: false } = self {
            let _ = std::fs::remove_dir_all(path);
        }
    }
}

pub struct RunRequest {
    pub run_directories: platform_custody::directory_mappings::DirectoryMappings,
    pub program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    pub allow_compiler_invocation: bool,
    pub allow_provider_loader: bool,
    pub guest_arguments: Vec<String>,
    pub build_snapshot: Option<BuildSnapshotRequest>,
    pub root_path: PathBuf,
    pub target_name: Option<String>,
    pub psi_work_budget: Option<std::num::NonZeroU64>, // None means unbounded for trusted source runs.
    pub keep_artifacts: bool,
    pub stream_output: bool,
    pub test_selection: Option<compiler::TestSelection>,
}

pub struct RunOutcome {
    pub execution: TerminalOutcome,
}

#[derive(Debug)]
pub enum RunError {
    TemporaryStorage(std::io::Error),
    ReferenceOutput(std::io::Error),
    Compilation(Vec<Diagnostic>),
}

impl std::fmt::Display for RunError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TemporaryStorage(error) => {
                write!(formatter, "cannot create run output directory: {error}")
            }
            Self::ReferenceOutput(error) => {
                write!(formatter, "cannot retain Psi run output: {error}")
            }
            Self::Compilation(diagnostics) => {
                formatter.write_str("compilation failed")?;
                diagnostics::write_bounded_diagnostics(formatter, diagnostics)
            }
        }
    }
}

impl std::error::Error for RunError {}

/// Admit the selected product for interpretation (or run registered Psi tests when requested).
fn prepare_program(
    artifact: Option<psi_authorization::AdmittedTerminalArtifact>,
    input: compilation::ProjectInput,
    test_psi_work_budget: Option<std::num::NonZeroU64>,
    mut present_test: impl FnMut(&str),
) -> Result<Option<compilation::RunProduct>, RunError> {
    match compilation::compile(artifact, input).map_err(RunError::Compilation)? {
        compilation::CompiledRun::Program(product) => Ok(Some(product)),
        compilation::CompiledRun::Tests(plan) => {
            for row in plan.rows() {
                present_test(&row);
            }
            for verdict in plan
                .with_psi_work_budget(test_psi_work_budget)
                .execute()
                .map_err(RunError::Compilation)?
            {
                present_test(&verdict);
            }
            Ok(None)
        }
    }
}

pub struct PreparedProjectRun {
    _output_directory: RunScratchDirectory, // Held for RAII cleanup until `execute_prepared_project` finishes (unless `keep_artifacts`).
    build_dir: PathBuf,
    report: Option<compilation::RunProduct>, // `None` when `--tests` already executed registered tests during preparation.
    psi_work_budget: u64,
    run_directories: platform_custody::directory_mappings::DirectoryMappings,
    program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    allow_compiler_invocation: bool,
    allow_provider_loader: bool,
    guest_arguments: Vec<String>,
    keep_artifacts: bool,
    stream_output: bool,
}

pub fn prepare_project(
    artifact: Option<psi_authorization::AdmittedTerminalArtifact>,
    request: RunRequest,
    present_test: impl FnMut(&str),
) -> Result<PreparedProjectRun, RunError> {
    let is_contained = artifact.is_some();
    let psi_work_budget = request.psi_work_budget.map_or(
        if is_contained {
            DEFAULT_PSI_WORK_ALLOWANCE
        } else {
            u64::MAX
        },
        std::num::NonZeroU64::get,
    );
    let output_directory = RunScratchDirectory::create("run", request.keep_artifacts)
        .map_err(RunError::TemporaryStorage)?;
    let build_directory = output_directory.path().to_path_buf();
    let report = prepare_program(
        artifact,
        compilation::ProjectInput {
            root_path: request.root_path,
            build_directory: build_directory.clone(),
            build_snapshot: request.build_snapshot,
            target_name: request.target_name,
            test_selection: request.test_selection.as_ref(),
        },
        request.psi_work_budget,
        present_test,
    )?;
    Ok(PreparedProjectRun {
        _output_directory: output_directory,
        build_dir: build_directory,
        report,
        psi_work_budget,
        run_directories: request.run_directories,
        program_launch: request.program_launch,
        allow_compiler_invocation: request.allow_compiler_invocation,
        allow_provider_loader: request.allow_provider_loader,
        guest_arguments: request.guest_arguments,
        keep_artifacts: request.keep_artifacts,
        stream_output: request.stream_output,
    })
}

pub fn execute_prepared_project(prepared: PreparedProjectRun) -> Result<RunOutcome, RunError> {
    let PreparedProjectRun {
        _output_directory,
        build_dir: build_directory,
        report,
        psi_work_budget,
        run_directories,
        program_launch,
        allow_compiler_invocation,
        allow_provider_loader,
        guest_arguments,
        keep_artifacts,
        stream_output,
    } = prepared;
    let Some(report) = report else {
        return Ok(RunOutcome {
            execution: TerminalOutcome::Completed(terminal_runtime::TerminalRuntimeObservation {
                synchronization_dispatch: "".into(),
                files: Default::default(),
                status: terminal_runtime::TerminalExecutionStatus::Complete(
                    terminal_runtime::TerminalExecutionResult::Unit,
                ),
                stdout: Vec::new(),
                stderr: Vec::new(),
                private_entry_ram: Vec::new(),
                effects: Vec::new(),
                work_usage: terminal_work::WorkMeter::with_budget(0).into_usage(),
                work_suspensions: 0,
                component_suspensions: 0,
            }),
        });
    };
    let outcome = TerminalOutcome::from(psi::execute(
        &report,
        Some(terminal_runtime::TerminalStandardInput::Stdin(
            std::io::stdin(),
        )),
        psi_work_budget,
        run_directories,
        program_launch,
        allow_compiler_invocation,
        allow_provider_loader,
        guest_arguments,
        if keep_artifacts {
            psi::Output::Capture
        } else if stream_output {
            psi::Output::Stream
        } else {
            psi::Output::CaptureStreams
        },
    ));
    if keep_artifacts && let TerminalOutcome::Completed(observation) = &outcome {
        // Only retain code after the host has admitted the actual installation.
        retained_artifacts::retain(&report, &build_directory)?;
        retain_terminal_observation(&build_directory, observation, psi_work_budget)?;
    }
    Ok(RunOutcome { execution: outcome })
}

fn retain_terminal_observation(
    build_directory: &std::path::Path,
    reference: &terminal_runtime::TerminalRuntimeObservation,
    psi_work_budget: u64,
) -> Result<(), RunError> {
    std::fs::write(build_directory.join("terminal.stdout"), &reference.stdout)
        .map_err(RunError::ReferenceOutput)?;
    std::fs::write(build_directory.join("terminal.stderr"), &reference.stderr)
        .map_err(RunError::ReferenceOutput)?;
    std::fs::write(
        build_directory.join("psi.work.tsv"),
        format_work_tsv(reference, psi_work_budget),
    )
    .map_err(RunError::ReferenceOutput)?;
    use std::fmt::Write as _;
    std::fs::write(
        build_directory.join("psi.dispatch"),
        reference.synchronization_dispatch.as_bytes(),
    )
    .map_err(RunError::ReferenceOutput)?;
    let mut events = String::with_capacity(reference.effects.len().saturating_mul(32));
    for effect in &reference.effects {
        let _ = writeln!(events, "{effect:?}");
    }
    std::fs::write(build_directory.join("terminal.effects"), events)
        .map_err(RunError::ReferenceOutput)?;
    for (position, contents) in &reference.private_entry_ram {
        std::fs::write(
            build_directory.join(format!("terminal.entry-ram.{position}.bin")),
            contents,
        )
        .map_err(RunError::ReferenceOutput)?;
    }
    Ok(())
}

fn format_work_tsv(
    reference: &terminal_runtime::TerminalRuntimeObservation,
    psi_work_budget: u64,
) -> String {
    format!(
        "work_budget\t{psi_work_budget}\nwork_used\t{}\nwork_schedule\t{:?}\n",
        reference.work_usage.total_units(),
        reference.work_usage.schedule(),
    )
}
