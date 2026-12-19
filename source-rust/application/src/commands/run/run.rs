// Console adapter for `omega run`.
//
// We pin runtime `--run-program` bindings before any Build or guest starts,
// open saved `.psi` inputs if requested, and branch between batch case runs
// (`--inputs`/`--input` + `--outputs`) and single execution. For a single run,
// we prepare/compile inside the worker budget (warming the integer-proof
// prefix when multiple workers are available) and then interpret on the
// process main thread so platform GUI hosts such as macOS AppKit run on the
// OS main thread.
//
// Exit code mapping keeps CLI/runtime failures disjoint from guest exit codes:
// - `0`: guest returned `Unit` (or `--outputs` recorded a completed execution).
// - guest `return_code`: `ExternalCompletion`.
// - `203`: guest crashed in Psi.
// - `202`: compiler refusal was `Incomplete` (resource bound reached).
// - `200`: compilation failure, unavailable/failed runtime, budget exhaustion,
//   awaiting/pending host effect, or I/O failure.
use omega::observation;

use crate::arguments::RunArguments;
use crate::diagnostic_output::DiagnosticOutput;
use crate::execution::{
    CaseRunRequest, RunError, RunRequest, TerminalOutcome, execute_prepared_project,
    prepare_project, run_project_cases,
};
use compiler::CompilerRequestOutcome;
use std::io::Write;

use std::path::PathBuf;

pub(crate) fn run(
    mut arguments: RunArguments,
    output: DiagnosticOutput,
    budget: &worker_budget::ExecutionBudget,
) -> ! {
    // Pin runtime `--run-program` executables before any Build or guest starts
    // so replacing a file on disk cannot alter an already granted binary.
    let program_launch = std::mem::take(&mut arguments.run_programs)
        .pin()
        .unwrap_or_else(|why| {
            eprintln!("runtime ProgramLaunch grant failed: {why}");
            std::process::exit(200);
        });
    let artifact = if arguments
        .main_path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"))
    {
        Some(
            crate::saved_program::input::open_run_program(
                &arguments.main_path,
                arguments.trusted_artifact.as_deref(),
                arguments.max_psi_input_bytes,
            )
            .unwrap_or_else(|diagnostics| {
                exit_run_error(
                    RunError::Compilation(diagnostics),
                    output,
                    "compilation failed",
                )
            }),
        )
    } else {
        None
    };
    if let Some(outputs) = arguments.outputs.clone()
        && (arguments.inputs.is_some() || !arguments.input_files.is_empty())
    {
        budget.run(move || {
            if worker_budget::current_workers() > 1 {
                worker_budget::spawn(compiler::warm_integer_proof_prefix);
            }
            run_cases(arguments, program_launch, outputs, artifact, output);
        });
    }
    let keep = arguments.keep;
    let outputs_directory = arguments.outputs;
    let run_request = RunRequest {
        run_directories: arguments.run_directories,
        program_launch,
        guest_arguments: arguments.guest_arguments,
        build_snapshot: crate::arguments::build_snapshot(
            arguments.profile_name,
            arguments.build_arguments,
            arguments.build_inputs,
            arguments.build_directories,
        ),
        root_path: arguments.main_path,
        target_name: arguments.target_name,
        psi_work_budget: arguments.psi_work_budget,
        keep_artifacts: keep,
        stream_output: outputs_directory.is_none() && !keep,
        test_selection: arguments.test_selection,
    };
    // Prepare on the compiler worker budget, then interpret on the process main
    // thread so platform GUI hosts (such as macOS AppKit) run on the OS main thread.
    let prepared = match budget.run(move || {
        if worker_budget::current_workers() > 1 {
            worker_budget::spawn(compiler::warm_integer_proof_prefix);
        }
        prepare_project(artifact, run_request, |row| eprintln!("{row}"))
    }) {
        Ok(prepared) => prepared,
        Err(error) => exit_run_error(error, output, "Psi compile FAILED:"),
    };
    let outcome = match execute_prepared_project(prepared) {
        Ok(outcome) => outcome,
        Err(error) => exit_run_error(error, output, "Psi compile FAILED:"),
    };
    package_compilation::flush_pending_core_store_writes();
    if let Some(directory) = outputs_directory {
        if keep {
            eprintln!("build dir kept: {}", outcome.build_dir.display());
        }
        match observation::write(&directory, &outcome.execution) {
            Ok(true) => std::process::exit(0),
            Ok(false) => std::process::exit(200),
            Err(error) => {
                eprintln!(
                    "cannot write execution observation in {}: {error}",
                    directory.display()
                );
                std::process::exit(200);
            }
        }
    }
    let status = present_terminal(outcome.execution);
    if keep {
        eprintln!("build dir kept: {}", outcome.build_dir.display());
    }
    std::process::exit(status);
}

fn present_terminal(outcome: TerminalOutcome) -> i32 {
    use terminal_runtime::{TerminalExecutionResult, TerminalExecutionStatus};
    let observation = match outcome {
        TerminalOutcome::Completed(observation) => observation,
        TerminalOutcome::Unavailable(reason) => {
            eprintln!("Psi: UNAVAILABLE ({reason})");
            return 200;
        }
        TerminalOutcome::Failed(reason) => {
            eprintln!("Psi execution FAILED: {reason}");
            return 200;
        }
    };
    forward_output_or_exit(&observation.stdout, &observation.stderr);
    print_private_entry_ram(&observation.private_entry_ram);
    match observation.status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => 0,
        TerminalExecutionStatus::ExternalCompletion(completion) => completion.return_code,
        TerminalExecutionStatus::Crashed(crash) => {
            eprintln!("Psi crash: {:?}", crash.cause);
            203
        }
        TerminalExecutionStatus::Complete(result) => {
            eprintln!("Psi: program entry returned a non-process result: {result:?}");
            200
        }
        TerminalExecutionStatus::SponsorExhausted(exhaustion) => {
            eprintln!("Psi: {exhaustion}; raise --psi-work-budget to permit more work");
            200
        }
        TerminalExecutionStatus::AwaitingEffect(site) => {
            eprintln!("Psi: execution awaits host readiness at {site:?}");
            200
        }
        TerminalExecutionStatus::HostComputationPending(site) => {
            eprintln!("Psi: execution has an unfinished host computation at {site:?}");
            200
        }
    }
}

fn run_cases(
    arguments: RunArguments,
    program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    outputs: PathBuf,
    artifact: Option<psi_authorization::AdmittedTerminalArtifact>,
    output: DiagnosticOutput,
) -> ! {
    let cases = match &arguments.inputs {
        Some(inputs) => {
            let entries = std::fs::read_dir(inputs).and_then(|entries| {
                let mut paths = Vec::new();
                for entry in entries {
                    let entry = entry?;
                    let file_name = entry.file_name();
                    if std::path::Path::new(&file_name)
                        .extension()
                        .is_some_and(|extension| extension == "stdin")
                    {
                        paths.push(entry.path());
                    }
                }
                Ok(paths)
            });
            let mut cases = match entries {
                Ok(paths) => paths,
                Err(error) => {
                    eprintln!("cannot read --inputs {}: {error}", inputs.display());
                    std::process::exit(200);
                }
            };
            cases.sort();
            if cases.is_empty() {
                eprintln!("--inputs {} holds no *.stdin files", inputs.display());
                std::process::exit(200);
            }
            cases
        }
        None => arguments.input_files,
    };
    let outcome = match run_project_cases(
        artifact,
        CaseRunRequest {
            run_directories: arguments.run_directories,
            program_launch,
            guest_arguments: arguments.guest_arguments,
            build_snapshot: crate::arguments::build_snapshot(
                arguments.profile_name,
                arguments.build_arguments,
                arguments.build_inputs,
                arguments.build_directories,
            ),
            root_path: arguments.main_path,
            target_name: arguments.target_name,
            psi_work_budget: arguments.psi_work_budget,
            inputs: cases,
            output_directory: outputs.clone(),
            keep_artifacts: arguments.keep,
        },
        |row| eprintln!("{row}"),
    ) {
        Ok(outcome) => outcome,
        Err(error) => exit_run_error(error, output, "compilation failed"),
    };
    let mut status = 0;
    for case in &outcome.cases {
        let (kind, detail) = case.termination.columns();
        eprintln!("case {}: Psi {kind} {detail}", case.name);
        if !case.termination.complete() {
            status = 200;
        }
    }
    eprintln!(
        "{} cases; streams and results.tsv in {}",
        outcome.cases.len(),
        outputs.display()
    );
    if arguments.keep {
        eprintln!("build dir kept: {}", outcome.build_dir.display());
    }
    std::process::exit(status);
}

fn forward_output_or_exit(stdout: &[u8], stderr: &[u8]) {
    let result = (|| -> std::io::Result<()> {
        let mut standard_output = std::io::stdout().lock();
        standard_output.write_all(stdout)?;
        standard_output.flush()?;
        let mut standard_error = std::io::stderr().lock();
        standard_error.write_all(stderr)?;
        standard_error.flush()
    })();
    if let Err(error) = result {
        let _ = writeln!(
            std::io::stderr().lock(),
            "cannot forward program output: {error}"
        );
        std::process::exit(200);
    }
}

fn print_private_entry_ram(private_entry_ram: &[(u32, Vec<u8>)]) {
    if private_entry_ram.is_empty() {
        return;
    }
    let mut stderr = std::io::stderr().lock();
    for (position, contents) in private_entry_ram {
        let hex = std::fmt::from_fn(|formatter| {
            for byte in contents {
                write!(formatter, "{byte:02x}")?;
            }
            Ok(())
        });
        let _ = writeln!(stderr, "entry RAM {position}: {hex}");
    }
}

fn exit_run_error(error: RunError, output: DiagnosticOutput, heading: &str) -> ! {
    match &error {
        RunError::Compilation(rows) => eprintln!("{heading}{}", output.ordered(rows)),
        RunError::TemporaryStorage(_)
        | RunError::StandardInput(_)
        | RunError::ReferenceOutput(_) => eprintln!("{error}"),
    }
    std::process::exit(compile_failure_status(&error))
}

fn compile_failure_status(error: &RunError) -> i32 {
    match error {
        RunError::Compilation(diagnostics)
            if matches!(
                CompilerRequestOutcome::of_refusal(diagnostics),
                CompilerRequestOutcome::Incomplete(_)
            ) =>
        {
            202
        }
        RunError::TemporaryStorage(_)
        | RunError::StandardInput(_)
        | RunError::ReferenceOutput(_)
        | RunError::Compilation(_) => 200,
    }
}
