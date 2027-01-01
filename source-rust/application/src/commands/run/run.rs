// Console adapter for `omega run`.
//
// We wire runtime `--run-allow ProgramLaunch` delegation before any Build or
// guest starts, open saved `.psi` inputs if requested, prepare/compile inside
// the worker budget (warming the integer-proof prefix when multiple workers are
// available), and then interpret on the process main thread so platform GUI
// hosts such as macOS AppKit run on the OS main thread.
//
// Exit code mapping keeps CLI/runtime failures disjoint from guest exit codes:
// - `0`: guest returned `Unit`.
// - guest `return_code`: `ExternalCompletion`.
// - `203`: guest crashed in Psi.
// - `202`: compiler refusal was `Incomplete` (resource bound reached).
// - `200`: compilation failure, unavailable/failed runtime, budget exhaustion,
//   awaiting/pending host effect, or I/O failure.

use crate::arguments::RunArguments;
use crate::diagnostic_output::DiagnosticOutput;
use crate::execution::{
    RunError, RunRequest, TerminalOutcome, execute_prepared_project, prepare_project,
};
use compiler::CompilerRequestOutcome;
use std::io::Write;

pub(crate) fn run(
    arguments: RunArguments,
    output: DiagnosticOutput,
    budget: &worker_budget::ExecutionBudget,
) -> ! {
    let program_launch = if arguments.run_allow_program_launch {
        terminal_runtime::TerminalProgramLaunchDelegation::Granted(
            terminal_runtime::RuntimeProgramLaunchTable::new(),
        )
    } else {
        terminal_runtime::TerminalProgramLaunchDelegation::Unprovided
    };
    let artifact = if arguments
        .main_path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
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
    let run_request = RunRequest {
        run_directories: arguments.run_directories,
        program_launch,
        allow_compiler_invocation: arguments.run_allow_compiler_invocation,
        allow_provider_loader: arguments.run_allow_provider_loader,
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
        keep_artifacts: false,
        stream_output: true,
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
    let status = present_terminal(outcome.execution);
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
        let hexadecimal_contents = std::fmt::from_fn(|formatter| {
            for byte in contents {
                write!(formatter, "{byte:02x}")?;
            }
            Ok(())
        });
        let _ = writeln!(stderr, "entry RAM {position}: {hexadecimal_contents}");
    }
}

fn exit_run_error(error: RunError, output: DiagnosticOutput, heading: &str) -> ! {
    match &error {
        RunError::Compilation(rows) => eprintln!("{heading}{}", output.ordered(rows)),
        RunError::TemporaryStorage(_) | RunError::ReferenceOutput(_) => eprintln!("{error}"),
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
        RunError::TemporaryStorage(_) | RunError::ReferenceOutput(_) | RunError::Compilation(_) => {
            200
        }
    }
}

fn present_terminal(outcome: TerminalOutcome) -> i32 {
    use crate::execution::PsiTermination;
    let mut hint = "";
    if let TerminalOutcome::Completed(observation) = &outcome {
        forward_output_or_exit(&observation.stdout, &observation.stderr);
        print_private_entry_ram(&observation.private_entry_ram);
        if matches!(
            observation.status,
            terminal_runtime::TerminalExecutionStatus::SponsorExhausted(_)
        ) {
            hint = "; raise --psi-work-budget to permit more work";
        }
    }
    match PsiTermination::of(&outcome) {
        PsiTermination::Returned => return 0,
        PsiTermination::Exited(code) => return code,
        crash @ PsiTermination::Crashed(_) => {
            eprintln!("Psi crash: {}", crash.columns().1);
            return 203;
        }
        PsiTermination::Unavailable(reason) => eprintln!("Psi: UNAVAILABLE ({reason})"),
        PsiTermination::Failed(reason) => eprintln!("Psi execution FAILED: {reason}"),
        PsiTermination::Incomplete(reason) => eprintln!("Psi: {reason}{hint}"),
    }
    200
}
