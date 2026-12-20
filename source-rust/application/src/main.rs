// Entry point for the `omega` binary.
//
// Before we touch `std::env::args_os()`, we check whether this process was
// relaunched as an internal worker: `build_program_launch::run_worker_if_requested`
// handles sandboxed Build program launches, and
// `terminal_runtime::run_native_provider_worker_if_requested` handles foreign
// library calls during interpretation. Both check an internal environment
// protocol, run the delegated work, and exit the process directly without
// returning here.
//
// For normal CLI invocations, we parse arguments and run lightweight commands
// (`help`, `version`, single-file `parse`/`format`, artifact-only `psi inspect`,
// source audit, and `packages discard-review`) directly on the main thread.
// Every other command runs on a shared `worker_budget::ExecutionBudget` via
// `run_on_execution_budget`, and we flush pending core-store writes before
// returning. Usage and worker-startup failures set the process exit code.
// The source subsystem handles authored-file operations; the remaining command
// adapters live in `commands::{analyze, compile, inspect, packages, rewrite, run}`.

// Why compiling commands share one `ExecutionBudget` (`run_on_execution_budget`):
//
// Parsing, lowered-form checking, and native completion all want parallel
// workers. We create one `worker_budget::ExecutionBudget` here—a fixed set of
// ordinary-stack workers shared by every parallel stage of this invocation.
// Running the command inside that budget lets nested checks in package readiness
// and compilation execute inline while source parsing, checking, and native
// completion fan out onto the same workers instead of spawning nested pools.
// For `Compile` with more than one worker, we also warm the integer-proof prefix
// asynchronously on a sibling worker so it overlaps with project opening.

#![deny(clippy::wildcard_enum_match_arm)]

#[path = "arguments/arguments.rs"]
mod arguments;
mod commands;
mod diagnostic_output;
#[path = "execution/execution.rs"]
mod execution;
#[path = "inspection/inspection.rs"]
mod inspection;
#[path = "saved_program/saved_program.rs"]
mod saved_program;

use arguments::{InspectTerminalArguments, Invocation};
use package_manager::PackageCommand;
use std::process::ExitCode;

#[cfg(feature = "allocation-stats")]
mod allocation_stats;

#[cfg(not(feature = "allocation-stats"))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() -> ExitCode {
    build_program_launch::run_worker_if_requested();
    terminal_runtime::run_native_provider_worker_if_requested();
    let (invocation, output) = match arguments::parse(std::env::args_os().skip(1)) {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("{}", error.message);
            return ExitCode::from(error.exit);
        }
    };
    match invocation {
        Invocation::Help(usage) => println!("{usage}"),
        Invocation::Version => println!(
            "omega {} ({}; {})",
            env!("OMEGA_VERSION"),
            env!("OMEGA_COMMIT"),
            env!("OMEGA_HOST")
        ),
        Invocation::ParseSource(path) => {
            if let Err(error) = omega_source::parse_file(&path) {
                eprintln!("{error}");
                return ExitCode::FAILURE;
            }
        }
        Invocation::FormatSource {
            paths,
            check,
            stdin,
        } => {
            if stdin {
                use std::io::{Read, Write};
                let mut source_text = String::new();
                if let Err(error) = std::io::stdin().read_to_string(&mut source_text) {
                    eprintln!("failed to read stdin: {error}");
                    return ExitCode::FAILURE;
                }
                match omega_source::format_text(&source_text) {
                    Ok(formatted) => {
                        if check {
                            if formatted != source_text {
                                eprintln!("needs formatting: <stdin>");
                                return ExitCode::FAILURE;
                            }
                        } else if let Err(error) = std::io::stdout().write_all(formatted.as_bytes())
                        {
                            eprintln!("failed to write stdout: {error}");
                            return ExitCode::FAILURE;
                        }
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                match omega_source::format_paths(&paths, check) {
                    Ok(report) => {
                        if check && !report.changed_files.is_empty() {
                            for path in &report.changed_files {
                                eprintln!("needs formatting: {}", path.display());
                            }
                            return ExitCode::FAILURE;
                        }
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        }
        Invocation::InspectTerminal(request @ InspectTerminalArguments::Artifact { .. }) => {
            commands::inspect::run(request, output);
        }
        Invocation::AuditSource(request) => commands::packages::run_source_audit(request),
        Invocation::Package {
            command: PackageCommand::DiscardReview,
            options,
            accept_all,
        } => commands::packages::run(PackageCommand::DiscardReview, options, accept_all, output),
        command @ Invocation::ListProfiles(_)
        | command @ Invocation::Compile(_)
        | command @ Invocation::Run(_)
        | command @ Invocation::Analyze(_)
        | command @ Invocation::Complexity(_)
        | command @ Invocation::RewriteSource(_)
        | command @ Invocation::InspectTerminal(_)
        | command @ Invocation::Package { .. }
        | command @ Invocation::AuditPackages(_) => {
            return run_on_execution_budget(command, output);
        }
    }
    ExitCode::SUCCESS
}

fn run_on_execution_budget(
    invocation: Invocation,
    output: diagnostic_output::DiagnosticOutput,
) -> ExitCode {
    let budget = match worker_budget::ExecutionBudget::for_host() {
        Ok(budget) => budget,
        Err(error) => {
            eprintln!("failed to start compiler workers: {error}");
            return ExitCode::FAILURE;
        }
    };
    if let Invocation::Run(request) = invocation {
        commands::run::run(request, output, &budget);
    }
    budget.run(move || {
        if matches!(invocation, Invocation::Compile(_)) && worker_budget::current_workers() > 1 {
            worker_budget::spawn(compiler::warm_integer_proof_prefix);
        }
        match invocation {
            Invocation::ListProfiles(path) => commands::compile::list_profiles(&path),
            Invocation::Compile(request) => commands::compile::run(request, output),
            Invocation::Analyze(request) => commands::analyze::run(request, output),
            Invocation::Complexity(request) => commands::inspect::complexity(request, output),
            Invocation::RewriteSource(request) => commands::rewrite::run(request, output),
            Invocation::InspectTerminal(request @ InspectTerminalArguments::Source { .. }) => {
                commands::inspect::run(request, output);
            }
            Invocation::Package {
                command,
                options,
                accept_all,
            } => commands::packages::run(command, options, accept_all, output),
            Invocation::AuditPackages(request) => commands::packages::run_audit(request),
            Invocation::Run(_)
            | Invocation::Help(_)
            | Invocation::Version
            | Invocation::ParseSource(_)
            | Invocation::FormatSource { .. }
            | Invocation::InspectTerminal(InspectTerminalArguments::Artifact { .. })
            | Invocation::AuditSource(_) => {
                unreachable!("handled before worker startup")
            }
        }
    });
    package_compilation::flush_pending_core_store_writes();
    ExitCode::SUCCESS
}
