/*

Entry point for the `omega` binary.

Help, version, single-file `parse`, artifact-only `psi inspect`, source audit,
and `packages discard-review` run directly on the main thread after argument
parsing. Other commands run on a compiler worker. Usage and thread-start
failures set the process exit code.
The source subsystem handles authored-file operations. The other command
adapters live in `commands::{compile, run, inspect, packages}`.

Before we touch `std::env::args_os()`, we check whether this process was
spawned as a native-provider helper (`run_native_provider_worker_if_requested`).
When an Omega program loads a foreign library at runtime, `terminal_runtime`
relaunches this same `omega` executable as a child process with an internal
environment protocol. If that protocol is present, the helper runs the foreign
call and exits the process directly; it never returns here.

*/

/*

Why compiling commands run on the invocation's execution budget
(`run_on_execution_budget`):

Parsing, lowered-form checking, and native completion all want parallel
workers. We create one `worker_budget::ExecutionBudget` here: a fixed set of
ordinary-stack workers shared by every parallel stage of this invocation. The
command runs on one of those workers, so nested checks inside package
readiness and compilation run inline, and source parsing, checking, and native
completion fan out onto the same workers instead of starting pools of their
own.

*/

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
        Invocation::FormatSource { paths, check } => {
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
        Invocation::InspectTerminal(request @ InspectTerminalArguments::Artifact { .. }) => {
            commands::inspect::run(request, output);
        }
        Invocation::AuditSource(request) => commands::packages::run_source_audit(request),
        Invocation::Package {
            command: PackageCommand::DiscardReview,
            options,
            accept_all,
        } => commands::packages::run(PackageCommand::DiscardReview, options, accept_all, output),
        command => return run_on_execution_budget(command, output),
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
