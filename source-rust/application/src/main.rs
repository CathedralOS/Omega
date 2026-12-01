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

Why the whole command runs on the invocation's execution budget
(`run_with_large_stack`):

Deep recursive AST, type, and proof traversals in the compiler can blow the
operating system's default main-thread stack (1 MB on Windows, 8 MB on Linux
and macOS), and parsing and native completion both want parallel workers.
We create one `worker_budget::ExecutionBudget` here: a fixed set of
256 MB-stack workers shared by every parallel stage of this invocation. The
command runs on one of those workers, so `run_on_compile_thread` checks inside
package readiness and compilation run inline, and source parsing and native
completion fan out onto the same workers instead of starting pools of their
own.

*/

mod arguments;
mod commands;
mod diagnostic_output;
mod execution;
mod inspection;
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
        Invocation::InspectTerminal(request @ InspectTerminalArguments::Artifact { .. }) => {
            commands::inspect::run(request, output);
        }
        Invocation::AuditSource(request) => commands::packages::run_source_audit(request),
        Invocation::Package {
            command: PackageCommand::DiscardReview,
            options,
            accept_all,
        } => commands::packages::run(PackageCommand::DiscardReview, options, accept_all, output),
        command => return run_with_large_stack(command, output),
    }
    ExitCode::SUCCESS
}

fn run_with_large_stack(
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
    budget.run(move || match invocation {
        Invocation::Compile(request) => commands::compile::run(request, output),
        Invocation::Run(request) => commands::run::run(request),
        Invocation::InspectTerminal(request @ InspectTerminalArguments::Source { .. }) => {
            commands::inspect::run(request, output);
        }
        Invocation::Package {
            command,
            options,
            accept_all,
        } => commands::packages::run(command, options, accept_all, output),
        Invocation::AuditPackages(request) => commands::packages::run_audit(request),
        Invocation::Help(_)
        | Invocation::Version
        | Invocation::ParseSource(_)
        | Invocation::InspectTerminal(InspectTerminalArguments::Artifact { .. })
        | Invocation::AuditSource(_) => {
            unreachable!("handled before worker startup")
        }
    });
    ExitCode::SUCCESS
}
