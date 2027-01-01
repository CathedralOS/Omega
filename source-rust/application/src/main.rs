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
// Each command owns its console output and exit status in commands/.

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

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

unsafe extern "C" {
    fn omega_set_mimalloc_defaults();
    fn omega_collect_mimalloc();
}

fn main() -> ExitCode {
    // SAFETY: Configure process-wide options once, before starting any workers.
    unsafe { omega_set_mimalloc_defaults() };
    worker_budget::register_phase_purge_hook(|| {
        // SAFETY: `mi_collect(true)` is thread-safe and reclaims only freed pages.
        unsafe { omega_collect_mimalloc() };
    });
    compiler::register_phase_purge_hooks();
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
        Invocation::RewriteHelp => println!("{}", arguments::source::RewriteUsage),
        Invocation::Version => println!(
            "omega {} ({}; {})",
            env!("OMEGA_VERSION"),
            env!("OMEGA_COMMIT"),
            env!("OMEGA_HOST")
        ),
        Invocation::ParseSource(path) => return commands::parse::run(&path),
        Invocation::FormatSource { input, check } => return commands::format::run(&input, check),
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
        | command @ Invocation::Chi(_)
        | command @ Invocation::Run(_)
        | command @ Invocation::Analyze(_)
        | command @ Invocation::Complexity(_)
        | command @ Invocation::RewriteSource(_)
        | command @ Invocation::InspectTerminal(_)
        | command @ Invocation::Package { .. }
        | command @ Invocation::AuditPackages(_) => {
            run_on_execution_budget(command, output);
        }
    }
    ExitCode::SUCCESS
}

fn run_on_execution_budget(
    invocation: Invocation,
    output: diagnostic_output::DiagnosticOutput,
) -> ! {
    let budget = match worker_budget::ExecutionBudget::for_host() {
        Ok(budget) => budget,
        Err(error) => {
            eprintln!("failed to start compiler workers: {error}");
            std::process::exit(1);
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
            Invocation::Chi(request) => commands::chi::run(request),
            Invocation::Analyze(request) => commands::analyze::run(request, output),
            Invocation::Complexity(request) => commands::complexity::run(request, output),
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
            | Invocation::RewriteHelp
            | Invocation::Version
            | Invocation::ParseSource(_)
            | Invocation::FormatSource { .. }
            | Invocation::InspectTerminal(InspectTerminalArguments::Artifact { .. })
            | Invocation::AuditSource(_) => {
                unreachable!("handled before worker startup")
            }
        }
        use std::io::Write as _;
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
        // Every command releases its temporary directories, output leases, and
        // flushed outputs before returning here. Exit directly so the OS
        // reclaims compiler arenas and worker-pool memory without recursive
        // Drop cascades.
        std::process::exit(0);
    });
    unreachable!("command execution exits directly after flushing outputs")
}

#[test]
fn mimalloc_defaults_respect_environment() {
    use std::process::Command;

    // mimalloc's verbose startup dump precedes main. Print the effective
    // options after applying our defaults in a fresh process instead.
    const PROBE: &str = "OMEGA_TEST_MIMALLOC_DEFAULTS";
    if std::env::var_os(PROBE).is_some() {
        unsafe extern "C" {
            fn mi_options_print();
        }
        // SAFETY: Only this test runs in the child, before any compiler workers.
        unsafe {
            omega_set_mimalloc_defaults();
            mi_options_print();
        }
        return;
    }

    let mut child = Command::new(std::env::current_exe().unwrap());
    child
        .args([
            "--exact",
            "mimalloc_defaults_respect_environment",
            "--test-threads=1",
        ])
        .env_clear()
        .env(PROBE, "1");
    let check = |command: &mut Command, delay: i32, decommits: bool, large_pages: bool| {
        let output = command.output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let settings = String::from_utf8_lossy(&output.stderr);
        for (name, value) in [
            ("purge_delay", delay),
            ("purge_decommits", i32::from(decommits)),
            ("allow_large_os_pages", i32::from(large_pages)),
        ] {
            let expected = format!("option '{name}': {value}");
            assert!(
                settings.lines().any(|line| line.trim_end() == expected),
                "{expected} missing from {settings}"
            );
        }
    };
    #[cfg(not(target_os = "macos"))]
    let (delay, decommits) = (3_600_000, true);
    #[cfg(target_os = "macos")]
    let (delay, decommits) = (1000, true);
    check(&mut child, delay, decommits, cfg!(target_os = "linux"));
    child
        .env("MIMALLOC_PURGE_DELAY", "37")
        .env(
            "MIMALLOC_PURGE_DECOMMITS",
            if decommits { "0" } else { "1" },
        )
        .env("MIMALLOC_ALLOW_LARGE_OS_PAGES", "0");
    check(&mut child, 37, !decommits, false);
}
