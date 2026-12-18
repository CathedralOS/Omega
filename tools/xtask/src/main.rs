/*
This is the single entry point for Omega's Rust-side repository tooling
(`mbx xtask <command>`). We dispatch every verification gate, formatter,
workspace/coordination helper, and bootstrap tool from one binary so all
subcommands share the same workspace-root resolution (`repo_root`) and
process-container / Git-locking primitives without per-script drift.

Most subcommands return `Result<(), u8>` and map through `ExitCode`. The one
exception is `gamma-invoke`, which calls `std::process::exit` directly because
a Windows Gamma evaluator can return a full 32-bit process status that would
be truncated by `u8`.

Status-printing commands route through `write_status`, which treats
`BrokenPipe` as a clean exit so callers piping into `head` or a prefix reader
do not turn an early close into a nonzero exit code.
*/

/*
The user-facing `usage()` text intentionally names the portable IR `Psi`
rather than the internal stage name `Terminal Psi`; the unit test at the
bottom enforces both that naming rule and that every dispatched subcommand
stays listed in `usage()`.
*/

mod alpha_forge;
mod audit_diff;
mod bench;
mod boundary;
mod branch_cleanup;
mod claims;
mod codex_run;
mod doctor;
mod execution;
mod fmt;
mod gamma_invoke;
mod host_ceiling;
mod optimization_inventory;
mod portable_services;
mod producer;
mod provenance;
mod qualification;
#[cfg(feature = "release-bundle")]
mod release;
mod repository;
mod rules;
mod rust_producer_omission;
mod samples;
mod source_closure;
mod status;
mod vm;
mod work_interval;
mod worktree;

use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

/// A status consumer may stop after reading a prefix of the output.
fn write_status(render: impl FnOnce(&mut dyn Write) -> io::Result<()>) -> Result<(), u8> {
    let mut output = io::stdout().lock();
    match render(&mut output).and_then(|()| output.flush()) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        Err(error) => {
            let _ = writeln!(io::stderr(), "xtask: could not write status: {error}");
            Err(1)
        }
    }
}

pub(crate) fn repo_root() -> Result<PathBuf, u8> {
    repository::current().map_err(|error| {
        eprintln!("xtask: {error}");
        1
    })
}

fn usage() -> &'static str {
    "\
usage: cargo xtask <command> [options]

verification and gates:
  check-rules               Verify commit lane, PR provenance, ratchets, and board hygiene
  check-boundary            Verify native/runtime production dependency and Psi/Omega boundaries
    --evaluate <build.omg> [--target <name>] [--profile <name>] [-- <build arguments>...]
  check-portable-services   Diff system's POSIX and Windows adapters for each portable call against a baseline
  sample-gate               Run differential native + Psi sample verification
  status-pack               Pack sample-gate JSON reports into the public /status/ snapshot
  qualify                   Run exact sample selections with retained producer evidence
  bench                     Run suite/v1, runtime/v1, diff/gate, collect-dashboard, and validate benchmark data
  audit-diff                Emit a compact raw-diff review packet with stale-main overlap and risk flags
  rust-producer-omission    Audit declared bootstrap dependencies (developer-only)
  vm                        Run LAN VM jobs under vm-heavy, fetch artifacts, and orchestrate measurements

formatting:
  fmt                       Format all workspace targets in bounded rustfmt chunks

coordination and workspace:
  doctor                    Run host toolchain and repository preflight checks
  claims                    Check PR overlap, manage work claims and hand off failures
  branch-cleanup            Report (or, with --delete, delete) stale merged remote branches
  worktree                  List, acquire/recycle, release, or clean isolated `.agents/worktree/` checkouts
  codex-run                 Acquire an isolated worktree and run `codex exec` with piped prompt EOF
  provenance                Emit the canonical model-audit footer from the active session transcript
  release-bundle            Build and smoke-test a native archive (--features release-bundle)

bootstrap tools:
  alpha-forge               Resolve an Alpha Windows .hex listing into the seed image
  gamma-invoke              Frame Gamma source and run one evaluator
  source-closure            Check and concatenate an ordered source-closure manifest"
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        println!("{}", usage());
        return ExitCode::SUCCESS;
    }
    let subcommand = args.remove(0);
    let result = match subcommand.as_str() {
        "fmt" => fmt::run(&args),
        "check-boundary" => boundary::run(&args),
        "branch-cleanup" => branch_cleanup::run(&args),
        "check-rules" => rules::run(&args),
        "check-portable-services" => portable_services::run(&args),
        "rust-producer-omission" => rust_producer_omission::run(&args),
        "sample-gate" => samples::run(&args),
        "status-pack" => status::run(&args),
        "qualify" => qualification::run(&args),
        "bench" => bench::run(&args),
        "audit-diff" => audit_diff::run(&args),
        "doctor" => doctor::run(&args),
        "claims" => claims::run(&args),
        "codex-run" => codex_run::run(&args),
        "provenance" => provenance::run(&args),
        #[cfg(feature = "release-bundle")]
        "release-bundle" => release::run(&args),
        "worktree" => worktree::run(&args),
        "alpha-forge" => alpha_forge::run(&args),
        // A Windows evaluator can return a full 32-bit process status.
        "gamma-invoke" => std::process::exit(gamma_invoke::run(&args)),
        "source-closure" => source_closure::run(&args),
        "vm" => vm::run(&args),
        other => {
            eprintln!("xtask: unknown command `{other}`\n\n{}", usage());
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(code) => ExitCode::from(code),
    }
}

#[cfg(test)]
mod tests {
    use super::usage;

    #[test]
    fn usage_uses_public_psi_name_and_lists_all_subcommands() {
        let help = usage();
        assert!(
            !help.contains("Terminal Psi"),
            "user-facing usage must use Psi, not Terminal Psi"
        );
        for cmd in [
            "fmt",
            "check-boundary",
            "check-rules",
            "check-portable-services",
            "rust-producer-omission",
            "sample-gate",
            "status-pack",
            "qualify",
            "bench",
            "audit-diff",
            "doctor",
            "claims",
            "codex-run",
            "provenance",
            "release-bundle",
            "worktree",
            "alpha-forge",
            "gamma-invoke",
            "source-closure",
            "vm",
        ] {
            assert!(help.contains(cmd), "usage missing subcommand `{cmd}`");
        }
    }
}
