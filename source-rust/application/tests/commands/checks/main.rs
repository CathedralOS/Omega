// Integration test suite for `omega --check`, Alpha bootstrap execution, stage telemetry,
// advisory diagnostics, and validation-subject boundaries.
//
// Each submodule invokes the compiled `omega` CLI against either staged temporary projects
// (`project::stage`) or repository fixtures (`support::repository_root()`), asserting exit
// codes, stderr diagnostics, and published artifacts. We cover target-specific checks,
// workspace member selection, spec-required refusals, unreachable branch/statement warnings,
// `--timings` stage counts, and four-way agreement between Psi, host native execution,
// the Alpha reference interpreter, and stamped Alpha seeds.
//
// Shared fixtures live under `tests/fixtures/` and `source-rust/application/tests/fixtures/`.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod alpha_bootstrap;
mod alpha_execution;
mod hosted_source_checks;
mod linux_riscv64;
mod spec_required_refusals;
mod target_check;
mod target_selected_implementations;
mod timings_tsv;
mod unreachable_branch_warnings;
mod unreachable_statement_warnings;
mod validation_subjects;
mod workspace_check;

#[test]
fn version_is_quiet_with_allocator_warnings_enabled() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .arg("--version")
        .env_clear()
        .env("MIMALLOC_SHOW_ERRORS", "1")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.starts_with(b"omega "), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}
