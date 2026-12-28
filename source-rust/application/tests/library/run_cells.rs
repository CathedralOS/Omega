//! Cell ownership is a property of Run, independent of the collection using it.
#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};

const BUILD: &str = include_str!("../fixtures/collections/run_cells/host.omg");
const PRELUDE: &str = include_str!("../fixtures/collections/run_cells/support.omg");

fn command(directory: &std::path::Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

fn run_psi_and_native(name: &str, body: &str) {
    let source = format!("{PRELUDE}\n{body}");
    let directory = project::stage(name, &[("main.omg", &source), ("build.omg", BUILD)]);

    let interpreted = command(directory.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&interpreted.stderr);
    assert!(
        interpreted.status.success(),
        "Psi failed for {name}:\n{report}"
    );

    let native =
        project::build_and_run_command(command(directory.path()).args(["build", "build.omg"]));
    assert!(
        native.compiler.status.success(),
        "Native build failed for {name}:\n{}",
        String::from_utf8_lossy(&native.compiler.stderr)
    );
    let guest = native.execution.expect("native guest execution");
    assert!(
        guest.status.success(),
        "Native run failed for {name}: {guest:?}"
    );
}

#[test]
fn linear_cell_transfer() {
    run_psi_and_native(
        "run-linear",
        include_str!("../fixtures/collections/run_cells/linear.omg"),
    );
}

#[test]
fn zero_sized_cell_transfer() {
    run_psi_and_native(
        "run-zero-sized",
        include_str!("../fixtures/collections/run_cells/zero_sized.omg"),
    );
}

#[test]
fn loan_cell_transfer() {
    run_psi_and_native(
        "run-loan",
        include_str!("../fixtures/collections/run_cells/loan.omg"),
    );
}

#[test]
fn rejected_cell_transfer() {
    run_psi_and_native(
        "run-rejected",
        include_str!("../fixtures/collections/run_cells/rejected.omg"),
    );
}

#[test]
fn run_custody_refuses_invalid_transfers_and_lender_writes() {
    for (name, body, reason) in [
        (
            "run-loan-conflict",
            include_str!("../fixtures/collections/run_cells/loan_conflict.omg"),
            "storage is changed while a conflicting reference remains live",
        ),
        (
            "run-leak",
            include_str!("../fixtures/collections/run_cells/leak.omg"),
            "a linear value is still held",
        ),
        (
            "run-release",
            include_str!("../fixtures/collections/run_cells/release.omg"),
            "cannot prove requires contract for call release_empty",
        ),
        (
            "run-empty",
            include_str!("../fixtures/collections/run_cells/empty.omg"),
            "cannot prove requires contract for call extract_cell",
        ),
    ] {
        let source = format!("{PRELUDE}\n{body}");
        let directory = project::stage(name, &[("main.omg", &source), ("build.omg", BUILD)]);
        let rejected = command(directory.path())
            .args(["psi", "inspect", "--machine", "invalid", "build.omg"])
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            !rejected.status.success() && report.contains(reason),
            "{name}: {report}"
        );
    }
}
