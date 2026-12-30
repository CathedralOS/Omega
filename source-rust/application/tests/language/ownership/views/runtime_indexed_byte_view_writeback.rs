// We check that runtime-indexed byte-view field stores update only the selected
// slot, keep sibling elements alive until replacement, and require proven
// bounds and established storage.

#[path = "../../../support/project.rs"]
mod project;
#[path = "../../../support/mod.rs"]
mod support;

use project::{build_and_run, omega};
use std::path::{Path, PathBuf};
use std::process;

fn project(relative: &str, fixture: &str) -> PathBuf {
    support::repository_root().join(relative).join(fixture)
}

fn report(output: &process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

// We run `omega run` and also emit the checked Psi artifact via `--emit-psi`
// so we can reopen and inspect its lowered store/release order.
fn run_and_reopen(project: &Path) -> String {
    let interpreted = omega(project, &["run", "build.omg"]);
    let psi = report(&interpreted);
    assert!(
        interpreted.status.success() && interpreted.stdout.is_empty(),
        "{psi}"
    );
    let compiled = build_and_run(project, &["build.omg"]);
    assert!(compiled.status.success(), "{}", report(&compiled));

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "indexed-view-writeback",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("program.psi");
    let emitted = omega(
        project,
        &[
            "build",
            "--emit-psi",
            artifact.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(emitted.status.success(), "{}", report(&emitted));
    let output = omega(
        project,
        &["psi", "inspect", "--artifact", artifact.to_str().unwrap()],
    );
    let inspected = report(&output);
    assert!(output.status.success(), "{inspected}");
    inspected
}

fn indexed_view_store(inspected: &str) -> usize {
    let store = inspected
        .lines()
        .position(|line| {
            line.contains("kind=StructuralByteViewFieldStore {")
                && line.contains("path: [RuntimeIndex {")
                && line.contains("obligation: ObligationId(")
        })
        .unwrap_or_else(|| panic!("{inspected}"));
    for index in ["FixedIndex(0)", "FixedIndex(1)"] {
        assert!(
            inspected.lines().any(|line| {
                line.contains("kind=StructuralByteSequenceFieldLength") && line.contains(index)
            }),
            "{inspected}"
        );
    }
    store
}

#[test]
fn a_call_replaces_only_the_selected_byte_view() {
    let project = project(
        "source-rust/application/tests/fixtures/ownership/run",
        "runtime_indexed_byte_view_writeback",
    );
    indexed_view_store(&run_and_reopen(&project));
}

#[test]
fn a_runtime_store_keeps_the_old_owned_array_contents_until_replacement() {
    let project = project(
        "source-rust/application/tests/fixtures/ownership/run",
        "owned_runtime_indexed_byte_view_writeback",
    );
    let inspected = run_and_reopen(&project);
    let store = indexed_view_store(&inspected);
    assert!(
        !inspected.lines().take(store).any(|line| {
            line.contains("kind=ReleaseReference {") && line.contains("FixedIndex(1)")
        }),
        "{inspected}"
    );
    let sibling_read = inspected.lines().position(|line| {
        line.contains("kind=StructuralByteSequenceFieldLength") && line.contains("FixedIndex(0)")
    });
    let sibling_release = inspected.lines().position(|line| {
        line.contains("kind=ReleaseReference {") && line.contains("FixedIndex(0)")
    });
    assert!(
        sibling_read
            .zip(sibling_release)
            .is_some_and(|(read, release)| store < read && read < release),
        "{inspected}"
    );
}

#[test]
fn an_indexed_store_refuses_an_owned_array_with_a_moved_element() {
    let project = project(
        "source-rust/application/tests/fixtures/borrows/fail",
        "owned_runtime_indexed_byte_view_writeback",
    );
    let output = omega(&project, &["--check", "build.omg"]);
    let refused = report(&output);
    assert_eq!(output.status.code(), Some(1), "{refused}");
    assert!(
        refused.contains("unestablished storage") && refused.contains("main.omg:11:39"),
        "{refused}"
    );
}

#[test]
fn a_written_entry_contract_cannot_omit_the_store_bound() {
    let project = project(
        "source-rust/application/tests/fixtures/borrows/fail",
        "runtime_indexed_byte_view_writeback",
    );
    let output = omega(&project, &["--check", "build.omg"]);
    let refused = report(&output);
    assert_eq!(output.status.code(), Some(1), "{refused}");
    assert!(
        refused.lines().any(|line| {
            line.contains("cannot prove operation safety in machine `replace_identifier` state `entry`: cannot prove index is within length 2.")
        }),
        "{refused}"
    );
    assert!(refused.contains("main.omg:6:21"), "{refused}");
}

#[test]
fn a_view_through_a_selected_inline_record_keeps_its_source() {
    let build = include_str!("../../../fixtures/ownership/run/indexed_field_reborrow/build.omg");
    let probe = include_str!("../../../fixtures/ownership/run/indexed_field_reborrow/probe.omg");
    let (_scratch, report) = project::stage_and_assert_omega_succeeds(
        "indexed-field-reborrow",
        &[("build.omg", build), ("probe.omg", probe)],
        &["build", "--compare-tests", "build.omg"],
    );
    assert!(report.contains("native/Psi comparison agrees"), "{report}");
}

#[test]
fn a_live_indexed_reborrow_prevents_an_overlapping_write() {
    let project = project(
        "source-rust/application/tests/fixtures/borrows/fail",
        "indexed_field_overlap",
    );
    let output = omega(&project, &["--check", "--verify", "build.omg"]);
    let refused = report(&output);
    assert_eq!(output.status.code(), Some(1), "{refused}");
    assert!(
        refused.contains("conflicting loans") && refused.contains("probe.omg:26:36"),
        "{refused}"
    );
}
