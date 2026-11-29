//! `size_of<T>()` and `align_of<T>()` report the layout the selected policy
//! laid out for the target (layouts/plans.md, "Queries consume the same exact
//! schema, target and layout-policy application as placement and ABI").
//! The value form observes the borrowed location and can appear in the
//! guarantee on the machine that returns its alignment.

#[path = "support/declared_exit.rs"]
mod declared_exit;
use declared_exit::project;
mod support;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(path: &str) -> PathBuf {
    support::repository_root().join(path)
}

fn check(directory: &Path, entry: &str) -> (Output, String) {
    let output = project::omega(directory, &["--check", entry]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    (output, report)
}

#[test]
fn layout_queries_observe_the_selected_c_layout_in_native_and_psi() {
    let project =
        fixture("source-rust/application/tests/fixtures/layouts/run/c_layout_size_alignment_query");
    declared_exit::assert_declared_exit(&project, "main.omg");

    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "saved-c-layout-query", false,
    ).unwrap();
    let saved = scratch.path().join("query.psi");
    let output = project::omega(
        &project,
        &["--emit-psi", saved.to_str().unwrap(), "--target", "linux_x86_64", "build.omg"],
    );
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let artifact = std::fs::read(saved).unwrap();
    let _reconstructed = terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact)
        .expect("the saved schema reconstructs the target's address field geometry");
}

#[test]
fn a_layout_query_of_a_record_the_policy_cannot_lay_out_is_refused() {
    let project = fixture(
        "source-rust/application/tests/fixtures/layouts/fail/c_layout_unsupported_size_query",
    );
    let (output, report) = check(&project, "main.omg");
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("layout policy for `Nested`")
            && report.contains("entry_count 65 is outside 0..=64"),
        "{report}"
    );
}

#[test]
fn a_call_returns_the_borrowed_locations_alignment_in_native_and_psi() {
    let project =
        fixture("source-rust/application/tests/fixtures/layouts/run/borrowed_alignment_contract");
    declared_exit::assert_declared_exit(&project, "build.omg");
}

#[test]
fn a_literal_cannot_stand_in_for_a_borrowed_locations_alignment() {
    let project =
        fixture("source-rust/application/tests/fixtures/layouts/fail/borrowed_alignment_contract");
    let (output, report) = check(&project, "build.omg");
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from alignment"),
        "{report}"
    );
}

#[test]
fn a_layout_query_preserves_the_last_value_stored_in_a_field() {
    let source = r#"data Cell { field: u16; }
machine main() crashes Trap {
    let mutable cell: Cell = Cell { field: 0u16 };
    cell.field = 3u16;
    transition size_of::<Cell>() == 2u64 && cell.field == 3u16 {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() { crash Trap; }
}"#;
    let fixture = project::stage(
        "stored-field-layout-guard",
        &[("main.omg", source), ("expected_native_exit.txt", "0")],
    );
    declared_exit::assert_declared_exit(fixture.path(), "main.omg");

    let overwritten = source.replace(
        "cell.field = 3u16;",
        "cell.field = 3u16;\n    cell.field = 4u16;",
    );
    project::write(fixture.path(), &[("main.omg", &overwritten)]);
    let run = project::omega(fixture.path(), &["run", "main.omg"]);
    let report = String::from_utf8_lossy(&run.stderr);
    assert!(
        !run.status.success() && report.contains("Psi crash: Trap"),
        "{report}"
    );
}

#[test]
fn indexed_and_shorthand_integer_operands_query_the_same_storage() {
    let source = r"const u13: u64 = 7u64;
machine value<const N: u64>() -> u64 { N }
machine select<T>() -> u64 { 11u64 }
machine main() crashes Trap {
    let bytes: u64 = size_of::<u13>();
    let alignment: u64 = align_of::<i<65>>();
    match bytes >= 2u64 && bytes == size_of::<u<13>>()
        && size_of::<i65>() >= 9u64 && alignment == align_of::<i65>()
        && alignment > 0u64 && value::<u13>() == 7u64
        && select::<u<13>>() == 11u64 {
        true -> {}, false -> { crash Trap; },
    }
}";
    let fixture = project::stage(
        "indexed-integer-layout-queries",
        &[("main.omg", source), ("expected_native_exit.txt", "0")],
    );
    declared_exit::assert_declared_exit(fixture.path(), "main.omg");
}
