// Integration test suite for Build-registered test groups (`wiki/spec/build/testing.md`).
//
// Each submodule stages a small Omega project into a temporary directory via `project`,
// invokes the compiled `omega` CLI (`build --tests`, `build --compare-tests`, or
// `run --tests`), and checks both the exit status and the structured per-test report.
// Every machine that satisfies a registered `builder.tests.group::<...>()` requirement is
// lowered and checked as its own root, executed on the Psi interpreter and (when available
// on the host) natively, and compared for termination, stdout, stderr, and declared file
// outputs. A crashing, mismatched, or unrunnable test refuses publication.
//
// Shared fixtures live under `tests/fixtures/build/run/` and `tests/fixtures/providers/run/`.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

mod build_test_group_settings;
mod build_test_groups;
mod registered_fixed_array_slice_windows;
mod registered_private_filesystem;
mod registered_streams;
mod registered_test_adapter;
mod registered_test_selection;

#[track_caller]
pub(crate) fn test_report_row<'a>(report: &'a str, test_name: &str, group_name: &str) -> &'a str {
    let label = format!("test `{test_name}` in group `{group_name}`");
    report
        .lines()
        .find(|line| line.contains(&label))
        .unwrap_or_else(|| panic!("missing result for `{test_name}` in `{group_name}`:\n{report}"))
}

#[track_caller]
pub(crate) fn assert_test_agreed_both_engines(report: &str, test_name: &str, group_name: &str) {
    let row = test_report_row(report, test_name, group_name);
    assert!(
        row.contains("passed on Psi interpreter, native")
            && row.contains("native/Psi comparison agrees"),
        "{row}"
    );
}
