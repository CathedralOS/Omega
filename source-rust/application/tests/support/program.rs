// Test-support harness for staging inline Omega programs or `build.omg`/`main.omg`
// fixtures and running checks or silent-return assertions against `omega`.
#![allow(dead_code)]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::Output;

#[path = "observations.rs"]
pub(crate) mod observations;
pub(crate) use observations::project;

const BUILD_INPUTS: &[&str] = &[
    "--build-input",
    "build.omg",
    "--build-input",
    "main.omg",
    "build.omg",
];

/// Each execution path and checker receives its own copy of the source.
fn source_project(source: &str) -> TemporaryDirectory {
    project::stage("omega-test-program", &[("main.omg", source)])
}

fn fixture_project(fixture: &Path) -> TemporaryDirectory {
    let scratch = TemporaryDirectory::create("omega-build-fixture", false).unwrap();
    for name in ["build.omg", "main.omg"] {
        std::fs::copy(fixture.join(name), scratch.path().join(name)).unwrap();
    }
    scratch
}

pub fn invoke(source: &str, arguments: &[&str]) -> (Output, String) {
    observations::run(&source_project(source), arguments, &["main.omg"])
}

pub fn invoke_files(files: &[(&str, &str)], arguments: &[&str]) -> (Output, String) {
    observations::run(
        &project::stage("omega-test-program", files),
        arguments,
        &["main.omg"],
    )
}

pub fn assert_silent_return(source: &str) {
    observations::assert_silent_return(|| source_project(source), &["main.omg"]);
}

pub fn assert_files_silent_return(files: &[(&str, &str)]) {
    observations::assert_silent_return(
        || project::stage("omega-test-program", files),
        &["main.omg"],
    );
}

pub fn check_fixture(fixture: &Path) -> (Output, String) {
    observations::run(&fixture_project(fixture), &["--check"], BUILD_INPUTS)
}

pub fn assert_fixture_silent_return(fixture: &Path) {
    observations::assert_silent_return(|| fixture_project(fixture), BUILD_INPUTS);
}

/// The fixture with each named optimization enabled before its first entry
/// binding, through the builder that binding names.
fn selected_fixture_project(fixture: &Path, optimizations: &[&str]) -> TemporaryDirectory {
    let scratch = fixture_project(fixture);
    let path = scratch.path().join("build.omg");
    let build = std::fs::read_to_string(&path).unwrap();
    let bind = build
        .find("    Build::bind(")
        .expect("the fixture binds an entry");
    let builder = build[bind + "    Build::bind(".len()..]
        .split(',')
        .next()
        .unwrap();
    let enabled: String = optimizations
        .iter()
        .map(|name| {
            format!(
                "    Optimizations::enable(@mutable {builder}.optimizations, Optimization::{name});\n"
            )
        })
        .collect();
    std::fs::write(
        &path,
        format!("{}{enabled}{}", &build[..bind], &build[bind..]),
    )
    .unwrap();
    scratch
}

pub fn assert_selected_fixture_silent_return(fixture: &Path, optimizations: &[&str]) {
    observations::assert_silent_return(
        || selected_fixture_project(fixture, optimizations),
        BUILD_INPUTS,
    );
}

pub fn assert_check_succeeds(source: &str) -> String {
    let (output, report) = invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
    report
}

pub fn assert_check_refused(source: &str, expected_fragments: &[&str]) -> String {
    let (output, report) = invoke(source, &["--check"]);
    assert!(
        !output.status.success(),
        "expected `--check` refusal, got success:\n{report}"
    );
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "missing expected diagnostic fragment `{expected_fragment}`:\n{report}"
        );
    }
    report
}

pub fn assert_files_check_succeeds(files: &[(&str, &str)]) -> String {
    let (output, report) = invoke_files(files, &["--check"]);
    assert!(output.status.success(), "{report}");
    report
}

pub fn assert_files_check_refused(files: &[(&str, &str)], expected_fragments: &[&str]) -> String {
    let (output, report) = invoke_files(files, &["--check"]);
    assert!(
        !output.status.success(),
        "expected `--check` refusal, got success:\n{report}"
    );
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "missing expected diagnostic fragment `{expected_fragment}`:\n{report}"
        );
    }
    report
}

pub fn assert_fixture_check_succeeds(fixture: &Path) -> String {
    let (output, report) = check_fixture(fixture);
    assert!(output.status.success(), "{report}");
    report
}

pub fn assert_fixture_check_refused(fixture: &Path, expected_fragments: &[&str]) -> String {
    let (output, report) = check_fixture(fixture);
    assert!(
        !output.status.success(),
        "expected fixture `--check` refusal, got success:\n{report}"
    );
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "missing expected diagnostic fragment `{expected_fragment}`:\n{report}"
        );
    }
    report
}
