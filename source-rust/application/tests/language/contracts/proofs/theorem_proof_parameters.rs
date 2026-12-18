// We verify that explicit theorem proof arguments supply their aliased implication without executing their source, and reject narrower or mismatched premises.

#[path = "../../../support/observations.rs"]
mod observations;
#[path = "../../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;

fn project(source_name: &str, change: Option<(&str, &str)>) -> TemporaryDirectory {
    let fixture = support::repository_root().join(
        "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/tests/fixtures/proofs/positive/named_implication",
    );
    let scratch = TemporaryDirectory::create("theorem-proof-parameters", false).unwrap();
    let original = std::fs::read_to_string(fixture.join(source_name)).unwrap();
    let source = if let Some((before, after)) = change {
        let changed = original.replace(before, after);
        assert_ne!(changed, original);
        changed
    } else {
        original
    };
    std::fs::write(scratch.path().join("main.omg"), source).unwrap();
    std::fs::copy(fixture.join("build.omg"), scratch.path().join("build.omg")).unwrap();
    scratch
}

const INPUTS: &[&str] = &[
    "--build-input",
    "build.omg",
    "--build-input",
    "main.omg",
    "build.omg",
];

#[test]
fn an_explicit_named_theorem_runs_without_a_callback() {
    observations::assert_silent_return(|| project("main.omg", None), INPUTS);
}

#[test]
fn a_narrower_theorem_is_refused_before_execution() {
    let project = project(
        "main.omg",
        Some((
            "use_step::<nonzero_is_positive>(7u8)",
            "use_step::<only_seven>(7u8)",
        )),
    );
    let (output, report) = observations::run(&project, &["--check"], INPUTS);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("explicit proof argument does not establish the complete aliased contract"),
        "{report}",
    );
}

#[test]
fn a_wrapping_sum_theorem_can_be_passed_at_overflow() {
    observations::assert_silent_return(|| project("wrapping_sum.omg", None), INPUTS);
}

#[test]
fn a_wrapping_theorem_cannot_require_the_saturating_result_to_agree() {
    let project = project(
        "wrapping_sum.omg",
        Some((
            "machine add_comm(x: i8, y: i8)",
            "machine add_comm(x: i8, y: i8)\nrequires (x +| y) == (x +% y)",
        )),
    );
    let (output, report) = observations::run(&project, &["--check"], INPUTS);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("explicit proof argument does not establish the complete aliased contract"),
        "{report}"
    );
}
