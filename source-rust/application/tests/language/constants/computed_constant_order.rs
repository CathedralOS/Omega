// Verifies demand-ordered evaluation across interdependent constants, array extents,
// and const arguments, rejecting cyclic dependencies and potentially crashing calls.

use super::{program, support};

use program::invoke;
use std::path::PathBuf;

fn fixture(tier: &str, case: &str) -> String {
    let path: PathBuf = support::repository_root()
        .join("source-rust/application/tests/fixtures/constants")
        .join(tier)
        .join(case);
    std::fs::read_to_string(path.join("main.omg")).unwrap()
}

fn expected(case: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/constants/fail")
        .join(case)
        .join("expected.txt");
    std::fs::read_to_string(path).unwrap().trim_end().to_owned()
}

fn runs_when_interpreted_and_built(case: &str) {
    program::assert_silent_return(&fixture("run", case));
}

// Checks that the negative twin differs from its positive program in exactly `line`
// and fails with the expected diagnostic at `position`.
fn twin_is_refused(run: &str, fail: &str, line: (&str, &str), position: &str) {
    let program = fixture("run", run);
    let twin = fixture("fail", fail);
    assert_eq!(program.matches(line.0).count(), 1);
    assert_eq!(program.replace(line.0, line.1), twin);
    let (output, report) = invoke(&twin, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains(&expected(fail)), "{report}");
    assert!(report.contains(position), "{report}");
}

#[test]
fn an_extent_call_that_reads_a_computed_constant_runs_when_interpreted_and_built() {
    runs_when_interpreted_and_built("extent_call_reads_constant");
}

#[test]
fn a_constant_computed_through_a_const_argument_call_runs_when_interpreted_and_built() {
    runs_when_interpreted_and_built("constant_through_const_argument");
}

#[test]
fn a_chain_of_arguments_and_constants_runs_when_interpreted_and_built() {
    runs_when_interpreted_and_built("const_argument_constant_chain");
}

#[test]
fn a_constant_that_its_own_argument_reads_is_refused() {
    twin_is_refused(
        "constant_through_const_argument",
        "constant_through_its_own_argument",
        (
            "machine capacity() -> u64 { 3u64 }",
            "machine capacity() -> u64 { TOTAL }",
        ),
        // `capacity()` in `Buffer<capacity()>`.
        "main.omg:10:24",
    );
}

#[test]
fn an_extent_call_that_may_crash_is_refused() {
    twin_is_refused(
        "extent_call_reads_constant",
        "extent_call_may_crash",
        (
            "machine width() -> u64 { WIDTH }",
            "machine width() -> u64 crashes? Trap { crash Trap; }",
        ),
        // `width()` in `[u8; width()]`.
        "main.omg:11:26",
    );
}
