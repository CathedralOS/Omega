// We verify that a subjectless `transition` parses a parenthesized comparison guard (`(a + b) > a + 3 -> done()`) while refusing a parenthesized tuple pattern (`patterns.md#bare-names-in-dispatch-arms`).

use super::{program, support};

fn fixture(tier: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/transitions")
        .join(tier)
        .join("parenthesized_guard/main.omg");
    std::fs::read_to_string(path).unwrap()
}

// Regression guard: the parser used to read `(a + b)` as a tuple pattern and reject
// the comparison tail (unit coverage lives in `01_tokens-to-syntax-trees/tests/unit/subjectless_guards.rs`).
#[test]
fn a_guard_that_starts_with_a_parenthesis_runs_natively_and_in_psi() {
    program::assert_silent_return(&fixture("run"));
}

#[test]
fn a_parenthesized_list_in_a_transition_without_a_subject_is_refused() {
    // The twins differ only in the first arm's condition.
    assert_eq!(
        fixture("run").replace("(a + b) > a + 3 -> done(),", "(a + b, a) -> done(),"),
        fixture("fail")
    );
    let (output, report) = program::invoke(&fixture("fail"), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("main.omg:5:9: anonymous transition blocks do not support tuple patterns"),
        "{report}"
    );
}
