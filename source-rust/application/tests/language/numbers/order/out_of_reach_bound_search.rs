//! A goal the prover cannot reach fails as a resource limit, promptly,
//! however many path facts surround it. Its search once recursed through
//! sign and bound queries for minutes before giving up.
use super::program;

const SOURCE: &str =
    include_str!("../../../fixtures/numbers/fail/out_of_reach_bound_search/main.omg");

const BUDGET_EXHAUSTED: &str =
    "proof search step budget exhausted: the proof search exceeded its step budget";

const GOAL_STEPS: &str = "[Incomplete code 37 (proof_search_goal_steps): obligation ";

#[test]
fn an_out_of_reach_range_goal_reports_its_exhausted_budget() {
    let (output, report) = program::invoke(SOURCE, &["--check"]);
    // A resource limit, not a verdict: the request is `Incomplete`.
    assert_eq!(output.status.code(), Some(2), "{report}");
    assert!(report.contains("may overflow `i64`"), "{report}");
    assert_eq!(report.matches(BUDGET_EXHAUSTED).count(), 1, "{report}");
    assert_eq!(report.matches(GOAL_STEPS).count(), 1, "{report}");
}

#[test]
fn the_unsigned_subtraction_needs_a_subtrahend_no_greater_than_shift() {
    let bounded = SOURCE.replace(
        "decoder.max_bits = decoder.max_bits - (shift as i64);",
        "decoder.max_bits = available;",
    );
    let (output, report) = program::invoke(&bounded, &["--check"]);
    assert!(output.status.success(), "{report}");

    // The fixture's shift is at most fifteen. Choosing sixteen in the taken
    // arm makes the subtraction underflow before the wrapping shift.
    let underflow = bounded.replace(
        "true -> count, false -> shift",
        "true -> 16u32, false -> shift",
    );
    let (output, report) = program::invoke(&underflow, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("local `padded` may overflow `u32`"),
        "{report}"
    );
}
