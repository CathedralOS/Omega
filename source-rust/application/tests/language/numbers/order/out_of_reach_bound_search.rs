//! An unprovable signed subtraction fails promptly, however many path facts
//! surround it. Its search once recursed through sign and bound queries for
//! minutes before giving up; after pre-filtering non-extractable compound
//! bounds (#7990), the prover decides directly that the operands' bounds
//! exceed the carrier.
use super::program;

const SOURCE: &str =
    include_str!("../../../fixtures/numbers/fail/out_of_reach_bound_search/main.omg");

#[test]
fn an_out_of_reach_range_goal_reports_its_exhausted_budget() {
    let (output, report) = program::invoke(SOURCE, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains("may overflow `i64`"), "{report}");
    assert!(
        report.contains("the operands' bounds exceed the carrier"),
        "{report}"
    );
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
