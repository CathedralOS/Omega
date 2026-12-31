// Tests that unprovable signed subtraction fails promptly instead of recursing
// through sign and bound queries; after pre-filtering non-extractable compound
// bounds (#7990), the prover directly reports that operand bounds exceed the carrier.

use super::program;

const SOURCE: &str =
    include_str!("../../../fixtures/numbers/fail/out_of_reach_bound_search/main.omg");

#[test]
fn saved_span_guard_retains_the_narrowing_bound() {
    let scan = include_str!("../../../fixtures/numbers/run/saved_span_guard/main.omg");
    program::assert_silent_return(scan);
    let too_wide = scan.replace("65534u64", "65535u64");
    program::assert_check_refused(&too_wide, &["u16"]);
}

#[test]
fn saturating_difference_keeps_the_projected_upper_bound() {
    let location =
        include_str!("../../../fixtures/numbers/run/projected_saturating_bound/main.omg");
    program::assert_silent_return(location);
    let too_wide = location
        .replace("extent: u32", "extent: u64")
        .replace("(array.extent as u64)", "array.extent");
    program::assert_check_refused(&too_wide, &["may overflow `u64`"]);
}

#[test]
fn computed_index_keeps_the_remaining_length_bound() {
    let scan = include_str!("../../../fixtures/numbers/run/remaining_length_scan/main.omg");
    program::assert_silent_return(scan);
    let too_far = scan.replace("row.offset + 8", "row.offset + 9");
    program::assert_check_refused(
        &too_far,
        &["exact arithmetic in machine `scan`", "may overflow `u64`"],
    );
    // A nonzero base can make these two reads observe different entries.
    let other_entry = scan.replace("row.offset + 8", "entries[index].offset + 8");
    program::assert_check_refused(
        &other_entry,
        &["exact arithmetic in machine `scan`", "may overflow `u64`"],
    );
}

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
