// An exclusive call on one arm can change the value returned to an owner.
// Both arms must carry exactly one obligation into the continuation.
use super::program;

const SOURCE: &str = include_str!("../../fixtures/ownership/run/conditional_loan/main.omg");
const FIELD_SOURCE: &str =
    include_str!("../../fixtures/ownership/run/conditional_field_loan/main.omg");

#[test]
fn an_exclusive_call_on_one_arm_returns_the_outer_owner() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn the_join_does_not_duplicate_the_returned_owner() {
    assert_second_move_refused(SOURCE, "let { number } = move ticket;", "ticket");
}

#[test]
fn an_exclusive_field_call_preserves_the_live_sibling_on_both_arms() {
    program::assert_silent_return(FIELD_SOURCE);
}

#[test]
fn a_returned_field_loan_does_not_duplicate_the_sibling() {
    assert_second_move_refused(
        FIELD_SOURCE,
        "let { number as untouched } = move spare;",
        "spare",
    );
}

#[test]
fn short_circuit_arrivals_do_not_duplicate_a_returned_owner() {
    assert_second_move_refused(SOURCE, "let { number as first } = move a;", "a");
}

fn assert_second_move_refused(source: &str, consume: &str, home: &str) {
    let twice = source.replacen(
        consume,
        &format!("{consume} let {{ number as repeated }} = move {home};"),
        1,
    );
    let (output, report) = program::invoke(&twice, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("decomposition source is not a complete live value"),
        "{report}"
    );
}
