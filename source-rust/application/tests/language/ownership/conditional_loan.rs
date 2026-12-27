// An exclusive call on one arm can change the value returned to an owner.
// Both arms must carry exactly one obligation into the continuation.
use super::program;

const SOURCE: &str = include_str!("../../fixtures/ownership/run/conditional_loan/main.omg");

#[test]
fn an_exclusive_call_on_one_arm_returns_the_outer_owner() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn the_join_does_not_duplicate_the_returned_owner() {
    let consume = "let { number } = move ticket;";
    let twice = SOURCE.replacen(
        consume,
        &format!("{consume} let {{ number as repeated }} = move ticket;"),
        1,
    );
    let (output, report) = program::invoke(&twice, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("decomposition source is not a complete live value"),
        "{report}"
    );
}
