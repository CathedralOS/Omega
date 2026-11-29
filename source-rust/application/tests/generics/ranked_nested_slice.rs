//! A nested helper retains the element index of the particular invocation.
use super::program;

const WALK: &str = include_str!("../fixtures/generics/run/ranked_nested_slice/main.omg");

#[test]
fn a_ranked_nested_slice_walk_returns_the_sum_at_each_constant() {
    program::assert_silent_return(WALK);
}

#[test]
fn forwarding_the_entire_generic_slice_fails_the_descent_check() {
    let source = WALK.replace("@items[1u64..]", "items");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("strict descent") && report.contains("walk"),
        "{report}"
    );
}
