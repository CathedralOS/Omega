//! A callee can require a strict order across two different carriers. The
//! caller establishes it by chaining the order facts on its three parameters.

use super::program;

const SOURCE: &str = include_str!("../../../fixtures/contracts/run/mixed_integer_order/main.omg");

#[test]
fn mixed_strict_and_nonstrict_premises_prove_the_callees_order() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn two_nonstrict_links_do_not_prove_a_strict_goal() {
    let source = SOURCE.replace("requires low < middle", "requires low <= middle");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call require_order from chain"),
        "{report}"
    );
    assert!(report.contains("main.omg:6:5"), "{report}");
}

#[test]
fn a_mixed_equality_transports_order_in_either_direction() {
    let source = "machine require_order(low: i8, high: i32) requires low < high {}
machine chain(low: i8, copy: u16, middle: i16, high: i32)
requires copy == low && copy < middle && high == middle
{ require_order(low, high); }
machine main() { chain(2i8, 2u16, 3i16, 3i32); }";
    program::assert_silent_return(source);

    let weaker = source.replace("copy < middle", "copy <= middle");
    let (output, report) = program::invoke(&weaker, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call require_order from chain"),
        "{report}"
    );
}

#[test]
fn a_strict_margin_survives_offsets_on_different_carriers() {
    let source = "machine require_order(low: i8, high: i32) requires low < high {}
machine chain(low: i8, middle: u16, high: i32)
requires low <= 100i8
requires high <= 10000i32
requires low + 3i8 <= middle && middle <= high + 2i32
{ require_order(low, high); }
machine main() { chain(1i8, 4u16, 2i32); }";
    program::assert_silent_return(source);

    let weaker = source.replace("low + 3i8", "low + 2i8");
    let (output, report) = program::invoke(&weaker, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call require_order from chain"),
        "{report}"
    );
}

#[test]
fn contradictory_integer_requirements_discharge_an_unrelated_call() {
    let source = "machine require_order(left: u8, right: i32) requires left < right {}
machine done() {}
machine chain(low: i16, middle: i16, left: u8, right: i32)
requires low <= 100i16
requires low + 2i16 <= middle && middle <= low + 1i16
{ require_order(left, right); }
machine dispatch(low: i16, middle: i16, left: u8, right: i32)
requires low <= 100i16
{
    transition low + 2i16 <= middle && middle <= low + 1i16 {
        true -> chain(low, middle, left, right),
        _ -> done()
    }
}
machine main() { dispatch(1i16, 3i16, 5u8, 0i32); }";
    program::assert_silent_return(source);

    let reachable = source.replace("low + 1i16", "low + 2i16");
    let (output, report) = program::invoke(&reachable, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call require_order from chain"),
        "{report}"
    );
}

#[test]
fn separated_bounds_prove_a_strict_order_across_carriers() {
    let source = "machine need(low: i8, high: i32) requires low < high {}
machine bounded(low: i8, high: i32)
requires low <= 5i8 && high >= 6i32
{ need(low, high); }
machine main() { bounded(5i8, 6i32); }";
    let (output, report) = program::invoke(source, &["--check", "--floor-only"]);
    assert!(output.status.success(), "{report}");
    program::assert_silent_return(source);

    let touching = source.replace("high >= 6i32", "high >= 5i32");
    let (output, report) = program::invoke(&touching, &["--check", "--floor-only"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call need from bounded"),
        "{report}"
    );
}

#[test]
fn strict_mixed_order_carries_literal_bounds_through_an_intermediate_value() {
    let source = "machine need(high: i32) requires high > 100i32 {}
machine bounded(low: i8, middle: u16, high: i32)
requires low >= 100i8 && low < middle && middle <= high
{ need(high); }
machine main() { bounded(100i8, 101u16, 101i32); }";
    let (output, report) = program::invoke(source, &["--check", "--floor-only"]);
    assert!(output.status.success(), "{report}");
    program::assert_silent_return(source);

    let touching = source.replace("low < middle", "low <= middle");
    let (output, report) = program::invoke(&touching, &["--check", "--floor-only"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call need from bounded"),
        "{report}"
    );
}
