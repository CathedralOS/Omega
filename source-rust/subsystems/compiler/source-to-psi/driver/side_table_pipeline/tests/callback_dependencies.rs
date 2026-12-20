// A synchronous caller needs proof that each waiting axis is absent after substitution.
use super::check_additive_pipeline;

const APPLY: &str =
    include_str!("../../../tests/fixtures/static_callback/pass/synchronous_selection/main.omg");

fn assert_refused(source: &str, reason: &str) {
    let errors = check_additive_pipeline(source)
        .err()
        .expect("caller must cover the selected callback contract");
    assert!(
        errors.iter().any(|error| error.message.contains(reason)),
        "{errors:?}"
    );
}

#[test]
fn an_unrelated_call_cannot_relax_the_declared_ceiling() {
    check_additive_pipeline(APPLY).expect("the selected callback is synchronous");
    let idle = APPLY.replace("suspends? Selected(value)", "value");
    assert_refused(&idle, "call may suspend");
    let unrelated = APPLY.replace("suspends? Selected(value)", "step(value)");
    assert_refused(&unrelated, "call may suspend");
    assert_refused(&unrelated.replace("suspends?", "blocks?"), "call may block");
}

#[test]
fn callback_permissions_only_relax_the_corresponding_axis() {
    let both = APPLY.replace("suspends? {", "suspends? blocks? {");
    assert_refused(&both, "call may block");

    let blocking = APPLY.replace("suspends?", "blocks?");
    check_additive_pipeline(&blocking).expect("the selected callback does not block");
    assert_refused(
        &blocking.replace("blocks? {", "suspends? blocks? {"),
        "call may suspend",
    );
}

#[test]
fn a_static_call_specializes_termination_and_suspension_independently() {
    let terminating = APPLY
        .replace("suspends?;", "suspends? terminates?;")
        .replace("suspends? {", "suspends? terminates? {")
        .replace("machine step(", "public machine step(");
    check_additive_pipeline(&terminating)
        .expect("a synchronous terminating selection discharges both dependencies");

    let silent = terminating.replace("reaches none {", "reaches none terminates? {");
    assert_refused(&silent, "guarantees termination but calls `apply`");
    let admitted = silent.replace("machine main() {", "machine main() terminates? {");
    check_additive_pipeline(&admitted)
        .expect("the caller can opt out of termination independently of suspension");

    let suspending = admitted.replace(
        "reaches none terminates? {",
        "reaches none suspends? terminates? {",
    );
    assert_refused(&suspending, "call may suspend");
}

#[test]
fn a_forwarded_callback_retains_its_own_contract() {
    let forwarded = APPLY.replace("apply::<step>", "relay::<step>").replace(
        "machine main()",
        "machine relay<const TransformStep: Transform>(value: u32) -> u32 suspends? {
            suspends? apply::<TransformStep>(value)
        }
        machine main()",
    );
    check_additive_pipeline(&forwarded).expect("the forwarded callback is synchronous");
    assert_refused(
        &forwarded.replace("reaches none {", "reaches none suspends? {"),
        "call may suspend",
    );
    // The concrete selection coincides with the binder, but is independent of it.
    assert_refused(
        &forwarded.replace("apply::<TransformStep>", "apply::<step>"),
        "call may suspend",
    );
    assert_refused(
        &forwarded.replace("suspends? Selected(value)", "step(value)"),
        "call may suspend",
    );
}

#[test]
fn a_nested_callback_use_can_relax_the_enclosing_ceiling() {
    let nested = APPLY.replace(
        "suspends? Selected(value)",
        "suspends? nested(value)
        machine nested(input: u32) -> u32 suspends? { suspends? Selected(input) }",
    );
    check_additive_pipeline(&nested).expect("nested caller uses the selected callback");
    assert_refused(
        &nested.replace("suspends? Selected(input)", "input"),
        "call may suspend",
    );
}
