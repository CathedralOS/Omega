// A synchronous caller needs proof that each waiting axis is absent after substitution.
use super::check_additive_pipeline;

const APPLY: &str =
    include_str!("../../../tests/fixtures/static_callback/pass/synchronous_selection/main.omg");

fn rejects_wait(source: &str, reason: &str) {
    let errors = check_additive_pipeline(source)
        .err()
        .expect("synchronous caller must reject the remaining effect");
    assert!(
        errors.iter().any(|error| error.message.contains(reason)),
        "{errors:?}"
    );
}

#[test]
fn an_unrelated_call_cannot_relax_the_declared_ceiling() {
    check_additive_pipeline(APPLY).expect("the selected callback is synchronous");
    let idle = APPLY.replace("suspends? Selected(value)", "value");
    rejects_wait(&idle, "call may suspend");
    let unrelated = APPLY.replace("suspends? Selected(value)", "step(value)");
    rejects_wait(&unrelated, "call may suspend");
    rejects_wait(&unrelated.replace("suspends?", "blocks?"), "call may block");
}

#[test]
fn callback_permissions_only_relax_the_corresponding_axis() {
    let both = APPLY.replace("suspends? {", "suspends? blocks? {");
    rejects_wait(&both, "call may block");

    let blocking = APPLY.replace("suspends?", "blocks?");
    check_additive_pipeline(&blocking).expect("the selected callback does not block");
    rejects_wait(
        &blocking.replace("blocks? {", "suspends? blocks? {"),
        "call may suspend",
    );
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
    rejects_wait(
        &forwarded.replace("reaches none {", "reaches none suspends? {"),
        "call may suspend",
    );
    // The concrete selection coincides with the binder, but is independent of it.
    rejects_wait(
        &forwarded.replace("apply::<TransformStep>", "apply::<step>"),
        "call may suspend",
    );
    rejects_wait(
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
    rejects_wait(
        &nested.replace("suspends? Selected(input)", "input"),
        "call may suspend",
    );
}
