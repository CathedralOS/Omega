//! Nested states that pass mutable views to each other keep their writes natively.
//!
//! Native selection lets `put` reuse the view slots of `step`, which enters it;
//! writes through either state still reach the caller's buffers.

use super::{program, support};

#[test]
fn nested_states_share_view_parameters_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/views/run/nested_view_sharing"),
    );
}

#[test]
fn qualifying_a_fresh_record_keeps_the_lifetime_of_its_borrowed_field() {
    let declaration = "data Boxed<'a> { number: @'a mutable u64; }
domain Boxed::Tracked;";
    let source = [
        declaration,
        r#"
machine main() crashes Trap {
    let mutable local: u64 = 5;
    let view: Boxed in Tracked = Boxed { number: @mutable local } as +Tracked;
    $view.number = 73;
    transition local == 73 { true -> {}, false -> { crash Trap; } }
}"#,
    ]
    .concat();
    program::assert_silent_return(&source);
    let escaping = [
        declaration,
        r#"
machine choose<'a>(long: @'a mutable u64) -> Boxed<'a> in Tracked {
    let mutable local: u64 = 5;
    Boxed { number: @mutable local } as +Tracked
}
machine main() {}"#,
    ]
    .concat();
    let (output, report) = program::invoke(&escaping, &["--check"]);
    assert!(
        !output.status.success() && report.contains("local storage cannot establish that promise"),
        "{report}"
    );
}
