// We verify that inlining a parity helper under `SelectedAcyclicCallInlining` preserves the integer and Boolean types of remaining arguments to a recursive call.

use super::{program, support};

#[test]
fn inlining_preserves_the_types_of_remaining_call_arguments() {
    let fixture =
        support::repository_root().join("tests/fixtures/calls/run/inlined_scalar_arguments");
    program::assert_fixture_silent_return(&fixture);
    program::assert_selected_fixture_silent_return(&fixture, &["SelectedAcyclicCallInlining"]);
}

#[test]
fn an_inlined_loop_borrows_the_declared_scalar_field_with_another_policy_in_scope() {
    let fixture = support::repository_root().join("tests/fixtures/calls/run/inlined_field_borrow");
    program::assert_fixture_silent_return(&fixture);
    program::assert_selected_fixture_silent_return(&fixture, &["SelectedAcyclicCallInlining"]);
}
