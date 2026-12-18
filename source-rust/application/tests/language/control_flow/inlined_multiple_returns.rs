// We verify that a helper returning from both arms of a branch preserves each arm's result in its caller's loop, both by default and under `SelectedAcyclicCallInlining`.

use super::{program, support};

#[test]
fn an_inlined_helper_returns_from_either_arm_when_interpreted_and_built() {
    let fixture =
        support::repository_root().join("tests/fixtures/calls/run/inlined_multiple_returns");
    program::assert_fixture_silent_return(&fixture);
    program::assert_selected_fixture_silent_return(&fixture, &["SelectedAcyclicCallInlining"]);
}
