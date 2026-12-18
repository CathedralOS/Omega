// We verify that folding chained sub-expression blocks (`block -> edge copies -> block`) in native selection preserves the loop's value against Psi.

use super::{program, support};

#[test]
fn a_chained_expression_loop_returns_the_same_value_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root().join(
            "source-rust/application/tests/fixtures/transitions/run/straight_line_loop_value",
        ),
    );
}
