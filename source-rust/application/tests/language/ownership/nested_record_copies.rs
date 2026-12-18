// Tests that nested states pass an unchanged copyable record without redundant
// native copies while still copying when a state mutates its own parameter.

use super::{program, support};

#[test]
fn unchanged_records_cross_nested_states_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/views/run/nested_record_copies"),
    );
}
