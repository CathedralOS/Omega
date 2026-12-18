// We check that byte views passed across state transitions keep their values in
// both Psi and native execution without spurious copies on the transition edge.

use super::{program, support};

#[test]
fn unchanged_views_cross_transitions_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/views/run/view_transition_copies"),
    );
}
