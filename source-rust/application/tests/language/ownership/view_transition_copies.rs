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

const GUARDED: &str = include_str!("../../fixtures/views/run/guarded_slice_reborrow/main.omg");

#[test]
fn a_guard_reborrow_ends_before_the_transition_reuses_the_original_slice() {
    program::assert_silent_return(GUARDED);
    program::assert_silent_return(&GUARDED.replace("@view[..]", "view"));
}

#[test]
fn nested_slice_reborrows_end_on_each_earlier_exit() {
    let source = GUARDED
        .replace(
            "let view: @[u8] = bytes;",
            "let parent: @[u8] = bytes; let view: @[u8] = @parent[..];",
        )
        .replace("n == 0 -> 0,", "n == 0 -> 0, n > 4 -> 2,")
        .replace(
            "transition skipped == 0",
            "let early: u64 = count(\"c\", 5); transition early == 2 && skipped == 0",
        );
    program::assert_silent_return(&source);
}

#[test]
fn a_write_before_the_guard_still_conflicts_with_the_live_view() {
    let source = GUARDED.replace(
        "let view: @[u8] = bytes;",
        "mutable local: [u8; 1] = [99]; let view: @[u8] = @local[..]; local[0] = 0;",
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("conflicting loans"), "{report}");
}
