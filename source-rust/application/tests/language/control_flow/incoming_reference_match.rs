// We check that a value `match` borrowing incoming records keeps every arm's loan live on the joined reference, allowing reads while refusing writes to any untaken arm's lender.

use super::{program, support};

fn assert_runs(fixture: &str) {
    program::assert_fixture_silent_return(&support::repository_root().join(fixture));
}

#[test]
fn a_match_of_one_incoming_reference_passes_to_a_borrowing_call() {
    assert_runs("source-rust/application/tests/fixtures/ownership/run/incoming_reference_match");
}

#[test]
fn a_match_of_two_incoming_references_passes_to_a_borrowing_call() {
    assert_runs(
        "source-rust/application/tests/fixtures/ownership/run/incoming_reference_match_two_lenders",
    );
}

#[test]
fn a_write_to_the_untaken_lender_while_the_match_is_live_is_refused() {
    let fixture = "source-rust/application/tests/fixtures/ownership/fail/incoming_reference_match_two_lenders_write";
    let expected = std::fs::read_to_string(
        support::repository_root()
            .join(fixture)
            .join("expected.txt"),
    )
    .unwrap();
    let (output, report) = program::check_fixture(&support::repository_root().join(fixture));
    assert!(!output.status.success(), "{report}");
    assert!(report.contains(expected.trim()), "{report}");
}

#[test]
fn a_match_dereferencing_borrowed_parameters_returns_plain_values() {
    assert_runs("source-rust/application/tests/fixtures/ownership/run/dereferenced_borrow_match");
}

#[test]
fn case_dispatch_reads_payloads_inside_borrowed_slice_windows() {
    assert_runs("source-rust/application/tests/fixtures/ownership/run/borrowed_slice_case");
}
