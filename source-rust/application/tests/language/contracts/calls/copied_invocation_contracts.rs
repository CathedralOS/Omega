// Verifies that copying a generic helper preserves its authored `invokes` ceiling
// and refuses entries outside that ceiling.

use super::{program, support};

fn fixture_path(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/calls")
        .join(tier)
        .join("copied_invocation_contracts")
}

#[test]
fn copied_invocation_contracts_run_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture_path("run"));
}

#[test]
fn a_copied_helper_cannot_enter_outside_its_written_ceiling() {
    let (output, report) = program::check_fixture(&fixture_path("fail"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("machine `relay` invokes")
            && report.contains("(synchronous invocation)")
            && !report.contains("not supported yet"),
        "{report}"
    );
}
