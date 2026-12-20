// Verifies that selecting a callback preserves its wrapper's lifetime and entry
// contracts and still rejects missing scalar requirements.

use super::{program, support};

fn fixture_path(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("tests/fixtures/calls")
        .join(tier)
        .join("lifetime_callback_contracts")
}

#[test]
fn lifetime_callback_contracts_run_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture_path("run"));
}

#[test]
fn a_callback_does_not_supply_a_missing_scalar_requirement() {
    let (output, report) = program::check_fixture(&fixture_path("fail"));
    assert!(!output.status.success(), "{report}");
    for detail in [
        "cannot prove requires contract for call checked_remaining from forward",
        "@mutable context.count <= @mutable context.storage.length && steps > 0",
        "needs fact `context.count <= context.storage.length && steps > 0`",
        "(obligation 1)",
    ] {
        assert!(report.contains(detail), "missing {detail} in {report}");
    }
}
