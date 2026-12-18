// Standalone integration test verifying that returning an incoming shared record
// reference reaches the caller's original record in both Psi and native execution.

#[path = "../../../support/declared_exit.rs"]
mod declared_exit;
#[path = "../../../support/mod.rs"]
mod support;

#[test]
fn a_shared_record_reference_returns_to_the_callers_original_record() {
    let project = support::repository_root()
        .join("tests/fixtures/ownership/run/incoming_record_reference_return");
    declared_exit::assert_declared_exit(&project, "main.omg");
}
