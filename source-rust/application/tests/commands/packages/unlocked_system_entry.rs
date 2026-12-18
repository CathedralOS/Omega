// We verify that an unlocked project runs both interpreted and natively by admitting
// the standard library's default entry schema without a lock binding.

#[path = "../../support/declared_exit.rs"]
mod declared_exit;
#[path = "../../support/mod.rs"]
mod support;

#[test]
fn an_unlocked_system_entry_runs_when_interpreted_and_built() {
    let project =
        support::repository_root().join("tests/fixtures/calls/run/published_process_exit");
    assert!(
        !project.join("omega.lock").exists(),
        "the fixture must stay unlocked"
    );
    declared_exit::assert_declared_exit(&project, "build.omg");
}
