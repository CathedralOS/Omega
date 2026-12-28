// We verify that a nested callable alias uses the witness supplied by its package and refuses capturing an unexported package witness.

use super::program;

const WORKER: &str = include_str!("../../fixtures/callables/run/nested_package_alias/main.omg");

#[test]
fn a_nested_callable_alias_takes_the_witness_supplied_by_its_package() {
    program::assert_silent_return(WORKER);
}

#[test]
fn a_nested_callable_alias_cannot_capture_a_package_witness() {
    let explicit_signature = "machine(x: @T)";
    assert_eq!(WORKER.matches(explicit_signature).count(), 1);
    let captured_witness_source = WORKER.replace(explicit_signature, "machine(x: @S)");
    let (output, report) = program::invoke(&captured_witness_source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "runtime callable has no complete structural type identity: callable identity contains an unresolved type or lifetime"
        ),
        "{report}"
    );
}
