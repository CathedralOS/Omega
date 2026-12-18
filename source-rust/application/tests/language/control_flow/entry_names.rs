// We verify that a machine's implicit entry state does not shadow a free helper, nested machine, or conformance helper named `entry`.

use super::program;

#[test]
fn an_implicit_state_does_not_hide_a_helper_named_entry() {
    let source = include_str!("../../fixtures/control_flow/run/entry_names/main.omg");
    program::assert_silent_return(source);
    let (missing, _) = source.split_once("machine entry(").expect("free helper");
    let (output, report) = program::invoke(missing, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("UndeclaredIdentifier"), "{report}");
}

#[test]
fn an_authored_nested_entry_remains_callable() {
    program::assert_silent_return(include_str!(
        "../../fixtures/control_flow/run/entry_names/nested.omg"
    ));
}

#[test]
fn a_conformance_can_call_a_helper_named_entry() {
    program::assert_silent_return(include_str!(
        "../../fixtures/control_flow/run/entry_names/implementation.omg"
    ));
}
