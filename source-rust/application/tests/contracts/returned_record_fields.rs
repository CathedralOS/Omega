//! Contracts can inspect data produced by a machine call.

use super::program;

const CONTRACT: &str = r#"
data Cell { value: u32; }
data Outer { inner: Cell; }

machine cell(value: u32) -> Cell { Cell { value: value } }
machine outer(value: u32) -> Outer
requires value > 0u32
{ Outer { inner: cell(value) } }

machine admit(value: u32)
requires value > 0u32
requires cell(value).value == value
requires outer(value).inner.value == 7u32
{}
"#;

#[test]
fn returned_fields_are_checked_at_the_call() {
    let source = format!("{CONTRACT}\nmachine main() {{ admit(7u32); }}");
    program::assert_silent_return(&source);

    let wrong_value = source.replace("admit(7u32)", "admit(8u32)");
    let (output, report) = program::invoke(&wrong_value, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call admit from main")
            && report.contains("outer(value).inner.value == 7"),
        "{report}"
    );
}

#[test]
fn a_returned_field_still_requires_the_callees_precondition() {
    let source = CONTRACT.replace(
        "machine admit(value: u32)\nrequires value > 0u32",
        "machine admit(value: u32)",
    );
    let (output, report) = program::invoke(
        &format!("{source}\nmachine main() {{ admit(7u32); }}"),
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("called machine in a clause has an unproved precondition"),
        "{report}"
    );
}
