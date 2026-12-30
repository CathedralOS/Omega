// Tests that nested states pass an unchanged copyable record without redundant
// native copies while still copying when a state mutates its own parameter.

use super::{program, support};

#[test]
fn primitive_field_read_on_one_match_arm_keeps_the_affine_local_live() {
    let source =
        include_str!("../../fixtures/ownership/pass/affine_field_read_after_branch/main.omg");
    let (output, report) = program::invoke(source, &["--check", "--verify"]);
    assert!(output.status.success(), "{report}");
}

#[test]
fn unchanged_records_cross_nested_states_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/views/run/nested_record_copies"),
    );
}

#[test]
fn copy_cannot_duplicate_linear_contents() {
    let source = r#"data Token [copy] { id: u32; }
data Wrapper [copy] { token: Token; }
machine main() { let item: Wrapper = Wrapper { token: Token { id: 1u32 } }; }
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
    let invalid = source.replacen("[copy]", "[linear]", 1);
    let (output, report) = program::invoke(&invalid, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("main.omg:2:")
            && report.contains("[copy]")
            && report.contains("[linear]")
            && !report.contains("ForeignIdentity"),
        "{report}"
    );
}

#[test]
fn a_reachable_drop_hook_and_its_helper_are_used() {
    let source = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Ticket access |layout|::DroppedBy<|reflect|::callable(destroy)> { id: u32; }
machine destroy(value: Ticket) { let Ticket { id as _ } = move value; helper(); }
machine helper() {}
machine unused() {}
machine main() { let ticket: Ticket = Ticket { id: 1u32 }; }
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("unused machine `unused`")
            && !report.contains("unused machine `destroy`")
            && !report.contains("unused machine `helper`"),
        "{report}"
    );
}
