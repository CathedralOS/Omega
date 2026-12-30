// A computed offset must select the same cell in a predicate and in the body.
use super::{program, support};

fn fixture(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("tests/fixtures/generics")
        .join(tier)
        .join("definition_const_expression")
}

#[test]
fn predicate_const_expressions_use_the_enclosing_bindings() {
    program::assert_fixture_silent_return(&fixture("run"));
}

#[test]
fn a_neighboring_cell_cannot_satisfy_the_same_postcondition() {
    let (output, report) = program::check_fixture(&fixture("fail"));
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn runtime_arithmetic_cannot_supply_a_const_parameter() {
    let source = support::repository_root()
        .join("tests/fixtures/generics/fail/definition_runtime_expression");
    let (output, report) = program::check_fixture(&source);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("invalid mathematical definition const argument"),
        "{report}"
    );
}
