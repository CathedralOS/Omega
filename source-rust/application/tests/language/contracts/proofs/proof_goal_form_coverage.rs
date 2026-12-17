//! A required goal of a form the prover has no rule for leaves the request
//! `Incomplete` at code 36, naming the obligation; a goal it has rules for
//! that is left unproved rejects. `wiki/spec/build/compiler_request.md`,
//! "Unproved goal form publication".
use super::program;

/// `relay` is public, so its call to `gated` must prove the requirement from
/// `relay`'s own contract, which says nothing of `flag`.
fn relayed(parameter: &str, requirement: &str, argument: &str) -> String {
    format!(
        "machine gated(flag: {parameter}) -> u8 requires {requirement} {{\n    1u8\n}}\n\
         \n\
         public machine relay(flag: {parameter}) -> u8 {{\n    gated(flag)\n}}\n\
         \n\
         machine main() {{\n    _ = relay({argument});\n}}\n"
    )
}

#[test]
fn a_goal_without_a_rule_is_incomplete_at_code_36() {
    // This inequality holds because (x - y)² is nonnegative. Proving it
    // requires reasoning about products of open signed values.
    let source = "machine gated(x: i64, y: i64) -> u8
        requires embed(x) * embed(x) + embed(y) * embed(y) >= 2 * embed(x) * embed(y)
        { 1u8 }
        public machine relay(x: i64, y: i64) -> u8 { gated(x, y) }
        machine main() {}";
    let (output, report) = program::invoke(source, &["--check"]);
    assert_eq!(output.status.code(), Some(2), "{report}");
    assert!(
        report.contains("[Incomplete code 36 (coverage_proof_goal_forms): obligation "),
        "{report}"
    );
}

#[test]
fn an_unproved_goal_with_rules_rejects_without_a_provision() {
    for source in [
        relayed("u8", "flag == 0u8", "0u8"),
        relayed("bool", "flag == false", "false"),
    ] {
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert!(
            report.contains("cannot prove requires contract for call gated from relay"),
            "{report}"
        );
        assert!(!report.contains("coverage_proof_goal_forms"), "{report}");
    }
}

#[test]
fn a_closed_comparison_establishes_which_boolean_is_supplied() {
    let source = |required| {
        format!(
            "machine gated(flag: bool) requires flag == {required} {{}}
         machine main() {{ let value: f64 = 1.0; gated(value == value); }}"
        )
    };
    let (accepted, report) = program::invoke(&source(true), &["--check"]);
    assert!(accepted.status.success(), "{report}");
    let (refused, report) = program::invoke(&source(false), &["--check"]);
    assert_eq!(refused.status.code(), Some(1), "{report}");
    assert!(
        report.contains("cannot prove requires contract for call gated"),
        "{report}"
    );
}

#[test]
fn a_negated_float_order_allows_an_unordered_operand() {
    for (requirement, expected_exit) in [("!(value > 5.0)", 0), ("value <= 5.0", 1)] {
        let source = format!(
            "machine consume(value: f64) requires {requirement} {{}}
             public machine relay(value: f64) requires !(value > 5.0) {{ consume(value); }}
             machine main() {{}}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(output.status.code(), Some(expected_exit), "{report}");
        if expected_exit == 1 {
            assert!(
                report.contains("cannot prove requires contract for call consume"),
                "{report}"
            );
        }
    }
}

#[test]
fn unproved_exit_names_the_written_statement_after_an_assignment() {
    let source = "machine check_bound(b: bool) -> u64 ensures result < 69u64 {
    mutable x: u64 = match b { true -> 2u64, false -> 1u64 };
    x = 69u64;
    x
}
machine main() {}";
    let (output, report) = program::invoke(source, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("cannot prove ensures contract for exit from check_bound at statement 2"),
        "{report}"
    );
    assert!(report.contains(":4:5"), "{report}");
}
