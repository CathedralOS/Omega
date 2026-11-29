use super::program;

const ENVELOPE: &str = include_str!("../fixtures/generics/run/nested_data_arguments/main.omg");

#[test]
fn nested_data_preserves_distinct_owner_and_local_parameters() {
    program::assert_silent_return(ENVELOPE);
}

#[test]
fn an_unused_owner_parameter_still_distinguishes_nested_records() {
    let constructor = "Envelope::<u32>::Marker";
    assert_eq!(ENVELOPE.matches(constructor).count(), 1);
    let different = ENVELOPE.replace(constructor, "Envelope::<bool>::Marker");
    let (output, report) = program::invoke(&different, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("requires `Envelope::Marker` with `T = u32`, but this value carries `bool`"),
        "{report}"
    );
}

#[test]
fn an_enclosing_lifetime_survives_a_nested_package_field() {
    program::assert_silent_return(include_str!(
        "../fixtures/generics/run/nested_borrowed_payload/main.omg"
    ));
}

#[test]
fn transparent_aliases_forward_scoped_type_arguments() {
    program::assert_silent_return(include_str!(
        "../fixtures/generics/run/nested_alias_arguments/main.omg"
    ));
}

const APPLIED_PATTERNS: &str =
    include_str!("../fixtures/generics/run/applied_pattern_heads/main.omg");

#[test]
fn applied_heads_select_both_payload_and_payload_free_cases() {
    program::assert_silent_return(APPLIED_PATTERNS);
}

#[test]
fn case_heads_check_their_owner_even_when_payloads_have_the_same_type() {
    let phantom = APPLIED_PATTERNS.replace("case Value(value: T)", "case Value(value: u32)");
    for arm in ["Value { value } ->", "Empty ->"] {
        let head = format!("Envelope::<u32>::Body::{arm}");
        assert_eq!(phantom.matches(&head).count(), 1);
        let mismatched = phantom.replace(&head, &format!("Envelope::<bool>::Body::{arm}"));
        let (output, report) = program::invoke(&mismatched, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("the case pattern requires `Envelope::Body` with `T = bool`, but this value carries `u32`"),
            "{report}"
        );
    }
}

#[test]
fn applied_alias_cases_drive_transition_coverage_and_bindings() {
    program::assert_silent_return(include_str!(
        "../fixtures/generics/run/applied_transition_heads/main.omg"
    ));
}
