// We verify that applied record, alias, and sum-case constructors check their declared type
// arguments and computed member indices against their receiving types.

use super::program;

const CONSTRUCTORS: &str =
    include_str!("../../../fixtures/generics/run/applied_constructors/main.omg");

#[test]
fn applied_records_aliases_and_cases_select_their_declared_fields() {
    program::assert_silent_return(CONSTRUCTORS);
}

#[test]
fn the_receiver_cannot_replace_a_constructor_argument() {
    let authored = "Tag::<bool8>";
    assert_eq!(CONSTRUCTORS.matches(authored).count(), 1);
    let different = CONSTRUCTORS.replace(authored, "Tag::<u32>");
    let (output, report) = program::invoke(&different, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires `Tag` with `T = bool8`, but this value carries `u32`"),
        "{report}"
    );
}

#[test]
fn arguments_on_a_case_cannot_satisfy_its_generic_owner() {
    let different = CONSTRUCTORS.replace(
        "Shapes::Choice::<u32>::Value",
        "Shapes::Choice::Value::<u32>",
    );
    let (output, report) = program::invoke(&different, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("constructor arguments must apply to a declared type"),
        "{report}"
    );
}

const COMPUTED_MEMBERS: &str =
    include_str!("../../../fixtures/generics/run/computed_member_arguments/main.omg");

#[test]
fn applied_fields_and_case_payloads_use_their_receiving_indices() {
    program::assert_silent_return(COMPUTED_MEMBERS);
}

#[test]
fn constructors_check_each_computed_member_index() {
    for (written, supplied, expected) in [
        (
            "7u64, 11u64",
            "8u64, 11u64",
            "requires `Tagged` with `N = 7` but this value supplies 8",
        ),
        (
            "7u64, 11u64",
            "7u64, 12u64",
            "requires `Tagged` with `M = 11` but this value supplies 12",
        ),
        (
            "Flag::<true>",
            "Flag::<false>",
            "requires `Flag` with `Enabled = true` but this value supplies false",
        ),
    ] {
        let (output, report) =
            program::invoke(&COMPUTED_MEMBERS.replace(written, supplied), &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(expected), "{report}");
    }
}

const COMPUTED_RECEIVERS: &str =
    include_str!("../../../fixtures/generics/run/computed_receiving_arguments/main.omg");

#[test]
fn computed_receivers_preserve_their_applied_field_and_case_types() {
    program::assert_silent_return(COMPUTED_RECEIVERS);
}

#[test]
fn computed_receivers_check_each_payload_against_its_formed_type() {
    for (binding, receiver) in [("item", "record"), ("other", "chosen")] {
        let declaration = format!("let {binding}: Tagged<7u64> = Tagged::<7u64>");
        assert_eq!(COMPUTED_RECEIVERS.matches(&declaration).count(), 1);
        let source = COMPUTED_RECEIVERS.replace(&declaration, &declaration.replace("7u64", "8u64"));
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("requires `Tagged` with `N = 7` but this value supplies 8")
                && report.contains(&format!("main::entry::{receiver}")),
            "{report}"
        );
    }
}
