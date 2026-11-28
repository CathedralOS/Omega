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
