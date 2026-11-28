use super::program;

const CONSTRUCTORS: &str = include_str!("../fixtures/generics/run/applied_constructors/main.omg");

#[test]
fn applied_records_aliases_and_cases_select_their_declared_fields() {
    program::assert_silent_return(CONSTRUCTORS);
}

#[test]
fn the_receiver_cannot_replace_a_constructor_argument() {
    let authored = "Tag::<bool>";
    assert_eq!(CONSTRUCTORS.matches(authored).count(), 1);
    let different = CONSTRUCTORS.replace(authored, "Tag::<u32>");
    let (output, report) = program::invoke(&different, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires `Tag` with `T = bool`, but this value carries `u32`"),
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
