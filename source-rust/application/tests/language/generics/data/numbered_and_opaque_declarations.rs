// We verify that generic data declarations may reserve retired case numbers
// (`wiki/spec/layouts/plans.md`) or stay opaque across boundaries
// (`wiki/spec/resources/authority.md`), while rejecting duplicate identities and unsupplied
// zero-initialization.

use super::program;

const NUMBERED: &str =
    include_str!("../../../fixtures/generics/run/numbered_generic_cases/main.omg");

#[test]
fn a_generic_sum_with_retired_numbers_runs_natively_and_in_psi() {
    program::assert_silent_return(NUMBERED);
}

#[test]
fn a_retired_number_cannot_repeat_a_case_number() {
    let authored = "retired #3;";
    assert_eq!(NUMBERED.matches(authored).count(), 1);
    let (output, report) =
        program::invoke(&NUMBERED.replace(authored, "retired #2;"), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "stable identity #2 is declared more than once among sum cases and their retired identities"
        ),
        "{report}"
    );
}

/// `relay` forwards a handle it was given; nothing in the program makes one.
const OPAQUE: &str = "public boundary data Handle<T>;

public machine relay(input: Handle<u64>) -> Handle<u64> { input }

machine main() {}
";

#[test]
fn opaque_generic_data_is_declared_and_passed_through() {
    program::assert_silent_return(OPAQUE);
}

#[test]
fn zero_does_not_supply_opaque_generic_data() {
    let authored = "machine main() {}";
    assert_eq!(OPAQUE.matches(authored).count(), 1);
    let unsupplied = OPAQUE.replace(authored, "machine main() { let held: Handle<u64>; }");
    let (output, report) = program::invoke(&unsupplied, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("opaque initialization requires boundary-supplied contents"),
        "{report}"
    );
}
