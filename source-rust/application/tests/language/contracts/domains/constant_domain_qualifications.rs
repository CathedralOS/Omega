// Verifies that constants preserve unrestricted element domains and unit quantities
// while refusing domains whose access plan restricts issuance (`wiki/spec/language/constants.md`).

use super::{program, support};

#[test]
fn a_constant_keeps_a_domain_anyone_may_issue_on_each_element() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/domains/run/constant_qualified_elements"),
    );
}

#[test]
fn a_constant_cannot_reissue_a_domain_its_plan_restricts() {
    let (output, report) = program::check_fixture(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/domains/fail/constant_issued_elements"),
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "constant `ISSUED` evaluation: a constant grants no authority, and \
             `Ticket::Stamped` restricts who may issue it"
        ),
        "{report}"
    );
}

#[test]
fn a_quantity_conversion_preserves_its_unit_and_scale() {
    let entry = program::project::fixture_directory("domains/run/quantity_conversion/build.omg");
    program::observations::assert_silent_return(
        || program::project::stage("quantity-conversion", &[]),
        &[entry.to_str().unwrap()],
    );
}

#[test]
fn a_meter_result_cannot_initialize_seconds() {
    let fixture = program::project::fixture_directory("domains/fail/quantity_wrong_unit");
    let (output, report) = program::project::run_combined(&fixture, &["--check", "build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("declared result-domain set does not equal its expected result-domain set")
            && report.contains("Quantity")
            && report
                .contains("length_exponent15:integer3:i321:113:time_exponent15:integer3:i321:0")
            && report
                .contains("length_exponent15:integer3:i321:013:time_exponent15:integer3:i321:1"),
        "{report}"
    );
}
