// We check that forwarding an extent keeps its runtime fields and that opening a grant without a partition law diagnoses the consumed value.

use super::program;

#[test]
fn forwarding_an_extent_preserves_its_runtime_fields() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/contracts/run/forward_extent/main.omg"
    ));
}

#[test]
fn opening_a_grant_without_a_partition_law_points_at_the_consumed_value() {
    let (output, report) = program::invoke(
        include_str!("../../../fixtures/contracts/fail/interval_content_identity/main.omg"),
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("qualified decomposition requires a partition law")
            && report.contains("main.omg:10:28"),
        "{report}"
    );
}
