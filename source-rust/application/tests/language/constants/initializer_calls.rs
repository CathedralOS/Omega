// Verifies that importing a table consumer retains its private initializer
// applications, distinct extents, and call contracts.

use super::program;

#[test]
fn imported_table_initializers_keep_distinct_extents_and_call_contracts() {
    let main_source = include_str!("../../fixtures/constants/run/initializer_calls/main.omg");
    let tables_source = include_str!("../../fixtures/constants/run/initializer_calls/tables.omg");
    program::assert_files_silent_return(&[
        ("main.omg", main_source),
        ("tables.omg", tables_source),
    ]);

    let stricter_tables_source = tables_source.replace("Count <= 4u64", "Count < 4u64");
    let (output, report) = program::invoke_files(
        &[
            ("main.omg", main_source),
            ("tables.omg", &stricter_tables_source),
        ],
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("cannot prove requires contract for call values from LONG: 4 >= 1 && 4 < 4"),
        "{report}"
    );
    assert!(!report.contains("in state ``"), "{report}");
}
