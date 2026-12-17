//! Importing a table consumer must retain its private initializer applications.
use super::program;

#[test]
fn imported_table_initializers_keep_distinct_extents_and_call_contracts() {
    let main = include_str!("../../fixtures/constants/run/initializer_calls/main.omg");
    let tables = include_str!("../../fixtures/constants/run/initializer_calls/tables.omg");
    program::assert_files_silent_return(&[("main.omg", main), ("tables.omg", tables)]);

    let invalid = tables.replace("Count <= 4u64", "Count < 4u64");
    let (output, report) = program::invoke_files(
        &[("main.omg", main), ("tables.omg", &invalid)],
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");
}
