// We verify that statically specialized copies of generic declarations preserve layout queries and
// still enforce their entry preconditions.

use super::{program, support};

fn fixture_path(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/layout")
        .join(tier)
        .join("declaration_copy_queries")
}

#[test]
fn copied_size_and_alignment_queries_agree_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture_path("run"));
}

#[test]
fn copying_a_layout_query_does_not_remove_the_entry_contract() {
    let (output, report) = program::check_fixture(&fixture_path("fail"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires") && report.contains("measure"),
        "{report}"
    );
}
