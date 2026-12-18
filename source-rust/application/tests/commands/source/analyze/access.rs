// We verify sparse field-access findings, brief-output truncation, and
// storage-fraction and element-size thresholds under `omega source analyze --sparse-access`.
use super::analyze;

const SPARSE: &str = "valid/sparse/build.omg";

#[test]
fn brief_output_identifies_the_remaining_finding() {
    let report = analyze(SPARSE, &[]);
    assert!(report.contains("1 more (#4)"), "{report}");
    assert!(report.contains("--finding"), "{report}");
}

#[test]
fn indexed_fields_charge_the_union_of_enclosing_fields() {
    let report = analyze(SPARSE, &["--sparse-access", "--details"]);
    assert_eq!(
        report.matches("access.sparse_fields").count(),
        4,
        "{report}"
    );
    for evidence in [
        "sparse_view",
        "sparse_write",
        "nested_array",
        "conditional",
        "Possible direct fields  metadata",
        "Possible direct fields  key, tag",
        "8 / 64 bytes (12.50%)",
        "16 / 64 bytes (25.00%)",
        "Observation  Established    Advice  Heuristic",
        "Indirect effects and cache traffic are unknown.",
    ] {
        assert!(report.contains(evidence), "{report}");
    }
    for suppressed in ["invariant", "delegated", "dense", "aliased", "whole"] {
        assert!(!report.contains(suppressed), "{report}");
    }
}

#[test]
fn sparse_thresholds_use_storage_fraction_and_element_size() {
    let fraction = analyze(
        SPARSE,
        &["--sparse-access", "--details", "--max-access-percent", "24"],
    );
    assert_eq!(
        fraction.matches("access.sparse_fields").count(),
        1,
        "{fraction}"
    );
    assert!(fraction.contains("sparse_view"), "{fraction}");
    let aliases = analyze(
        SPARSE,
        &["--sparse-access", "--details", "--max-access-percent", "38"],
    );
    assert!(
        aliases.contains("aliased") && aliases.contains("24 / 64 bytes"),
        "{aliases}"
    );
    assert!(!aliases.contains("whole"), "{aliases}");
    let size = analyze(
        SPARSE,
        &["--sparse-access", "--details", "--min-element-size", "65"],
    );
    assert!(!size.contains("access.sparse_fields"), "{size}");
}
