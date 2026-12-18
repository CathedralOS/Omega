// We check structure-padding reports across targets, attainable-reduction thresholds,
// and suppression of unavoidable tail padding or constrained layouts.
use super::analyze;

const NESTED: &str = "layout/run/nested/main.omg";

#[test]
fn reports_native_field_storage_for_nested_records_and_arrays() {
    for target in ["linux_x86_64", "windows_arm64"] {
        let report = analyze(NESTED, &["--padding", "--target", target, "--finding", "1"]);
        for evidence in [
            target,
            "layout.padding",
            "Reading",
            "first",
            "middle",
            "Size  48 bytes",
            "Alternative  32 bytes",
            "Savings  16 bytes per instance",
        ] {
            assert!(report.contains(evidence), "missing {evidence} in {report}");
        }
    }
}

#[test]
fn threshold_uses_the_attainable_reduction_not_total_padding() {
    for flags in [["--min-padding", "17"], ["--min-padding-percent", "34"]] {
        let report = analyze(NESTED, &["--padding", "--details", flags[0], flags[1]]);
        assert!(!report.contains("layout.padding"), "{report}");
    }
}

#[test]
fn rejects_unavoidable_tail_padding_and_visible_contracts() {
    for fixture in [
        "layout/run/compact/main.omg",
        "layout/run/constrained/build.omg",
    ] {
        let report = analyze(
            fixture,
            &[
                "--padding",
                "--target",
                "linux_x86_64",
                "--details",
                "--min-padding",
                "1",
                "--min-padding-percent",
                "1",
            ],
        );
        assert!(!report.contains("layout.padding"), "{report}");
    }
}
