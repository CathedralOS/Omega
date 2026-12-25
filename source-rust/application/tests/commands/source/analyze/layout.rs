// We check structure-padding reports across targets, attainable-reduction thresholds,
// and suppression of unavoidable tail padding or constrained layouts.
use super::{TemporaryDirectory, analyze, invoke, invoke_with, success};
use target::{TargetPlatformFamily, TargetProfile};

const NESTED: &str = "layout/run/nested/main.omg";

// Resolve the profile before checking whether the selected rules support its layout.
// Set OMEGA_HOSTED_CLI to compare both the report and the complete diagnostic.
#[test]
fn saved_analysis_uses_the_same_target_catalog_as_source() {
    let scratch = TemporaryDirectory::create("analysis-targets", false).unwrap();
    let artifact = scratch.path().join("nested.psi");
    let path = artifact.to_str().unwrap();
    success(&["--emit-psi", path, NESTED]);
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(|path| std::fs::canonicalize(path).expect("resolve OMEGA_HOSTED_CLI"));
    let inspect = |name: &str| {
        let arguments = [
            "source",
            "analyze",
            "--artifact",
            path,
            "--target",
            name,
            "--summary",
        ];
        let reference = invoke(&arguments);
        if let Some(binary) = &hosted {
            assert_eq!(invoke_with(binary, &arguments), reference, "{name}");
        }
        reference
    };
    for profile in TargetProfile::ALL {
        let name = profile.target_name();
        let output = inspect(name);
        match profile.platform_family() {
            TargetPlatformFamily::Linux
            | TargetPlatformFamily::Macos
            | TargetPlatformFamily::Ios
            | TargetPlatformFamily::Windows => {
                assert!(output.status.success(), "{name}: {output:?}");
                assert!(
                    String::from_utf8_lossy(&output.stdout)
                        .lines()
                        .next()
                        .is_some_and(|title| title.ends_with(name)),
                    "{output:?}"
                );
            }
            _ => {
                assert_eq!(output.status.code(), Some(1), "{name}");
                assert_eq!(
                    String::from_utf8_lossy(&output.stderr),
                    format!(
                        "cannot analyze program: record analysis requires a hosted native target, got {name}\n"
                    )
                );
            }
        }
    }
    for name in [
        "wasm32",
        "uefi_arm64",
        "freestanding_x86_64",
        "freestanding_arm64",
        "unknown",
    ] {
        let output = inspect(name);
        assert_eq!(output.status.code(), Some(1), "{name}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            diagnostic.contains(&format!("unknown target profile `{name}`")),
            "{diagnostic}"
        );
        assert!(diagnostic.contains("linux_riscv64"), "{diagnostic}");
    }
}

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
