// We check that offline package review preserves collection-length operand types
// and validates open fixed-array extents before application.
use super::{package_manifest, project};

#[test]
fn reviewing_a_length_comparison_preserves_the_selected_operand_type() {
    let root_directory = project::stage("review-length", &[]);
    let build_manifest = package_manifest("length_contract");
    for (label, limit) in [("count", "8"), ("boolean", "false")] {
        let project_directory = root_directory.path().join(label);
        let api_source = format!(
            "public machine inspect(bytes: [u8; 8]) requires bytes.length == {limit} {{ }}"
        );
        project::write(
            &project_directory,
            &[("build.omg", &build_manifest), ("api.omg", &api_source)],
        );
        let output = project::omega_command(root_directory.path())
            .args([
                "packages",
                "update",
                "--offline",
                "--target",
                "macos_arm64",
                "--project",
            ])
            .arg(&project_directory)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        if label == "count" {
            assert!(output.status.success(), "{stderr}");
            assert!(project_directory.join("omega.lock").is_file());
        } else {
            assert!(!output.status.success());
            assert!(stderr.contains("clause operand types differ"), "{stderr}");
            assert!(!project_directory.join("omega.lock").exists());
        }
    }
}

#[test]
fn reviewing_an_open_array_extent_checks_its_type_before_application() {
    // No machine or closed application supplies a value for Count in this package.
    let build_manifest = package_manifest("open_extent");
    for (operator, valid) in [("+", true), ("<", false)] {
        let api_source = format!(
            "public const Bias: u64 = 1u64;
             public data Padded<const Count: u64> = [u8; Count {operator} Bias];"
        );
        let (accepted, diagnostic) = project::check(
            "review-open-extent",
            &[("build.omg", &build_manifest), ("api.omg", &api_source)],
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "linux_x86_64",
                "--project",
                ".",
            ],
        );
        assert_eq!(accepted, valid, "{diagnostic}");
        if !valid {
            assert!(
                diagnostic.contains("a fixed-array extent requires an integer, found `bool`"),
                "{diagnostic}"
            );
        }
    }
}
