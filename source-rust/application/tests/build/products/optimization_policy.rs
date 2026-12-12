//! Rollback is scoped to the requested product and lives outside its bytes.

use crate::project::{omega, stage};
use omega::build::{ProjectBuildRequest, build_project};
use package_compilation::optimization_requests::OptimizationRollback;

#[test]
fn invalid_rollback_precedes_discovery_and_auxiliary_output() {
    let directory = stage("rollback-scope", &[]);
    for (mode, name, reason) in [
        (&["--check"][..], "ControlFlowCleanup", "--check"),
        (
            &["--emit-psi", "out.psi"][..],
            "SelectedAddressOffsetFold",
            "SelectedAddressOffsetFold",
        ),
    ] {
        let result = omega(
            directory.path(),
            &[
                mode,
                &[
                    "--disable-optimization",
                    name,
                    "--every-validator",
                    "--report-file",
                    "report.txt",
                    "missing.omg",
                ],
            ]
            .concat(),
        );
        let diagnostics = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success());
        assert!(
            diagnostics.contains(reason) && diagnostics.contains("rollback"),
            "{diagnostics}"
        );
        assert!(result.stdout.is_empty());
        assert!(!directory.path().join("report.txt").exists());
        assert!(!directory.path().join("out.psi").exists());

        let request = ProjectBuildRequest::new(directory.path().join("missing.omg"));
        let mut request = if mode[0] == "--check" {
            request.check_only(false)
        } else {
            request.emit_psi(directory.path().join("out.psi"), None)
        };
        request.optimization_rollback = OptimizationRollback::from_exact_names([name]).unwrap();
        let failure = build_project(&request).err().expect("invalid scope");
        let message = failure.to_string();
        assert!(
            message.contains(reason) && message.contains("rollback"),
            "{message}"
        );
    }
}

#[test]
fn psi_rollback_is_visible_and_does_not_enter_artifact_identity() {
    let directory = stage(
        "psi-rollback",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/build/optimization/rollback/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/rollback/main.omg"),
            ),
        ],
    );
    let compile = |extra: &[&str]| {
        let result = omega(
            directory.path(),
            &[
                &[
                    "build",
                    "--emit-psi",
                    "out.psi",
                    "--target",
                    "linux_x86_64",
                    "--report-file",
                    "report.txt",
                ][..],
                extra,
                &["build.omg"],
            ]
            .concat(),
        );
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let stdout = String::from_utf8(result.stdout).unwrap();
        let report = std::fs::read_to_string(directory.path().join("report.txt")).unwrap();
        let bytes = std::fs::read(directory.path().join("out.psi")).unwrap();
        std::fs::remove_file(directory.path().join("out.psi")).unwrap();
        std::fs::remove_file(directory.path().join("report.txt")).unwrap();
        (stdout, report, bytes)
    };
    let (stdout, report, enabled) = compile(&[]);
    assert!(!stdout.contains("optimizer rollback"));
    assert!(!report.contains("optimizer rollback"));
    let (stdout, report, unchanged) = compile(&["--disable-optimization", "CopyPropagation"]);
    let receipt = "optimizer rollback: requested=[CopyPropagation]; applied=[]; effective=[ControlFlowCleanup]";
    assert!(stdout.contains(receipt), "{stdout}");
    assert!(report.contains(receipt), "{report}");
    assert!(enabled == unchanged);
    let (stdout, report, disabled) = compile(&["--disable-optimization", "ControlFlowCleanup"]);
    let receipt = "optimizer rollback: requested=[ControlFlowCleanup]; applied=[ControlFlowCleanup]; effective=[]";
    assert!(stdout.contains(receipt), "{stdout}");
    assert!(report.contains(receipt), "{report}");
    assert!(enabled != disabled);
    let (_, _, all_disabled) = compile(&["--no-opt"]);
    assert!(disabled == all_disabled);
}
