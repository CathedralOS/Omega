// End-to-end checks that optimization rollback is validated before discovery, stays outside Psi
// artifact identity, and propagates from the root policy to independent suppliers.

use super::{build_manifest, project, support};
use omega::build::{ProjectBuildRequest, build_project};
use package_compilation::optimization_requests::OptimizationRollback;

#[test]
fn invalid_rollback_precedes_discovery_and_auxiliary_output() {
    let scratch_directory = project::stage("rollback-scope", &[]);
    let root = scratch_directory.path();
    for (mode_arguments, optimization_name, expected_fragment) in [
        (&["--check"][..], "ControlFlowCleanup", "--check"),
        (
            &["--emit-psi", "out.psi"][..],
            "SelectedAddressOffsetFold",
            "SelectedAddressOffsetFold",
        ),
    ] {
        let arguments = [
            mode_arguments,
            &[
                "--disable-optimization",
                optimization_name,
                "--every-validator",
                "--report-file",
                "report.txt",
                "missing.omg",
            ],
        ]
        .concat();
        let output = project::omega(root, &arguments);
        project::assert_output_refused(
            &output,
            &[expected_fragment, "rollback"],
            optimization_name,
        );
        assert!(output.stdout.is_empty());
        assert!(!root.join("report.txt").exists());
        assert!(!root.join("out.psi").exists());

        let request = ProjectBuildRequest::new(root.join("missing.omg"));
        let mut request = if mode_arguments[0] == "--check" {
            request.check_only(false)
        } else {
            request.emit_psi(root.join("out.psi"), None)
        };
        request.optimization_rollback =
            OptimizationRollback::from_exact_names([optimization_name]).unwrap();
        let message = build_project(&request)
            .expect_err("invalid scope")
            .to_string();
        assert!(
            message.contains(expected_fragment) && message.contains("rollback"),
            "{message}"
        );
    }
}

#[test]
fn psi_rollback_is_visible_and_does_not_enter_artifact_identity() {
    let base_build = include_str!("../../fixtures/build/optimization/rollback/build.omg");
    let report_build = build_manifest::insert_before_first_bind(
        base_build,
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let scratch_directory = project::stage(
        "psi-rollback",
        &[
            ("build.omg", base_build),
            ("build_report.omg", &report_build),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/rollback/main.omg"),
            ),
        ],
    );
    let root = scratch_directory.path();
    let compile = |manifest_file: &str, extra_arguments: &[&str]| {
        let arguments = [
            &[
                "build",
                "--emit-psi",
                "out.psi",
                "--target",
                "linux_x86_64",
                "--report-file",
                "report.txt",
            ][..],
            extra_arguments,
            &[manifest_file],
        ]
        .concat();
        let output = project::omega(root, &arguments);
        project::assert_output_succeeds(&output, manifest_file);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains("allocation_requests="), "{stderr}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        let report = std::fs::read_to_string(root.join("report.txt")).unwrap();
        let psi_bytes = std::fs::read(root.join("out.psi")).unwrap();
        std::fs::remove_file(root.join("out.psi")).unwrap();
        std::fs::remove_file(root.join("report.txt")).unwrap();
        (stdout, report, psi_bytes)
    };

    let (stdout, report, enabled_bytes) = compile("build.omg", &[]);
    assert!(!stdout.contains("optimizer rollback"));
    assert!(!report.contains("optimizer rollback") && !report.contains("optimizer:"));

    let (stdout, report, unchanged_bytes) = compile(
        "build_report.omg",
        &["--disable-optimization", "CopyPropagation"],
    );
    assert!(
        report.contains("optimizer: psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    let noop_receipt = "optimizer rollback: requested=[CopyPropagation]; applied=[]; effective=[ControlFlowCleanup]";
    assert!(
        stdout.contains(noop_receipt) && report.contains(noop_receipt),
        "{stdout}\n{report}"
    );
    assert!(enabled_bytes == unchanged_bytes);

    let (stdout, report, disabled_bytes) = compile(
        "build.omg",
        &["--disable-optimization", "ControlFlowCleanup"],
    );
    let applied_receipt = "optimizer rollback: requested=[ControlFlowCleanup]; applied=[ControlFlowCleanup]; effective=[]";
    assert!(
        stdout.contains(applied_receipt) && report.contains(applied_receipt),
        "{stdout}\n{report}"
    );
    assert!(enabled_bytes != disabled_bytes);

    let (_, report, all_disabled_bytes) = compile(
        "build_report.omg",
        &["--disable-optimization", "ControlFlowCleanup"],
    );
    assert!(
        report.contains("optimizer: psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    assert!(disabled_bytes == all_disabled_bytes);

    for removed_flag in ["--no-opt", "--stats"] {
        assert!(
            !project::omega(root, &["build", removed_flag, "build.omg"])
                .status
                .success(),
            "{removed_flag} must be rejected as an unknown CLI option"
        );
    }
}

#[test]
fn profile_arguments_select_rules_before_compiler_rollback() {
    let profile_build = build_manifest::insert_before_first_bind(
        include_str!("../../fixtures/build/optimization/rollback/profile.omg"),
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let scratch_directory = project::stage(
        "profile-rollback",
        &[
            ("build.omg", &profile_build),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/rollback/main.omg"),
            ),
        ],
    );
    let root = scratch_directory.path();
    let compile = |options: &[&str], forwarded_arguments: &[&str]| {
        let arguments = [
            &["build", "--emit-psi", "out.psi", "--target", "linux_x86_64"][..],
            options,
            &["build.omg", "--"],
            forwarded_arguments,
        ]
        .concat();
        let output = project::omega(root, &arguments);
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stderr}");
        let psi_path = root.join("out.psi");
        let psi_bytes = std::fs::read(&psi_path).unwrap();
        std::fs::remove_file(psi_path).unwrap();
        (stderr, String::from_utf8(output.stdout).unwrap(), psi_bytes)
    };

    let shipping_profile = ["--profile", "shipping"];
    let (_, _, default_bytes) = compile(&[], &["--cleanup"]);
    let (_, _, disabled_bytes) = compile(&shipping_profile, &["--cleanup=false"]);
    assert!(default_bytes == disabled_bytes);

    let (report, stdout, selected_bytes) = compile(
        &shipping_profile,
        &["--cleanup", "--disable-optimization", "ControlFlowCleanup"],
    );
    assert!(
        report.contains("psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(!stdout.contains("optimizer rollback"));
    assert!(selected_bytes != disabled_bytes);

    let (report, stdout, rolled_back_bytes) = compile(
        &[
            "--profile",
            "shipping",
            "--disable-optimization",
            "ControlFlowCleanup",
        ],
        &["--cleanup"],
    );
    assert!(report.contains("psi_passes=0 psi_rules=[]"), "{report}");
    assert!(
        stdout.contains("applied=[ControlFlowCleanup]; effective=[]"),
        "{stdout}"
    );
    assert!(rolled_back_bytes == disabled_bytes);
}

#[test]
fn captured_option_selects_the_exact_rule_and_reports_without_stats() {
    let scratch_directory = project::stage(
        "captured-option",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/build/optimization/rollback/options.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/rollback/main.omg"),
            ),
        ],
    );
    let root = scratch_directory.path();
    let compile = |extra_arguments: &[&str]| {
        let arguments = [
            &[
                "build",
                "--emit-psi",
                "options.psi",
                "--target",
                "linux_x86_64",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "--optional-build-input",
                "enable-cleanup",
            ][..],
            extra_arguments,
            &["build.omg"],
        ]
        .concat();
        let output = project::omega(root, &arguments);
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stderr}");
        let psi_bytes = std::fs::read(root.join("options.psi")).unwrap();
        std::fs::remove_file(root.join("options.psi")).unwrap();
        (stderr, psi_bytes)
    };

    let (report, empty_bytes) = compile(&[]);
    assert!(
        report.contains("psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );

    project::write(root, &[("enable-cleanup", "")]);
    let (report, enabled_bytes) = compile(&[]);
    assert!(
        report.contains("psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(enabled_bytes != empty_bytes);

    let (report, rolled_back_bytes) = compile(&["--disable-optimization", "ControlFlowCleanup"]);
    assert!(
        report.contains("psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    assert!(rolled_back_bytes == empty_bytes);
}

#[test]
fn independent_supplier_uses_the_root_policy_after_rollback() {
    worker_budget::ExecutionBudget::for_host()
        .unwrap()
        .run(check_supplier_policy);
}

fn check_supplier_policy() {
    let repository_root = support::repository_root();
    package_compilation::toolchain_library::configure(&project::library_root_directory()).unwrap();
    let fixture_root =
        repository_root.join("tests/fixtures/synchronization/run/independent_scalar_results");
    let read_fixture =
        |relative_path| std::fs::read_to_string(fixture_root.join(relative_path)).unwrap();
    let enable_only = |relative_path, optimization_name: &str| {
        read_fixture(relative_path).replace(
            "build.product =",
            &format!(
                "Optimizations::disable_all(@mutable build.optimizations);\n    Optimizations::enable(@mutable build.optimizations, Optimization::{optimization_name});\n    build.product ="
            ),
        )
    };
    let scratch_directory = project::stage(
        "root-policy",
        &[
            (
                "supplier/build.omg",
                &enable_only("supplier/build.omg", "CopyPropagation"),
            ),
            ("supplier/main.omg", &read_fixture("supplier/main.omg")),
            (
                "application/build.omg",
                &enable_only("application/build.omg", "ControlFlowCleanup"),
            ),
            (
                "application/main.omg",
                &read_fixture("application/main.omg"),
            ),
        ],
    );
    let profile = target::TargetProfile::LinuxX64;
    let planned = package_manager::project::open_product(
        &scratch_directory.path().join("application/build.omg"),
        profile,
        true,
        &scratch_directory.path().join("build"),
        None,
    )
    .unwrap();
    let [dependency] = planned.package_inputs().unwrap().dependency_acquisitions() else {
        panic!("one independent supplier")
    };
    let mut product = planned.product_stage(&[profile]).unwrap();
    let publish = |stage: &project_build::ProductStage<'_>| {
        compiler::ComponentSuppliers::publish(stage, dependency.package, profile).unwrap()
    };
    let enabled = publish(&product);
    assert_eq!(enabled.optimizations.as_slice().len(), 1);
    assert_eq!(
        enabled.optimizations.as_slice()[0].build_case_name(),
        "ControlFlowCleanup"
    );
    let passes = enabled
        .authorization
        .artifact()
        .optimization()
        .selections()
        .as_slice();
    assert_eq!(passes.len(), 1);
    assert_eq!(passes[0].name(), "ControlFlowCleanup");

    product
        .apply_rollback(&OptimizationRollback::from_exact_names(["ControlFlowCleanup"]).unwrap())
        .unwrap();
    let disabled = publish(&product);
    assert!(disabled.optimizations.is_empty());
    assert!(
        disabled
            .authorization
            .artifact()
            .optimization()
            .selections()
            .is_empty()
    );
}

#[test]
fn omega_build_warns_on_stderr_when_default_optimizations_disabled() {
    let main_source = "public machine main() {}\n";
    let cases = [
        ("warn-default-on", "default_on", &[][..], "", None),
        (
            "warn-disable-one",
            "disable_one",
            &["CopyPropagation"][..],
            "",
            Some("warning: default optimizations disabled: CopyPropagation"),
        ),
        (
            "warn-disable-all",
            "disable_all",
            &[][..],
            "    Optimizations::disable_all(@mutable builder.optimizations);",
            Some("warning: all default optimizations disabled"),
        ),
    ];
    for (case_name, product_name, disabled_passes, extra_statements, expected_warning) in cases {
        let manifest = build_manifest::hosted_application_manifest(
            product_name,
            "|app|::main",
            &["linux_x86_64"],
            &[],
            &[],
            disabled_passes,
            extra_statements,
        );
        let scratch_directory = project::stage(
            case_name,
            &[("main.omg", main_source), ("build.omg", &manifest)],
        );
        let output = project::omega(
            scratch_directory.path(),
            &[
                "build",
                "--emit-psi",
                "out.psi",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        project::assert_output_succeeds(&output, case_name);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !stdout.contains("default optimizations disabled"),
            "warning leaked to stdout: {stdout}"
        );
        match expected_warning {
            None => assert!(
                !stderr.contains("default optimizations disabled"),
                "unexpected warning: {stderr}"
            ),
            Some(warning) => assert!(
                stderr.contains(warning),
                "missing `{warning}` on stderr: {stderr}"
            ),
        }
    }
}
