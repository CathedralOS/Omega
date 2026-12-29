// Build selects the root and independent supplier optimizations. Reports describe
// those selections without changing the published Psi.
use super::{build_manifest, project, support};

#[test]
fn compiler_rejects_optimization_flags_before_reading_the_project() {
    let scratch = project::stage("optimization-options", &[]);
    let root = scratch.path();
    for mode in [&["build"][..], &["--check"], &["--emit-psi", "out.psi"]] {
        let arguments = [
            mode,
            &[
                "--disable-optimization",
                "ControlFlowCleanup",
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
            &["unrecognized option `--disable-optimization`"],
            "optimization choices belong to Build",
        );
        assert_eq!(output.status.code(), Some(64));
        assert!(output.stdout.is_empty());
        assert!(!root.join("report.txt").exists());
        assert!(!root.join("out.psi").exists());
    }
}

#[test]
fn reports_leave_psi_identity_unchanged() {
    let base_build = include_str!("../../fixtures/build/optimization/build.omg");
    let report_build = build_manifest::insert_before_first_bind(
        base_build,
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let disabled_build = build_manifest::insert_before_first_bind(
        &report_build,
        "    Optimizations::disable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);",
    );
    let scratch_directory = project::stage(
        "psi-selection",
        &[
            ("build.omg", base_build),
            ("build_report.omg", &report_build),
            ("disabled.omg", &disabled_build),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/main.omg"),
            ),
        ],
    );
    let root = scratch_directory.path();
    let compile = |manifest_file: &str| {
        let output = project::omega(
            root,
            &[
                "build",
                "--emit-psi",
                "out.psi",
                "--target",
                "linux_x86_64",
                "--report-file",
                "report.txt",
                manifest_file,
            ],
        );
        project::assert_output_succeeds(&output, manifest_file);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains("allocation_requests="), "{stderr}");
        let report = std::fs::read_to_string(root.join("report.txt")).unwrap();
        let psi_bytes = std::fs::read(root.join("out.psi")).unwrap();
        std::fs::remove_file(root.join("out.psi")).unwrap();
        std::fs::remove_file(root.join("report.txt")).unwrap();
        (report, psi_bytes)
    };

    let (report, enabled_bytes) = compile("build.omg");
    assert!(!report.contains("optimizer:"));
    let (report, unchanged_bytes) = compile("build_report.omg");
    assert!(
        report.contains("optimizer: psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(enabled_bytes == unchanged_bytes);

    let (report, disabled_bytes) = compile("disabled.omg");
    assert!(
        report.contains("optimizer: psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    assert!(enabled_bytes != disabled_bytes);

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
fn profile_arguments_select_rules() {
    let profile_build = build_manifest::insert_before_first_bind(
        include_str!("../../fixtures/build/optimization/profile.omg"),
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let scratch_directory = project::stage(
        "profile-optimization",
        &[
            ("build.omg", &profile_build),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/main.omg"),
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
        (stderr, psi_bytes)
    };

    let shipping_profile = ["--profile", "shipping"];
    let (_, default_bytes) = compile(&[], &["--cleanup"]);
    let (_, disabled_bytes) = compile(&shipping_profile, &["--cleanup=false"]);
    assert!(default_bytes == disabled_bytes);

    let (report, selected_bytes) = compile(&shipping_profile, &["--cleanup"]);
    assert!(
        report.contains("psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(selected_bytes != disabled_bytes);
}

#[test]
fn captured_option_selects_the_exact_rule_and_reports_without_stats() {
    let scratch_directory = project::stage(
        "captured-option",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/build/optimization/options.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/main.omg"),
            ),
        ],
    );
    let root = scratch_directory.path();
    let compile = || {
        let output = project::omega(
            root,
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
                "build.omg",
            ],
        );
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stderr}");
        let psi_bytes = std::fs::read(root.join("options.psi")).unwrap();
        std::fs::remove_file(root.join("options.psi")).unwrap();
        (stderr, psi_bytes)
    };

    let (report, empty_bytes) = compile();
    assert!(
        report.contains("psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );

    project::write(root, &[("enable-cleanup", "")]);
    let (report, enabled_bytes) = compile();
    assert!(
        report.contains("psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(enabled_bytes != empty_bytes);
}

#[test]
fn independent_supplier_uses_the_root_build_selection() {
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
                "application/main.omg",
                &read_fixture("application/main.omg"),
            ),
        ],
    );
    let profile = target::TargetProfile::LinuxX64;
    let publish = |build: &str| {
        project::write(
            scratch_directory.path(),
            &[("application/build.omg", build)],
        );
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
        let stage = planned.product_stage(&[profile]).unwrap();
        compiler::ComponentSuppliers::publish(&stage, dependency.package, profile).unwrap()
    };
    let build = enable_only("application/build.omg", "ControlFlowCleanup");
    let enabled = publish(&build);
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

    let disabled = publish(&build.replace("Optimizations::enable(", "Optimizations::disable("));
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
