// End-to-end checks that optimization rollback is validated before discovery, stays outside Psi artifact identity, and propagates from the root policy to independent suppliers.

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
        let failure = build_project(&request).expect_err("invalid scope");
        let message = failure.to_string();
        assert!(
            message.contains(reason) && message.contains("rollback"),
            "{message}"
        );
    }
}

#[test]
fn psi_rollback_is_visible_and_does_not_enter_artifact_identity() {
    let base_build = include_str!("../../fixtures/build/optimization/rollback/build.omg");
    let report_build = base_build.replace(
        "Build::bind(",
        "Optimizations::emit_report(@mutable builder.optimizations);\n    Build::bind(",
    );
    let directory = stage(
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
    let compile = |manifest: &str, extra: &[&str]| {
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
                &[manifest],
            ]
            .concat(),
        );
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let diagnostics = String::from_utf8_lossy(&result.stderr);
        assert!(
            !diagnostics.contains("allocation_requests="),
            "{diagnostics}"
        );
        let stdout = String::from_utf8(result.stdout).unwrap();
        let report = std::fs::read_to_string(directory.path().join("report.txt")).unwrap();
        let bytes = std::fs::read(directory.path().join("out.psi")).unwrap();
        std::fs::remove_file(directory.path().join("out.psi")).unwrap();
        std::fs::remove_file(directory.path().join("report.txt")).unwrap();
        (stdout, report, bytes)
    };
    let (stdout, report, enabled) = compile("build.omg", &[]);
    assert!(!stdout.contains("optimizer rollback"));
    assert!(!report.contains("optimizer rollback"));
    assert!(!report.contains("optimizer:"));
    let (stdout, report, unchanged) = compile(
        "build_report.omg",
        &["--disable-optimization", "CopyPropagation"],
    );
    assert!(
        report.contains("optimizer: psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    let receipt = "optimizer rollback: requested=[CopyPropagation]; applied=[]; effective=[ControlFlowCleanup]";
    assert!(stdout.contains(receipt), "{stdout}");
    assert!(report.contains(receipt), "{report}");
    assert!(enabled == unchanged);
    let (stdout, report, disabled) = compile(
        "build.omg",
        &["--disable-optimization", "ControlFlowCleanup"],
    );
    let receipt = "optimizer rollback: requested=[ControlFlowCleanup]; applied=[ControlFlowCleanup]; effective=[]";
    assert!(stdout.contains(receipt), "{stdout}");
    assert!(report.contains(receipt), "{report}");
    assert!(enabled != disabled);
    let (_, report, all_disabled) = compile(
        "build_report.omg",
        &["--disable-optimization", "ControlFlowCleanup"],
    );
    assert!(
        report.contains("optimizer: psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    assert!(disabled == all_disabled);
    for removed in ["--no-opt", "--stats"] {
        let rejected = omega(directory.path(), &["build", removed, "build.omg"]);
        assert!(
            !rejected.status.success(),
            "{removed} must be rejected as an unknown CLI option"
        );
    }
}

#[test]
fn profile_arguments_select_rules_before_compiler_rollback() {
    let profile_build = include_str!("../../fixtures/build/optimization/rollback/profile.omg")
        .replace(
            "Build::bind(",
            "Optimizations::emit_report(@mutable builder.optimizations);\n    Build::bind(",
        );
    let directory = stage(
        "profile-rollback",
        &[
            ("build.omg", &profile_build),
            (
                "main.omg",
                include_str!("../../fixtures/build/optimization/rollback/main.omg"),
            ),
        ],
    );
    let compile = |options: &[&str], arguments: &[&str]| {
        let result = omega(
            directory.path(),
            &[
                &["build", "--emit-psi", "out.psi", "--target", "linux_x86_64"][..],
                options,
                &["build.omg", "--"],
                arguments,
            ]
            .concat(),
        );
        let diagnostics = String::from_utf8(result.stderr).unwrap();
        assert!(result.status.success(), "{diagnostics}");
        let path = directory.path().join("out.psi");
        let bytes = std::fs::read(&path).unwrap();
        std::fs::remove_file(path).unwrap();
        (
            diagnostics,
            String::from_utf8(result.stdout).unwrap(),
            bytes,
        )
    };
    let profile = ["--profile", "shipping"];
    let (_, _, default) = compile(&[], &["--cleanup"]);
    let (_, _, disabled) = compile(&profile, &["--cleanup=false"]);
    assert!(default == disabled);
    let (report, stdout, selected) = compile(
        &profile,
        &["--cleanup", "--disable-optimization", "ControlFlowCleanup"],
    );
    assert!(
        report.contains("psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(!stdout.contains("optimizer rollback"));
    assert!(selected != disabled);
    let (report, stdout, rolled_back) = compile(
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
    assert!(rolled_back == disabled);
}

#[test]
fn captured_option_selects_the_exact_rule_and_reports_without_stats() {
    let directory = stage(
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
    let compile = |extra: &[&str]| {
        let result = omega(
            directory.path(),
            &[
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
                extra,
                &["build.omg"],
            ]
            .concat(),
        );
        let diagnostics = String::from_utf8(result.stderr).unwrap();
        assert!(result.status.success(), "{diagnostics}");
        let bytes = std::fs::read(directory.path().join("options.psi")).unwrap();
        std::fs::remove_file(directory.path().join("options.psi")).unwrap();
        (diagnostics, bytes)
    };
    let (report, empty) = compile(&[]);
    assert!(
        report.contains("psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    std::fs::write(directory.path().join("enable-cleanup"), "").unwrap();
    let (report, enabled) = compile(&[]);
    assert!(
        report.contains("psi_passes=1 psi_rules=[ControlFlowCleanup]"),
        "{report}"
    );
    assert!(enabled != empty);
    let (report, rolled_back) = compile(&["--disable-optimization", "ControlFlowCleanup"]);
    assert!(
        report.contains("psi_passes=0 psi_rules=[] psi_changed=false"),
        "{report}"
    );
    assert!(rolled_back == empty);
}

#[test]
fn independent_supplier_uses_the_root_policy_after_rollback() {
    worker_budget::ExecutionBudget::for_host()
        .unwrap()
        .run(check_supplier_policy);
}

fn check_supplier_policy() {
    let repository = crate::support::repository_root();
    package_compilation::toolchain_library::configure(&repository.join("source/library")).unwrap();
    let fixture = repository.join("tests/fixtures/synchronization/run/independent_scalar_results");
    let source = |name| std::fs::read_to_string(fixture.join(name)).unwrap();
    let enable = |path, name: &str| {
        source(path).replace(
            "build.product =",
            &format!(
                "Optimizations::disable_all(@mutable build.optimizations);\n    Optimizations::enable(@mutable build.optimizations, Optimization::{name});\n    build.product ="
            ),
        )
    };
    let supplier = enable("supplier/build.omg", "CopyPropagation");
    let receiver = enable("application/build.omg", "ControlFlowCleanup");
    let directory = stage(
        "root-policy",
        &[
            ("supplier/build.omg", &supplier),
            ("supplier/main.omg", &source("supplier/main.omg")),
            ("application/build.omg", &receiver),
            ("application/main.omg", &source("application/main.omg")),
        ],
    );
    let profile = target::TargetProfile::LinuxX64;
    let planned = package_manager::project::open_product(
        &directory.path().join("application/build.omg"),
        profile,
        true,
        &directory.path().join("build"),
        None,
    )
    .unwrap();
    let [dependency] = planned.package_inputs().unwrap().dependency_acquisitions() else {
        panic!("one independent supplier")
    };
    let mut product = planned.product_stage(&[profile]).unwrap();
    let publish = |product: &project_build::ProductStage<'_>| {
        compiler::ComponentSuppliers::publish(product, dependency.package, profile).unwrap()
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

    // 1. Default build (no disable): succeeds with no disabled-optimization warning on stderr.
    let default_directory = stage(
        "warn-default-on",
        &[
            ("main.omg", main_source),
            (
                "build.omg",
                "use main.omg as app;\n\
                 machine build(builder: @mutable BuildPlan) {\n\
                     builder.product = BuildProduct::Application { name: \"default_on\" };\n\
                     Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
                 }\n",
            ),
        ],
    );
    let default_run = omega(
        default_directory.path(),
        &[
            "build",
            "--emit-psi",
            "out.psi",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    assert!(
        default_run.status.success(),
        "{}",
        String::from_utf8_lossy(&default_run.stderr)
    );
    let default_stderr = String::from_utf8_lossy(&default_run.stderr);
    assert!(
        !default_stderr.contains("default optimizations disabled"),
        "unexpected warning on default build: {default_stderr}"
    );

    // 2. Single disabled default-ON pass: warns on stderr naming the pass, exits 0, does not pollute stdout.
    let single_directory = stage(
        "warn-disable-one",
        &[
            ("main.omg", main_source),
            (
                "build.omg",
                "use main.omg as app;\n\
                 machine build(builder: @mutable BuildPlan) {\n\
                     builder.product = BuildProduct::Application { name: \"disable_one\" };\n\
                     Optimizations::disable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
                     Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
                 }\n",
            ),
        ],
    );
    let single_run = omega(
        single_directory.path(),
        &[
            "build",
            "--emit-psi",
            "out.psi",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    assert!(
        single_run.status.success(),
        "{}",
        String::from_utf8_lossy(&single_run.stderr)
    );
    let single_stdout = String::from_utf8_lossy(&single_run.stdout);
    let single_stderr = String::from_utf8_lossy(&single_run.stderr);
    assert!(
        !single_stdout.contains("default optimizations disabled"),
        "warning leaked to stdout: {single_stdout}"
    );
    assert!(
        single_stderr.contains("warning: default optimizations disabled: CopyPropagation"),
        "missing single-pass warning on stderr: {single_stderr}"
    );

    // 3. disable_all: warns on stderr summarizing all default optimizations disabled, exits 0, clean stdout.
    let all_directory = stage(
        "warn-disable-all",
        &[
            ("main.omg", main_source),
            (
                "build.omg",
                "use main.omg as app;\n\
                 machine build(builder: @mutable BuildPlan) {\n\
                     builder.product = BuildProduct::Application { name: \"disable_all\" };\n\
                     Optimizations::disable_all(@mutable builder.optimizations);\n\
                     Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
                 }\n",
            ),
        ],
    );
    let all_run = omega(
        all_directory.path(),
        &[
            "build",
            "--emit-psi",
            "out.psi",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    assert!(
        all_run.status.success(),
        "{}",
        String::from_utf8_lossy(&all_run.stderr)
    );
    let all_stdout = String::from_utf8_lossy(&all_run.stdout);
    let all_stderr = String::from_utf8_lossy(&all_run.stderr);
    assert!(
        !all_stdout.contains("default optimizations disabled"),
        "warning leaked to stdout: {all_stdout}"
    );
    assert!(
        all_stderr.contains("warning: all default optimizations disabled"),
        "missing disable_all warning on stderr: {all_stderr}"
    );
}
