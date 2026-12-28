// Verifies `--validator` and `--every-validator` stage-output checks, deterministic call-inlining
// output, and multi-target validator reporting while ensuring default compilation runs no
// validators (`wiki/spec/build/command_line.md#independent-stage-validators`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;

const CASE_FIXTURE: &str = "tests/fixtures/calls/run/indexed_case_discriminator";
const TARGET_VALIDATOR: &str = "TargetOperationCorrespondence";
const BUILD_INPUTS: &[&str] = &[
    "--build-input",
    "build.omg",
    "--build-input",
    "main.omg",
    "build.omg",
];

fn stage_fixture_copy(label: &str, fixture_relative_path: &str) -> TemporaryDirectory {
    let source_directory = project::repository_root().join(fixture_relative_path);
    let scratch_directory =
        TemporaryDirectory::create(&format!("stage-validators-{label}"), false).unwrap();
    for file_name in ["main.omg", "build.omg"] {
        fs::copy(
            source_directory.join(file_name),
            scratch_directory.path().join(file_name),
        )
        .unwrap();
    }
    scratch_directory
}

fn compile_fixture(
    label: &str,
    fixture_relative_path: &str,
    arguments: &[&str],
) -> (bool, String, String) {
    let scratch_directory = stage_fixture_copy(label, fixture_relative_path);
    let report_path = scratch_directory.path().join("report.txt");
    let mut full_arguments = arguments.to_vec();
    full_arguments.extend(["--report-file", report_path.to_str().unwrap(), "main.omg"]);
    let (output, console) = project::run_combined(scratch_directory.path(), &full_arguments);
    let report = fs::read_to_string(report_path).unwrap_or_default();
    (output.status.success(), console, report)
}

fn validator_row(result: &str) -> String {
    let host_target = project::host_target_name();
    format!(
        "stage validator {TARGET_VALIDATOR} (target {host_target}, stage target operations): {result}"
    )
}

#[test]
fn a_named_validator_runs_on_the_compiled_target_operations_and_passes() {
    let (success, console, report) = compile_fixture(
        "named",
        CASE_FIXTURE,
        &["build", "--timings", "--validator", TARGET_VALIDATOR],
    );
    assert!(success, "{console}");
    assert!(console.contains("validator rows"), "{console}");
    assert!(
        console.lines().any(|line| line == validator_row("passed")),
        "{console}"
    );
    assert!(
        report.lines().any(|line| line == validator_row("passed")),
        "{report}"
    );
}

#[test]
fn a_fixed_frame_request_retains_and_audits_the_original_allocation() {
    let validator_name = "FixedFrameCorrespondence";
    let (success, console, report) = compile_fixture(
        "fixed-frame",
        "tests/fixtures/ownership/run/borrowed_root_replacement",
        &["build", "--validator", validator_name],
    );
    assert!(success, "{console}");
    let host_target = project::host_target_name();
    let expected = format!(
        "stage validator {validator_name} (target {host_target}, stage fixed-frame machine code): passed"
    );
    assert!(report.lines().any(|line| line == expected), "{report}");
}

#[test]
fn byte_view_home_retirement_passes_the_named_validator() {
    let (success, console, report) = compile_fixture(
        "view-retirement",
        "source-rust/application/tests/fixtures/views/run/byte_view_edge_retirement",
        &["build", "--validator", TARGET_VALIDATOR],
    );
    assert!(success, "{console}");
    assert!(
        report.lines().any(|line| line == validator_row("passed")),
        "{report}"
    );
}

#[test]
fn two_borrow_provider_call_agrees_across_native_and_psi_and_passes_target_validator() {
    let host_target = project::host_target_name();
    for (variant, signature) in [
        ("elided", "write(left: @mutable i64, right: @mutable i64)"),
        (
            "named",
            "write<'left, 'right>(left: @'left mutable i64, right: @'right mutable i64)",
        ),
    ] {
        let main_source = format!(
            r#"boundary trait PairWrite {{
    machine {signature} reaches none;
}}

PairWriter satisfies PairWrite {{
    machine {signature} {{
        $left = 41;
        $right = 43;
    }}
}}

machine main() crashes? Trap {{
    mutable left: i64 = 17;
    mutable right: i64 = 23;
    PairWrite::write(@mutable left, @mutable right);
    transition left == 41 && right == 43 {{
        true -> accepted(),
        _ -> rejected()
    }}
    machine accepted() {{}}
    machine rejected() crashes Trap {{ crash Trap; }}
}}
"#
        );
        let build_source = build_manifest::hosted_application_manifest(
            &format!("two_borrow_{variant}"),
            "|app|::main",
            &["alpha_bootstrap", host_target],
            &[],
            &[],
            &[],
            &format!(
                "    Build::select_provider::<|app|::PairWrite, |app|::PairWriter>(builder, {host_target});"
            ),
        );
        let scratch_directory = project::stage(
            &format!("stage-validators-two-borrow-{variant}"),
            &[("main.omg", &main_source), ("build.omg", &build_source)],
        );
        let report_path = scratch_directory.path().join("report.txt");
        let mut build_arguments = vec![
            "build",
            "--validator",
            TARGET_VALIDATOR,
            "--report-file",
            report_path.to_str().unwrap(),
        ];
        build_arguments.extend_from_slice(BUILD_INPUTS);
        let (build_output, build_console) =
            project::run_combined(scratch_directory.path(), &build_arguments);
        let report = fs::read_to_string(&report_path).unwrap_or_default();
        assert!(build_output.status.success(), "{variant}: {build_console}");
        assert!(
            build_console
                .lines()
                .any(|line| line == validator_row("passed")),
            "{variant}: {build_console}"
        );
        assert!(
            report.lines().any(|line| line == validator_row("passed")),
            "{variant}: {report}"
        );

        let executable_path = scratch_directory.path().join("build").join(format!(
            "two_borrow_{variant}{}",
            std::env::consts::EXE_SUFFIX
        ));
        let native_output =
            project::assert_executable_exit(&executable_path, 0, &format!("{variant} native"));

        let mut psi_arguments = vec!["run"];
        psi_arguments.extend_from_slice(BUILD_INPUTS);
        let (psi_output, psi_console) =
            project::run_combined(scratch_directory.path(), &psi_arguments);
        assert!(psi_output.status.success(), "{variant}: {psi_console}");
        assert_eq!(
            psi_output.status.code(),
            native_output.status.code(),
            "{variant}"
        );
        assert_eq!(psi_output.stdout, native_output.stdout, "{variant}: stdout");
        assert_eq!(psi_output.stderr, native_output.stderr, "{variant}: stderr");
        assert!(
            psi_output.stdout.is_empty() && psi_output.stderr.is_empty(),
            "{variant}: {psi_console}"
        );

        // Negative twin: aliasing the same mutable storage for both borrows is refused.
        fs::write(
            scratch_directory.path().join("main.omg"),
            main_source.replace(
                "PairWrite::write(@mutable left, @mutable right);",
                "PairWrite::write(@mutable left, @mutable left);",
            ),
        )
        .unwrap();
        let mut aliased_arguments = vec!["build", "--validator", TARGET_VALIDATOR];
        aliased_arguments.extend_from_slice(BUILD_INPUTS);
        project::assert_omega_refused(scratch_directory.path(), &aliased_arguments, &[]);
    }
}

#[test]
fn every_validator_reports_what_ran_and_what_was_inapplicable() {
    let (success, console, report) =
        compile_fixture("every", CASE_FIXTURE, &["build", "--every-validator"]);
    assert!(success, "{console}");
    assert!(
        report.lines().any(|line| line == validator_row("passed")),
        "{report}"
    );
    assert!(
        report.lines().any(|line| {
            line.starts_with("stage validator roster (omega ")
                && line.ends_with(&format!(
                    "): {TARGET_VALIDATOR}, FixedFrameCorrespondence, FactTransportAccounting"
                ))
        }),
        "{report}"
    );
    let (success, console, report) = compile_fixture(
        "every-check",
        CASE_FIXTURE,
        &["--check", "--every-validator"],
    );
    assert!(success, "{console}");
    let inapplicable = validator_row("inapplicable: --check produces no native target operations");
    assert!(report.lines().any(|line| line == inapplicable), "{report}");
    assert!(!report.contains("passed"), "{report}");
}

#[test]
fn selected_call_inlining_produces_identical_executables_across_processes() {
    let scratch_directory = stage_fixture_copy(
        "inlining",
        "tests/fixtures/calls/run/inlined_multiple_returns",
    );
    let manifest_path = scratch_directory.path().join("build.omg");
    let updated_manifest = build_manifest::insert_before_first_bind(
        &fs::read_to_string(&manifest_path).unwrap(),
        &build_manifest::optimization_enable_statements("plan", &["SelectedAcyclicCallInlining"]),
    );
    fs::write(manifest_path, updated_manifest).unwrap();

    let compile_bytes = || {
        let output_directory = TemporaryDirectory::create("inlining", false).unwrap();
        let mut build_arguments = vec![
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            output_directory.path().to_str().unwrap(),
        ];
        build_arguments.extend_from_slice(BUILD_INPUTS);
        project::assert_omega_succeeds(scratch_directory.path(), &build_arguments);
        let executable_bytes =
            fs::read(output_directory.path().join("inlined_multiple_returns")).unwrap();
        assert!(!executable_bytes.is_empty());
        executable_bytes
    };
    let first_bytes = compile_bytes();
    let second_bytes = compile_bytes();
    assert_eq!(first_bytes.len(), second_bytes.len());
    assert_eq!(
        first_bytes
            .iter()
            .zip(&second_bytes)
            .position(|(left, right)| left != right),
        None,
        "first differing executable byte"
    );
}

#[test]
fn default_compilation_runs_no_validator() {
    let (success, console, report) =
        compile_fixture("default", CASE_FIXTURE, &["build", "--timings"]);
    assert!(success, "{console}");
    for phase in [
        "timeline / compile_native",
        "timeline / publish_native",
        "Psi 06: LoweredProgram -> CheckedProgram",
    ] {
        assert!(console.contains(phase), "missing {phase}: {console}");
    }
    assert!(!console.contains("stage validator"), "{console}");
    assert!(!console.contains("validator rows"), "{console}");
    assert!(!report.contains("stage validator"), "{report}");
}

#[test]
fn unknown_and_unproduced_validators_are_invocation_errors() {
    let (success, console, _) = compile_fixture(
        "unknown",
        CASE_FIXTURE,
        &["build", "--validator", "NoSuchValidator"],
    );
    assert!(!success, "{console}");
    assert!(
        console.contains("unknown stage validator `NoSuchValidator`"),
        "{console}"
    );
    let (success, console, report) = compile_fixture(
        "named-check",
        CASE_FIXTURE,
        &[
            "--check",
            "--every-validator",
            "--validator",
            TARGET_VALIDATOR,
        ],
    );
    assert!(!success, "{console}");
    assert!(
        console.contains(&format!(
            "stage validator `{TARGET_VALIDATOR}` cannot run in this compilation: --check produces no native target operations"
        )),
        "{console}"
    );
    assert!(
        report.starts_with("stage validator roster (omega "),
        "{report}"
    );
    assert!(
        report.contains("target: host default\nfailed: ")
            && report.contains("--check produces no native target operations"),
        "{report}"
    );
}

#[test]
fn failed_target_output_directory_still_reports_and_builds_a_valid_sibling() {
    let scratch_directory = stage_fixture_copy(
        "partial-target-output",
        "tests/fixtures/calls/run/scalar_contract_route_exit",
    );
    let output_directory = TemporaryDirectory::create("batch-targets", false).unwrap();
    fs::write(output_directory.path().join("windows_x86_64"), b"occupied").unwrap();
    let report_path = output_directory.path().join("report.txt");
    let mut build_arguments = vec![
        "build",
        "--target",
        "windows_x86_64",
        "--target",
        "linux_x86_64",
        "--build-dir",
        output_directory.path().to_str().unwrap(),
        "--report-file",
        report_path.to_str().unwrap(),
    ];
    build_arguments.extend_from_slice(BUILD_INPUTS);
    let output = project::omega(scratch_directory.path(), &build_arguments);
    let report = fs::read_to_string(report_path).unwrap();
    assert!(!output.status.success());
    assert!(
        report.contains("target: windows_x86_64\nfailed:"),
        "{report}"
    );
    assert!(
        report.contains("product: native artifact\ntarget: linux_x86_64"),
        "{report}"
    );
    assert!(report.contains("published native output"), "{report}");
}

#[test]
fn multi_target_multi_root_project_passes_stage_validators_and_agrees_with_psi_on_linux_x86_64() {
    let scratch_directory = stage_fixture_copy(
        "multi-target-custody",
        "tests/fixtures/calls/run/scalar_contract_route_exit",
    );
    let output_directory = TemporaryDirectory::create("multi-target", false).unwrap();
    let report_path = output_directory.path().join("report.txt");
    let targets = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
    ];
    let mut build_arguments = vec!["build", "--every-validator"];
    for target_name in targets {
        build_arguments.extend(["--target", target_name]);
    }
    build_arguments.extend([
        "--build-dir",
        output_directory.path().to_str().unwrap(),
        "--report-file",
        report_path.to_str().unwrap(),
    ]);
    build_arguments.extend_from_slice(BUILD_INPUTS);
    let (build_output, build_console) =
        project::run_combined(scratch_directory.path(), &build_arguments);
    let report = fs::read_to_string(&report_path).unwrap();
    assert!(
        build_output.status.success(),
        "multi-target build failed:\n{build_console}\nreport:\n{report}"
    );
    for target_name in targets {
        assert!(
            report.contains(&format!("product: native artifact\ntarget: {target_name}")),
            "{report}"
        );
        assert!(
            report.contains(&format!(
                "stage validator {TARGET_VALIDATOR} (target {target_name}, stage target operations): passed"
            )),
            "{report}"
        );
        assert!(
            report.contains(&format!(
                "stage validator FixedFrameCorrespondence (target {target_name}, stage fixed-frame machine code): passed"
            )),
            "{report}"
        );
    }

    let mut psi_arguments = vec!["run", "--target", "linux_x86_64"];
    psi_arguments.extend_from_slice(BUILD_INPUTS);
    let (psi_output, psi_console) = project::run_combined(scratch_directory.path(), &psi_arguments);
    assert!(
        psi_output.status.success(),
        "Psi run failed:\n{psi_console}"
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let native_executable = output_directory
            .path()
            .join("linux_x86_64/scalar_contract_route_exit");
        let native_output =
            project::assert_executable_exit(&native_executable, 0, "multi-target linux_x86_64");
        assert_eq!(native_output.status.code(), psi_output.status.code());
        assert_eq!(native_output.stdout, psi_output.stdout);
        assert!(native_output.stderr.is_empty());
        assert_eq!(native_output.stderr, psi_output.stderr);
    }
}
