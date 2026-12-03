//! `--validator` and `--every-validator` run stage-output checks
//! inside one compilation and report a row for each; default compilation runs
//! none (wiki/spec/build/command_line.md#independent-stage-validators).

#[path = "../../support/mod.rs"]
mod support;

use std::path::PathBuf;
use std::process::{Command, Stdio};

const CASE_FIXTURE: &str = "tests/fixtures/calls/run/indexed_case_discriminator";
const NAME: &str = "TargetOperationCorrespondence";

// Each test compiles its own copy so concurrent tests never share a build directory.
fn project(test: &str, fixture: &str) -> PathBuf {
    let source = support::repository_root().join(fixture);
    let copy = std::env::temp_dir().join(format!(
        "omega-stage-validators-{test}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    for file in ["main.omg", "build.omg"] {
        std::fs::copy(source.join(file), copy.join(file)).unwrap();
    }
    copy
}

fn compile(test: &str, fixture: &str, arguments: &[&str]) -> (bool, String, String) {
    let directory = project(test, fixture);
    let report = directory.join("report.txt");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .arg("--report-file")
        .arg(&report)
        .arg("main.omg")
        .current_dir(&directory)
        .stdin(Stdio::null())
        .output()
        .expect("omega runs on the hosted target");
    let console = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let report = std::fs::read_to_string(report).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&directory);
    (output.status.success(), console, report)
}

fn row(result: &str) -> String {
    let host = target::TargetProfile::from_omega_target_name(None)
        .unwrap()
        .target_name();
    format!("stage validator {NAME} (target {host}, stage target operations): {result}")
}

#[test]
fn a_named_validator_runs_on_the_compiled_target_operations_and_passes() {
    let (success, console, report) =
        compile("named", CASE_FIXTURE, &["--timings", "--validator", NAME]);
    assert!(success, "{console}");
    assert!(console.contains("validator rows"), "{console}");
    assert!(
        console.lines().any(|line| line == row("passed")),
        "{console}"
    );
    assert!(report.lines().any(|line| line == row("passed")), "{report}");
}

#[test]
fn a_fixed_frame_request_retains_and_audits_the_original_allocation() {
    let name = "FixedFrameCorrespondence";
    let (success, console, report) = compile(
        "fixed-frame",
        "tests/fixtures/ownership/run/borrowed_root_replacement",
        &["--validator", name],
    );
    assert!(success, "{console}");
    let host = target::TargetProfile::from_omega_target_name(None)
        .unwrap()
        .target_name();
    let expected =
        format!("stage validator {name} (target {host}, stage fixed-frame machine code): passed");
    assert!(report.lines().any(|line| line == expected), "{report}");
}

#[test]
fn byte_view_home_retirement_passes_the_named_validator() {
    let (success, console, report) = compile(
        "view-retirement",
        "source-rust/application/tests/fixtures/views/run/byte_view_edge_retirement",
        &["--validator", NAME],
    );
    assert!(success, "{console}");
    assert!(report.lines().any(|line| line == row("passed")), "{report}");
}

#[test]
fn two_borrow_provider_call_agrees_across_native_and_psi_and_passes_target_validator() {
    let host = target::TargetProfile::from_omega_target_name(None)
        .unwrap()
        .target_name();
    let binary_name = if cfg!(windows) {
        "omega-program.exe"
    } else {
        "omega-program"
    };
    for (variant, signature) in [
        ("elided", "write(left: @mutable i64, right: @mutable i64)"),
        (
            "named",
            "write<'left, 'right>(left: @'left mutable i64, right: @'right mutable i64)",
        ),
    ] {
        let directory = std::env::temp_dir().join(format!(
            "omega-stage-validators-two-borrow-{variant}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let main_source = format!(
            r#"boundary trait PairWrite {{
    machine {signature} reaches none;
}}

PairWriter satisfies PairWrite {{
    machine {signature} {{
        left = 41;
        right = 43;
    }}
}}

machine main() crashes? Trap {{
    let mutable left: i64 = 17;
    let mutable right: i64 = 23;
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
        let build_source = format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "two_borrow_{variant}" }};
    Build::select_provider::<|app|::PairWrite, |app|::PairWriter>(builder, {host});
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::main);
    Build::bind(builder, {host}::ProgramEntry, |app|::main);
}}
"#
        );
        std::fs::write(directory.join("main.omg"), &main_source).unwrap();
        std::fs::write(directory.join("build.omg"), &build_source).unwrap();
        let report_path = directory.join("report.txt");
        let build = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--validator", NAME, "--report-file"])
            .arg(&report_path)
            .args([
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ])
            .current_dir(&directory)
            .stdin(Stdio::null())
            .output()
            .expect("omega builds the two-borrow provider call");
        let build_console = format!(
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr),
        );
        let report = std::fs::read_to_string(&report_path).unwrap_or_default();
        assert!(build.status.success(), "{variant}: {build_console}");
        assert!(
            build_console.lines().any(|line| line == row("passed")),
            "{variant}: {build_console}"
        );
        assert!(
            report.lines().any(|line| line == row("passed")),
            "{variant}: {report}"
        );

        let native = Command::new(directory.join("build").join(binary_name))
            .current_dir(&directory)
            .stdin(Stdio::null())
            .output()
            .expect("native two-borrow provider binary executes on the host");
        assert!(
            native.status.success(),
            "{variant}: native exit {:?}, stderr={}",
            native.status.code(),
            String::from_utf8_lossy(&native.stderr),
        );

        let psi = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args([
                "run",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ])
            .current_dir(&directory)
            .stdin(Stdio::null())
            .output()
            .expect("omega runs the two-borrow provider call under Psi");
        let psi_console = format!(
            "{}{}",
            String::from_utf8_lossy(&psi.stdout),
            String::from_utf8_lossy(&psi.stderr),
        );
        assert!(psi.status.success(), "{variant}: {psi_console}");
        assert!(
            psi_console.contains("Psi exit 0"),
            "{variant}: {psi_console}"
        );

        // Negative twin: aliasing the same mutable storage for both borrows is refused.
        std::fs::write(
            directory.join("main.omg"),
            main_source.replace(
                "PairWrite::write(@mutable left, @mutable right);",
                "PairWrite::write(@mutable left, @mutable left);",
            ),
        )
        .unwrap();
        let aliased = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args([
                "--validator",
                NAME,
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ])
            .current_dir(&directory)
            .stdin(Stdio::null())
            .output()
            .expect("omega rejects aliased mutable borrows");
        let _ = std::fs::remove_dir_all(&directory);
        assert!(
            !aliased.status.success(),
            "{variant}: aliased mutable borrows must be refused"
        );
    }
}

#[test]
fn every_validator_reports_what_ran_and_what_was_inapplicable() {
    let (success, console, report) = compile("every", CASE_FIXTURE, &["--every-validator"]);
    assert!(success, "{console}");
    assert!(report.lines().any(|line| line == row("passed")), "{report}");
    // The enumerated set names the compiler and the roster it came from.
    assert!(
        report
            .lines()
            .any(|line| line.starts_with("stage validator roster (omega ")
                && line.ends_with(&format!(
                    "): {NAME}, FixedFrameCorrespondence, SelectedInstructionRewriteReplay"
                ))),
        "{report}"
    );
    // This program selects no selected-instruction rewrite rule, so the
    // determinism check has no run to check and says so instead of passing.
    assert!(
        report.lines().any(|line| line.starts_with(
            "stage validator SelectedInstructionRewriteReplay (target "
        ) && line.ends_with(
            "stage selected-instruction rewrite determinism): inapplicable: no selected-instruction rewrite rule ran"
        )),
        "{report}"
    );
    let (success, console, report) = compile(
        "every-check",
        CASE_FIXTURE,
        &["--check", "--every-validator"],
    );
    assert!(success, "{console}");
    let inapplicable = row("inapplicable: --check produces no native target operations");
    assert!(report.lines().any(|line| line == inapplicable), "{report}");
    assert!(!report.contains("passed"), "{report}");
}

/// Call inlining is an opt-in Stage 06 rewrite: a default build runs no
/// selected-instruction rewrite, and a build that selects it keeps the run for
/// the replay validator, which re-executes it and checks its postconditions.
#[test]
fn selected_call_inlining_is_replayed_and_a_default_build_runs_no_rewrite() {
    let name = "SelectedInstructionRewriteReplay";
    let host = target::TargetProfile::from_omega_target_name(None)
        .unwrap()
        .target_name();
    let row = |result: &str| {
        format!(
            "stage validator {name} (target {host}, stage selected-instruction rewrite determinism): {result}"
        )
    };
    for (test, optimizations, expected) in [
        (
            "rewrite-default",
            "",
            row("inapplicable: no selected-instruction rewrite rule ran"),
        ),
        (
            "rewrite-inlining",
            "    Optimizations::enable(@mutable plan.optimizations, Optimization::SelectedAcyclicCallInlining);\n",
            row(
                "passed (producer repeatability only; independent rewrite validation not performed)",
            ),
        ),
    ] {
        let directory = project(test, "tests/fixtures/calls/run/inlined_multiple_returns");
        let build = std::fs::read_to_string(directory.join("build.omg")).unwrap();
        let bind = build.find("    Build::bind(").unwrap();
        std::fs::write(
            directory.join("build.omg"),
            format!("{}{optimizations}{}", &build[..bind], &build[bind..]),
        )
        .unwrap();
        let report = directory.join("report.txt");
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--every-validator", "--report-file"])
            .arg(&report)
            .args([
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ])
            .current_dir(&directory)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let report = std::fs::read_to_string(report).unwrap_or_default();
        let _ = std::fs::remove_dir_all(&directory);
        assert!(output.status.success(), "{test}: {report}");
        assert!(
            report.lines().any(|line| line == expected),
            "{test}: {report}"
        );
    }
}

#[test]
fn default_compilation_runs_no_validator() {
    // The timing list names every stage that ran; a validator run adds a
    // `validator rows` step, which default compilation never has.
    let (success, console, report) = compile("default", CASE_FIXTURE, &["--timings"]);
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
    let (success, console, _) =
        compile("unknown", CASE_FIXTURE, &["--validator", "NoSuchValidator"]);
    assert!(!success, "{console}");
    assert!(
        console.contains("unknown stage validator `NoSuchValidator`"),
        "{console}"
    );
    let (success, console, report) = compile(
        "named-check",
        CASE_FIXTURE,
        &["--check", "--every-validator", "--validator", NAME],
    );
    assert!(!success, "{console}");
    assert!(
        console.contains(&format!(
            "stage validator `{NAME}` cannot run in this compilation: --check produces no native target operations"
        )),
        "{console}"
    );
    // A refused compilation still writes its report before exiting, the
    // same way a failing stage validator's rows reach it.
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
    let directory = project(
        "partial-target-output",
        "tests/fixtures/calls/run/scalar_contract_route_exit",
    );
    let outputs =
        platform_custody::temporary_directory::TemporaryDirectory::create("batch-targets", false)
            .unwrap();
    // The first requested deployment cannot acquire its output directory.
    std::fs::write(outputs.path().join("windows_x86_64"), b"occupied").unwrap();
    let report = outputs.path().join("report.txt");
    let result = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "--target",
            "windows_x86_64",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(outputs.path())
        .arg("--report-file")
        .arg(&report)
        .args([
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .output()
        .unwrap();
    let report = std::fs::read_to_string(report).unwrap();
    std::fs::remove_dir_all(directory).unwrap();
    assert!(!result.status.success());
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
    let directory = project(
        "multi-target-custody",
        "tests/fixtures/calls/run/scalar_contract_route_exit",
    );
    let outputs =
        platform_custody::temporary_directory::TemporaryDirectory::create("multi-target", false)
            .unwrap();
    let report_path = outputs.path().join("report.txt");
    let build = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "--every-validator",
            "--target",
            "linux_x86_64",
            "--target",
            "linux_arm64",
            "--target",
            "macos_arm64",
            "--target",
            "windows_x86_64",
            "--build-dir",
        ])
        .arg(outputs.path())
        .arg("--report-file")
        .arg(&report_path)
        .args([
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(&report_path).unwrap();
    assert!(
        build.status.success(),
        "multi-target build failed:\nstdout: {}\nstderr: {}\nreport:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
        report
    );
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
    ] {
        assert!(
            report.contains(&format!("product: native artifact\ntarget: {target}")),
            "missing native product for {target} in:\n{report}"
        );
        assert!(
            report.contains(&format!(
                "stage validator TargetOperationCorrespondence (target {target}, stage target operations): passed"
            )),
            "TargetOperationCorrespondence did not pass for {target} in:\n{report}"
        );
        assert!(
            report.contains(&format!(
                "stage validator FixedFrameCorrespondence (target {target}, stage fixed-frame machine code): passed"
            )),
            "FixedFrameCorrespondence did not pass for {target} in:\n{report}"
        );
    }

    let psi = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "run",
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .stdin(std::process::Stdio::null())
        .output()
        .unwrap();
    assert!(
        psi.status.success(),
        "Psi run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let native_exe = outputs.path().join("linux_x86_64/omega-program");
        let native = Command::new(&native_exe)
            .stdin(std::process::Stdio::null())
            .output()
            .unwrap_or_else(|err| panic!("failed to run {}: {err}", native_exe.display()));
        assert_eq!(
            native.status.code(),
            psi.status.code(),
            "native/Psi exit mismatch"
        );
        assert_eq!(native.stdout, psi.stdout, "native/Psi stdout mismatch");
        assert!(
            native.stderr.is_empty(),
            "unexpected native stderr: {}",
            String::from_utf8_lossy(&native.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&psi.stderr).trim(),
            "Psi exit 0",
            "expected Psi exit 0 summary"
        );
    }

    std::fs::remove_dir_all(directory).unwrap();
}
