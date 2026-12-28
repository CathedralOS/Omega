// Test-support helpers for invoking `omega` in a staged directory and asserting
// silent Unit return across both `omega run` and native `omega build`.
#![allow(dead_code)]

#[path = "project.rs"]
pub(crate) mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::Output;

pub fn run(
    scratch_directory: &TemporaryDirectory,
    arguments: &[&str],
    inputs: &[&str],
) -> (Output, String) {
    let output = project::omega_command(scratch_directory.path())
        .args(arguments)
        .args(inputs)
        .output()
        .expect("the compiler runs on the fixture");
    let report = project::combined_output(&output);
    eprintln!("{report}");
    (output, report)
}

/// These programs return Unit without producing output. Check the guest's
/// observation separately from the host command that captured it.
pub fn assert_silent_return(stage_project: impl Fn() -> TemporaryDirectory, inputs: &[&str]) {
    let interpreted_project = stage_project();
    let (interpreted_output, interpreted_report) = run(&interpreted_project, &["run"], inputs);
    assert!(interpreted_output.status.success(), "{interpreted_report}");
    assert!(
        interpreted_output.stdout.is_empty(),
        "interpreted stdout: {:?}",
        interpreted_output.stdout
    );
    assert!(
        interpreted_output.stderr.is_empty(),
        "interpreted stderr: {:?}",
        interpreted_output.stderr
    );

    let native_project = stage_project();
    let mut build_command = project::omega_command(native_project.path());
    build_command.arg("build").args(inputs);
    let built_program = project::build_and_run_command(&mut build_command);
    assert!(
        built_program.compiler.status.success(),
        "{:?}",
        built_program.compiler
    );
    let execution = built_program.execution.unwrap();
    assert!(execution.status.success(), "{execution:?}");
    assert!(
        execution.stdout.is_empty() && execution.stderr.is_empty(),
        "{execution:?}"
    );
    let build_report = built_program.report;
    assert!(
        build_report
            .lines()
            .any(|line| line == "process-exit-excluded"),
        "{build_report}"
    );
}

/// Stage single-file `main.omg`, assert silent Psi success (`omega run`), then build and execute
/// natively with `omega build --every-validator` and verify identical exit status/stdout/stderr.
pub fn assert_silent_native_matches_psi_every_validator(
    case_label: &str,
    source: &str,
    require_process_exit_excluded: bool,
) {
    let psi_scratch = project::stage(case_label, &[("main.omg", source)]);
    let (psi_output, psi_report) = run(&psi_scratch, &["run"], &["main.omg"]);
    assert!(
        psi_output.status.success(),
        "[{case_label}] Psi run failed:\n{psi_report}"
    );
    assert!(
        psi_output.stdout.is_empty() && psi_output.stderr.is_empty(),
        "[{case_label}] expected silent Psi run, got stdout={:?} stderr={:?}",
        psi_output.stdout,
        psi_output.stderr,
    );

    let native_scratch = project::stage(case_label, &[("main.omg", source)]);
    let mut build_command = project::omega_command(native_scratch.path());
    build_command.args(["build", "--every-validator", "main.omg"]);
    let built_program = project::build_and_run_command(&mut build_command);
    assert!(
        built_program.compiler.status.success(),
        "[{case_label}] native build --every-validator failed:\n{}",
        project::combined_output(&built_program.compiler),
    );
    let native_execution = built_program
        .execution
        .expect("native binary executed after successful build");
    assert!(
        native_execution.status.success(),
        "[{case_label}] native execution failed ({:?}):\n{}",
        native_execution.status,
        project::combined_output(&native_execution),
    );
    assert_eq!(
        native_execution.stdout, psi_output.stdout,
        "[{case_label}] native stdout diverged from Psi"
    );
    assert_eq!(
        native_execution.stderr, psi_output.stderr,
        "[{case_label}] native stderr diverged from Psi"
    );
    if require_process_exit_excluded {
        assert!(
            built_program
                .report
                .lines()
                .any(|line| line == "process-exit-excluded"),
            "[{case_label}] unexpected build report:\n{}",
            built_program.report
        );
    }
}

/// Stage single-file `main.omg` under a neutral scratch prefix, assert `omega --check` rejects it
/// cleanly without ICE/panic, and match at least one expected diagnostic fragment (when non-empty).
pub fn assert_check_refused_cleanly(
    case_label: &str,
    source: &str,
    expected_any: &[&str],
    require_exit_one: bool,
    extra_forbidden: &[&str],
) -> String {
    let scratch_directory = project::stage("neg-case", &[("main.omg", source)]);
    let (output, report) = run(&scratch_directory, &["--check"], &["main.omg"]);
    assert!(
        !output.status.success(),
        "[{case_label}] invalid program unexpectedly passed --check:\n{report}"
    );
    if require_exit_one {
        assert_eq!(
            output.status.code(),
            Some(1),
            "[{case_label}] expected clean exit code 1, got {:?}:\n{report}",
            output.status.code()
        );
    }
    project::assert_no_compiler_ice(case_label, &output);
    let lowercase = report.to_ascii_lowercase();
    for forbidden in [
        "rust_backtrace",
        "entered unreachable code",
        "stack overflow",
    ] {
        assert!(
            !lowercase.contains(forbidden),
            "[{case_label}] unexpected ICE/panic (`{forbidden}`):\n{report}"
        );
    }
    for forbidden in extra_forbidden {
        assert!(
            !report.contains(forbidden),
            "[{case_label}] unexpected ICE or test-authoring error (`{forbidden}`):\n{report}"
        );
    }
    if !expected_any.is_empty() {
        let matched = expected_any
            .iter()
            .any(|fragment| lowercase.contains(&fragment.to_ascii_lowercase()));
        assert!(
            matched,
            "[{case_label}] diagnostic did not match any expected fragment {expected_any:?}:\n{report}"
        );
    }
    report
}
