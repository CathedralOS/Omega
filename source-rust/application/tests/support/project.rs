// Test-support harness for staging scratch projects, running `omega`, and
// capturing compiler diagnostics separately from built executable outputs.
#![allow(dead_code)]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// Resolve the repository root from the checkout, regardless of working directory.
pub fn repository_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|ancestor| {
            ancestor.join("tests/fixtures").is_dir()
                && ancestor.join("source/library/system").is_dir()
        })
        .expect("the checkout contains the fixture corpus and bundled standard library")
}

/// Resolve a fixture directory under `source-rust/application/tests/fixtures/`.
pub fn fixture_directory(relative_path: &str) -> PathBuf {
    repository_root()
        .join("source-rust/application/tests/fixtures")
        .join(relative_path)
}

/// Resolve a shared fixture directory under `tests/fixtures/`.
pub fn workspace_fixture_directory(relative_path: &str) -> PathBuf {
    repository_root().join("tests/fixtures").join(relative_path)
}

/// Resolve the bundled standard library root (`source/library`).
pub fn library_root_directory() -> PathBuf {
    repository_root().join("source/library")
}

/// Return the canonical Omega target name for the current host platform.
pub fn host_target_name() -> &'static str {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => "linux_x86_64",
        ("linux", "aarch64") => "linux_arm64",
        ("macos", "aarch64") => "macos_arm64",
        ("macos", "x86_64") => "macos_x86_64",
        ("windows", "x86_64") => "windows_x86_64",
        ("windows", "aarch64") => "windows_arm64",
        (operating_system, architecture) => {
            panic!("unsupported host target: {operating_system}_{architecture}")
        }
    }
}

/// Format a host filesystem path for use inside an Omega string literal
/// (stripping Windows extended-length `\\?\` prefixes and normalizing
/// path separators to `/`).
pub fn omega_path_literal(path: &Path) -> String {
    let raw_path = path.to_string_lossy();
    raw_path
        .strip_prefix(r"\\?\")
        .unwrap_or(&raw_path)
        .replace('\\', "/")
}

/// Reference a repository package from a Build staged outside the checkout.
/// The Build imports `{omega}/build/dependency.omg` and supplies its plan name.
pub fn package_dependency(plan: &str, directory: &str) -> String {
    let location = omega_path_literal(&repository_root().join("packages").join(directory));
    format!(
        r#"    _ = Build::dependency({plan}, |dependency|::from_source(Source::Path {{ location: "{location}" }}));"#
    )
}

/// Writes each `(relative path, contents)` pair, creating parent directories,
/// into a scratch directory named after `directory_prefix`. The project is
/// removed when the returned directory is dropped.
pub fn stage(directory_prefix: &str, files: &[(&str, &str)]) -> TemporaryDirectory {
    let scratch_directory = TemporaryDirectory::create(directory_prefix, false).unwrap();
    write(scratch_directory.path(), files);
    scratch_directory
}

pub fn write(root_directory: &Path, files: &[(&str, &str)]) {
    for (relative_path, contents) in files {
        let target_path = root_directory.join(relative_path);
        std::fs::create_dir_all(target_path.parent().unwrap()).unwrap();
        std::fs::write(target_path, contents).unwrap();
    }
}

/// Build an `omega` `Command` rooted at `working_directory` with stdin closed.
pub fn omega_command(working_directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command.current_dir(working_directory).stdin(Stdio::null());
    command
}

/// Runs `omega` in `working_directory` with stdin closed.
pub fn omega(working_directory: &Path, arguments: &[&str]) -> Output {
    omega_command(working_directory)
        .args(arguments)
        .output()
        .expect("omega runs")
}

/// Runs `omega` in `working_directory` with explicit environment variables and stdin closed.
pub fn omega_with_env(
    working_directory: &Path,
    arguments: &[&str],
    environment_variables: &[(&str, &str)],
) -> Output {
    let mut command = omega_command(working_directory);
    command.args(arguments);
    for (variable_name, variable_value) in environment_variables {
        command.env(variable_name, variable_value);
    }
    command.output().expect("omega runs")
}

/// Combine UTF-8 stdout and stderr from a process `Output` for diagnostic assertions.
pub fn combined_output(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Run `omega` in `working_directory` and return `(Output, combined_stdout_and_stderr)`.
pub fn run_combined(working_directory: &Path, arguments: &[&str]) -> (Output, String) {
    let output = omega(working_directory, arguments);
    let report = combined_output(&output);
    (output, report)
}

/// Stage `files` into a temporary directory, run `omega` with `arguments`, and return
/// `(scratch_directory, output, combined_stdout_and_stderr)`.
pub fn stage_and_run(
    directory_prefix: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> (TemporaryDirectory, Output, String) {
    let scratch_directory = stage(directory_prefix, files);
    let (output, report) = run_combined(scratch_directory.path(), arguments);
    (scratch_directory, output, report)
}

/// Whether `omega` succeeded, and its stderr.
pub fn status(output: &Output) -> (bool, String) {
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Stages `files`, runs `omega` there, and returns whether it succeeded with its stderr.
pub fn check(directory_prefix: &str, files: &[(&str, &str)], arguments: &[&str]) -> (bool, String) {
    status(&omega(stage(directory_prefix, files).path(), arguments))
}

/// Assert that `output` succeeded and return its combined stdout+stderr text.
pub fn assert_output_succeeds(output: &Output, context: &str) -> String {
    let report = combined_output(output);
    assert!(output.status.success(), "{context}:\n{report}");
    report
}

/// Assert that `output` failed and that its combined stdout+stderr contains every expected fragment.
pub fn assert_output_refused(
    output: &Output,
    expected_fragments: &[&str],
    context: &str,
) -> String {
    let report = combined_output(output);
    assert!(
        !output.status.success(),
        "{context}: expected failure, got success:\n{report}"
    );
    for expected_fragment in expected_fragments {
        assert!(
            report.contains(expected_fragment),
            "{context}: missing expected diagnostic fragment `{expected_fragment}`:\n{report}"
        );
    }
    report
}

/// Run `omega` in `working_directory`, assert success, and return combined output.
pub fn assert_omega_succeeds(working_directory: &Path, arguments: &[&str]) -> String {
    let (output, report) = run_combined(working_directory, arguments);
    assert!(
        output.status.success(),
        "omega {arguments:?} failed:\n{report}"
    );
    report
}

/// Run `omega` in `working_directory`, assert failure containing all `expected_fragments`,
/// and return combined output.
pub fn assert_omega_refused(
    working_directory: &Path,
    arguments: &[&str],
    expected_fragments: &[&str],
) -> String {
    let output = omega(working_directory, arguments);
    assert_output_refused(&output, expected_fragments, &format!("omega {arguments:?}"))
}

/// Stage `files` into a temporary directory, run `omega` with `arguments`, assert success,
/// and return `(scratch_directory, combined_stdout_and_stderr)`.
pub fn stage_and_assert_omega_succeeds(
    directory_prefix: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> (TemporaryDirectory, String) {
    let scratch_directory = stage(directory_prefix, files);
    let report = assert_omega_succeeds(scratch_directory.path(), arguments);
    (scratch_directory, report)
}

/// Stage `files` into a temporary directory, run `omega` with `arguments`, assert failure
/// containing all `expected_fragments`, and return `(scratch_directory, combined_stdout_and_stderr)`.
pub fn stage_and_assert_omega_refused(
    directory_prefix: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
    expected_fragments: &[&str],
) -> (TemporaryDirectory, String) {
    let scratch_directory = stage(directory_prefix, files);
    let report = assert_omega_refused(scratch_directory.path(), arguments, expected_fragments);
    (scratch_directory, report)
}

/// Execute a built native binary with stdin closed and assert its exact exit code.
pub fn assert_executable_exit(
    executable_path: &Path,
    expected_exit_code: i32,
    context: &str,
) -> Output {
    let execution = Command::new(executable_path)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|error| {
            panic!(
                "{context}: failed to execute {}: {error}",
                executable_path.display()
            )
        });
    assert_eq!(
        execution.status.code(),
        Some(expected_exit_code),
        "{context}: unexpected exit status: {execution:?}"
    );
    execution
}

/// Execute a built native binary and assert exit 0 with empty stdout and stderr.
pub fn assert_executable_silent_success(executable_path: &Path, context: &str) {
    let execution = assert_executable_exit(executable_path, 0, context);
    assert!(
        execution.stdout.is_empty() && execution.stderr.is_empty(),
        "{context}: expected silent exit, got: {execution:?}"
    );
}

/// Build an executable outside the fixture, then launch it with the fixture as its working directory.
pub fn build_and_run(working_directory: &Path, arguments: &[&str]) -> Output {
    observe(working_directory, &[&["build"], arguments].concat())
}

/// Observe a CLI action, including the process outcome when exercising a built artifact.
pub fn observe(working_directory: &Path, arguments: &[&str]) -> Output {
    observe_command(omega_command(working_directory).args(arguments))
}

pub fn observe_command(command: &mut Command) -> Output {
    if command.get_args().next() == Some(std::ffi::OsStr::new("build")) {
        let built_program = build_and_run_command(command);
        built_program.execution.unwrap_or(built_program.compiler)
    } else {
        command.output().expect("omega runs")
    }
}

pub struct BuiltProgram {
    pub compiler: Output,          // Raw stdout/stderr/status from `omega build`.
    pub report: String,            // Build report text; empty when `compiler.status` failed.
    pub execution: Option<Output>, // `None` when compilation failed; `Some` once the built binary ran.
}

/// Return compiler diagnostics separately from the executable's raw streams and status.
pub fn build_and_run_command(command: &mut Command) -> BuiltProgram {
    let scratch_directory = TemporaryDirectory::create("fixture-executable", false).unwrap();
    let is_saved_artifact = command
        .get_args()
        .last()
        .and_then(|argument| Path::new(argument).extension())
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"));
    let report_path = scratch_directory.path().join("build-report.txt");
    if !is_saved_artifact {
        command.arg("--report-file").arg(&report_path);
    }
    let build_output = command
        .arg("--build-dir")
        .arg(scratch_directory.path().join("product"))
        .output()
        .expect("omega build runs");
    if !build_output.status.success() {
        return BuiltProgram {
            compiler: build_output,
            report: String::new(),
            execution: None,
        };
    }
    let (report, executable_prefix) = if is_saved_artifact {
        (
            String::from_utf8(build_output.stdout.clone()).unwrap(),
            "executable ",
        )
    } else {
        (
            std::fs::read_to_string(report_path).unwrap(),
            "published native output to ",
        )
    };
    let executable_path = report
        .lines()
        .find_map(|line| line.strip_prefix(executable_prefix))
        .unwrap_or_else(|| panic!("missing executable in build report: {report}"));
    let mut process = Command::new(executable_path);
    if let Some(working_directory) = command.get_current_dir() {
        process.current_dir(working_directory);
    }
    let execution = process
        .stdin(Stdio::null())
        .output()
        .expect("built program runs");
    BuiltProgram {
        compiler: build_output,
        report,
        execution: Some(execution),
    }
}

/// A working native supplier must return. Bound the run so a lock regression
/// fails the test even when both admission and execution would otherwise hang.
pub fn assert_native_returns(executable_path: &Path, case_name: &str) {
    let mut native_process = Command::new(executable_path).spawn().unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
    loop {
        if let Some(exit_status) = native_process.try_wait().unwrap() {
            assert!(exit_status.success(), "{case_name}: {exit_status}");
            return;
        }
        if std::time::Instant::now() >= deadline {
            native_process.kill().unwrap();
            native_process.wait().unwrap();
            panic!("{case_name}: the selected native supplier did not return");
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
}

/// Assert that a compiler/runtime invocation did not panic, emit an ICE, or abort abnormally.
pub fn assert_no_compiler_ice(case_label: &str, output: &Output) {
    let combined = combined_output(output);
    let lowered = combined.to_ascii_lowercase();
    assert!(
        !lowered.contains("panicked at")
            && !lowered.contains("internal compiler error")
            && !lowered.contains("stack backtrace"),
        "{case_label} triggered a compiler panic/ICE:\n{combined}"
    );
    if let Some(exit_code) = output.status.code() {
        assert!(
            exit_code != -1073741819 && exit_code != -1073741571 && exit_code != 101,
            "{case_label} crashed with abnormal exit code {exit_code}:\n{combined}"
        );
    }
}

/// Build an `omega` `Command` with bundled library resolution and cleared host package-lock env.
pub fn isolated_omega_command(working_directory: &Path) -> Command {
    let mut command = omega_command(working_directory);
    command
        .env("OMEGA_LIBRARY_ROOT", library_root_directory())
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3");
    command
}

/// Assert that `omega` refuses `arguments` without an ICE and matches all `expected_fragments`.
pub fn assert_check_refused_without_ice(
    working_directory: &Path,
    arguments: &[&str],
    expected_fragments: &[&str],
    case_label: &str,
) -> String {
    let output = isolated_omega_command(working_directory)
        .args(arguments)
        .output()
        .expect("omega runs");
    assert_no_compiler_ice(case_label, &output);
    assert_output_refused(&output, expected_fragments, case_label)
}

/// Build `build.omg` for `target_name` with `--every-validator`, verify both correspondence
/// validators passed, and return the written build report text.
pub fn assert_validated_target_build(
    project_directory: &Path,
    target_name: &str,
    build_directory: &Path,
    report_path: &Path,
    case_label: &str,
) -> String {
    let build_output = isolated_omega_command(project_directory)
        .args([
            "build",
            "--every-validator",
            "--target",
            target_name,
            "--build-dir",
        ])
        .arg(build_directory)
        .arg("--report-file")
        .arg(report_path)
        .arg("build.omg")
        .output()
        .expect("omega build runs");
    assert_no_compiler_ice(&format!("{case_label} ({target_name})"), &build_output);
    let report = std::fs::read_to_string(report_path).unwrap_or_default();
    assert!(
        build_output.status.success(),
        "{case_label} ({target_name}) build failed:\n{}\nreport:\n{report}",
        combined_output(&build_output),
    );
    for validator_banner in [
        format!(
            "stage validator TargetOperationCorrespondence (target {target_name}, stage target operations): passed"
        ),
        format!(
            "stage validator FixedFrameCorrespondence (target {target_name}, stage fixed-frame machine code): passed"
        ),
    ] {
        assert!(
            report.contains(&validator_banner),
            "{case_label} ({target_name}): missing `{validator_banner}`:\n{report}"
        );
    }
    report
}

/// Stage `build.omg` + `main.omg`, run Psi, build+run host native with `--every-validator`
/// asserting exact status/stdout/stderr agreement, then cross-build every target in `cross_targets`.
pub fn assert_validated_psi_native_and_cross_targets(
    case_label: &str,
    build_source: &str,
    main_source: &str,
    cross_targets: &[&str],
) {
    let scratch_directory = stage(
        case_label,
        &[
            ("app/build.omg", build_source),
            ("app/main.omg", main_source),
        ],
    );
    let application_directory = scratch_directory.path().join("app");

    let psi_output = isolated_omega_command(&application_directory)
        .args(["run", "build.omg"])
        .output()
        .expect("omega run runs");
    assert_no_compiler_ice(&format!("{case_label} (psi)"), &psi_output);
    assert_output_succeeds(&psi_output, &format!("{case_label} (psi)"));

    let host_target = host_target_name();
    let host_build_directory = scratch_directory.path().join("host_out");
    let host_report_path = scratch_directory.path().join("host_report.txt");
    let host_report = assert_validated_target_build(
        &application_directory,
        host_target,
        &host_build_directory,
        &host_report_path,
        &format!("{case_label} (host native)"),
    );
    let executable_path = PathBuf::from(
        host_report
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published native executable"),
    );
    assert!(
        executable_path.is_file(),
        "{case_label}: missing native executable at {}",
        executable_path.display()
    );
    let native_output = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .expect("host native executable runs");
    assert_output_succeeds(&native_output, &format!("{case_label} (host native run)"));
    assert_eq!(
        native_output.status.code(),
        psi_output.status.code(),
        "{case_label}: native vs Psi exit code mismatch"
    );
    assert_eq!(
        native_output.stdout, psi_output.stdout,
        "{case_label}: native vs Psi stdout mismatch"
    );
    assert_eq!(
        native_output.stderr, psi_output.stderr,
        "{case_label}: native vs Psi stderr mismatch"
    );
    let _ = std::fs::remove_dir_all(&host_build_directory);

    for &cross_target in cross_targets {
        if cross_target == host_target {
            continue;
        }
        let cross_build_directory = scratch_directory
            .path()
            .join(format!("cross_{cross_target}"));
        let cross_report_path = scratch_directory
            .path()
            .join(format!("cross_{cross_target}_report.txt"));
        assert_validated_target_build(
            &application_directory,
            cross_target,
            &cross_build_directory,
            &cross_report_path,
            &format!("{case_label} (cross)"),
        );
        let _ = std::fs::remove_dir_all(&cross_build_directory);
    }
}

/// Compare two multi-line stdout strings and panic with up to 25 diverging lines on mismatch.
pub fn assert_stdout_lines_equal(
    case_label: &str,
    left_name: &str,
    left: &str,
    right_name: &str,
    right: &str,
) {
    if left == right {
        return;
    }
    let left_lines: Vec<&str> = left.lines().collect();
    let right_lines: Vec<&str> = right.lines().collect();
    let mut differences = Vec::new();
    let max_line_count = left_lines.len().max(right_lines.len());
    for line_index in 0..max_line_count {
        let left_line = left_lines.get(line_index).copied().unwrap_or("<missing>");
        let right_line = right_lines.get(line_index).copied().unwrap_or("<missing>");
        if left_line != right_line {
            differences.push(format!(
                "  line {}: {left_name}=`{left_line}` vs {right_name}=`{right_line}`",
                line_index + 1
            ));
            if differences.len() >= 25 {
                differences.push("  ... (more differences truncated)".to_owned());
                break;
            }
        }
    }
    panic!(
        "[{case_label}] {left_name} != {right_name}:\n{}",
        differences.join("\n")
    );
}

/// Stage `build.omg`, `build_disabled.omg`, and `main.omg`; verify Psi execution, native
/// `disable_all` with `--every-validator`, native full-opt with `--every-validator`, bit-exact
/// exit code and stdout agreement, optional expected stdout, and optional cross-target builds.
pub fn assert_psi_and_dual_opt_native_agree(
    case_label: &str,
    build_opt: &str,
    build_disabled: &str,
    main_source: &str,
    expected_stdout: Option<&str>,
    require_non_empty_stdout: bool,
    cross_targets: &[&str],
) -> String {
    let library_root = library_root_directory();
    let scratch_directory = stage(
        case_label,
        &[
            ("build.omg", build_opt),
            ("build_disabled.omg", build_disabled),
            ("main.omg", main_source),
        ],
    );

    let psi_output = observe_command(
        omega_command(scratch_directory.path())
            .args(["run", "build.omg"])
            .env("OMEGA_LIBRARY_ROOT", &library_root),
    );
    assert!(
        psi_output.status.success(),
        "[{case_label}] Psi execution failed ({:?}):\n{}",
        psi_output.status.code(),
        combined_output(&psi_output),
    );
    let psi_stdout = String::from_utf8(psi_output.stdout.clone()).expect("UTF-8 Psi stdout");
    if require_non_empty_stdout {
        assert!(
            !psi_stdout.trim().is_empty(),
            "[{case_label}] Psi produced empty stdout"
        );
    }
    if let Some(expected) = expected_stdout {
        assert_stdout_lines_equal(case_label, "psi", &psi_stdout, "expected", expected);
    }

    let host_target = host_target_name();
    for (mode_label, manifest) in [
        ("native_disable_all", "build_disabled.omg"),
        ("native_full_opt", "build.omg"),
    ] {
        let mut build_command = omega_command(scratch_directory.path());
        build_command
            .args([
                "build",
                "--every-validator",
                "--target",
                host_target,
                manifest,
            ])
            .env("OMEGA_LIBRARY_ROOT", &library_root);
        let built_program = build_and_run_command(&mut build_command);
        assert!(
            built_program.compiler.status.success(),
            "[{case_label}] {host_target} {mode_label} --every-validator build failed:\n{}",
            combined_output(&built_program.compiler),
        );
        let native_output = built_program
            .execution
            .expect("built host executable must run after successful build");
        assert!(
            native_output.status.success(),
            "[{case_label}] {host_target} {mode_label} execution failed ({:?}):\n{}",
            native_output.status.code(),
            combined_output(&native_output),
        );
        assert_eq!(
            psi_output.status.code(),
            native_output.status.code(),
            "[{case_label}] {mode_label} exit code mismatch against Psi"
        );
        let native_stdout =
            String::from_utf8(native_output.stdout.clone()).expect("UTF-8 native stdout");
        assert_stdout_lines_equal(case_label, mode_label, &native_stdout, "psi", &psi_stdout);
        assert_eq!(
            psi_output.stdout, native_output.stdout,
            "[{case_label}] {mode_label} raw stdout bytes diverged from Psi"
        );
    }

    for &cross_target in cross_targets {
        if cross_target == host_target {
            continue;
        }
        for (mode_label, manifest) in [
            ("disable-all", "build_disabled.omg"),
            ("full-opt", "build.omg"),
        ] {
            let output_directory = format!("out-{cross_target}-{mode_label}");
            let output = omega_command(scratch_directory.path())
                .args([
                    "build",
                    "--every-validator",
                    "--target",
                    cross_target,
                    "--build-dir",
                    &output_directory,
                    manifest,
                ])
                .env("OMEGA_LIBRARY_ROOT", &library_root)
                .output()
                .expect("cross-target omega build runs");
            assert_output_succeeds(
                &output,
                &format!("[{case_label}] {cross_target} {mode_label} cross-target build failed"),
            );
        }
    }

    psi_stdout
}
