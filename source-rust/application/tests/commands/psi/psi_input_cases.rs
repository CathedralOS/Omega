// We verify that `omega run` preserves binary stdin/stdout/stderr, reports Psi crashes
// (203) and exhausted work budgets (202), runs `--tests`, and rejects removed batch flags.
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

fn run_with_stdin(project: &Path, options: &[&str], stdin_bytes: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project)
        .arg("run")
        .args(options)
        .arg("build.omg")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let result = stdin.write_all(stdin_bytes);
            drop(stdin);
            result
        });
        let observed = child.wait_with_output().unwrap();
        writer.join().unwrap().unwrap();
        observed
    })
}

fn project() -> TemporaryDirectory {
    let scratch = TemporaryDirectory::create("psi-input-cases", false).unwrap();
    let fixture = support::repository_root()
        .join("source-rust/application/tests/fixtures/cli/run/psi_input_cases");
    for file in ["build.omg", "main.omg"] {
        fs::copy(fixture.join(file), scratch.path().join(file)).unwrap();
    }
    scratch
}

#[test]
fn directory_cases_keep_finite_binary_streams_and_guest_termination_in_name_order() {
    let scratch = project();
    for bytes in [&b"\xffB"[..], b"Z\0"] {
        let execution = run_with_stdin(scratch.path(), &["--target", "linux_x86_64"], bytes);
        assert_eq!(
            execution.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&execution.stderr)
        );
        assert_eq!(execution.stdout, bytes);
        assert_eq!(execution.stderr, b"!");
    }
    let short = run_with_stdin(scratch.path(), &["--target", "linux_x86_64"], b"X");
    assert_eq!(short.status.code(), Some(203), "{short:?}");
    assert!(
        String::from_utf8_lossy(&short.stderr).contains("Psi crash: Trap"),
        "{}",
        String::from_utf8_lossy(&short.stderr)
    );
    let registered = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(scratch.path())
        .args(["run", "--tests", "--target", "linux_x86_64", "build.omg"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&registered.stderr);
    assert!(registered.status.success(), "{report}");
    for name in ["first", "second"] {
        let label = format!("test `{name}` in group `Checks::ready`");
        assert_eq!(report.matches(&label).count(), 1, "{report}");
        assert!(
            report
                .lines()
                .any(|line| line.contains(&label) && line.ends_with(": passed on Psi interpreter")),
            "{report}"
        );
    }
    for flag in ["--inputs", "--input", "--outputs"] {
        let rejected = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(scratch.path())
            .args(["run", flag, "ignored", "build.omg"])
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert!(
            !rejected.status.success(),
            "{flag} must be rejected as an unknown CLI option"
        );
    }
}

#[test]
fn explicit_cases_record_each_exhausted_allowance_in_argument_order() {
    let scratch = project();
    for bytes in [&b"Z\0"[..], b"\xffB"] {
        let execution = run_with_stdin(
            scratch.path(),
            &["--target", "linux_x86_64", "--psi-work-budget", "1"],
            bytes,
        );
        let stderr = String::from_utf8_lossy(&execution.stderr);
        assert_eq!(execution.status.code(), Some(200), "{stderr}");
        assert!(stderr.contains("Work budget exhausted"), "{stderr}");
    }
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
#[test]
fn compiled_program_preserves_binary_input_and_separate_streams_for_each_process() {
    use std::io::Write;

    let scratch = project();
    let compiled = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(scratch.path())
        .args(["build", "--build-dir", "compiled", "build.omg"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(compiled.status.success(), "{compiled:?}");
    for bytes in [b"Z\0", b"\xffB"] {
        let mut child = Command::new(scratch.path().join("compiled/psi_input_cases"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let observed = std::thread::scope(|scope| {
            let writer = scope.spawn(move || {
                let result = stdin.write_all(bytes);
                drop(stdin);
                result
            });
            let observed = child.wait_with_output().unwrap();
            writer.join().unwrap().unwrap();
            observed
        });
        assert_eq!(observed.status.code(), Some(0), "{observed:?}");
        assert_eq!(observed.stdout, bytes);
        assert_eq!(observed.stderr, b"!");
    }
}
