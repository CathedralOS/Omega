//! A project that outgrows the hosted compiler's direct source pool must
//! preserve the imported declarations used to prove its bodies.
//! Set OMEGA_HOSTED_CLI to also run the independently built Omega CLI.

use super::{project, support};
use std::path::Path;
use std::process::{Command, Stdio};

fn check_project(
    case: &str,
    dependency: &str,
    edit: (&str, &str),
    rust_diagnostic: &str,
    hosted_diagnostic: &str,
) {
    let root = support::repository_root();
    let fixture = root
        .join("source-rust/application/tests/fixtures/hosted_checks/positive")
        .join(case);
    let source = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    let imported = std::fs::read_to_string(fixture.join(dependency)).unwrap();
    assert_eq!(source.matches(edit.0).count(), 1);
    let invalid = source.replace(edit.0, edit.1);
    let rust = Path::new(env!("CARGO_BIN_EXE_omega"));
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(std::fs::canonicalize)
        .transpose()
        .expect("resolve OMEGA_HOSTED_CLI");

    // Keep each file within one window. Together the padded files exceed
    // the 256 KiB direct pool without changing any token or source position.
    for padding in [0, 140_000] {
        let spaces = " ".repeat(padding);
        let project = project::stage(case, &[(dependency, &format!("{imported}{spaces}"))]);
        for (body, valid) in [(&source, true), (&invalid, false)] {
            std::fs::write(project.path().join("main.omg"), format!("{body}{spaces}")).unwrap();
            for (compiler, diagnostic) in std::iter::once((rust, rust_diagnostic))
                .chain(hosted.as_deref().map(|path| (path, hosted_diagnostic)))
            {
                let output = Command::new(compiler)
                    .current_dir(project.path())
                    .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
                    .args(["--check", "--target", "linux_x86_64", "main.omg"])
                    .stdin(Stdio::null())
                    .output()
                    .unwrap();
                let stderr = String::from_utf8_lossy(&output.stderr);
                assert_eq!(
                    output.status.code(),
                    Some(if valid { 0 } else { 1 }),
                    "{compiler:?} {case} padding={padding} valid={valid}: {stderr}"
                );
                if !valid {
                    assert!(
                        stderr.contains(diagnostic),
                        "{compiler:?} {case} padding={padding}: expected {diagnostic:?}, got {stderr}"
                    );
                }
            }
        }
    }
}

#[test]
fn imported_constant_in_private_measure() {
    check_project(
        "rank",
        "limits.omg",
        ("head(limit, i + 1)", "head(limit, i)"),
        "cannot prove termination",
        "termination measure does not strictly decrease",
    );
}

#[test]
fn imported_operation_guarantee() {
    check_project(
        "conformer",
        "step.omg",
        ("= n;", "= 0;"),
        "cannot prove ensures contract",
        "cannot prove ensures contract",
    );
}
