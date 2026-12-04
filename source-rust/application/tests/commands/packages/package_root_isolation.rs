//! Exercise per-root lock, target, and acceptance isolation through the public `omega` CLI.
use super::support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::{fs, process::Command};
use target::TargetProfile;

fn write_application(root: &Path, name: &str, target_name: &str) {
    fs::create_dir_all(root).unwrap();
    fs::write(
        root.join("build.omg"),
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{name}" }};
    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);
}}"#
        ),
    )
    .unwrap();
    fs::write(root.join("main.omg"), "machine main() {}").unwrap();
}

fn run_omega(cwd: &Path, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(args)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(cwd)
        .output()
        .unwrap()
}

#[test]
fn public_cli_isolates_locks_targets_and_acceptance_per_root() {
    let host = TargetProfile::host_if_supported().unwrap();
    let other = if host == TargetProfile::LinuxArm64 {
        TargetProfile::LinuxX64
    } else {
        TargetProfile::LinuxArm64
    };
    let host_name = host.target_name();
    let other_name = other.target_name();

    let temp = TemporaryDirectory::create("cli-root-isolation", false).unwrap();
    let root_a = temp.path().join("root_a");
    let root_b = temp.path().join("root_b");
    write_application(&root_a, "root_a", host_name);
    write_application(&root_b, "root_b", host_name);

    let root_a_str = root_a.to_str().unwrap();
    let root_b_str = root_b.to_str().unwrap();
    let root_a_entry = root_a.join("build.omg");
    let root_b_entry = root_b.join("build.omg");
    let root_a_entry_str = root_a_entry.to_str().unwrap();
    let root_b_entry_str = root_b_entry.to_str().unwrap();

    // Positive: lock, audit, check, staged build, and run all succeed for root_a on host.
    let update = run_omega(
        temp.path(),
        &[
            "packages",
            "update",
            "--project",
            root_a_str,
            "--offline",
            "--target",
            host_name,
        ],
    );
    assert!(
        update.status.success() && root_a.join("omega.lock").is_file(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&update.stdout),
        String::from_utf8_lossy(&update.stderr),
    );

    let audit_a = run_omega(
        temp.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_a_str,
            "--offline",
            "--target",
            host_name,
        ],
    );
    assert!(
        audit_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&audit_a.stdout),
        String::from_utf8_lossy(&audit_a.stderr),
    );

    let check_a = run_omega(
        temp.path(),
        &[
            "--check",
            "--offline",
            "--target",
            host_name,
            root_a_entry_str,
        ],
    );
    assert!(
        check_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&check_a.stdout),
        String::from_utf8_lossy(&check_a.stderr),
    );

    let build_a = run_omega(
        temp.path(),
        &[
            "build",
            "--offline",
            "--target",
            host_name,
            root_a_entry_str,
        ],
    );
    assert!(
        build_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&build_a.stdout),
        String::from_utf8_lossy(&build_a.stderr),
    );

    let run_a = run_omega(
        temp.path(),
        &["run", "--target", host_name, root_a_entry_str],
    );
    assert!(
        run_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&run_a.stdout),
        String::from_utf8_lossy(&run_a.stderr),
    );

    // Negative twin 1: target isolation on root_a — an unaccepted target is refused by both audit and check.
    let audit_other = run_omega(
        temp.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_a_str,
            "--offline",
            "--target",
            other_name,
        ],
    );
    assert_eq!(audit_other.status.code(), Some(1));
    let audit_other_stderr = String::from_utf8_lossy(&audit_other.stderr);
    assert!(
        audit_other_stderr.contains("omega.lock has no accepted target"),
        "{audit_other_stderr}"
    );

    let check_other = run_omega(
        temp.path(),
        &[
            "--check",
            "--offline",
            "--target",
            other_name,
            root_a_entry_str,
        ],
    );
    assert_eq!(check_other.status.code(), Some(1));
    let check_other_stderr = String::from_utf8_lossy(&check_other.stderr);
    assert!(
        check_other_stderr.contains("no accepted section for exact target"),
        "{check_other_stderr}"
    );

    // Negative twin 2: cross-root lock isolation — copying root_a's omega.lock into root_b
    // is refused by both `omega packages audit` and `omega --check` before adopting pins.
    fs::copy(root_a.join("omega.lock"), root_b.join("omega.lock")).unwrap();

    let audit_b = run_omega(
        temp.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_b_str,
            "--offline",
            "--target",
            host_name,
        ],
    );
    assert_eq!(audit_b.status.code(), Some(1));
    let audit_b_output = format!(
        "{}{}",
        String::from_utf8_lossy(&audit_b.stdout),
        String::from_utf8_lossy(&audit_b.stderr)
    );
    assert!(
        audit_b_output.contains("accepted inspection pins belong to another root request"),
        "{audit_b_output}"
    );

    let check_b = run_omega(
        temp.path(),
        &[
            "--check",
            "--offline",
            "--target",
            host_name,
            root_b_entry_str,
        ],
    );
    assert_eq!(check_b.status.code(), Some(1));
    let check_b_stderr = String::from_utf8_lossy(&check_b.stderr);
    assert!(
        check_b_stderr.contains("accepted Git pins belong to another root request"),
        "{check_b_stderr}"
    );

    // Staged `omega build` and `omega run` do not discover a neighboring omega.lock,
    // so root_b still builds and runs cleanly on the staged route.
    let build_b = run_omega(
        temp.path(),
        &[
            "build",
            "--offline",
            "--target",
            host_name,
            root_b_entry_str,
        ],
    );
    assert!(
        build_b.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&build_b.stdout),
        String::from_utf8_lossy(&build_b.stderr),
    );

    let run_b = run_omega(
        temp.path(),
        &["run", "--target", host_name, root_b_entry_str],
    );
    assert!(
        run_b.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&run_b.stdout),
        String::from_utf8_lossy(&run_b.stderr),
    );
}
