// We verify that the public CLI isolates package locks, target sections, and
// acceptance pins per project root.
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

fn run_omega(working_directory: &Path, arguments: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .current_dir(working_directory)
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

    let temporary_directory = TemporaryDirectory::create("cli-root-isolation", false).unwrap();
    let root_a = temporary_directory.path().join("root_a");
    let root_b = temporary_directory.path().join("root_b");
    write_application(&root_a, "root_a", host_name);
    write_application(&root_b, "root_b", host_name);

    let root_a_text = root_a.to_str().unwrap();
    let root_b_text = root_b.to_str().unwrap();
    let root_a_entry = root_a.join("build.omg");
    let root_b_entry = root_b.join("build.omg");
    let root_a_entry_text = root_a_entry.to_str().unwrap();
    let root_b_entry_text = root_b_entry.to_str().unwrap();

    // Positive: lock, audit, check, staged build, and run all succeed for root_a on host.
    let update = run_omega(
        temporary_directory.path(),
        &[
            "packages",
            "update",
            "--project",
            root_a_text,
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
        temporary_directory.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_a_text,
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
        temporary_directory.path(),
        &[
            "--check",
            "--offline",
            "--target",
            host_name,
            root_a_entry_text,
        ],
    );
    assert!(
        check_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&check_a.stdout),
        String::from_utf8_lossy(&check_a.stderr),
    );

    let build_a = run_omega(
        temporary_directory.path(),
        &[
            "build",
            "--offline",
            "--target",
            host_name,
            root_a_entry_text,
        ],
    );
    assert!(
        build_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&build_a.stdout),
        String::from_utf8_lossy(&build_a.stderr),
    );

    let run_a = run_omega(
        temporary_directory.path(),
        &["run", "--target", host_name, root_a_entry_text],
    );
    assert!(
        run_a.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&run_a.stdout),
        String::from_utf8_lossy(&run_a.stderr),
    );

    // Negative twin 1: target isolation on root_a — an unaccepted target is refused by both audit and check.
    let audit_other = run_omega(
        temporary_directory.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_a_text,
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
        temporary_directory.path(),
        &[
            "--check",
            "--offline",
            "--target",
            other_name,
            root_a_entry_text,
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
        temporary_directory.path(),
        &[
            "packages",
            "audit",
            "--project",
            root_b_text,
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
        temporary_directory.path(),
        &[
            "--check",
            "--offline",
            "--target",
            host_name,
            root_b_entry_text,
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
        temporary_directory.path(),
        &[
            "build",
            "--offline",
            "--target",
            host_name,
            root_b_entry_text,
        ],
    );
    assert!(
        build_b.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&build_b.stdout),
        String::from_utf8_lossy(&build_b.stderr),
    );

    let run_b = run_omega(
        temporary_directory.path(),
        &["run", "--target", host_name, root_b_entry_text],
    );
    assert!(
        run_b.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&run_b.stdout),
        String::from_utf8_lossy(&run_b.stderr),
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn offline_local_packages_supply_each_roots_native_output() {
    use super::project;

    let temporary_directory = TemporaryDirectory::create("local-package-roots", false).unwrap();
    let first = temporary_directory.path().join("first");
    let second = temporary_directory.path().join("second");
    let check_arguments = [
        "--check",
        "--offline",
        "--target",
        "linux_x86_64",
        "build.omg",
    ];
    for (root, marker) in [(&first, b'A'), (&second, b'B')] {
        project::write(
            root,
            &[
                (
                    "build.omg",
                    r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "consumer" };
    mutable local: DependencyDescription = |dependency|::from_source(Source::Path { location: "dep" });
    |dependency|::with_alias(@mutable local, "kit");
    _ = Build::dependency(builder, local);
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_authority|::StandardOutput>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
                ),
                (
                    "main.omg",
                    r#"use {kit}/main.omg as kit;
use {system}/console/console.omg;
use {omega}/language/core/authority/process_authority.omg;
machine main() reaches |process_authority|::StandardOutput {
    |console|::Console::write_byte(|kit|::value());
}"#,
                ),
                (
                    "dep/build.omg",
                    r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "marker" };
}"#,
                ),
                (
                    "dep/main.omg",
                    &format!("public machine value() -> i32 {{ {marker} }}"),
                ),
            ],
        );
        let update = run_omega(
            root,
            &[
                "packages",
                "update",
                "--project",
                ".",
                "--offline",
                "--target",
                "linux_x86_64",
                "--dangerously-accept-all",
            ],
        );
        assert!(update.status.success(), "{root:?}: {update:?}");
        assert!(root.join("omega.lock").is_file());
    }

    for (root, expected) in [(&first, b"A"), (&second, b"B")] {
        let check = run_omega(root, &check_arguments);
        assert!(check.status.success(), "{root:?}: {check:?}");
        let native = project::build_and_run_command(
            Command::new(env!("CARGO_BIN_EXE_omega"))
                .args([
                    "build",
                    "--offline",
                    "--target",
                    "linux_x86_64",
                    "build.omg",
                ])
                .env(
                    "OMEGA_LIBRARY_ROOT",
                    support::repository_root().join("source/library"),
                )
                .current_dir(root)
                .stdin(std::process::Stdio::null()),
        );
        assert!(native.compiler.status.success(), "{:?}", native.compiler);
        let run = native.execution.unwrap();
        assert_eq!(run.status.code(), Some(0), "{root:?}: {run:?}");
        assert_eq!(run.stdout, expected, "{root:?}");
        assert!(run.stderr.is_empty(), "{root:?}: {run:?}");
    }

    fs::copy(first.join("omega.lock"), second.join("omega.lock")).unwrap();
    let rejected = run_omega(&second, &check_arguments);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("accepted Git pins belong to another root request"),
        "{rejected:?}",
    );
    let intact = run_omega(&first, &check_arguments);
    assert!(intact.status.success(), "{intact:?}");
}
