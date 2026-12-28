// We verify that the public CLI isolates package locks, target sections, and
// acceptance pins per project root.
use super::{
    application_manifest_with_dependencies, assert_omega_with_library_succeeds, package_manifest,
    project, run_omega_with_library,
};

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use target::TargetProfile;

fn write_application(root_directory: &Path, name: &str, target_name: &str) {
    project::write(
        root_directory,
        &[
            (
                "build.omg",
                &application_manifest_with_dependencies(name, target_name, &[]),
            ),
            ("main.omg", "machine main() {}"),
        ],
    );
}

#[test]
fn public_cli_isolates_locks_targets_and_acceptance_per_root() {
    let host_target = TargetProfile::host_if_supported().unwrap();
    let other_target = if host_target == TargetProfile::LinuxArm64 {
        TargetProfile::LinuxX64
    } else {
        TargetProfile::LinuxArm64
    };
    let host_name = host_target.target_name();
    let other_name = other_target.target_name();

    let scratch_directory = TemporaryDirectory::create("cli-root-isolation", false).unwrap();
    let root_a = scratch_directory.path().join("root_a");
    let root_b = scratch_directory.path().join("root_b");
    write_application(&root_a, "root_a", host_name);
    write_application(&root_b, "root_b", host_name);

    let root_a_text = root_a.to_str().unwrap();
    let root_b_text = root_b.to_str().unwrap();
    let root_a_entry = root_a.join("build.omg");
    let root_b_entry = root_b.join("build.omg");
    let root_a_entry_text = root_a_entry.to_str().unwrap();
    let root_b_entry_text = root_b_entry.to_str().unwrap();

    // Positive: lock, audit, check, staged build, and run all succeed for root_a on host.
    assert_omega_with_library_succeeds(
        scratch_directory.path(),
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
    assert!(root_a.join("omega.lock").is_file());

    for arguments in [
        vec![
            "packages",
            "audit",
            "--project",
            root_a_text,
            "--offline",
            "--target",
            host_name,
        ],
        vec![
            "--check",
            "--offline",
            "--target",
            host_name,
            root_a_entry_text,
        ],
        vec![
            "build",
            "--offline",
            "--target",
            host_name,
            root_a_entry_text,
        ],
        vec!["run", "--target", host_name, root_a_entry_text],
    ] {
        assert_omega_with_library_succeeds(scratch_directory.path(), &arguments);
    }

    // Negative twin 1: target isolation on root_a — an unaccepted target is refused by both audit and check.
    let audit_other = run_omega_with_library(
        scratch_directory.path(),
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

    let check_other = run_omega_with_library(
        scratch_directory.path(),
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

    let audit_b = run_omega_with_library(
        scratch_directory.path(),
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
    let audit_b_output = project::combined_output(&audit_b);
    assert!(
        audit_b_output.contains("accepted inspection pins belong to another root request"),
        "{audit_b_output}"
    );

    let check_b = run_omega_with_library(
        scratch_directory.path(),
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
    assert_omega_with_library_succeeds(
        scratch_directory.path(),
        &[
            "build",
            "--offline",
            "--target",
            host_name,
            root_b_entry_text,
        ],
    );
    assert_omega_with_library_succeeds(
        scratch_directory.path(),
        &["run", "--target", host_name, root_b_entry_text],
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn offline_local_packages_supply_each_roots_native_output() {
    let scratch_directory = TemporaryDirectory::create("local-package-roots", false).unwrap();
    let first_root = scratch_directory.path().join("first");
    let second_root = scratch_directory.path().join("second");
    let check_arguments = [
        "--check",
        "--offline",
        "--target",
        "linux_x86_64",
        "build.omg",
    ];
    let dependency_build = package_manifest("marker");
    for (root_directory, marker) in [(&first_root, b'A'), (&second_root, b'B')] {
        project::write(
            root_directory,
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
                ("dep/build.omg", &dependency_build),
                (
                    "dep/main.omg",
                    &format!("public machine value() -> i32 {{ {marker} }}"),
                ),
            ],
        );
        assert_omega_with_library_succeeds(
            root_directory,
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
        assert!(root_directory.join("omega.lock").is_file());
    }

    for (root_directory, expected_stdout) in [(&first_root, b"A"), (&second_root, b"B")] {
        assert_omega_with_library_succeeds(root_directory, &check_arguments);
        let native_program = project::build_and_run_command(
            project::omega_command(root_directory)
                .args([
                    "build",
                    "--offline",
                    "--target",
                    "linux_x86_64",
                    "build.omg",
                ])
                .env("OMEGA_LIBRARY_ROOT", project::library_root_directory()),
        );
        assert!(
            native_program.compiler.status.success(),
            "{:?}",
            native_program.compiler
        );
        let execution = native_program.execution.unwrap();
        assert_eq!(
            execution.status.code(),
            Some(0),
            "{root_directory:?}: {execution:?}"
        );
        assert_eq!(execution.stdout, expected_stdout, "{root_directory:?}");
        assert!(
            execution.stderr.is_empty(),
            "{root_directory:?}: {execution:?}"
        );
    }

    fs::copy(
        first_root.join("omega.lock"),
        second_root.join("omega.lock"),
    )
    .unwrap();
    let rejected = run_omega_with_library(&second_root, &check_arguments);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("accepted Git pins belong to another root request"),
        "{rejected:?}",
    );
    assert_omega_with_library_succeeds(&first_root, &check_arguments);
}
