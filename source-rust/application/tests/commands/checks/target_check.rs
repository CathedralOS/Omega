// Verifies target-scoped `omega --check` behavior including lockfile section verification, layout-dependent bounds, unbound application entries, entryless packages, and missing target providers.

use super::{project, support};

use std::path::Path;
use std::process::{Command, Output, Stdio};

fn check(entry: impl AsRef<Path>, target: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--verbose", "--target", target])
        .arg(support::repository_root().join(entry))
        .stdin(Stdio::null())
        .output()
        .expect("omega checks the program")
}

#[test]
fn a_locked_product_verifies_the_bound_rows_at_their_own_targets() {
    let project = project::stage(
        "verify-reviewed-target-sections",
        &[
            ("main.omg", "machine main() {}"),
            (
                "build.omg",
                r#"use main.omg as app;
                machine build(builder: @mutable BuildPlan) {
                    builder.product = BuildProduct::Application { name: "both" };
                    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
                    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
                }"#,
            ),
        ],
    );
    let update = |targets: &[&str]| {
        let mut arguments = vec!["packages", "update", "--offline"];
        for target in targets {
            arguments.extend(["--target", *target]);
        }
        let result = project::omega(project.path(), &arguments);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    };
    let verify = |target| {
        project::omega(
            project.path(),
            &["--check", "--verify", "--target", target, "build.omg"],
        )
    };
    update(&["linux_arm64"]);
    let missing = verify("linux_x86_64");
    assert!(!missing.status.success());
    let message = String::from_utf8_lossy(&missing.stderr);
    assert!(
        message.contains("no accepted section for exact target linux_x86_64"),
        "{message}"
    );

    let missing_bound = verify("linux_arm64");
    assert!(!missing_bound.status.success());
    let message = String::from_utf8_lossy(&missing_bound.stderr);
    assert!(
        message.contains("no accepted runtime policy for linux_x86_64"),
        "{message}"
    );

    update(&["linux_arm64", "linux_x86_64"]);
    for target in ["linux_x86_64", "linux_arm64"] {
        let result = verify(target);
        assert!(
            result.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }

    // Only the first section (ARM64) has an obsolete compiler identity.
    let lock = project.path().join("omega.lock");
    let reviewed = std::fs::read_to_string(&lock).unwrap();
    let (before, compilation) = reviewed.split_once("\ncompiler ").unwrap();
    let (identity, after) = compilation.split_once('\n').unwrap();
    std::fs::write(
        &lock,
        format!("{before}\ncompiler {}\n{after}", "f".repeat(identity.len())),
    )
    .unwrap();
    let stale = verify("linux_x86_64");
    assert!(!stale.status.success());
    let message = String::from_utf8_lossy(&stale.stderr);
    assert!(
        message.contains("linux_arm64") && message.contains("compiler identity changed"),
        "{message}"
    );
}

#[test]
fn a_data_predicate_keeps_its_own_carrier_beside_the_target_contract() {
    let scratch = project::stage(
        "predicate-carrier",
        &[(
            "main.omg",
            "data NativePlace requires true { local: u64; }\npublic machine main() {}",
        )],
    );
    let output = check(scratch.path().join("main.omg"), "linux_x86_64");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_layout_dependent_subtraction_must_fit_its_carrier() {
    let sample_root =
        support::repository_root().join("samples/spec/layouts/size_align_layout_geometry");
    let scratch =
        platform_custody::temporary_directory::TemporaryDirectory::create("layout-sub", false)
            .unwrap();
    for variant in ["local", "invalid_local"] {
        let source_directory = sample_root.join(variant);
        let destination_directory = scratch.path().join(variant);
        std::fs::create_dir_all(&destination_directory).unwrap();
        for file_name in ["build.omg", "main.omg"] {
            std::fs::copy(
                source_directory.join(file_name),
                destination_directory.join(file_name),
            )
            .unwrap();
        }
    }
    let positive = check(scratch.path().join("local/main.omg"), "linux_x86_64");
    assert!(positive.status.success(), "{positive:?}");
    let negative = check(
        scratch.path().join("invalid_local/main.omg"),
        "linux_x86_64",
    );
    assert_eq!(negative.status.code(), Some(1), "{negative:?}");
    let stderr = String::from_utf8_lossy(&negative.stderr);
    assert!(
        stderr.contains("bounds [-8, -8] lie outside [0, 18446744073709551615]"),
        "{stderr}"
    );
}

#[test]
fn an_executable_application_requires_a_bound_entry() {
    let directory = project::stage(
        "check-unbound-entry",
        &[
            ("main.omg", "machine main() {}"),
            (
                "build.omg",
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "unbound" }; }"#,
            ),
        ],
    );
    let output = check(directory.path().join("build.omg"), "linux_x86_64");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("no unique checked entry contract"),
        "{stderr}"
    );
}

#[test]
fn an_entryless_package_can_be_checked_on_its_own() {
    let package = "source-rust/subsystems/compiler/tests/fixtures/core/fail/content_projection_foreign_package/owner/build.omg";
    let output = check(package, "linux_x86_64");
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_checked_application_needs_its_selected_providers() {
    let directory = "source-rust/application/tests/fixtures/build/fail/target_selected_implementation_missing_row";
    for root in ["build.omg", "main.omg"] {
        let entry = format!("{directory}/{root}");
        let linux = check(&entry, "linux_x86_64");
        assert!(linux.status.success(), "{entry}: {linux:?}");
        let windows = check(&entry, "windows_x86_64");
        assert_eq!(windows.status.code(), Some(1), "{entry}: {windows:?}");
        let stderr = String::from_utf8_lossy(&windows.stderr);
        for member in ["record", "no_follow_flag"] {
            let expected = format!(
                "boundary requirement `TargetConstants::{member}` has no provider on target `windows_x86_64`"
            );
            assert!(stderr.contains(&expected), "{entry}: {stderr}");
        }
    }
}

#[test]
fn system_dependency_reach_ceiling_enforces_program_launch_across_check_and_build() {
    let main_source = r#"use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;
use {system}/console_process/console_process.omg as cp;

public machine main()
blocks?
reaches |proc_exit|::ProcessExit + |launch_auth|::ProgramLaunch {
    let args: [@[u8]; 0] = [];
    let env: [@[u8]; 0] = [];
    let s: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/true", @args[..], "", @env[..], |cp|::stdio_inherit());
    match s {
        |cp|::SpawnOutcome::Ok { child } -> {
            _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
            _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
            _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
            _ = blocks? |cp|::ConsoleProcessService::wait(child.process);
        },
        |cp|::SpawnOutcome::Error { .. } -> {}
    };
    |proc_exit|::ProcessExit::exit_process(0);
}
"#;

    let negative_directory = project::stage(
        "system-ceiling-program-launch-negative",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "cp_reach_neg" };
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
            ("main.omg", main_source),
        ],
    );

    let checked = project::omega(
        negative_directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let check_stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(
        !checked.status.success(),
        "check must refuse ProgramLaunch when absent from system reach ceiling"
    );
    assert!(
        check_stderr.contains("dependency `system` exceeds its reach ceiling")
            && check_stderr.contains("ProgramLaunch"),
        "{check_stderr}"
    );

    let built = project::omega(
        negative_directory.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let build_stderr = String::from_utf8_lossy(&built.stderr);
    assert!(
        !built.status.success(),
        "native build must refuse ProgramLaunch when absent from system reach ceiling"
    );
    assert!(
        build_stderr.contains("dependency `system` exceeds its reach ceiling")
            && build_stderr.contains("ProgramLaunch"),
        "{build_stderr}"
    );

    let positive_directory = project::stage(
        "system-ceiling-program-launch-positive",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "cp_reach_pos" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|launch_auth|::ProgramLaunch>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
            ("main.omg", main_source),
        ],
    );
    let allowed = project::omega(
        positive_directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(
        allowed.status.success(),
        "check should accept ProgramLaunch when admitted in system reach ceiling: {}",
        String::from_utf8_lossy(&allowed.stderr)
    );
}
