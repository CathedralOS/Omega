// Verifies target-scoped `omega --check` behavior including lockfile section verification,
// layout-dependent bounds, unbound application entries, entryless packages, and missing target
// providers.

use super::{project, support};

use std::path::Path;
use std::process::Output;

fn check_target(entry: impl AsRef<Path>, target_name: &str) -> Output {
    let entry_path = support::repository_root().join(entry);
    project::omega(
        support::repository_root(),
        &[
            "--check",
            "--verbose",
            "--target",
            target_name,
            entry_path.to_str().unwrap(),
        ],
    )
}

#[test]
fn a_locked_product_verifies_the_bound_rows_at_their_own_targets() {
    let scratch_directory = project::stage(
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
        for target_name in targets {
            arguments.extend(["--target", *target_name]);
        }
        project::assert_omega_succeeds(scratch_directory.path(), &arguments);
    };
    let verify_args =
        |target_name: &'static str| ["--check", "--verify", "--target", target_name, "build.omg"];

    update(&["linux_arm64"]);
    project::assert_omega_refused(
        scratch_directory.path(),
        &verify_args("linux_x86_64"),
        &["no accepted section for exact target linux_x86_64"],
    );
    project::assert_omega_refused(
        scratch_directory.path(),
        &verify_args("linux_arm64"),
        &["no accepted runtime policy for linux_x86_64"],
    );

    update(&["linux_arm64", "linux_x86_64"]);
    for target_name in ["linux_x86_64", "linux_arm64"] {
        project::assert_omega_succeeds(scratch_directory.path(), &verify_args(target_name));
    }

    // Only the first section (ARM64) has an obsolete compiler identity.
    let lock_path = scratch_directory.path().join("omega.lock");
    let reviewed = std::fs::read_to_string(&lock_path).unwrap();
    let (before, compilation) = reviewed.split_once("\ncompiler ").unwrap();
    let (identity, after) = compilation.split_once('\n').unwrap();
    std::fs::write(
        &lock_path,
        format!("{before}\ncompiler {}\n{after}", "f".repeat(identity.len())),
    )
    .unwrap();
    project::assert_omega_refused(
        scratch_directory.path(),
        &verify_args("linux_x86_64"),
        &["linux_arm64", "compiler identity changed"],
    );
}

#[test]
fn a_data_predicate_keeps_its_own_carrier_beside_the_target_contract() {
    let scratch_directory = project::stage(
        "predicate-carrier",
        &[(
            "main.omg",
            "data NativePlace requires true { local: u64; }\npublic machine main() {}",
        )],
    );
    project::assert_output_succeeds(
        &check_target(scratch_directory.path().join("main.omg"), "linux_x86_64"),
        "predicate carrier",
    );
}

#[test]
fn a_layout_dependent_subtraction_must_fit_its_carrier() {
    let sample_root =
        support::repository_root().join("samples/spec/layouts/size_align_layout_geometry");
    let scratch_directory =
        platform_custody::temporary_directory::TemporaryDirectory::create("layout-sub", false)
            .unwrap();
    for variant in ["local", "invalid_local"] {
        let source_directory = sample_root.join(variant);
        let destination_directory = scratch_directory.path().join(variant);
        std::fs::create_dir_all(&destination_directory).unwrap();
        for file_name in ["build.omg", "main.omg"] {
            std::fs::copy(
                source_directory.join(file_name),
                destination_directory.join(file_name),
            )
            .unwrap();
        }
    }
    project::assert_output_succeeds(
        &check_target(
            scratch_directory.path().join("local/main.omg"),
            "linux_x86_64",
        ),
        "valid layout subtraction",
    );
    let negative = check_target(
        scratch_directory.path().join("invalid_local/main.omg"),
        "linux_x86_64",
    );
    assert_eq!(negative.status.code(), Some(1), "{negative:?}");
    project::assert_output_refused(
        &negative,
        &["bounds [-8, -8] lie outside [0, 18446744073709551615]"],
        "invalid layout subtraction",
    );
}

#[test]
fn an_executable_application_requires_a_bound_entry() {
    let scratch_directory = project::stage(
        "check-unbound-entry",
        &[
            ("main.omg", "machine main() {}"),
            (
                "build.omg",
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "unbound" }; }"#,
            ),
        ],
    );
    let output = check_target(scratch_directory.path().join("build.omg"), "linux_x86_64");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    project::assert_output_refused(
        &output,
        &["no unique checked entry contract"],
        "unbound application entry",
    );
}

#[test]
fn an_entryless_package_can_be_checked_on_its_own() {
    let package = "source-rust/subsystems/compiler/tests/fixtures/core/fail/content_projection_foreign_package/owner/build.omg";
    project::assert_output_succeeds(&check_target(package, "linux_x86_64"), "entryless package");
}

#[test]
fn a_checked_application_needs_its_selected_providers() {
    let directory = "source-rust/application/tests/fixtures/build/fail/target_selected_implementation_missing_row";
    for root_file in ["build.omg", "main.omg"] {
        let entry = format!("{directory}/{root_file}");
        project::assert_output_succeeds(&check_target(&entry, "linux_x86_64"), &entry);
        let windows = check_target(&entry, "windows_x86_64");
        assert_eq!(windows.status.code(), Some(1), "{entry}: {windows:?}");
        project::assert_output_refused(
            &windows,
            &[
                "boundary requirement `TargetConstants::record` has no provider on target `windows_x86_64`",
                "boundary requirement `TargetConstants::no_follow_flag` has no provider on target `windows_x86_64`",
            ],
            &entry,
        );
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
    let system_ceiling_manifest = |product_name: &str, include_program_launch: bool| {
        let (extra_use, services) = if include_program_launch {
            (
                "use {omega}/language/core/process/program_launch.omg as launch_auth;\n",
                "    let allowed: [BoundaryServiceReference; 2] = [\n\
                 \x20       Build::service::<|proc_exit|::ProcessExit>(builder),\n\
                 \x20       Build::service::<|launch_auth|::ProgramLaunch>(builder)\n\
                 \x20   ];",
            )
        } else {
            (
                "",
                "    let allowed: [BoundaryServiceReference; 1] = [\n\
                 \x20       Build::service::<|proc_exit|::ProcessExit>(builder)\n\
                 \x20   ];",
            )
        };
        format!(
            "use main.omg as app;\n\
             use {{omega}}/build/dependency.omg;\n\
             use {{omega}}/language/core/process/process_exit.omg as proc_exit;\n\
             {extra_use}\n\
             machine build(builder: @mutable BuildPlan) {{\n\
             \x20   builder.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n\
             {services}\n\
             \x20   let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});\n\
             \x20   _ = |dependency|::add(builder, system, @allowed[..]);\n\
             \x20   Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
             }}\n"
        )
    };

    let negative_directory = project::stage(
        "system-ceiling-program-launch-negative",
        &[
            ("build.omg", &system_ceiling_manifest("cp_reach_neg", false)),
            ("main.omg", main_source),
        ],
    );
    let expected_fragments = [
        "dependency `system` exceeds its reach ceiling",
        "ProgramLaunch",
    ];
    project::assert_omega_refused(
        negative_directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
        &expected_fragments,
    );
    project::assert_omega_refused(
        negative_directory.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
        &expected_fragments,
    );

    let positive_directory = project::stage(
        "system-ceiling-program-launch-positive",
        &[
            ("build.omg", &system_ceiling_manifest("cp_reach_pos", true)),
            ("main.omg", main_source),
        ],
    );
    project::assert_omega_succeeds(
        positive_directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
}
