// End-to-end checks for Build profile discovery, profile-argument separation from program arguments, and successor-stage isolation.

use super::project;
use std::process::{Command, Output, Stdio};

const BUILD: &str = include_str!("../../fixtures/arguments/build/profiles/build.omg");
const MAIN: &str = include_str!("../../fixtures/arguments/build/profiles/main.omg");

fn success(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn discovery_is_local_and_does_not_execute_the_build() {
    let source = r#"use absent.omg;
machine build(builder: @mutable BuildPlan) {}
machine build_profile_shipping(builder: @mutable BuildPlan) {}
machine build_profile_ci(builder: @mutable BuildPlan) {}"#;
    let directory = project::stage("list-profiles", &[("custom.omg", source)]);
    let listing = project::omega(
        directory.path(),
        &["build", "--list-profiles", "custom.omg"],
    );
    assert_eq!(
        success(listing).lines().collect::<Vec<_>>(),
        ["default", "shipping", "ci"]
    );
    let (_, reason) = project::status(&project::omega(
        directory.path(),
        &["run", "--profile", "CI", "custom.omg"],
    ));
    assert!(
        reason.contains("unknown Build profile") && reason.contains("shipping"),
        "{reason}"
    );
}

#[test]
fn profiles_and_forwarded_arguments_are_separate_from_program_arguments() {
    let directory = project::stage("profile-run", &[("build.omg", BUILD), ("main.omg", MAIN)]);
    let root = directory.path();
    let run = |workers: &str| {
        project::omega(
            root,
            &[
                "run",
                "--profile",
                "shipping",
                "build.omg",
                "--build-args",
                "--workers",
                workers,
                "--",
                "--workers=3",
            ],
        )
    };
    success(run("8"));
    let (command_succeeded, reason) = project::status(&run("7"));
    assert!(
        !command_succeeded && reason.contains("wrong_workers.omg"),
        "{reason}"
    );
    // Default entry does not inspect workers. No --build-args is required.
    success(project::omega(
        root,
        &["run", "build.omg", "--", "--workers=3"],
    ));
    let built = project::omega(
        root,
        &[
            "build",
            "--profile",
            "shipping",
            "--report-file",
            "report.txt",
            "--build-dir",
            "out",
            "build.omg",
            "--",
            "--workers=8",
        ],
    );
    success(built);
    let report = std::fs::read_to_string(root.join("report.txt")).unwrap();
    let executable = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .unwrap_or_else(|| panic!("{report}"));
    let output = Command::new(root.join(executable))
        .current_dir(root)
        .arg("--workers=3")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    success(output);
}

#[test]
fn named_helpers_handle_invalid_duplicate_and_overflow_on_both_engines() {
    let program = include_str!("../../fixtures/arguments/build/parsing/main.omg");
    let directory = project::stage("profile-options", &[("main.omg", program)]);
    success(project::omega(directory.path(), &["run", "main.omg"]));
    success(project::build_and_run(directory.path(), &["main.omg"]));
}

#[test]
fn selection_and_arguments_stop_at_the_successor() {
    let initial = r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::InterpretedBuild { entry: "unexpected.omg" };
    }
    machine build_profile_ci(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::InterpretedBuild { entry: "stage.omg" };
    }"#;
    let next = r#"use main.omg as app;
    machine build(builder: @mutable BuildPlan) {
        match builder.arguments.length == 0 {
            true -> ready(builder),
            false -> { builder.product = BuildProduct::InterpretedBuild { entry: "leak.omg" }; }
        };
        machine ready(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Application { name: "empty" };
            Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
        }
    }"#;
    let directory = project::stage(
        "profile-stage",
        &[
            ("build.omg", initial),
            ("stage.omg", next),
            ("main.omg", "machine main() {}"),
        ],
    );
    success(project::omega(
        directory.path(),
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--profile",
            "ci",
            "build.omg",
            "--build-args",
            "private",
        ],
    ));
}
#[test]
fn only_free_profiles_in_the_entry_file_are_selectable() {
    let source = r#"machine build(builder: @mutable BuildPlan) {
        configure(builder)
        machine configure(plan: @mutable BuildPlan) {}
        machine build_profile_private(plan: @mutable BuildPlan) {}
    }
    // machine build_profile_comment(plan: @mutable BuildPlan) {}
    machine build_profile_ci(plan: @mutable BuildPlan) { build(plan) }"#;
    for (label, content) in [
        ("nested", source.to_owned()),
        (
            "duplicate",
            format!("{source}\nmachine build_profile_ci(plan: @mutable BuildPlan) {{}}"),
        ),
        (
            "reserved",
            format!("{source}\nmachine build_profile_default(plan: @mutable BuildPlan) {{}}"),
        ),
    ] {
        let directory = project::stage(label, &[("build.omg", &content)]);
        let listed = project::omega(directory.path(), &["build", "--list-profiles", "build.omg"]);
        if label == "nested" {
            assert_eq!(
                success(listed).lines().collect::<Vec<_>>(),
                ["default", "ci"]
            );
        } else {
            let (command_succeeded, message) = project::status(&listed);
            assert!(
                !command_succeeded && message.contains("invalid or duplicate Build profile"),
                "{message}"
            );
        }
    }
}
