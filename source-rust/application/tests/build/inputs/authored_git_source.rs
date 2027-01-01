// End-to-end checks that an authored Git dependency pin builds offline from its cached commit and respects borrowed-registration lifetimes.

#![cfg(any(unix, windows))]

#[path = "../../support/project.rs"]
mod project;

use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn git(repository: &Path, arguments: &[&str]) -> String {
    let output = Command::new("git")
        .args([
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(arguments)
        .current_dir(repository)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

// We override `GIT_SSH_COMMAND` to exec `git upload-pack` directly against the
// local fixture repo so the SSH URL needs no network or daemon and can be
// cleanly severed by renaming the directory before the offline rebuild.
fn build(project: &Path, remote: &Path, output: &Path, offline: bool) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command.arg("build").arg("--build-dir").arg(output);
    if offline {
        command.arg("--offline");
    }
    command
        .arg("build.omg")
        .current_dir(project)
        .env("OMEGA_GIT_TEST_REMOTE", remote)
        .env("OMEGA_CACHE_DIR", project.parent().unwrap().join("cache"))
        .env("GIT_SSH_VARIANT", "simple")
        .env(
            "GIT_SSH_COMMAND",
            "sh -c 'exec git upload-pack \"$OMEGA_GIT_TEST_REMOTE\"' ssh",
        )
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn publish_answer(remote: &Path) -> String {
    project::write(
        remote,
        &[
            (
                "build.omg",
                r#"machine build(build: @mutable BuildPlan) { build.product = BuildProduct::Package { name: "answers" }; }"#,
            ),
            ("answer.omg", "public machine value() -> u64 { 37u64 }"),
        ],
    );
    git(remote, &["init", "--quiet"]);
    git(remote, &["add", "."]);
    git(remote, &["commit", "--quiet", "-m", "publish answer"]);
    git(remote, &["rev-parse", "HEAD"])
}

const APP: &str = r#"use {pinned_answers}/answer.omg as answer;
machine main() crashes? Trap {
    let value: u64 = |answer|::value();
    transition value { 37u64 -> {}, _ -> { crash Trap; } }
}"#;

#[test]
fn an_authored_git_pin_rebuilds_offline_without_the_tracking_ref_or_a_lock() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let directory = project::stage("authored-git-pin", &[]);
    let remote = directory.path().join("remote");
    let application_directory = directory.path().join("app");
    let pin = publish_answer(&remote);
    let build_file = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependencies/providers/git.omg as upstream;
machine build(build: @mutable BuildPlan) {{
    build.product = BuildProduct::Application {{ name: "pinned" }};
    let answers: DependencyDescription = |upstream|::dependency(
        "pinned_answers", "ssh://git@pin.invalid/answers.git", "refs/heads/no-such-tracking-ref", "{pin}");
    _ = Build::dependency(build, answers);
    Build::bind(build, {}::ProgramEntry, |app|::main);
}}"#,
        target.target_name()
    );
    project::write(
        &application_directory,
        &[("build.omg", &build_file), ("main.omg", APP)],
    );

    for offline in [false, true] {
        if offline {
            fs::rename(&remote, directory.path().join("disconnected")).unwrap();
        }
        let destination = directory
            .path()
            .join(if offline { "rebuilt" } else { "first" });
        let output = build(&application_directory, &remote, &destination, offline);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.status.success(), "{report}");
        let executable = destination.join("pinned");
        let status = Command::new(executable)
            .current_dir(&application_directory)
            .status()
            .unwrap();
        assert!(status.success(), "{status}");
    }
}

#[test]
fn a_borrowed_git_registration_finishes_within_every_input_lifetime() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let directory = project::stage("git-registration-lifetimes", &[]);
    let remote = directory.path().join("remote");
    let application_directory = directory.path().join("app");
    let pin = publish_answer(&remote);
    let build_file = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependencies/providers/git.omg as upstream;
machine register<'alias, 'repo, 'pin>(
    plan: @mutable BuildPlan<'alias>, name: @'alias [u8], repository: @'repo [u8], revision: @'pin [u8]
) suspends? {{
    let dep: DependencyDescription = |upstream|::dependency(name, repository, "refs/heads/main", revision);
    let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    suspends? Build::finish_borrowed(plan, reg);
}}
machine build(plan: @mutable BuildPlan) suspends? {{
    plan.product = BuildProduct::Application {{ name: "pinned" }};
    suspends? register(plan, "pinned_answers", "ssh://git@pin.invalid/answers.git", "{pin}");
    Build::bind(plan, {}::ProgramEntry, |app|::main);
}}"#,
        target.target_name()
    );
    project::write(
        &application_directory,
        &[("build.omg", &build_file), ("main.omg", APP)],
    );
    let destination = directory.path().join("borrowed");
    let result = build(&application_directory, &remote, &destination, false);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        Command::new(destination.join("pinned"))
            .status()
            .unwrap()
            .success()
    );

    let retained = build_file.replace(
        "let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    suspends? Build::finish_borrowed(plan, reg);",
        "_ = Build::dependency(plan, dep);",
    );
    fs::write(application_directory.join("build.omg"), retained).unwrap();
    let result = build(
        &application_directory,
        &remote,
        &directory.path().join("retained"),
        false,
    );
    let diagnostics = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(1), "{diagnostics}");
    let reason = diagnostics
        .lines()
        .find_map(|line| line.trim_start().strip_prefix("error: "))
        .expect("the checker reports a reason for refusing the retained registration");
    assert!(
        reason
            .split_whitespace()
            .any(|word| matches!(word, "lifetime" | "lifetimes"))
            && !reason.contains("not supported"),
        "{diagnostics}"
    );
}

fn publish_workspace(remote: &Path) -> String {
    project::write(
        remote,
        &[
            (
                "build.omg",
                r#"use {omega}/build/workspace.omg;
machine build(plan: @mutable BuildPlan) {
    let shared: WorkspaceMembers = |workspace|::with_member(plan, WorkspaceMembers {}, "shared");
    let east: WorkspaceMembers = |workspace|::with_member(plan, shared, "east");
    let members: WorkspaceMembers = |workspace|::with_member(plan, east, "west");
    plan.product = BuildProduct::Workspace { members: members };
}"#,
            ),
            (
                "shared/build.omg",
                r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "shared" }; }"#,
            ),
            (
                "shared/answer.omg",
                "public machine value() -> u64 { 37u64 }",
            ),
        ],
    );
    for name in ["east", "west"] {
        let declaration = format!(
            r#"use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path {{ location: "../shared" }}));
    plan.product = BuildProduct::Package {{ name: "{name}" }};
}}"#
        );
        project::write(
            &remote.join(name),
            &[
                ("build.omg", &declaration),
                (
                    "answer.omg",
                    "use {shared}/answer.omg as answer;\npublic machine value() -> u64 { |answer|::value() }",
                ),
            ],
        );
    }
    git(remote, &["init", "--quiet"]);
    git(remote, &["add", "."]);
    git(remote, &["commit", "--quiet", "-m", "publish workspace"]);
    git(remote, &["rev-parse", "HEAD"])
}

fn named_member(pin: &str, name: &str) -> String {
    format!(
        r#"    _ = Build::dependency(plan, |dependency|::from_source(Source::Git {{
        repository: "ssh://git@pin.invalid/workspace.git", revision: "{pin}",
        selection: PackageSelection::Named {{ package: "{name}" }}
    }}));"#
    )
}

#[test]
fn a_path_dependency_can_select_a_named_git_member_while_its_build_is_deferred() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let directory = project::stage("nested-git-selection", &[]);
    let remote = directory.path().join("remote");
    let pin = publish_workspace(&remote);
    let child = format!(
        r#"use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Package {{ name: "pinned_answers" }};
{}
}}"#,
        named_member(&pin, "east")
    );
    project::write(
        &directory.path().join("answers"),
        &[
            ("build.omg", &child),
            (
                "answer.omg",
                "use {east}/answer.omg as east;\npublic machine value() -> u64 { |east|::value() }",
            ),
        ],
    );
    let app = directory.path().join("app");
    let manifest = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "nested" }};
    _ = Build::dependency(plan, |dependency|::from_source(Source::Path {{ location: "../answers" }}));
    Build::bind(plan, {}::ProgramEntry, |app|::main);
}}"#,
        target.target_name()
    );
    project::write(&app, &[("build.omg", &manifest), ("main.omg", APP)]);
    let destination = directory.path().join("out");
    let output = build(&app, &remote, &destination, false);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        Command::new(destination.join("nested"))
            .status()
            .unwrap()
            .success()
    );
}

#[test]
fn sibling_git_selections_resolve_their_own_relative_dependencies_in_either_order() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let directory = project::stage("named-git-siblings", &[]);
    let remote = directory.path().join("remote");
    let app = directory.path().join("app");
    let pin = publish_workspace(&remote);
    let main = r#"use {east}/answer.omg as east;
use {west}/answer.omg as west;
machine main() crashes? Trap {
    let both_selected: bool8 = |east|::value() == 37u64 && |west|::value() == 37u64;
    transition both_selected { true -> passed(), false -> failed() }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}"#;

    // Reorder the selections after disconnecting Git. Neither sibling may
    // borrow the other sibling's selection when opening its dependency.
    for (first, second, offline) in [
        ("east", "west", false),
        ("west", "east", true),
        ("east", "missing", true),
    ] {
        if offline && remote.exists() {
            fs::rename(&remote, directory.path().join("disconnected")).unwrap();
        }
        let manifest = format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "siblings" }};
{}
{}
    Build::bind(plan, {}::ProgramEntry, |app|::main);
}}"#,
            named_member(&pin, first),
            named_member(&pin, second),
            target.target_name()
        );
        project::write(&app, &[("build.omg", &manifest), ("main.omg", main)]);
        let destination = directory.path().join(second);
        let output = build(&app, &remote, &destination, offline);
        if second == "missing" {
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success());
            assert!(
                error.contains("workspace has no declared package `missing`"),
                "{error}"
            );
            continue;
        }
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            Command::new(destination.join("siblings"))
                .status()
                .unwrap()
                .success()
        );
    }
}
