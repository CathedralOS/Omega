// End-to-end checks that an authored Git dependency pin builds offline from its cached commit and respects borrowed-registration lifetimes.

#![cfg(unix)]

#[path = "../../support/project.rs"]
mod project;

use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn git(repo: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .args([
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(args)
        .current_dir(repo)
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
    transition |answer|::value() { 37u64 -> passed(), _ -> failed() }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}"#;

#[test]
fn an_authored_git_pin_rebuilds_offline_without_the_tracking_ref_or_a_lock() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let dir = project::stage("authored-git-pin", &[]);
    let remote = dir.path().join("remote");
    let app = dir.path().join("app");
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
    project::write(&app, &[("build.omg", &build_file), ("main.omg", APP)]);

    for offline in [false, true] {
        if offline {
            fs::rename(&remote, dir.path().join("disconnected")).unwrap();
        }
        let destination = dir.path().join(if offline { "rebuilt" } else { "first" });
        let output = build(&app, &remote, &destination, offline);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.status.success(), "{report}");
        let executable = destination.join("omega-program");
        let status = Command::new(executable).current_dir(&app).status().unwrap();
        assert!(status.success(), "{status}");
    }
}

#[test]
fn a_borrowed_git_registration_finishes_within_every_input_lifetime() {
    let Some(target) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let dir = project::stage("git-registration-lifetimes", &[]);
    let remote = dir.path().join("remote");
    let app = dir.path().join("app");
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
    project::write(&app, &[("build.omg", &build_file), ("main.omg", APP)]);
    let destination = dir.path().join("borrowed");
    let result = build(&app, &remote, &destination, false);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        Command::new(destination.join("omega-program"))
            .status()
            .unwrap()
            .success()
    );

    let retained = build_file.replace(
        "let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    suspends? Build::finish_borrowed(plan, reg);",
        "_ = Build::dependency(plan, dep);",
    );
    fs::write(app.join("build.omg"), retained).unwrap();
    let result = build(&app, &remote, &dir.path().join("retained"), false);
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
