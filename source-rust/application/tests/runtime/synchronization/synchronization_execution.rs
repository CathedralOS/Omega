// A spurious wake never supplies ownership: the lock must recheck the word.
#[path = "../../support/program.rs"]
mod program;

use program::project;
use std::path::Path;

const KIT: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/kit.omg");
const APPLICATION: &str =
    include_str!("../../fixtures/synchronization/positive/linear_waits/activations.omg");
const BUILD: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/hosted.omg");
const ENTRY: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");

fn stage(application: &str) -> platform_custody::temporary_directory::TemporaryDirectory {
    let build = format!("use {{omega}}/build/dependency.omg;\nuse {{omega}}/language/core/concurrency/wait_wake.omg;\n{BUILD}").replace(
        "    builder.product",
        r#"    let package: DependencyDescription = |dependency|::from_source(Source::Path { location: "../lib" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|wait_wake|::WaitWake>(builder)];
    _ = |dependency|::add(builder, package, @allowed[..]);
    builder.product"#,
    );
    let (_, parking) = ENTRY.split_once("public UncontendedWaitWake").unwrap();
    let source = format!("{application}\npublic UncontendedWaitWake{parking}");
    project::stage(
        "sync-cross-pkg",
        &[
            (
                "lib/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "sync_kit" };
}"#,
            ),
            ("lib/main.omg", KIT),
            ("app/build.omg", &build),
            ("app/main.omg", &source),
        ],
    )
}

fn verify_host(root: &Path, product_name: &str) {
    for arguments in [
        &["run", "--psi-work-budget", "100000", "build.omg"][..],
        &["build", "--build-dir", "out", "build.omg"][..],
    ] {
        let (accepted, report) = project::status(&project::omega(root, arguments));
        assert!(accepted, "{arguments:?}: {report}");
    }
    let executable = format!("{product_name}{}", std::env::consts::EXE_SUFFIX);
    project::assert_native_returns(&root.join("out").join(executable), product_name);
}

#[test]
fn cross_package_synchronization_protocols_and_replacement_rejection() {
    let directory = stage(APPLICATION);
    let root = directory.path().join("app");
    verify_host(&root, "linear_waits");
    let source = std::fs::read_to_string(root.join("main.omg")).unwrap();
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, report) = project::status(&project::omega(
            &root,
            &["build", "--target", target, "build.omg"],
        ));
        assert!(built, "{target}: {report}");
    }

    let publish = "|synchronization|::fulfill::<u64>(move request.obligation, expected);";
    let late = source.replace(publish, "").replace(
        "let difference:",
        &format!("{publish}\n    let difference:"),
    );
    reject(&root, &late, "deadlock");

    let inverted = source.replace(
        "pair.first, pair.second, 20u64",
        "pair.second, pair.first, 20u64",
    );
    reject(&root, &inverted, "cycle");

    // Reading the counter while owing a request establishes request -> counter.
    // Moving the wait under the guard adds the opposite edge.
    let wait = "let expected: u64 = blocks? |synchronization|::wait::<u64>(move request);";
    let (prefix, answer) = KIT.split_once("public machine answer").unwrap();
    let reversed = answer
        .replace(wait, "")
        .replace("let total:", &format!("{wait}\n    let total:"));
    std::fs::write(
        directory.path().join("lib/main.omg"),
        format!("{prefix}public machine answer{reversed}"),
    )
    .unwrap();
    reject(&root, &source, "cycle");
}

fn reject(root: &Path, source: &str, reason: &str) {
    std::fs::write(root.join("main.omg"), source).unwrap();
    let (accepted, report) = project::status(&project::omega(root, &["--check", "build.omg"]));
    assert!(
        !accepted && report.contains(reason) && !report.contains("internal compiler error"),
        "expected {reason}, accepted={accepted}: {report}"
    );
}

#[test]
fn parking_cannot_add_a_crash_to_a_lock() {
    let directory = project::stage(
        "parking-contract",
        &[("main.omg", ENTRY), ("build.omg", BUILD)],
    );
    let root = directory.path();
    verify_host(root, "linear_waits");
    for cause in ["Trap", "Abort"] {
        let source = ENTRY
            .replace("blocks? {", &format!("blocks? crashes? {cause} {{"))
            .replace(
                "|wait_wake|::WaitOutcome::Woken",
                &format!("crash {cause};"),
            );
        let reason = match cause {
            "Trap" => "crash guarantee of `UncontendedWaitWake::wait`",
            _ => "`UncontendedWaitWake::wait` has an uncovered Abort crash",
        };
        reject(root, &source, reason);
    }
}

#[test]
fn controlled_schedule_guard_release_reacquire_and_wakeup_native_and_psi() {
    let source = r#"use {sync_kit}/main.omg as sync_kit;
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

public machine main() reaches |wait_wake|::WaitWake blocks? terminates? crashes? Trap {
    let counter: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> = |synchronization|::new_lock::<u64>(0u64);
    let gate: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> = |synchronization|::new_lock::<u64>(0u64);
    blocks? |sync_kit|::add(@counter, @gate, 7u64);
    blocks? |sync_kit|::add(@counter, @gate, 35u64);
    let total: u64 = blocks? |sync_kit|::read(@counter);
    transition total == 42u64 { true -> {}, false -> { crash Trap; } }
}
"#;
    let directory = stage(source);
    verify_host(&directory.path().join("app"), "linear_waits");
}

#[test]
fn bounded_notifications_never_broadcast_or_invent_a_wake_count() {
    const WINDOWS: &str = include_str!(
        "../../../../../source/library/system/wait_wake/platforms/windows/x86_64/wait_wake.omg"
    );
    const SYSTEM: &str =
        include_str!("../../../../../source/library/system/wait_wake/wait_wake.omg");
    const IO: &str = include_str!(
        "../../fixtures/synchronization/positive/bounded_notifications/counting_io.omg"
    );
    const MAIN: &str =
        include_str!("../../fixtures/synchronization/positive/bounded_notifications/main.omg");
    const PLAN: &str =
        include_str!("../../fixtures/synchronization/positive/bounded_notifications/build.omg");

    // Keep the real provider and select a counting implementation of its private OS boundary.
    let provider = format!("{}\n{IO}", WINDOWS.replace("use wait_wake/", "use "));
    let directory = project::stage(
        "bounded-wakes",
        &[
            ("main.omg", MAIN),
            ("build.omg", PLAN),
            ("provider.omg", &provider),
            ("wait_wake.omg", SYSTEM),
        ],
    );
    verify_host(directory.path(), "wake_check");
}
