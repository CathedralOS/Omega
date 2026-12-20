// Each negative program is checked before execution so a missed cycle cannot hang the test.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::program::project;

pub(super) const SOURCE: &str =
    include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");
const BUILD: &str = include_str!("../../fixtures/synchronization/positive/linear_waits/build.omg");
pub(super) const ENTER: &str = "blocks? exercise(@first, @second, @mutable slot);";
const RELEASE: &str = "|synchronization|::release::<u64>(move outer);";
const INNER: &str = "let inner:";

pub(super) fn check(source: &str, refusal: Option<&str>) {
    let scratch = project::stage(
        "linear-guards",
        &[("main.omg", source), ("build.omg", BUILD)],
    );
    let root = scratch.path();
    let (built, report) = project::status(&project::omega(
        root,
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    ));
    if let Some(reason) = refusal {
        assert!(
            !built && !report.contains("internal compiler error") && report.contains(reason),
            "{report}"
        );
        return;
    }
    assert!(built, "{report}");
    let (ran, report) = project::status(&project::omega(
        root,
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--psi-work-budget",
            "100000",
            "build.omg",
        ],
    ));
    assert!(ran, "{report}");
    project::assert_native_returns(&root.join("out/omega-program"), "linear guards");
}

#[test]
fn returning_after_release_allows_reacquisition() {
    check(
        &SOURCE.replace(ENTER, &format!("{ENTER}\n    {ENTER}")),
        None,
    );
}

#[test]
fn every_guard_must_be_consumed() {
    check(
        &SOURCE.replace(RELEASE, ""),
        Some("linear value is still held"),
    );
}

#[test]
fn reacquisition_before_release_forms_a_self_loop() {
    let alias = SOURCE.replace("@first, @second", "@first, @first");
    check(&alias, Some("deadlock"));
    check(
        &alias
            .replace(RELEASE, "")
            .replace(INNER, &format!("{RELEASE}\n    {INNER}")),
        None,
    );
}

#[test]
fn releasing_a_sibling_does_not_end_the_first_guard() {
    let acquire = SOURCE.lines().find(|line| line.contains(INNER)).unwrap();
    let retry = acquire
        .replace("inner:", "again:")
        .replace("(second)", "(first)");
    let retake = format!("{retry}\n    |synchronization|::release::<u64>(move again);");
    check(
        &SOURCE.replace(RELEASE, &format!("{RELEASE}\n{retake}")),
        None,
    );
    check(
        &SOURCE.replace(RELEASE, &format!("{retake}\n    {RELEASE}")),
        Some("deadlock"),
    );
}

#[test]
fn a_moved_guard_retains_the_original_lock() {
    let moved = SOURCE.replace(INNER, "let kept: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = move outer;\n    let inner:").replace("move outer);","move kept);");
    check(&moved, None);
    check(
        &moved.replace("@first, @second", "@first, @first"),
        Some("deadlock"),
    );
}

#[test]
fn machine_lock_order_follows_actual_arguments() {
    let reverse = ENTER.replace("@first, @second", "@second, @first");
    check(SOURCE, None);
    check(
        &SOURCE.replace(ENTER, &format!("{ENTER}\n    {reverse}")),
        Some("cycle"),
    );
}

#[test]
fn completion_and_guard_waits_share_one_order() {
    let acquire = SOURCE
        .lines()
        .find(|line| line.contains("let outer:"))
        .unwrap();
    let completion = "let completion: |synchronization|::Completion<'storage, u64> = |synchronization|::oneshot::<u64>(slot);";
    let fulfill = "|synchronization|::fulfill::<u64>(move completion.obligation, 42u64);";
    let wait = "let answer: u64 = blocks? |synchronization|::wait::<u64>(move completion.awaiter);";
    // The responder holds the obligation while taking first, then fulfills it.
    // The caller holds second while waiting. Aliasing first and second closes
    // a cycle without waiting on an obligation held by the same participant.
    let inner = SOURCE.lines().find(|line| line.contains(INNER)).unwrap();
    let release_inner = "|synchronization|::release::<u64>(move inner);";
    let body = format!(
        "    {completion}\n{acquire}\n    {RELEASE}\n    {fulfill}\n{inner}\n    {wait}\n    {release_inner}"
    );
    let (signature, rest) = SOURCE.split_once(acquire).unwrap();
    let (_, entry) = rest.split_once(RELEASE).unwrap();
    let source = format!("{signature}{body}{entry}");
    check(&source, None);
    check(
        &source.replace("@first, @second", "@first, @first"),
        Some("cycle"),
    );
}

#[test]
fn prepared_workers_share_one_lock_order() {
    let workers = include_str!("../../fixtures/synchronization/positive/linear_waits/workers.omg");
    let source = SOURCE.replace("use {omega}/language/core/concurrency/synchronization.omg;", "")
        .replace("use {omega}/language/core/concurrency/wait_wake.omg;", "")
        .replace(ENTER,r#"mutable first_stack: [u8; 65536];
    mutable second_stack: [u8; 65536];
    let _: u8 = blocks? run_pair(@first, @second, @mutable first_stack[..], @mutable second_stack[..]);"#);
    let inverted = source.replace("machine exercise", &format!("{workers}\nmachine exercise"));
    check(&inverted.replace("u8, worker_ba", "u8, worker_ab"), None);
    check(&inverted, Some("cycle"));
}
