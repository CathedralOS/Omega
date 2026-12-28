// Verifies `omega --check --floor-only` conformance, counterexample reporting, beyond-floor
// rejections, and synchronization-floor checks (`wiki/spec/build/command_line.md#checker-conformance`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::Output;

fn stage_floor_project(
    label: &str,
    main_source: &str,
    bundled_dependencies: &[&str],
    extra_uses: &str,
    extra_statements: &str,
) -> TemporaryDirectory {
    let base_manifest = build_manifest::hosted_application_manifest(
        "floor_check",
        "|app|::main",
        build_manifest::ALL_HOSTED_TARGETS,
        bundled_dependencies,
        &[],
        &[],
        extra_statements,
    );
    let build_source = if extra_uses.is_empty() {
        base_manifest
    } else {
        format!("{extra_uses}\n{base_manifest}")
    };
    project::stage(
        &format!("floor-only-{label}"),
        &[("build.omg", &build_source), ("main.omg", main_source)],
    )
}

fn run_omega_with_library(working_directory: &Path, arguments: &[&str]) -> (Output, String) {
    let library_root = project::library_root_directory();
    let output = project::omega_with_env(
        working_directory,
        arguments,
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    );
    let console = project::combined_output(&output);
    (output, console)
}

#[test]
fn floor_only_without_check_is_a_usage_error() {
    let scratch_directory = stage_floor_project("usage", "public machine main() {}", &[], "", "");
    let (output, console) =
        run_omega_with_library(scratch_directory.path(), &["--floor-only", "main.omg"]);
    assert_eq!(output.status.code(), Some(64), "{console}");
    assert!(
        console.contains("--floor-only requires --check"),
        "{console}"
    );
}

#[test]
fn checked_resource_operations_do_not_require_crash_permissions() {
    let source = include_str!("../../fixtures/resources/positive/no_crash_permissions/main.omg");
    let scratch_directory =
        stage_floor_project("resource-effects", source, &["allocation"], "", "");
    for arguments in [
        &["--check", "build.omg"][..],
        &["--check", "--floor-only", "build.omg"][..],
    ] {
        let (output, report) = run_omega_with_library(scratch_directory.path(), arguments);
        assert!(output.status.success(), "{report}");
    }

    // Direct allocation has no rejection outcome. Its provider can still crash.
    let direct_source = source
        .replace(
            "|allocator|::AllocationOutcome<|allocator|::Allocation",
            "|allocator|::Allocation",
        )
        .replace("ExplicitRelease>>", "ExplicitRelease>")
        .replace("::try_allocate(", "::allocate(");
    std::fs::write(scratch_directory.path().join("main.omg"), direct_source).unwrap();
    let (output, report) =
        run_omega_with_library(scratch_directory.path(), &["--check", "build.omg"]);
    assert!(
        !output.status.success()
            && report.contains("uncovered Trap crash")
            && !report.contains("uncovered Abort crash"),
        "{report}"
    );
}

#[test]
fn floor_corpus_passes_under_omega_check_floor_only() {
    let source = "\
machine get(items: @[u8], i: u64, n: u64) -> u8
requires i < n && n <= items.length
{
    items[i]
}

machine area(count: u32, size: u32) -> u32
requires count <= 1000u32 && size <= 1000u32
ensures result <= 1000000u32
{
    count * size
}

machine chain(a: u64, b: u64, c: u64, d: u64) -> u64
requires a < b && b <= c && c < d
ensures a < d && a != d
{
    a
}

machine split(x: u64) -> u64
requires x == 1u64 || x == 2u64 || x == 3u64
ensures result <= 10u64
{
    x + 7u64
}

public machine main() {
    let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _b: u8 = get(@bytes[..], 1u64, 3u64);
    let _a: u32 = area(10u32, 20u32);
    let _c: u64 = chain(1u64, 2u64, 3u64, 4u64);
    let _s: u64 = split(2u64);
}
";
    let scratch_directory = stage_floor_project("floor-pass", source, &[], "", "");
    let (output, console) = run_omega_with_library(
        scratch_directory.path(),
        &["--check", "--floor-only", "main.omg"],
    );
    assert!(output.status.success(), "{console}");
}

#[test]
fn unproved_order_goal_reports_counterexample_under_floor_only() {
    let source = "\
machine bad_get(items: @[u8], i: u64, n: u64) -> u8
requires i <= n && n <= items.length
{
    items[i]
}

public machine main() {
    let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _b: u8 = bad_get(@bytes[..], 1u64, 3u64);
}
";
    let scratch_directory = stage_floor_project("counterexample", source, &[], "", "");
    let (output, console) = run_omega_with_library(
        scratch_directory.path(),
        &["--check", "--floor-only", "main.omg"],
    );
    assert_eq!(output.status.code(), Some(1), "{console}");
    assert!(
        console.contains("does not follow from the premises in scope")
            && console.contains("counterexample:"),
        "{console}"
    );
}

#[test]
fn beyond_floor_obligation_passes_default_check_and_rejects_under_floor_only() {
    let source = "\
machine cancel_addend(a: u64, b: u64) -> u64
requires a <= 1000u64 && b <= 1000u64
ensures result == a
{
    (a + b) - b
}

public machine main() {
    let _r: u64 = cancel_addend(3u64, 4u64);
}
";
    let scratch_directory = stage_floor_project("beyond-floor", source, &[], "", "");
    let (default_output, default_console) =
        run_omega_with_library(scratch_directory.path(), &["--check", "main.omg"]);
    let (floor_output, floor_console) = run_omega_with_library(
        scratch_directory.path(),
        &["--check", "--floor-only", "main.omg"],
    );
    assert!(default_output.status.success(), "{default_console}");
    assert_eq!(floor_output.status.code(), Some(1), "{floor_console}");
    assert!(
        floor_console.contains("beyond the required automatic discharge floor"),
        "{floor_console}"
    );
    assert!(
        floor_console.contains("main.omg"),
        "diagnostic must report source location: {floor_console}"
    );
}

#[test]
fn synchronization_floor_passes_and_deadlocks_reject_under_default_and_floor_only() {
    let base_source = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

public UncontendedWaitWake satisfies |synchronization|::AtomicParking {
    machine wait(
        word: @AtomicU64,
        expected: u64
    ) -> |wait_wake|::WaitOutcome
        reaches |wait_wake|::WaitWake
        blocks? {
        |wait_wake|::WaitOutcome::Woken
    }

    machine wake_one(
        word: @AtomicU64
    ) -> |wait_wake|::WakeCount
        reaches |wait_wake|::WaitWake {
        |wait_wake|::WakeCount::Known { count: 0u64 }
    }

    machine acquisition_progress() -> |synchronization|::SynchronizationAcquisition
        reaches none {
        |synchronization|::SynchronizationAcquisition {}
    }
}

data LockOp = machine(lock: @|synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
    reaches |wait_wake|::WaitWake
    blocks?;

machine take_and_drop<'s>(
    lock: @'s |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake
    blocks?
{
    let guard: |synchronization|::Guard<'s, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
}

machine nested<'s>(
    first: @'s |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>,
    second: @'s |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake
    blocks?
{
    let outer: |synchronization|::Guard<'s, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(first);
    let inner: |synchronization|::Guard<'s, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(second);
    |synchronization|::release::<u64>(move inner);
    |synchronization|::release::<u64>(move outer);
}

machine sequential<'s>(
    lock: @'s |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake
    blocks?
{
    let g1: |synchronization|::Guard<'s, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move g1);
    let g2: |synchronization|::Guard<'s, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move g2);
}

public machine main()
    reaches |wait_wake|::WaitWake
    blocks?
{
    let a: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> =
        |synchronization|::new_lock::<u64>(0u64);
    let b: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> =
        |synchronization|::new_lock::<u64>(0u64);
    BODY
}
"#;

    let mut provider_statements =
        String::from("    Build::accept_boundary::<|app|::UncontendedWaitWake>(builder);\n");
    for target_name in build_manifest::ALL_HOSTED_TARGETS {
        provider_statements.push_str(&format!(
            "    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, {target_name});\n"
        ));
    }

    for (label, body, expect_success) in [
        (
            "sync-floor-pass",
            "blocks? nested(@a, @b);\n    blocks? sequential(@a);",
            true,
        ),
        ("sync-floor-alias", "blocks? nested(@a, @a);", false),
        (
            "sync-floor-callback",
            "let cb: LockOp = take_and_drop;\n    let held: |synchronization|::Guard<'_, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(@a);\n    blocks? invoke cb(@a);\n    |synchronization|::release::<u64>(move held);",
            false,
        ),
    ] {
        let scratch_directory = stage_floor_project(
            label,
            &base_source.replace("BODY", body),
            &[],
            "use {omega}/language/core/concurrency/synchronization.omg;",
            &provider_statements,
        );
        for arguments in [
            &["--check", "main.omg"][..],
            &["--check", "--floor-only", "main.omg"][..],
        ] {
            let (output, console) = run_omega_with_library(scratch_directory.path(), arguments);
            if expect_success {
                assert!(output.status.success(), "{label} {arguments:?}: {console}");
            } else {
                assert_eq!(
                    output.status.code(),
                    Some(1),
                    "{label} {arguments:?}: {console}"
                );
            }
        }
    }
}

#[test]
fn wide_signed_division_rejects_only_the_overflowing_dividend() {
    let successor =
        "-115792089237316195423570985008687907853269984665640564039457584007913129639935i257";
    let minimum =
        "-115792089237316195423570985008687907853269984665640564039457584007913129639936i257";
    let division_program = |dividend| {
        format!(
            "machine divide(x: i257) -> i257 requires x == {dividend} {{ x / -1i257 }}\nmachine main() {{ _ = divide({dividend}); }}"
        )
    };
    let scratch_directory = stage_floor_project(
        "wide-signed-division",
        &division_program(successor),
        &[],
        "",
        "",
    );
    let (valid, valid_console) = run_omega_with_library(
        scratch_directory.path(),
        &["--check", "--floor-only", "main.omg"],
    );
    std::fs::write(
        scratch_directory.path().join("main.omg"),
        division_program(minimum),
    )
    .unwrap();
    let (invalid, invalid_console) = run_omega_with_library(
        scratch_directory.path(),
        &["--check", "--floor-only", "main.omg"],
    );
    assert!(valid.status.success(), "{valid_console}");
    assert_eq!(invalid.status.code(), Some(1), "{invalid_console}");
    assert!(
        invalid_console.contains("partial exact division in machine `divide`"),
        "{invalid_console}"
    );
}
