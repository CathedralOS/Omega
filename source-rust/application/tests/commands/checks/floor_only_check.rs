// Verifies `omega --check --floor-only` conformance, counterexample reporting, beyond-floor rejections, and synchronization-floor checks (`wiki/spec/build/command_line.md#checker-conformance`).

use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

fn write_project(test: &str, main_source: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("omega-floor-only-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let build_source = "\
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"floor_check\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";
    std::fs::write(directory.join("build.omg"), build_source).unwrap();
    std::fs::write(directory.join("main.omg"), main_source).unwrap();
    directory
}

fn run_omega(directory: &PathBuf, arguments: &[&str]) -> (Output, String) {
    let library_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("source/library");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .current_dir(directory)
        .env("OMEGA_LIBRARY_ROOT", library_root)
        .stdin(Stdio::null())
        .output()
        .expect("omega binary runs");
    let console = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    (output, console)
}

#[test]
fn floor_only_without_check_is_a_usage_error() {
    let directory = write_project("usage", "public machine main() {}");
    let (output, console) = run_omega(&directory, &["--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
    assert_eq!(output.status.code(), Some(64), "{console}");
    assert!(
        console.contains("--floor-only requires --check"),
        "{console}"
    );
}

#[test]
fn checked_resource_operations_do_not_require_crash_permissions() {
    let source = include_str!("../../fixtures/resources/positive/no_crash_permissions/main.omg");
    let directory = write_project("resource-effects", source);
    let build_source = "\
use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"floor_check\" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: \"allocation\" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";
    std::fs::write(directory.join("build.omg"), build_source).unwrap();
    for arguments in [
        &["--check", "build.omg"][..],
        &["--check", "--floor-only", "build.omg"][..],
    ] {
        let (output, report) = run_omega(&directory, arguments);
        assert!(output.status.success(), "{report}");
    }

    // Direct allocation has no rejection outcome. Its provider can still crash.
    let direct = source
        .replace(
            "|allocator|::AllocationOutcome<|allocator|::Allocation",
            "|allocator|::Allocation",
        )
        .replace("ExplicitRelease>>", "ExplicitRelease>")
        .replace("::try_allocate(", "::allocate(");
    std::fs::write(directory.join("main.omg"), direct).unwrap();
    let (output, report) = run_omega(&directory, &["--check", "build.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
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
    let directory = write_project("floor-pass", source);
    let (output, console) = run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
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
    let directory = write_project("counterexample", source);
    let (output, console) = run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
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
    let directory = write_project("beyond-floor", source);
    let (default_output, default_console) = run_omega(&directory, &["--check", "main.omg"]);
    let (floor_output, floor_console) =
        run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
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
    let base = r#"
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

    let write_sync = |test: &str, main_source: &str| {
        let directory = write_project(test, main_source);
        let build_source = "\
use {omega}/language/core/concurrency/synchronization.omg;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"floor_check\" };
    Build::accept_boundary::<|app|::UncontendedWaitWake>(builder);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, linux_x86_64);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, linux_arm64);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, macos_arm64);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, macos_x86_64);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, windows_x86_64);
    Build::select_provider::<|synchronization|::AtomicParking, |app|::UncontendedWaitWake>(builder, windows_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";
        std::fs::write(directory.join("build.omg"), build_source).unwrap();
        directory
    };

    // 1. Valid in-fragment synchronization (distinct nested guards + sequential guards)
    //    must pass under both default `--check` and `--check --floor-only`.
    let valid = base.replace(
        "BODY",
        "blocks? nested(@a, @b);\n    blocks? sequential(@a);",
    );
    let directory = write_sync("sync-floor-pass", &valid);
    let (default_output, default_console) = run_omega(&directory, &["--check", "main.omg"]);
    let (floor_output, floor_console) =
        run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
    assert!(default_output.status.success(), "{default_console}");
    assert!(floor_output.status.success(), "{floor_console}");

    // 2. Aliased guard reentry (`nested(@a, @a)`) must reject under both modes.
    let aliased = base.replace("BODY", "blocks? nested(@a, @a);");
    let directory = write_sync("sync-floor-alias", &aliased);
    let (default_output, default_console) = run_omega(&directory, &["--check", "main.omg"]);
    let (floor_output, floor_console) =
        run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
    assert_eq!(default_output.status.code(), Some(1), "{default_console}");
    assert_eq!(floor_output.status.code(), Some(1), "{floor_console}");

    // 3. Callback reentry while holding a live guard must reject under both modes.
    let callback_reentry = base.replace(
        "BODY",
        "let cb: LockOp = take_and_drop;\n    let held: |synchronization|::Guard<'_, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(@a);\n    blocks? invoke cb(@a);\n    |synchronization|::release::<u64>(move held);",
    );
    let directory = write_sync("sync-floor-callback", &callback_reentry);
    let (default_output, default_console) = run_omega(&directory, &["--check", "main.omg"]);
    let (floor_output, floor_console) =
        run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    let _ = std::fs::remove_dir_all(&directory);
    assert_eq!(default_output.status.code(), Some(1), "{default_console}");
    assert_eq!(floor_output.status.code(), Some(1), "{floor_console}");
}

#[test]
fn wide_signed_division_rejects_only_the_overflowing_dividend() {
    let successor =
        "-115792089237316195423570985008687907853269984665640564039457584007913129639935i257";
    let minimum =
        "-115792089237316195423570985008687907853269984665640564039457584007913129639936i257";
    let program = |dividend| {
        format!(
            "machine divide(x: i257) -> i257 requires x == {dividend} {{ x / -1i257 }}\nmachine main() {{ _ = divide({dividend}); }}"
        )
    };
    let directory = write_project("wide-signed-division", &program(successor));
    let (valid, valid_console) = run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    std::fs::write(directory.join("main.omg"), program(minimum)).unwrap();
    let (invalid, invalid_console) =
        run_omega(&directory, &["--check", "--floor-only", "main.omg"]);
    std::fs::remove_dir_all(&directory).unwrap();
    assert!(valid.status.success(), "{valid_console}");
    assert_eq!(invalid.status.code(), Some(1), "{invalid_console}");
    assert!(
        invalid_console.contains("partial exact division in machine `divide`"),
        "{invalid_console}"
    );
}
