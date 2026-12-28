// We test `omega source rewrite` across redundant-terminates, effect-clause,
// call-marker, and invokes rules, `--check` dry runs, and distinct error exit codes.

use omega_source::RewriteRule;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .current_dir(working_directory)
        .output()
        .expect("spawn omega")
}

#[test]
fn rewrite_help_and_errors_list_every_registered_rule_in_order() {
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI").map(std::path::PathBuf::from);
    for binary in std::iter::once(Path::new(env!("CARGO_BIN_EXE_omega"))).chain(hosted.as_deref()) {
        let invoke = |options: &[&str]| {
            Command::new(binary)
                .args(["source", "rewrite"])
                .args(options)
                .output()
                .expect("run source rewrite")
        };
        let help = invoke(&["--help"]);
        assert!(help.status.success() && help.stderr.is_empty(), "{help:?}");
        let usage = String::from_utf8(help.stdout).unwrap();
        let mut lines = usage.lines();
        assert_eq!(
            lines.next(),
            Some(
                "usage: omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>"
            )
        );
        assert_eq!(lines.next(), Some(""));
        assert_eq!(lines.next(), Some("Registered rules:"));
        for rule in RewriteRule::ALL {
            let row = format!("  {} - {}", rule.name(), rule.description());
            assert_eq!(lines.next(), Some(row.as_str()));
        }
        assert_eq!(lines.next(), None);
        for (options, reason) in [
            (&[][..], ""),
            (&["unknown", "main.omg"], "unknown rewrite rule `unknown`\n"),
            (
                &["terminal-match", "main.omg"],
                "unknown rewrite rule `terminal-match`\n",
            ),
            (
                &["redundant-invokes", "redundant-invokes", "main.omg"],
                "duplicate rewrite rule `redundant-invokes`\n",
            ),
        ] {
            let error = invoke(options);
            assert_eq!(error.status.code(), Some(2), "{error:?}");
            assert!(error.stdout.is_empty());
            assert_eq!(
                String::from_utf8_lossy(&error.stderr),
                format!("{reason}{usage}")
            );
        }
    }
}

#[test]
fn redundant_terminates_strips_private_terminating_and_preserves_cyclic_callees_and_public() {
    let directory = TemporaryDirectory::create("source-rewrite-terminates", false).unwrap();
    let main_path = directory.path().join("main.omg");
    let original = "\
// Keep leading comment
machine leaf(
    x: u64
) -> u64
    terminates?
{
    x
}

machine wrapper(
    x: u64
) -> u64
    terminates?
{
    leaf(x)
}

machine spin(
    n: u64
) -> u64
    terminates?
{
    transition n == 0u64 {
        true -> 0u64,
        _ -> spin(n)
    }
}

machine calls_spin(
    n: u64
) -> u64
    terminates?
{
    spin(n)
}

public machine exported(
    x: u64
) -> u64
    terminates?
{
    x
}

machine main()
    terminates?
{
    let a: u64 = wrapper(1u64);
    let _b: u64 = exported(a);
    let _c: u64 = calls_spin(0u64);
}
";
    fs::write(&main_path, original).unwrap();

    // Baseline program checks cleanly.
    let baseline = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        baseline.status.success(),
        "baseline failed: {}",
        String::from_utf8_lossy(&baseline.stderr)
    );

    // `--check` reports proposed edits, exits 1, and leaves file untouched.
    let check_before = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-terminates",
            "--check",
            "main.omg",
        ],
    );
    assert_eq!(
        check_before.status.code(),
        Some(1),
        "expected exit 1 on --check with edits:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_before.stdout),
        String::from_utf8_lossy(&check_before.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_before.stdout);
    assert!(
        check_stdout.contains("redundant-terminates"),
        "{check_stdout}"
    );
    assert!(check_stdout.contains("`leaf`"), "{check_stdout}");
    assert!(check_stdout.contains("`wrapper`"), "{check_stdout}");
    assert_eq!(fs::read_to_string(&main_path).unwrap(), original);

    // Applying the rewrite strips `terminates?` from `leaf` and `wrapper`,
    // while preserving `spin`, `calls_spin`, `exported`, and `main`.
    let applied = run_omega(
        directory.path(),
        &["source", "rewrite", "redundant-terminates", "main.omg"],
    );
    assert!(
        applied.status.success(),
        "rewrite apply failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&applied.stdout),
        String::from_utf8_lossy(&applied.stderr)
    );
    let updated = fs::read_to_string(&main_path).unwrap();
    assert!(updated.contains("// Keep leading comment"), "{updated}");

    // `leaf` and `wrapper` lost `terminates?`.
    let leaf_section = &updated[..updated.find("machine spin").unwrap()];
    assert!(
        !leaf_section.contains("terminates?"),
        "expected leaf and wrapper to drop terminates?:\n{leaf_section}"
    );
    // `spin`, `calls_spin`, `exported`, and `main` kept `terminates?` (4 remaining).
    assert_eq!(
        updated.matches("terminates?").count(),
        4,
        "expected spin, calls_spin, exported, and main to keep terminates?:\n{updated}"
    );

    // Subsequent `--check` is clean (exit 0) and `omega --check` passes.
    let check_after = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-terminates",
            "--check",
            "main.omg",
        ],
    );
    assert!(
        check_after.status.success(),
        "expected clean --check after apply:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_after.stdout),
        String::from_utf8_lossy(&check_after.stderr)
    );
    let recheck = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        recheck.status.success(),
        "recheck failed:\n{}",
        String::from_utf8_lossy(&recheck.stderr)
    );
}

#[test]
fn call_markers_follow_the_checked_call_when_two_files_use_the_same_name() {
    let directory = TemporaryDirectory::create("source-rewrite-same-name", false).unwrap();
    let main_path = directory.path().join("main.omg");
    let other = directory.path().join("other.omg");
    let root = "\
use other.omg as other;

machine main() blocks? suspends? {
    let first: u64 = suspends? blocks? read_count();
    let second: u64 = suspends? |other|::read();
}
machine read_count() -> u64 blocks? { 10u64 }
";
    let imported = "\
public machine read() -> u64 suspends? {
    suspends? blocks? read_count()
}
machine read_count() -> u64 suspends? { 20u64 }
";
    fs::write(&main_path, root).unwrap();
    fs::write(&other, imported).unwrap();
    let applied = run_omega(
        directory.path(),
        &["source", "rewrite", "redundant-call-markers", "main.omg"],
    );
    assert!(applied.status.success(), "{applied:?}");
    assert_eq!(
        fs::read_to_string(main_path).unwrap(),
        root.replace("suspends? blocks? read_count", "blocks? read_count"),
    );
    assert_eq!(
        fs::read_to_string(other).unwrap(),
        imported.replace("suspends? blocks? read_count", "suspends? read_count"),
    );
}

#[test]
fn call_markers_follow_the_clauses_that_remain_after_rewriting() {
    let directory = TemporaryDirectory::create("source-rewrite-waiting", false).unwrap();
    let path = directory.path().join("main.omg");
    // The caller precedes both callees. Each published contract still requires one axis.
    let original = "\
machine main() blocks? suspends? {
    let first: u64 = suspends? blocks? read_count();
    let second: u64 = suspends? blocks? fetch_count();
}
machine read_count() -> u64 blocks? { 10u64 }
machine fetch_count() -> u64 suspends? { 20u64 }
";
    fs::write(&path, original).unwrap();
    let arguments = ["source", "rewrite", "redundant-call-markers", "main.omg"];
    let applied = run_omega(directory.path(), &arguments);
    assert!(applied.status.success(), "{applied:?}");
    let expected = original
        .replace("suspends? blocks? read_count", "blocks? read_count")
        .replace("suspends? blocks? fetch_count", "suspends? fetch_count");
    assert_eq!(fs::read_to_string(&path).unwrap(), expected);

    let repeated = run_omega(directory.path(), &arguments);
    assert!(repeated.status.success(), "{repeated:?}");
    assert_eq!(fs::read_to_string(&path).unwrap(), expected);

    let combined = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-call-markers",
            "redundant-effect-clauses",
            "main.omg",
        ],
    );
    assert!(combined.status.success(), "{combined:?}");
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        expected.replace("suspends? ", "").replace("blocks? ", "")
    );
}

#[test]
fn protected_wait_propagates_through_private_callers() {
    let directory = TemporaryDirectory::create("source-rewrite-published-wait", false).unwrap();
    let path = directory.path().join("main.omg");
    let original = "\
public machine read_count() -> u64 blocks? { 10u64 }
machine forward() -> u64 blocks? { suspends? blocks? read_count() }
machine main() blocks? {
    let count: u64 = suspends? blocks? forward();
}
";
    fs::write(&path, original).unwrap();
    let applied = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-call-markers",
            "redundant-effect-clauses",
            "main.omg",
        ],
    );
    assert!(applied.status.success(), "{applied:?}");
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        original.replace("suspends? ", "")
    );
}

#[test]
fn redundant_effect_clauses_and_call_markers_strip_unused_opt_outs_and_keep_reaches() {
    let directory = TemporaryDirectory::create("source-rewrite-effects", false).unwrap();
    let main_path = directory.path().join("main.omg");
    let original = "\
// Helper comment
machine clean_helper(
    x: u64
) -> u64
    reaches none
    crashes? Trap
    blocks?
    suspends?
{
    x
}

machine trapping_helper(
    a: u64,
    b: u64
) -> u64
    crashes? Trap
{
    transition b == 0u64 {
        true -> { crash Trap; },
        _ -> a
    }
}

machine caller(
    x: u64
) -> u64
    crashes? Trap
    blocks?
    suspends?
{
    suspends? blocks? clean_helper(x)
}

machine main()
    crashes? Trap
    blocks?
    suspends?
{
    let v: u64 = suspends? blocks? caller(10u64);
    let _r: u64 = trapping_helper(v, 2u64);
}
";
    fs::write(&main_path, original).unwrap();

    let baseline = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        baseline.status.success(),
        "baseline failed:\n{}",
        String::from_utf8_lossy(&baseline.stderr)
    );

    let applied = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-effect-clauses",
            "redundant-call-markers",
            "main.omg",
        ],
    );
    assert!(
        applied.status.success(),
        "rewrite apply failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&applied.stdout),
        String::from_utf8_lossy(&applied.stderr)
    );
    let updated = fs::read_to_string(&main_path).unwrap();

    // `reaches none` and comments are preserved.
    assert!(updated.contains("// Helper comment"), "{updated}");
    assert!(updated.contains("reaches none"), "{updated}");

    // `clean_helper` dropped `crashes? Trap`, `blocks?`, `suspends?`.
    let clean_section = &updated[..updated.find("machine trapping_helper").unwrap()];
    assert!(!clean_section.contains("crashes?"), "{clean_section}");
    assert!(!clean_section.contains("blocks?"), "{clean_section}");
    assert!(!clean_section.contains("suspends?"), "{clean_section}");

    // `trapping_helper` kept `crashes? Trap`.
    let trap_start = updated.find("machine trapping_helper").unwrap();
    let caller_start = updated.find("machine caller").unwrap();
    assert!(
        updated[trap_start..caller_start].contains("crashes? Trap"),
        "trapping_helper must keep crashes? Trap:\n{}",
        &updated[trap_start..caller_start]
    );

    // `caller` dropped redundant `crashes? Trap`/`blocks?`/`suspends?` header clauses and call markers.
    let main_start = updated.find("machine main").unwrap();
    let caller_section = &updated[caller_start..main_start];
    assert!(
        !caller_section.contains("crashes?")
            && !caller_section.contains("blocks?")
            && !caller_section.contains("suspends?"),
        "caller should strip redundant markers and clauses:\n{caller_section}"
    );
    assert!(
        caller_section.contains("clean_helper(x)"),
        "{caller_section}"
    );

    // Re-running `--check` is clean and `omega --check` passes.
    let check_after = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-effect-clauses",
            "redundant-call-markers",
            "--check",
            "main.omg",
        ],
    );
    assert!(
        check_after.status.success(),
        "expected clean --check after rewrite:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_after.stdout),
        String::from_utf8_lossy(&check_after.stderr)
    );
    let recheck = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        recheck.status.success(),
        "recheck failed:\n{}",
        String::from_utf8_lossy(&recheck.stderr)
    );
}

#[test]
fn invalid_usage_analysis_failure_and_pending_journal_report_distinct_exit_statuses() {
    let directory = TemporaryDirectory::create("source-rewrite-errors", false).unwrap();
    let main_path = directory.path().join("main.omg");
    let invalid = "machine main() -> u64 { true }\n";
    fs::write(&main_path, invalid).unwrap();

    // Unknown rule -> usage error exit 2.
    let unknown = run_omega(
        directory.path(),
        &["source", "rewrite", "not-a-rule", "main.omg"],
    );
    assert_eq!(unknown.status.code(), Some(2), "{unknown:?}");

    // Baseline check failure -> distinct nonzero exit (NOT 0, 1, or 2), writes nothing.
    let bad_check = run_omega(
        directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-terminates",
            "--check",
            "main.omg",
        ],
    );
    let code = bad_check.status.code().unwrap_or(0);
    assert!(
        code > 2,
        "analysis failure exit code ({code}) must be distinct from 0/1/2:\n{}",
        String::from_utf8_lossy(&bad_check.stderr)
    );
    assert_eq!(fs::read_to_string(&main_path).unwrap(), invalid);

    // Pending recovery journal blocks non-check rewrites with distinct failure code.
    fs::write(
        &main_path,
        "machine f() -> u64 terminates? { 1u64 }\nmachine main() { let _x: u64 = f(); }\n",
    )
    .unwrap();
    fs::create_dir_all(directory.path().join(".omega-rewrite-recovery")).unwrap();
    let blocked = run_omega(
        directory.path(),
        &["source", "rewrite", "redundant-terminates", "main.omg"],
    );
    let blocked_code = blocked.status.code().unwrap_or(0);
    assert!(blocked_code > 2, "{blocked:?}");
    assert!(
        String::from_utf8_lossy(&blocked.stderr).contains("recovery journal"),
        "{}",
        String::from_utf8_lossy(&blocked.stderr)
    );
}

#[test]
fn redundant_invokes_strips_unused_handler_clause_and_keeps_live_handler() {
    let directory = TemporaryDirectory::create("source-rewrite-invokes", false).unwrap();
    let main_path = directory.path().join("main.omg");
    let original = "\
data Callback = machine(v: u64) -> u64 reaches none;

machine bump(
    x: u64
) -> u64
    reaches none
{
    x
}

machine unused_cb(
    cb: Callback,
    x: u64
) -> u64
    reaches none
    invokes cb
{
    x
}

machine used_cb(
    cb: Callback,
    x: u64
) -> u64
    reaches none
    invokes cb
{
    invoke cb(x)
}

machine main()
    reaches none
{
    let a: u64 = unused_cb(bump, 1u64);
    let _b: u64 = used_cb(bump, a);
}
";
    fs::write(&main_path, original).unwrap();

    let baseline = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        baseline.status.success(),
        "baseline failed:\n{}",
        String::from_utf8_lossy(&baseline.stderr)
    );

    let applied = run_omega(
        directory.path(),
        &["source", "rewrite", "redundant-invokes", "main.omg"],
    );
    assert!(
        applied.status.success(),
        "rewrite apply failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&applied.stdout),
        String::from_utf8_lossy(&applied.stderr)
    );
    let updated = fs::read_to_string(&main_path).unwrap();

    let unused_start = updated.find("machine unused_cb").unwrap();
    let used_start = updated.find("machine used_cb").unwrap();
    assert!(
        !updated[unused_start..used_start].contains("invokes cb"),
        "unused_cb should drop invokes cb:\n{}",
        &updated[unused_start..used_start]
    );
    assert!(
        updated[used_start..].contains("invokes cb"),
        "used_cb must keep invokes cb:\n{}",
        &updated[used_start..]
    );

    let recheck = run_omega(directory.path(), &["--check", "main.omg"]);
    assert!(
        recheck.status.success(),
        "recheck failed:\n{}",
        String::from_utf8_lossy(&recheck.stderr)
    );
}

#[test]
fn rewrite_rejects_terminal_match_before_planning_or_writing() {
    let directory = TemporaryDirectory::create("rewrite-invalid-dispatch", false).unwrap();
    let path = directory.path().join("main.omg");
    let source =
        "machine choose(flag: bool8) -> u32 terminates? { match flag { true -> 1, _ -> 2 } }
machine main() { let _choice: u32 = choose(true); }
";
    fs::write(&path, source).unwrap();
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI").map(std::path::PathBuf::from);
    for binary in std::iter::once(Path::new(env!("CARGO_BIN_EXE_omega"))).chain(hosted.as_deref()) {
        let output = Command::new(binary)
            .current_dir(directory.path())
            .args(["source", "rewrite", "redundant-terminates", "main.omg"])
            .output()
            .expect("run source rewrite");
        assert!(
            output.status.code().is_some_and(|code| code > 2),
            "{output:?}"
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("[terminal-match]"),
            "{output:?}"
        );
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(fs::read_to_string(&path).unwrap(), source);
    }
}
