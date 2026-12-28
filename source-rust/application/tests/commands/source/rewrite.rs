// We test `omega source rewrite` across redundant-terminates, effect-clause,
// call-marker, and invokes rules, `--check` dry runs, and distinct error exit codes.

#[path = "../../support/project.rs"]
mod project;

use omega_source::RewriteRule;
use std::fs;
use std::path::Path;
use std::process::Command;

fn assert_rewrite_check_clean_and_valid(working_directory: &Path, rules: &[&str]) {
    let mut check_arguments = vec!["source", "rewrite"];
    check_arguments.extend_from_slice(rules);
    check_arguments.extend(["--check", "main.omg"]);
    project::assert_omega_succeeds(working_directory, &check_arguments);
    project::assert_omega_succeeds(working_directory, &["--check", "main.omg"]);
}

fn apply_rewrite_and_read(working_directory: &Path, rules: &[&str]) -> String {
    let mut arguments = vec!["source", "rewrite"];
    arguments.extend_from_slice(rules);
    arguments.push("main.omg");
    project::assert_omega_succeeds(working_directory, &arguments);
    fs::read_to_string(working_directory.join("main.omg")).unwrap()
}

#[test]
fn rewrite_help_and_errors_list_every_registered_rule_in_order() {
    let hosted_cli = std::env::var_os("OMEGA_HOSTED_CLI").map(std::path::PathBuf::from);
    for binary_path in
        std::iter::once(Path::new(env!("CARGO_BIN_EXE_omega"))).chain(hosted_cli.as_deref())
    {
        let invoke = |options: &[&str]| {
            Command::new(binary_path)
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
    let scratch_directory = project::stage("source-rewrite-terminates", &[("main.omg", original)]);
    project::assert_omega_succeeds(scratch_directory.path(), &["--check", "main.omg"]);

    // `--check` reports proposed edits, exits 1, and leaves the file untouched.
    let check_before = project::omega(
        scratch_directory.path(),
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
        "expected exit 1 on --check with edits:\n{}",
        project::combined_output(&check_before)
    );
    let check_stdout = String::from_utf8_lossy(&check_before.stdout);
    for expected_fragment in ["redundant-terminates", "`leaf`", "`wrapper`"] {
        assert!(check_stdout.contains(expected_fragment), "{check_stdout}");
    }
    assert_eq!(
        fs::read_to_string(scratch_directory.path().join("main.omg")).unwrap(),
        original
    );

    let updated = apply_rewrite_and_read(scratch_directory.path(), &["redundant-terminates"]);
    assert!(updated.contains("// Keep leading comment"), "{updated}");
    let leaf_section = &updated[..updated.find("machine spin").unwrap()];
    assert!(!leaf_section.contains("terminates?"), "{leaf_section}");
    assert_eq!(updated.matches("terminates?").count(), 4, "{updated}");
    assert_rewrite_check_clean_and_valid(scratch_directory.path(), &["redundant-terminates"]);
}

#[test]
fn call_markers_follow_the_checked_call_when_two_files_use_the_same_name() {
    let root_source = "\
use other.omg as other;

machine main() blocks? suspends? {
    let first: u64 = suspends? blocks? read_count();
    let second: u64 = suspends? |other|::read();
}
machine read_count() -> u64 blocks? { 10u64 }
";
    let imported_source = "\
public machine read() -> u64 suspends? {
    suspends? blocks? read_count()
}
machine read_count() -> u64 suspends? { 20u64 }
";
    let scratch_directory = project::stage(
        "source-rewrite-same-name",
        &[("main.omg", root_source), ("other.omg", imported_source)],
    );
    let updated_root =
        apply_rewrite_and_read(scratch_directory.path(), &["redundant-call-markers"]);
    assert_eq!(
        updated_root,
        root_source.replace("suspends? blocks? read_count", "blocks? read_count"),
    );
    assert_eq!(
        fs::read_to_string(scratch_directory.path().join("other.omg")).unwrap(),
        imported_source.replace("suspends? blocks? read_count", "suspends? read_count"),
    );
}

#[test]
fn call_markers_follow_the_clauses_that_remain_after_rewriting() {
    let original = "\
machine main() blocks? suspends? {
    let first: u64 = suspends? blocks? read_count();
    let second: u64 = suspends? blocks? fetch_count();
}
machine read_count() -> u64 blocks? { 10u64 }
machine fetch_count() -> u64 suspends? { 20u64 }
";
    let scratch_directory = project::stage("source-rewrite-waiting", &[("main.omg", original)]);
    let expected = original
        .replace("suspends? blocks? read_count", "blocks? read_count")
        .replace("suspends? blocks? fetch_count", "suspends? fetch_count");
    assert_eq!(
        apply_rewrite_and_read(scratch_directory.path(), &["redundant-call-markers"]),
        expected
    );
    assert_eq!(
        apply_rewrite_and_read(scratch_directory.path(), &["redundant-call-markers"]),
        expected
    );
    assert_eq!(
        apply_rewrite_and_read(
            scratch_directory.path(),
            &["redundant-call-markers", "redundant-effect-clauses"]
        ),
        expected.replace("suspends? ", "").replace("blocks? ", "")
    );
}

#[test]
fn protected_wait_propagates_through_private_callers() {
    let original = "\
public machine read_count() -> u64 blocks? { 10u64 }
machine forward() -> u64 blocks? { suspends? blocks? read_count() }
machine main() blocks? {
    let count: u64 = suspends? blocks? forward();
}
";
    let scratch_directory =
        project::stage("source-rewrite-published-wait", &[("main.omg", original)]);
    assert_eq!(
        apply_rewrite_and_read(
            scratch_directory.path(),
            &["redundant-call-markers", "redundant-effect-clauses"]
        ),
        original.replace("suspends? ", "")
    );
}

#[test]
fn redundant_effect_clauses_and_call_markers_strip_unused_opt_outs_and_keep_reaches() {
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
    let scratch_directory = project::stage("source-rewrite-effects", &[("main.omg", original)]);
    project::assert_omega_succeeds(scratch_directory.path(), &["--check", "main.omg"]);

    let rules = ["redundant-effect-clauses", "redundant-call-markers"];
    let updated = apply_rewrite_and_read(scratch_directory.path(), &rules);
    assert!(updated.contains("// Helper comment"), "{updated}");
    assert!(updated.contains("reaches none"), "{updated}");

    let trap_start = updated.find("machine trapping_helper").unwrap();
    let caller_start = updated.find("machine caller").unwrap();
    let main_start = updated.find("machine main").unwrap();
    let clean_section = &updated[..trap_start];
    assert!(
        !clean_section.contains("crashes?")
            && !clean_section.contains("blocks?")
            && !clean_section.contains("suspends?"),
        "{clean_section}"
    );
    assert!(
        updated[trap_start..caller_start].contains("crashes? Trap"),
        "{}",
        &updated[trap_start..caller_start]
    );
    let caller_section = &updated[caller_start..main_start];
    assert!(
        !caller_section.contains("crashes?")
            && !caller_section.contains("blocks?")
            && !caller_section.contains("suspends?")
            && caller_section.contains("clean_helper(x)"),
        "{caller_section}"
    );
    assert_rewrite_check_clean_and_valid(scratch_directory.path(), &rules);
}

#[test]
fn invalid_usage_analysis_failure_and_pending_journal_report_distinct_exit_statuses() {
    let invalid = "machine main() -> u64 { true }\n";
    let scratch_directory = project::stage("source-rewrite-errors", &[("main.omg", invalid)]);
    let main_path = scratch_directory.path().join("main.omg");

    let unknown = project::omega(
        scratch_directory.path(),
        &["source", "rewrite", "not-a-rule", "main.omg"],
    );
    assert_eq!(unknown.status.code(), Some(2), "{unknown:?}");

    let bad_check = project::omega(
        scratch_directory.path(),
        &[
            "source",
            "rewrite",
            "redundant-terminates",
            "--check",
            "main.omg",
        ],
    );
    let exit_code = bad_check.status.code().unwrap_or(0);
    assert!(
        exit_code > 2,
        "analysis failure exit code ({exit_code}) must be distinct from 0/1/2:\n{}",
        String::from_utf8_lossy(&bad_check.stderr)
    );
    assert_eq!(fs::read_to_string(&main_path).unwrap(), invalid);

    fs::write(
        &main_path,
        "machine f() -> u64 terminates? { 1u64 }\nmachine main() { let _x: u64 = f(); }\n",
    )
    .unwrap();
    fs::create_dir_all(scratch_directory.path().join(".omega-rewrite-recovery")).unwrap();
    let blocked = project::omega(
        scratch_directory.path(),
        &["source", "rewrite", "redundant-terminates", "main.omg"],
    );
    assert!(blocked.status.code().unwrap_or(0) > 2, "{blocked:?}");
    let blocked_stderr = String::from_utf8_lossy(&blocked.stderr);
    assert!(
        blocked_stderr.contains("recovery journal"),
        "{blocked_stderr}"
    );
}

#[test]
fn redundant_invokes_strips_unused_handler_clause_and_keeps_live_handler() {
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
    let scratch_directory = project::stage("source-rewrite-invokes", &[("main.omg", original)]);
    project::assert_omega_succeeds(scratch_directory.path(), &["--check", "main.omg"]);
    let updated = apply_rewrite_and_read(scratch_directory.path(), &["redundant-invokes"]);

    let unused_start = updated.find("machine unused_cb").unwrap();
    let used_start = updated.find("machine used_cb").unwrap();
    assert!(
        !updated[unused_start..used_start].contains("invokes cb"),
        "{}",
        &updated[unused_start..used_start]
    );
    assert!(
        updated[used_start..].contains("invokes cb"),
        "{}",
        &updated[used_start..]
    );
    project::assert_omega_succeeds(scratch_directory.path(), &["--check", "main.omg"]);
}

#[test]
fn rewrite_rejects_terminal_match_before_planning_or_writing() {
    let source = "machine choose(flag: bool8) -> u32 terminates? { match flag { true -> 1, _ -> 2 } }\n\
         machine main() { let _choice: u32 = choose(true); }\n";
    let scratch_directory = project::stage("rewrite-invalid-dispatch", &[("main.omg", source)]);
    let hosted_cli = std::env::var_os("OMEGA_HOSTED_CLI").map(std::path::PathBuf::from);
    for binary_path in
        std::iter::once(Path::new(env!("CARGO_BIN_EXE_omega"))).chain(hosted_cli.as_deref())
    {
        let output = Command::new(binary_path)
            .current_dir(scratch_directory.path())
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
        assert_eq!(
            fs::read_to_string(scratch_directory.path().join("main.omg")).unwrap(),
            source
        );
    }
}
