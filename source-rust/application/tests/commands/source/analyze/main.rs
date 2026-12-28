// This file is the integration-test anchor for `omega source analyze`. We run the
// shipping `omega` binary directly against `tests/fixtures/analyze` with stdin
// closed, sharing `invoke`, `success`, and `analyze` with the `access`, `allocation`,
// `layout`, and `timings` submodules. The tests here cover the cross-cutting CLI
// contract: summary and `--finding` drill-down share one `.omanalysis` wire report
// (without overwriting an existing wire file), `--artifact` analysis uses semantic
// IDs while enforcing `--max-psi-input-bytes`, malformed flags exit 64 before
// compilation, and invalid source reproduces `omega --check` stderr verbatim.

// We intentionally keep this suite focused on CLI behavior, wire round-trips, rule
// thresholds, and stderr counter structure rather than wall-clock speed or internal
// analyzer state. Timing checks assert stage nesting and call counts, never clock
// precision, and unit-level rule tests live in `omega-source`.
mod access;
mod allocation;
mod layout;
mod timings;

use omega_source::analysis::{Evidence, wire::decode};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const RECORD: &str = "layout/run/nested/main.omg";

fn invoke(arguments: &[&str]) -> Output {
    invoke_with(Path::new(env!("CARGO_BIN_EXE_omega")), arguments)
}

fn invoke_with(binary: &Path, arguments: &[&str]) -> Output {
    Command::new(binary)
        .args(arguments)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/analyze"))
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn success(arguments: &[&str]) -> String {
    let output = invoke(arguments);
    assert!(
        output.status.success(),
        "{arguments:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn analyze(fixture: &str, flags: &[&str]) -> String {
    let mut arguments = vec!["source", "analyze", fixture];
    arguments.extend_from_slice(flags);
    success(&arguments)
}

#[test]
fn summary_and_drill_down_share_the_complete_advisory_report() {
    let scratch = TemporaryDirectory::create("source-analysis", false).unwrap();
    let path = scratch.path().join("report.omanalysis");
    let wire = path.to_str().unwrap();
    let summary = analyze(RECORD, &["--summary", "--wire", wire]);
    assert!(
        summary.contains("Structure padding") && !summary.contains("#1"),
        "{summary}"
    );
    let saved = fs::read(&path).unwrap();
    let report = decode(&saved).unwrap();
    assert_eq!(report.findings.len(), 1);
    let finding = &report.findings[0];
    assert!(
        finding
            .location
            .as_ref()
            .is_some_and(|site| site.path.ends_with("main.omg") && site.line > 0),
        "{finding:?}"
    );
    assert!(
        matches!(&finding.evidence,Evidence::Padding(row) if row.size==48 && row.alternative==32)
    );
    let detail = analyze(RECORD, &["--all", "--finding", "1"]);
    assert!(
        detail.contains("#1 layout.padding") && detail.contains(&finding.subject),
        "{detail}"
    );
    let refused = invoke(&["source", "analyze", RECORD, "--wire", wire]);
    assert!(!refused.status.success());
    let message = String::from_utf8(refused.stderr).unwrap();
    assert!(
        message.contains(wire) && message.contains("already exists"),
        "{message}"
    );
    assert_eq!(fs::read(path).unwrap(), saved);
}

#[test]
fn standalone_report_uses_semantic_ids_and_respects_input_limits() {
    let scratch = TemporaryDirectory::create("analysis-standalone", false).unwrap();
    let path = scratch.path().join("record.psi");
    let psi = path.to_str().unwrap();
    success(&["--emit-psi", psi, RECORD]);
    let before = fs::read(&path).unwrap();
    let summary = success(&["source", "analyze", "--artifact", psi]);
    assert!(summary.contains("#1 layout.padding"), "{summary}");
    let detail = success(&["source", "analyze", "--artifact", psi, "--details"]);
    assert!(
        detail.contains("[id ") && detail.contains("Size  48 bytes"),
        "{detail}"
    );
    assert!(
        !invoke(&[
            "source",
            "analyze",
            "--artifact",
            psi,
            "--max-psi-input-bytes",
            "1"
        ])
        .status
        .success()
    );
    assert_eq!(before, fs::read(path).unwrap());
}

#[test]
fn saved_psi_reports_are_create_only_and_leave_no_staging_files() {
    let scratch = TemporaryDirectory::create("saved-psi-reports", false).unwrap();
    let artifact = scratch.path().join("record.psi");
    let psi = artifact.to_str().unwrap();
    success(&["--emit-psi", psi, RECORD]);
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(|path| fs::canonicalize(path).expect("resolve OMEGA_HOSTED_CLI"));
    let reports = scratch.path().join("reports");
    fs::create_dir(&reports).unwrap();
    let occupied = reports.join(".omega-record-stage-0-10");
    fs::write(&occupied, b"unrelated file").unwrap();

    for (command, action, option, prefix) in [
        (
            "source",
            "analyze",
            "--wire",
            "cannot analyze program: cannot save report",
        ),
        (
            "psi",
            "inspect",
            "--emit-observation-profile",
            "cannot inspect Psi observation profile: cannot save observation profile",
        ),
    ] {
        let path = reports.join(".omega-record-stage-0-1");
        let output = path.to_str().unwrap();
        let arguments = [command, action, "--artifact", psi, option, output];
        let mut reference = None;
        for binary in
            std::iter::once(Path::new(env!("CARGO_BIN_EXE_omega"))).chain(hosted.as_deref())
        {
            // Force a partial write, then require an immediate retry to succeed.
            // Ignore SIGXFSZ so the child can handle the write error and clean up.
            #[cfg(all(target_os = "linux", target_env = "gnu"))]
            {
                let partial = Command::new("env")
                    .args(["--ignore-signal=XFSZ", "prlimit", "--fsize=1:1", "--"])
                    .arg(binary)
                    .args(arguments)
                    .stdin(Stdio::null())
                    .output()
                    .unwrap();
                assert_eq!(partial.status.code(), Some(1), "{partial:?}");
                assert!(
                    String::from_utf8_lossy(&partial.stderr).starts_with(prefix),
                    "{partial:?}"
                );
                assert!(!path.try_exists().unwrap());
                assert_eq!(fs::read_dir(&reports).unwrap().count(), 1);
            }
            let saved = invoke_with(binary, &arguments);
            assert!(
                saved.status.success(),
                "{option}: {}",
                String::from_utf8_lossy(&saved.stderr)
            );
            let bytes = fs::read(&path).unwrap();
            assert!(!bytes.is_empty());
            if let Some(expected) = &reference {
                assert_eq!(&bytes, expected, "{option}");
            } else {
                reference = Some(bytes);
            }
            fs::write(&path, b"keep this").unwrap();
            let refused = invoke_with(binary, &arguments);
            assert!(!refused.status.success());
            assert_eq!(
                String::from_utf8_lossy(&refused.stderr).trim_end(),
                format!("{prefix}: {output} already exists")
            );
            assert_eq!(fs::read(&path).unwrap(), b"keep this");
            assert_eq!(fs::read(&occupied).unwrap(), b"unrelated file");
            assert_eq!(fs::read_dir(&reports).unwrap().count(), 2);
            fs::remove_file(&path).unwrap();
        }
    }
}

#[test]
fn malformed_options_fail_before_compilation() {
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(|path| fs::canonicalize(path).expect("resolve OMEGA_HOSTED_CLI"));
    for (flags, diagnostic) in [
        (
            &["--max-access-percent", "101"][..],
            "analysis percentages must be between 0 and 100",
        ),
        (
            &["--min-padding-percent", "256"],
            "analysis percentages must be between 0 and 100",
        ),
        (
            &["--min-padding", "-1"],
            "--min-padding requires a nonempty value, not an option",
        ),
        (
            &["--target", "--verbose"],
            "--target requires a nonempty value, not an option",
        ),
        (
            &["--min-element-size", "4294967296"],
            "--min-element-size expects a nonnegative integer in range",
        ),
        (
            &["--min-allocation", "18446744073709551616"],
            "--min-allocation expects a nonnegative integer in range",
        ),
        (
            &["--max-psi-input-bytes", "bad"],
            "--max-psi-input-bytes requires a nonnegative integer byte count",
        ),
        (&["--summary", "--details"], "duplicate report view"),
        (&["--details", "--finding"], "duplicate report view"),
        (&["--summary", "--summary"], "duplicate --summary"),
        (&["--finding", "1", "--finding"], "duplicate --finding"),
        (&["--finding", "0"], "finding numbers start at 1"),
        (
            &["--all", "--allocations"],
            "choose --all or individual rules",
        ),
        (&["--padding", "--padding"], "duplicate --padding"),
        (&["--timings", "--timings"], "duplicate --timings"),
        (
            &["--min-padding", "0", "--min-padding"],
            "duplicate --min-padding",
        ),
        (&["--wire"], "--wire requires a value"),
        (
            &["--artifact", "test.psi"],
            "provide exactly one <root.omg> or --artifact <file>",
        ),
        (&["second.omg"], "unexpected extra argument `second.omg`"),
        (&["--top", "5"], "unrecognized option `--top`"),
    ] {
        let arguments = [&["source", "analyze", RECORD][..], flags].concat();
        let reference = invoke(&arguments);
        assert_eq!(reference.status.code(), Some(64), "{flags:?}");
        assert_eq!(
            String::from_utf8_lossy(&reference.stderr).lines().next(),
            Some(diagnostic),
            "{flags:?}"
        );
        if let Some(binary) = &hosted {
            assert_eq!(invoke_with(binary, &arguments), reference, "{flags:?}");
        }
    }
}

#[test]
fn rejected_source_preserves_the_compiler_diagnostic() {
    let scratch = TemporaryDirectory::create("analysis-rejected-source", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/analyze/source/invalid/type_mismatch/main.omg");
    let isolated = scratch.path().join("main.omg");
    fs::copy(fixture, &isolated).unwrap();
    let invalid = isolated.to_str().unwrap();
    let ordinary = invoke(&["--check", "--target", "linux_x86_64", invalid]);
    let analysis = invoke(&["source", "analyze", "--target", "linux_x86_64", invalid]);
    assert!(!ordinary.status.success());
    assert_eq!(ordinary.status, analysis.status);
    assert!(!ordinary.stderr.is_empty());
    let diagnostic = String::from_utf8_lossy(&ordinary.stderr);
    for internal in ["IntegerType {", "Some(", "TypeId(", "Terminal Psi"] {
        assert!(!diagnostic.contains(internal), "{diagnostic}");
    }
    assert_eq!(
        String::from_utf8_lossy(&ordinary.stderr),
        String::from_utf8_lossy(&analysis.stderr)
    );
    assert!(analysis.stdout.is_empty());
}
