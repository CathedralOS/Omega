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
    Command::new(env!("CARGO_BIN_EXE_omega"))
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
    let mut args = vec!["source", "analyze", fixture];
    args.extend_from_slice(flags);
    success(&args)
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
fn malformed_options_fail_before_compilation() {
    for flags in [
        &["--max-access-percent", "101"][..],
        &["--min-padding", "-1"],
        &["--summary", "--details"],
        &["--finding", "0"],
        &["--all", "--allocations"],
        &["--padding", "--padding"],
        &["--timings", "--timings"],
        &["--artifact", "test.psi"],
        &["--top", "5"],
    ] {
        let mut args = vec!["source", "analyze", RECORD];
        args.extend_from_slice(flags);
        assert_eq!(invoke(&args).status.code(), Some(64), "{flags:?}");
    }
}

#[test]
fn rejected_source_preserves_the_compiler_diagnostic() {
    let invalid = "source/invalid/type_mismatch/main.omg";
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
