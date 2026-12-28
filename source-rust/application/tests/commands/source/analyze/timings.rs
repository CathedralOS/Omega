// We verify that `omega source analyze --timings` writes stage and rule counters to
// stderr only, leaves report and wire output unchanged, and skips unneeded stages on
// refusals or filtered runs.
use super::{RECORD, TemporaryDirectory, fs, invoke, invoke_with, success};
use std::path::Path;

fn measured(options: &[&str]) -> (Vec<u8>, String) {
    let mut arguments = vec!["source", "analyze", "--timings"];
    arguments.extend_from_slice(options);
    let output = invoke(&arguments);
    let trace = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{trace}");
    (output.stdout, trace)
}

fn counter(trace: &str, row: &str, name: &str) -> u64 {
    let line = trace
        .lines()
        .find(|line| line.starts_with(row))
        .unwrap_or_else(|| panic!("missing {row} in {trace}"));
    line.split_whitespace()
        .find_map(|field| {
            let (key, value) = field.split_once('=')?;
            (key == name).then(|| value.parse().unwrap())
        })
        .unwrap_or_else(|| panic!("missing {name} in {line}"))
}

fn check_trace(trace: &str, stages: &[&str], machines: u64, cycles: u64) {
    let mut sum = 0;
    for stage in stages {
        assert!(
            trace.contains(&format!("analysis begin {stage}\n")),
            "{trace}"
        );
        sum += counter(trace, &format!("analysis end {stage} "), "elapsed_ns");
    }
    assert!(sum <= counter(trace, "analysis total ", "elapsed_ns"));
    let calls = |name| counter(trace, &format!("analysis part {name} "), "calls");
    assert_eq!(calls("layout"), 1);
    assert_eq!(calls("control_flow"), machines);
    assert_eq!(calls("layout.padding"), 1);
    assert_eq!(calls("access.sparse_fields"), cycles);
    assert_eq!(calls("allocation.in_loop"), cycles + 1);
    assert_eq!(calls("report"), 1);
    assert!(!trace.contains("analysis metrics flow="), "{trace}");
}

// OMEGA_HOSTED_CLI exercises the same checked input and counters. Each command
// reports the elapsed time and scratch capacity of its own implementation.
#[test]
fn saved_artifact_trace_preserves_report_and_counts() {
    let scratch = TemporaryDirectory::create("artifact-trace", false).unwrap();
    let artifact = scratch.path().join("record.psi");
    let file = artifact.to_str().unwrap();
    success(&["--emit-psi", file, RECORD]);
    let stages = [
        "artifact_read",
        "artifact_decode",
        "inspect_psi",
        "release_input",
        "wire_encode",
        "wire_write",
        "render",
    ];
    let check = |binary: &Path, label: &str| {
        let plain = invoke_with(binary, &["source", "analyze", "--artifact", file]);
        assert!(
            plain.status.success() && plain.stderr.is_empty(),
            "{plain:?}"
        );
        let path = scratch.path().join(label);
        let timed = invoke_with(
            binary,
            &[
                "source",
                "analyze",
                "--artifact",
                file,
                "--timings",
                "--wire",
                path.to_str().unwrap(),
            ],
        );
        let trace = String::from_utf8(timed.stderr).unwrap();
        assert!(timed.status.success(), "{trace}");
        assert_eq!(timed.stdout, plain.stdout);
        assert!(
            !trace.contains("build_plan") && !trace.contains("publication"),
            "{trace}"
        );
        let bytes = fs::read(path).unwrap();
        let report = omega_source::analysis::wire::decode(&bytes).unwrap();
        check_trace(&trace, &stages, report.machines, report.cycles);
        (plain.stdout, bytes)
    };
    let reference = check(Path::new(env!("CARGO_BIN_EXE_omega")), "rust.omanalysis");
    if let Some(hosted) = std::env::var_os("OMEGA_HOSTED_CLI") {
        let binary = fs::canonicalize(hosted).expect("resolve OMEGA_HOSTED_CLI");
        assert_eq!(check(&binary, "hosted.omanalysis"), reference);
    }
}

#[test]
fn timings_leave_the_report_and_wire_unchanged() {
    let scratch = TemporaryDirectory::create("analysis-timings", false).unwrap();
    let first = scratch.path().join("plain.omanalysis");
    let second = scratch.path().join("timed.omanalysis");
    let root = "valid/sparse/build.omg";
    let plain = invoke(&["source", "analyze", root, "--wire", first.to_str().unwrap()]);
    assert!(plain.status.success());
    assert!(!String::from_utf8_lossy(&plain.stderr).contains("analysis begin"));
    let (text, trace) = measured(&[root, "--wire", second.to_str().unwrap()]);
    assert_eq!(text, plain.stdout);
    for label in [
        "Product / Product/resolve:",
        "Product / Psi 05:",
        "Product / Product/judge:",
        "Product / Product/publish:",
    ] {
        assert!(trace.contains(label), "{trace}");
    }
    assert_eq!(fs::read(first).unwrap(), fs::read(&second).unwrap());
    let report = omega_source::analysis::wire::decode(&fs::read(second).unwrap()).unwrap();
    let stages = [
        "build_plan",
        "publication",
        "inspect_psi",
        "release_input",
        "wire_encode",
        "wire_write",
        "render",
    ];
    check_trace(&trace, &stages, report.machines, report.cycles);
    for rule in ["layout.padding", "access.sparse_fields"] {
        assert!(
            counter(
                &trace,
                &format!("analysis part {rule} "),
                "peak_scratch_bytes"
            ) > 0
        );
    }
}

#[test]
fn a_refusal_keeps_the_diagnostic_and_stops_before_publication() {
    let scratch = TemporaryDirectory::create("analysis-timed-refusal", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/analyze/source/invalid/type_mismatch/main.omg");
    let isolated = scratch.path().join("main.omg");
    fs::copy(fixture, &isolated).unwrap();
    let invalid = isolated.to_str().unwrap();
    let plain = invoke(&["source", "analyze", invalid]);
    let timed = invoke(&["source", "analyze", invalid, "--timings"]);
    assert!(!plain.status.success());
    assert_eq!(plain.status, timed.status);
    assert!(timed.stdout.is_empty());
    let trace = String::from_utf8(timed.stderr).unwrap();
    let diagnostic = String::from_utf8(plain.stderr).unwrap();
    assert!(
        !diagnostic.is_empty() && trace.contains(&diagnostic),
        "{trace}"
    );
    assert!(!trace.contains("Product / Product/publish:"), "{trace}");
    assert!(!trace.contains("analysis begin inspect_psi"), "{trace}");
}

#[test]
fn artifact_and_rule_selection_skip_unneeded_stages() {
    let scratch = TemporaryDirectory::create("analysis-timed-psi", false).unwrap();
    let path = scratch.path().join("record.psi");
    let file = path.to_str().unwrap();
    success(&["--emit-psi", file, RECORD]);
    let (_, trace) = measured(&["--artifact", file, "--padding"]);
    assert!(!trace.contains("Product /"), "{trace}");
    assert!(
        trace.contains("analysis end artifact_read ")
            && trace.contains("analysis end artifact_decode "),
        "{trace}"
    );
    for absent in [
        "build_plan",
        "publication",
        "control_flow",
        "sparse_fields",
        "allocation.in_loop",
        "wire_",
    ] {
        assert!(!trace.contains(absent), "{trace}");
    }
    let (_, trace) = measured(&["allocation/loop/main.omg", "--allocations"]);
    assert!(!trace.contains("analysis part layout"), "{trace}");
    assert!(
        counter(
            &trace,
            "analysis part allocation.in_loop ",
            "peak_scratch_bytes"
        ) > 0
    );
}
