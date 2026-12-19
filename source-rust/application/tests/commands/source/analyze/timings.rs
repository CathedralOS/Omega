// We verify that `omega source analyze --timings` writes stage and rule counters to
// stderr only, leaves report and wire output unchanged, and skips unneeded stages on
// refusals or filtered runs.
use super::{RECORD, TemporaryDirectory, fs, invoke, success};

fn measured(options: &[&str]) -> (Vec<u8>, String) {
    let mut args = vec!["source", "analyze", "--timings"];
    args.extend_from_slice(options);
    let output = invoke(&args);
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
    let mut sum = 0;
    for stage in stages {
        assert!(
            trace.contains(&format!("analysis begin {stage}\n")),
            "{trace}"
        );
        sum += counter(&trace, &format!("analysis end {stage} "), "elapsed_ns");
    }
    assert!(sum <= counter(&trace, "analysis total ", "elapsed_ns"));
    let calls = |name| counter(&trace, &format!("analysis part {name} "), "calls");
    assert_eq!(calls("layout"), 1);
    assert_eq!(calls("control_flow"), report.machines);
    assert_eq!(calls("layout.padding"), 1);
    assert_eq!(calls("access.sparse_fields"), report.cycles);
    assert_eq!(calls("allocation.in_loop"), report.cycles + 1);
    assert_eq!(calls("report"), 1);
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
    let invalid = "source/invalid/type_mismatch/main.omg";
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
