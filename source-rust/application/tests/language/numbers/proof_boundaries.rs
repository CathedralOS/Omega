// Source-to-image checks for mathematical evidence and dependent structural paths.
use super::program::{self, observations::project};
use std::fs;
use std::process::{Command, Stdio};

const PAIR: &str = include_str!("../../fixtures/proof_boundaries/run/projected_pair/main.omg");

pub(super) fn rejected(source: &str) -> String {
    let (output, report) = program::invoke(source, &["--check", "--every-validator"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    let diagnostic = report.to_ascii_lowercase();
    for unexpected in [
        "internal compiler error",
        "panicked",
        "stack overflow",
        "ice:",
    ] {
        assert!(!diagnostic.contains(unexpected), "{report}");
    }
    report
}

fn refuse_change(source: &str, original: &str, replacement: &str, expected: &str) {
    assert_eq!(source.matches(original).count(), 1);
    let report = rejected(&source.replace(original, replacement));
    assert!(report.contains(expected), "{report}");
}

pub(super) fn checked_image(source: &str, optimize: bool) -> Vec<u8> {
    let scratch = project::stage("proof-boundaries", &[("main.omg", source)]);
    let directory = scratch.path();
    let psi = project::omega(directory, &["run", "--outputs", "observed", "main.omg"]);
    assert!(psi.status.success(), "{psi:?}");
    let observed = directory.join("observed");
    assert_eq!(
        fs::read(observed.join("termination.tsv")).unwrap(),
        b"psi\treturn\n"
    );
    let mut arguments = vec![
        "build",
        "--every-validator",
        "--build-dir",
        "product",
        "--report-file",
        "report",
    ];
    if !optimize {
        arguments.push("--no-opt");
    }
    arguments.push("main.omg");
    let build = project::omega(directory, &arguments);
    assert!(build.status.success(), "{build:?}");
    let report = fs::read_to_string(directory.join("report")).unwrap();
    let path = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .expect(&report);
    let executable = directory.join(path);
    let native = Command::new(&executable)
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    for (stream, bytes) in [("stdout", native.stdout), ("stderr", native.stderr)] {
        let expected = fs::read(observed.join(stream)).unwrap();
        assert!(expected.is_empty(), "unexpected Psi {stream}: {expected:?}");
        assert_eq!(bytes, expected, "native {stream}");
    }
    fs::read(executable).unwrap()
}

#[test]
fn erasing_a_parameter_and_argument_leaves_the_native_image_unchanged() {
    let plain = PAIR
        .replace(", proof [erased]: i32", "")
        .replace(", 1935827731", "");
    assert!(!plain.contains("proof") && !plain.contains("1935827731"));
    for optimize in [false, true] {
        let with_proof = checked_image(PAIR, optimize);
        let without_proof = checked_image(&plain, optimize);
        assert!(
            with_proof == without_proof,
            "erased argument changed native image, optimize={optimize}"
        );
    }
}

#[test]
fn an_erased_formal_cannot_supply_storage_return_or_control_flow() {
    for expression in [
        "proof",
        "Pair { low: proof, high: pair.high }.high",
        "match proof == 0 { true -> 1, false -> 2 }",
    ] {
        refuse_change(
            PAIR,
            "{ pair.high }",
            &format!("{{ {expression} }}"),
            "runtime use of an erased binding",
        );
    }
}

#[test]
fn projected_requirements_keep_both_sibling_paths() {
    refuse_change(
        PAIR,
        "pick(packet.right",
        "pick(packet.left",
        "packet.left.low < packet.left.high",
    );
    refuse_change(
        PAIR,
        "right: Pair { low: 3",
        "right: Pair { low: 8",
        "cannot prove requires contract for call forward",
    );
}

#[test]
fn mathematical_assumptions_cannot_decide_runtime_branches_or_results() {
    let source = "boundary let decide(): bool8;
        machine main() { transition true { true -> yes(), _ -> no() }
            machine yes() {} machine no() {} }";
    checked_image(source, true);
    for replacement in [
        "transition decide()",
        "let result: bool8 = decide(); transition result",
    ] {
        refuse_change(
            source,
            "transition true",
            replacement,
            "mathematical binding has no executable realization",
        );
    }
}

#[test]
fn direct_recursion_cannot_hide_a_negative_function_field() {
    let source = "data Children = machine(index: u64) -> Tree;
        data Tree { case Leaf; case Next(prev: Tree); case Branch(children: Children); }
        machine main() {}";
    checked_image(source, true);
    checked_image(&source.replace("case Next(prev: Tree);", ""), true);
    for input in ["Tree", "[Tree; 2]"] {
        refuse_change(
            source,
            "index: u64",
            &format!("index: {input}"),
            "not strictly positive",
        );
    }
}
