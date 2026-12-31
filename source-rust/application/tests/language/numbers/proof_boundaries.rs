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

const DISABLE_ALL_BUILD: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "proof_boundaries" };
    Optimizations::disable_all(@mutable builder.optimizations);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

pub(super) fn checked_image(source: &str, optimize: bool) -> Vec<u8> {
    let scratch = project::stage(
        "proof-boundaries",
        &[
            ("main.omg", source),
            ("build_disabled.omg", DISABLE_ALL_BUILD),
        ],
    );
    let directory = scratch.path();
    let psi = project::omega(directory, &["run", "main.omg"]);
    assert!(psi.status.success(), "{psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "unexpected Psi output: {psi:?}"
    );
    let manifest = if optimize {
        "main.omg"
    } else {
        "build_disabled.omg"
    };
    let arguments = [
        "build",
        "--every-validator",
        "--build-dir",
        "product",
        "--report-file",
        "report",
        manifest,
    ];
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
    assert_eq!(native.stdout, psi.stdout, "native stdout");
    assert_eq!(native.stderr, psi.stderr, "native stderr");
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
        "transition proof == 0 { true -> 1, false -> 2 }",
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
        "match decide() { true -> yes(), _ -> no() };",
        "let result: bool8 = decide(); transition result { true -> yes(), _ -> no() }",
    ] {
        refuse_change(
            source,
            "transition true { true -> yes(), _ -> no() }",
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

#[test]
fn choice_boundary_let_cannot_materialize_or_drive_constant_arm_control_flow() {
    let source = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Flag {
    case No;
    case Yes;
}

public boundary let choose<
    u: |proof|::Level,
    Carrier: |proof|::Type<u>
>(
    inhabited: |proof|::Squash<Carrier>
): Carrier;

public let choose_flag(): Flag = choose::<0, Flag>(|proof|::squash::<Flag>(Flag::Yes));

machine main() {
    transition true { true -> yes(), _ -> no() }
    machine yes() {}
    machine no() {}
}
"#;
    // Declaring a mathematical `boundary let` (and a checked proof-side `let`
    // calling it) with no executable demand compiles cleanly in both Psi and
    // native builds with zero provider lookup.
    checked_image(source, true);

    for replacement in [
        "let picked: Flag = choose_flag(); transition picked { Flag::Yes -> yes(), Flag::No -> no() }",
        // Choice-driven control flow with identical constant arms must still reject.
        "let constant_out: i32 = match choose_flag() { Flag::Yes -> 1, Flag::No -> 1 }; transition constant_out == 1 { true -> yes(), _ -> no() }",
        "let picked: Flag = choose_flag(); transition picked { Flag::Yes -> yes(), Flag::No -> yes() }",
    ] {
        let report =
            rejected(&source.replace("transition true { true -> yes(), _ -> no() }", replacement));
        assert!(
            report.contains("mathematical binding has no executable realization"),
            "expected no-executable-realization rejection, got:\n{report}"
        );
        assert!(
            !report.to_ascii_lowercase().contains("provider"),
            "mathematical axiom must never trigger executable provider lookup:\n{report}"
        );
    }

    // Direct runtime call to `choose` also rejects cleanly with zero provider lookup.
    let direct_runtime = rejected(&source.replace(
        "transition true { true -> yes(), _ -> no() }",
        "let picked: Flag = choose::<0, Flag>(|proof|::squash::<Flag>(Flag::Yes)); transition picked { Flag::Yes -> yes(), Flag::No -> no() }",
    ));
    assert!(
        !direct_runtime.to_ascii_lowercase().contains("provider"),
        "direct runtime use of mathematical axiom must never trigger provider lookup:\n{direct_runtime}"
    );
}
