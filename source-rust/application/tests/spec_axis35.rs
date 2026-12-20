//! Public compiler and runtime boundaries for service effects and activation resources.
#[path = "support/project.rs"]
mod project;

use std::path::Path;
use std::process::{Command, Output};
use target::TargetProfile;

const EFFECTS: &str = include_str!("fixtures/effects_and_resources/accept/effects/main.omg");
const GENERATORS: &str =
    include_str!("../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");

fn system_path() -> String {
    project::omega_path_literal(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../source/library/system")
            .canonicalize()
            .unwrap(),
    )
}

fn streams(target: &str) -> String {
    include_str!("fixtures/effects_and_resources/accept/streams/build.omg")
        .replace("SYSTEM_PATH", &system_path())
        .replace("HOST", target)
}

fn refused(output: &Output, reason: &str) {
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(report.contains(reason), "expected {reason} in {report}");
    for failure in [
        "internal compiler error",
        "panicked",
        "stack overflow",
        "fatal runtime error",
    ] {
        assert!(!report.to_lowercase().contains(failure), "{report}");
    }
}

fn reject_edit(source: &str, original: &str, replacement: &str, reason: &str) {
    assert_eq!(source.matches(original).count(), 1);
    let invalid = source.replace(original, replacement);
    let scratch = project::stage("resource-refusal", &[("main.omg", &invalid)]);
    refused(
        &project::omega(
            scratch.path(),
            &["--check", "--every-validator", "main.omg"],
        ),
        reason,
    );
}

fn run(command: &mut Command, root: &Path) -> Output {
    command
        .current_dir(root)
        .stdin(std::fs::File::open(root.join("input")).unwrap())
        .output()
        .unwrap()
}

fn compare(source: &str, build: Option<&str>, input: &[u8], expected: i32) {
    let scratch = project::stage("resource-execution", &[("main.omg", source)]);
    let root = scratch.path();
    let entry = if let Some(plan) = build {
        project::write(root, &[("build.omg", plan)]);
        "build.omg"
    } else {
        "main.omg"
    };
    std::fs::write(root.join("input"), input).unwrap();
    let built = project::omega(
        root,
        &["build", "--every-validator", "--build-dir", "out", entry],
    );
    assert!(built.status.success(), "{built:?}");
    let executable = root
        .join("out")
        .join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
    let native = run(&mut Command::new(executable), root);
    assert_eq!(native.status.code(), Some(expected), "{native:?}");
    assert!(
        native.stdout.is_empty() && native.stderr.is_empty(),
        "{native:?}"
    );

    // Keep compiler warnings separate from the program's own streams.
    let psi = run(
        Command::new(env!("CARGO_BIN_EXE_omega")).args(["run", "--outputs", "observed", entry]),
        root,
    );
    assert!(psi.status.success(), "{psi:?}");
    let observed = root.join("observed");
    let termination = if expected == 0 {
        "psi\treturn\n".to_owned()
    } else {
        format!("psi\texit\t{expected}\n")
    };
    assert_eq!(
        std::fs::read_to_string(observed.join("termination.tsv")).unwrap(),
        termination
    );
    assert_eq!(
        std::fs::read(observed.join("stdout")).unwrap(),
        native.stdout
    );
    assert_eq!(
        std::fs::read(observed.join("stderr")).unwrap(),
        native.stderr
    );
}

#[test]
fn transitive_reach_uses_the_union_of_published_ceilings() {
    compare(EFFECTS, None, &[], 0);
    reject_edit(EFFECTS, "Read + Write", "Read", "adds `Write`");
    reject_edit(EFFECTS, "Read + Write", "none", "service reach");
}

#[test]
fn suspension_and_blocking_require_independent_acknowledgements_and_ceilings() {
    for (original, replacement, reason) in [
        (
            "suspends? blocks? forward",
            "blocks? forward",
            "call may suspend",
        ),
        (
            "suspends? blocks? forward",
            "suspends? forward",
            "call may block",
        ),
        (
            "Write suspends? blocks?",
            "Write blocks?",
            "caller's suspends ceiling is false",
        ),
        (
            "Write suspends? blocks?",
            "Write suspends?",
            "caller's blocks ceiling is false",
        ),
        (
            "suspends? blocks? forward",
            "suspends blocks? forward",
            "guaranteed-suspending callee",
        ),
        (
            "suspends? blocks? forward",
            "suspends? blocks forward",
            "guaranteed-blocking callee",
        ),
    ] {
        reject_edit(EFFECTS, original, replacement, reason);
    }
}

#[test]
fn a_live_loan_still_excludes_mutation_after_a_suspending_call() {
    let source = include_str!("fixtures/effects_and_resources/accept/borrow/main.omg");
    compare(source, None, &[], 0);
    reject_edit(
        source,
        "pause();",
        "pause(); value = 99;",
        "conflicting loans",
    );
}

#[test]
fn the_last_append_fits_but_the_next_requires_more_capacity() {
    let source = include_str!("fixtures/effects_and_resources/accept/growth/main.omg");
    compare(source, None, &[], 0);
    reject_edit(source, "used = 3", "used = 4", "buffer.used < 4");
}

#[test]
fn a_claim_at_capacity_survives_a_call_and_one_extra_byte_returns_rejected() {
    let source = include_str!("fixtures/effects_and_resources/accept/claim/main.omg");
    compare(source, None, &[], 0);
    reject_edit(
        source,
        "let length: u64 = bytes.length;",
        "let length: u64 = bytes.length; let invalid: u8 = bytes[8];",
        "cannot prove index is within length",
    );
    let early_release = source.replace("let length: u64 = bytes.length;", "");
    reject_edit(
        &early_release,
        "::release(live);",
        "::release(live); let length: u64 = bytes.length;",
        "conflicting loans",
    );
}

#[test]
fn a_call_and_two_return_edges_cost_three_units() {
    let scratch = project::stage(
        "logical-work",
        &[
            (
                "main.omg",
                include_str!("fixtures/effects_and_resources/accept/work/main.omg"),
            ),
            (
                "build.omg",
                include_str!("fixtures/effects_and_resources/accept/work/build.omg"),
            ),
        ],
    );
    let run = |budget| {
        project::omega(
            scratch.path(),
            &[
                "build",
                "--tests",
                "--target",
                "linux_x86_64",
                "--psi-work-budget",
                budget,
                "build.omg",
            ],
        )
    };
    let exact = run("3");
    assert!(
        exact.status.success()
            && project::status(&exact)
                .1
                .contains("passed on Psi interpreter"),
        "{exact:?}"
    );
    refused(
        &run("2"),
        "Work budget exhausted: 2 units used, 0 remaining; next charge requires 1 (schedule 1)",
    );
}

#[test]
fn line_input_stops_at_capacity_and_preserves_the_next_delimiter() {
    let host = TargetProfile::host_if_supported().unwrap();
    let source = include_str!("fixtures/effects_and_resources/accept/input/main.omg");
    let plan = streams(host.target_name());
    compare(source, Some(&plan), b"A\n\0\r\n", 0);
    let invalid = source.replace("bytes[..0]", "bytes[..4]");
    let scratch = project::stage(
        "input-extent",
        &[("main.omg", &invalid), ("build.omg", &plan)],
    );
    refused(
        &project::omega(scratch.path(), &["build", "--every-validator", "build.omg"]),
        "cannot prove subslice range",
    );
}

fn macho_stack_size(image: &[u8]) -> u64 {
    let word = |offset| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap());
    let mut offset = 32;
    for _ in 0..word(16) {
        if word(offset) == 0x8000_0028 {
            return u64::from_le_bytes(image[offset + 16..offset + 24].try_into().unwrap());
        }
        offset += word(offset + 4) as usize;
    }
    panic!("missing LC_MAIN");
}

#[test]
fn macos_grows_the_loader_stack_only_when_the_checked_path_exceeds_the_default() {
    let source = include_str!("fixtures/effects_and_resources/accept/entry/main.omg");
    let stack = |target: &str, no_opt: bool, length: usize| {
        let plan = streams(target);
        let program = source
            .replace("8322824", &length.to_string())
            .replace("8322823", &(length - 1).to_string());
        let scratch = project::stage(
            "entry-stack",
            &[("main.omg", &program), ("build.omg", &plan)],
        );
        let mut arguments = vec![
            "build",
            "--target",
            target,
            "--every-validator",
            "--build-dir",
            "out",
        ];
        if no_opt {
            arguments.push("--no-opt");
        }
        arguments.push("build.omg");
        let output = project::omega(scratch.path(), &arguments);
        assert!(output.status.success(), "{output:?}");
        macho_stack_size(&std::fs::read(scratch.path().join("out/omega-program")).unwrap())
    };
    // Inlining shortens the call path. LC_MAIN stays zero at each exact
    // boundary and requests one extra 64 KiB granule on the next byte.
    for (no_opt, last_byte) in [(true, 8_322_824), (false, 8_322_968)] {
        assert_eq!(stack("macos_arm64", no_opt, last_byte), 0);
        assert_eq!(stack("macos_arm64", no_opt, last_byte + 1), 8_454_144);
    }
    assert_eq!(stack("macos_x86_64", false, 4096), 0);
    assert_eq!(stack("macos_x86_64", false, 9_000_000), 9_109_504);
}

#[test]
fn parked_producers_retain_affine_handles_borrows_and_spilled_values() {
    use std::fmt::Write;
    // Independent atomic reads cannot be folded into one constant or repeated
    // after resumption. Keep more values live than any hosted integer register file.
    let mut before = String::from(
        "let ticket: Ticket = Ticket { value: saved };\nlet view: @u32 = @ticket.value;\n",
    );
    let mut total = String::from("0u32");
    for index in 0..40 {
        writeln!(
            before,
            "let sample{index}: u32 = work.audit.starts.load(Receive);"
        )
        .unwrap();
        write!(total, " +% sample{index}").unwrap();
    }
    let source = GENERATORS
        .replace("data Audit {", "data Ticket { value: u32; }\nmachine redeem(ticket: Ticket) -> u32 { ticket.value }\ndata Audit {")
        .replace("let answer:", &format!("{before}let answer:"))
        .replace("let result: u32 = match answer", &format!(
            "let observed: u32 = $view;\nlet retained: u32 = redeem(move ticket);\nlet total: u32 = {total};\nlet verified: u32 = match total == 40u32 && observed == retained {{ true -> retained, false -> 0u32 }};\nlet result: u32 = match answer"))
        .replace("-> saved +%", "-> verified +%");
    assert_eq!(source.matches("-> verified +%").count(), 2);
    let plan = include_str!("../../../tests/fixtures/calls/run/caller_owned_generators/build.omg")
        .replace("../../../../../source/library/system", &system_path());
    compare(&source, Some(&plan), &[], 73);
    reject_edit(
        &source,
        "move crossed.owner",
        "move left_parked",
        "transferred or consumed",
    );
    reject_edit(
        &source,
        "move crossed.permit",
        "move right_item.permit",
        "transferred or consumed",
    );
    reject_edit(
        &source,
        "let answer:",
        "let premature: u32 = redeem(move ticket); let answer:",
        "borrowed storage",
    );
}
