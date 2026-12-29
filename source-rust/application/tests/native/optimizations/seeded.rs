//! Set OMEGA_DIFF_SEED and OMEGA_DIFF_COUNT for a consecutive sweep.
//! A seed alone replays one program, including its single contract mutation.
use super::{
    HEX_OUTPUT, OptimizationProfile, SeededGenerator, composable_optimization_rules,
    output_declaration, render_build_file,
};
use crate::project;
use std::fmt::Write as _;
use std::process::{Command, Output, Stdio};
use target::TargetProfile;

#[derive(Clone, Copy)]
enum Step {
    Exact,
    Wrapping,
    Saturating,
    Dispatch,
    Slice,
    Branch,
}

struct Program {
    source: String,
    expected: String,
    valid_call: String,
    invalid_call: String,
}

fn generate(seed: u64) -> Program {
    let mut random = SeededGenerator::new(seed, 0);
    let width = [8, 13, 16, 23, 32][random.range_u64(0, 4) as usize];
    let maximum = (1u64 << width) - 1;
    let word = format!("u{width}");
    let initial = random.range_u64(0, maximum - 1);
    let valid_call = format!("increment({initial}{word})");
    let invalid_call = format!("increment({maximum}{word})");
    let index = random.range_u64(0, 2);
    let mut source = format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{omega}}/language/core/numeric/numeric_policy.omg;
{HEX_OUTPUT}
data Boxed<Item> {{ payload: Item; }}
trait Read<Item> {{ machine read(item: @Item) -> {word} reaches none; }}
Payload satisfies Read<Boxed<{word}>> {{
    machine read(item: @Boxed<{word}>) -> {word} reaches none {{ item.payload }}
}}
machine inspect<Item, const Source: Read<Item>>(item: @Item) -> {word} {{
    Source::read(item)
}}
data Choice [copy] {{
    case Plain(value: {word});
    case Masked(value: {word}, mask: {word});
}}
machine increment(value: {word}) -> {word}
    requires value < {maximum}{word}
    ensures result == value + 1{word}
{{
    value + 1{word}
}}
machine update(items: @mutable [{word}], mask: {word}) -> {word}
    requires items.length == 3u64
{{
    items[{index}u64] = items[{index}u64] ^ mask;
    items[{index}u64]
}}
public machine main() reaches |process_authority|::StandardOutput {{
    let value0: {word} = {valid_call};
"#
    );

    // Every production consumes and returns the selected word. Shuffle the
    // mandatory steps, then interleave extra productions for deeper programs.
    let choices = [
        Step::Exact,
        Step::Wrapping,
        Step::Saturating,
        Step::Dispatch,
        Step::Slice,
        Step::Branch,
    ];
    let mut steps = choices.to_vec();
    for _ in 0..random.range_u64(0, 5) {
        steps.push(choices[random.range_u64(0, choices.len() as u64 - 1) as usize]);
    }
    for end in (1..steps.len()).rev() {
        steps.swap(end, random.range_u64(0, end as u64) as usize);
    }

    let mut expected = String::new();
    let mut value = initial + 1;
    for (position, step) in steps.into_iter().enumerate() {
        let input = format!("value{position}");
        let output = format!("value{}", position + 1);
        let operand = random.range_u64(1, maximum);
        let literal = format!("{operand}{word}");
        let expression = match step {
            Step::Exact => {
                value ^= operand;
                format!("{input} ^ {literal}")
            }
            Step::Wrapping | Step::Saturating => {
                let policy = if matches!(step, Step::Wrapping) {
                    value = (value + operand) & maximum;
                    "Wrapping"
                } else {
                    value = (value + operand).min(maximum);
                    "Saturating"
                };
                format!(
                    "(({input} as + |numeric_policy|::{policy}) + {literal}) as - |numeric_policy|::{policy}"
                )
            }
            Step::Dispatch => {
                writeln!(
                    source,
                    "    let boxed{position}: Boxed<{word}> = Boxed {{ payload: {input} }};"
                )
                .unwrap();
                format!("inspect::<Boxed<{word}>, Payload>(@boxed{position})")
            }
            Step::Slice => {
                let mut entries = [
                    format!("0{word}"),
                    literal.clone(),
                    format!("{maximum}{word}"),
                ];
                entries[index as usize] = input;
                writeln!(
                    source,
                    "    mutable items{position}: [{word}; 3] = [{}];",
                    entries.join(", ")
                )
                .unwrap();
                value ^= operand;
                format!("update(@mutable items{position}[..], {literal})")
            }
            Step::Branch => {
                if random.next_u64() & 1 == 0 {
                    format!("select(Choice::Plain {{ value: {input} }})")
                } else {
                    value ^= operand;
                    format!("select(Choice::Masked {{ value: {input}, mask: {literal} }})")
                }
            }
        };
        writeln!(
            source,
            "    let {output}: {word} = {expression};\n    emit_hex_u64({output} as u64);"
        )
        .unwrap();
        write!(expected, "{value:016x}").unwrap();
    }
    writeln!(
        source,
        r#"
    machine select(choice: Choice) -> {word} {{
        transition choice {{
            Choice::Plain {{ value }} -> value,
            Choice::Masked {{ value, mask }} -> value ^ mask
        }}
    }}
}}"#
    )
    .unwrap();
    Program {
        source,
        expected,
        valid_call,
        invalid_call,
    }
}

fn verify_status(seed: u64, stage: &str, output: &Output, expected: i32) {
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
    .to_ascii_lowercase();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "seed {seed} {stage}: {report}"
    );
    for marker in [
        "panicked",
        "internal compiler error",
        "ice:",
        "stack backtrace",
    ] {
        assert!(!report.contains(marker), "seed {seed} {stage}: {report}");
    }
}

fn verify(seed: u64, build: &str, declaration: &str) {
    eprintln!("OMEGA_DIFF_SEED={seed}");
    let program = generate(seed);
    let source = format!("{declaration}\n{}", program.source);
    let reference = render_build_file("seeded", TargetProfile::host(), &[]);
    let scratch = project::stage(
        "omega-seeded",
        &[("main.omg", &source), ("build.omg", &reference)],
    );
    let root = scratch.path();
    let accepted = project::omega(root, &["--check", "build.omg"]);
    verify_status(seed, "positive check", &accepted, 0);
    let psi = project::omega(root, &["run", "build.omg"]);
    verify_status(seed, "Psi", &psi, 0);
    assert_eq!(
        psi.stdout,
        program.expected.as_bytes(),
        "seed {seed} Psi\n{source}"
    );
    assert!(psi.stderr.is_empty(), "seed {seed}: {psi:?}");
    let disabled_build = reference.replace(
        "Build::bind(",
        "Optimizations::disable_all(@mutable builder.optimizations);\n    Build::bind(",
    );
    assert!(
        disabled_build.contains("Optimizations::disable_all("),
        "seed {seed}: failed to inject Optimizations::disable_all into build_disabled.omg"
    );
    project::write(
        root,
        &[
            ("build_disabled.omg", &disabled_build),
            ("build_default.omg", &reference),
            ("build.omg", build),
        ],
    );
    for (mode, manifest) in [
        ("disable-all", "build_disabled.omg"),
        ("default-opt", "build_default.omg"),
        ("full-opt", "build.omg"),
    ] {
        let built = project::build_and_run_command(
            Command::new(env!("CARGO_BIN_EXE_omega"))
                .args(["build", "--every-validator", manifest])
                .current_dir(root)
                .stdin(Stdio::null()),
        );
        verify_status(seed, &format!("{mode} build"), &built.compiler, 0);
        let native = built.execution.unwrap();
        verify_status(seed, &format!("{mode} execution"), &native, 0);
        assert_eq!(native.stdout, psi.stdout, "seed {seed} {mode}\n{source}");
        assert_eq!(native.stderr, psi.stderr, "seed {seed} {mode}");
    }

    assert_eq!(source.matches(&program.valid_call).count(), 1);
    let twin = source.replace(&program.valid_call, &program.invalid_call);
    project::write(root, &[("main.omg", &twin), ("build.omg", &reference)]);
    let rejected = project::omega(root, &["--check", "build.omg"]);
    verify_status(seed, "negative twin", &rejected, 1);
    let diagnostics = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        diagnostics.contains("cannot prove requires contract for call increment"),
        "seed {seed}: {diagnostics}"
    );
}

#[test]
fn seeded_compositions() {
    let host = TargetProfile::host();
    let rules = composable_optimization_rules(host, OptimizationProfile::FullPipeline);
    let build = render_build_file("seeded", host, &rules);
    let declaration = output_declaration(host);
    let first = std::env::var("OMEGA_DIFF_SEED").ok();
    let count = std::env::var("OMEGA_DIFF_COUNT").ok();
    if first.is_none() && count.is_none() {
        // One trace per width, including three-byte sum payloads and slice elements.
        for seed in [0, 1, 2, 4, 9] {
            verify(seed, &build, &declaration);
        }
        return;
    }
    let first = first.map_or(0, |value| {
        value.parse::<u64>().expect("invalid OMEGA_DIFF_SEED")
    });
    let count = count.map_or(1, |value| {
        value.parse::<u64>().expect("invalid OMEGA_DIFF_COUNT")
    });
    assert!(count > 0);
    for offset in 0..count {
        verify(first.wrapping_add(offset), &build, &declaration);
    }
}
