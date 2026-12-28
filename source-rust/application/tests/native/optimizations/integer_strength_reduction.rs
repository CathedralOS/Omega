// Keep the left operand live across many constant right operands. Compare every
// word, including the high bits, without folding the observations into a digest.
use super::{Optimization, OptimizationProfile, TargetProfile, composable_optimization_rules};
use std::fmt::Write;
use std::process::{Command, Stdio};

use crate::project;

const OUTPUT: &str = "reaches |process_authority|::StandardOutput";

fn verify(label: &str, source: &str, expected: &[u8], traps: bool) {
    let host = TargetProfile::host();
    let rules = composable_optimization_rules(host, OptimizationProfile::FullPipeline);
    assert!(rules.contains(&Optimization::UnsignedPowerOfTwoRemainderMask));
    assert!(rules.contains(&Optimization::SelectedScalarCleanup));
    let mut build = format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "integer_words" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_authority|::StandardOutput>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, {}::ProgramEntry, |app|::main);
"#,
        host.target_name()
    );
    let reference =
        format!("{build}    Optimizations::disable_all(@mutable builder.optimizations);\n}}\n");
    for rule in rules {
        writeln!(
            build,
            "    Optimizations::enable(@mutable builder.optimizations, Optimization::{});",
            rule.build_case_name()
        )
        .unwrap();
    }
    build.push_str("}\n");
    let scratch = project::stage(
        "integer-words",
        &[
            ("main.omg", source),
            ("build_disabled.omg", &reference),
            ("build.omg", &build),
        ],
    );
    let root = scratch.path();
    let psi = project::omega(root, &["run", "build_disabled.omg"]);
    let diagnostic = String::from_utf8_lossy(&psi.stderr);
    if traps {
        assert!(
            !psi.status.success() && diagnostic.contains("Psi crash: Trap"),
            "{label}: {psi:?}"
        );
    } else {
        assert!(psi.status.success(), "{label}: {diagnostic}");
    }
    check_bytes(label, "Psi", expected, &psi.stdout);
    let mut previous = None;
    for (mode, manifest) in [
        ("disable-all", "build_disabled.omg"),
        ("full-opt", "build.omg"),
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
        command.current_dir(root).stdin(Stdio::null()).args([
            "build",
            "--every-validator",
            manifest,
        ]);
        let result = project::build_and_run_command(&mut command);
        assert!(
            result.compiler.status.success(),
            "{label} {mode}: {}",
            String::from_utf8_lossy(&result.compiler.stderr)
        );
        let native = result.execution.unwrap();
        assert_eq!(
            native.status.success(),
            !traps,
            "{label} {mode}: {native:?}"
        );
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if traps {
            use std::os::unix::process::ExitStatusExt;
            // The x86-64 trap site emits UD2 (SIGILL), not a faulting IDIV (SIGFPE).
            assert_eq!(native.status.signal(), Some(4), "{label} {mode}");
        }
        assert!(native.stderr.is_empty(), "{label} {mode}: {native:?}");
        check_bytes(label, mode, expected, &native.stdout);
        if let Some(status) = previous {
            assert_eq!(status, native.status, "{label}");
        }
        previous = Some(native.status);
    }
}

fn check_bytes(label: &str, mode: &str, expected: &[u8], actual: &[u8]) {
    assert_eq!(actual.len(), expected.len(), "{label} {mode}");
    if let Some(index) = actual
        .iter()
        .zip(expected)
        .position(|(actual, expected)| actual != expected)
    {
        panic!(
            "{label} {mode} byte {index}: got {}, expected {}",
            actual[index], expected[index]
        );
    }
}

fn prelude(carrier: &str, width: u32) -> String {
    let bytes = width / 8;
    format!(
        r#"use {{omega}}/language/core/authority/process_authority.omg;
use {{system}}/console/console.omg;
machine emit(value: {carrier}) {OUTPUT} {{
    let bytes: @[u8; {bytes}] = @value as @[u8; {bytes}];
    |console|::Console::write(@bytes[..]);
}}
"#
    )
}

fn values(width: u32, signed: bool) {
    let carrier = format!("{}{width}", if signed { "i" } else { "u" });
    let high_bit = 1i128 << (width - 1);
    let minimum = if signed { -high_bit } else { 0 };
    let maximum = if signed {
        high_bit - 1
    } else {
        high_bit * 2 - 1
    };
    let mut inputs = vec![0, 1, 2, 3, 4, 7, maximum - 1, maximum];
    if signed {
        inputs.extend([minimum, minimum + 1, -7, -4, -3, -2, -1]);
    } else {
        inputs.extend([high_bit - 1, high_bit, high_bit + 1, maximum - 6]);
    }
    let mut source = prelude(&carrier, width);
    let mut calls = String::new();
    let mut expected = Vec::new();
    let bytes = (width / 8) as usize;
    // Bound each machine's size while covering every representable power.
    for start in (0..width).step_by(8) {
        writeln!(
            source,
            "machine block_{start}(value: {carrier}) {OUTPUT} {{"
        )
        .unwrap();
        let mut operations = Vec::new();
        for count in start..start + 8 {
            let divisor = 1i128 << count;
            if divisor <= maximum {
                operations.extend([("/", divisor), ("%", divisor)]);
            }
            if signed && divisor > 1 {
                operations.extend([("/", -divisor), ("%", -divisor)]);
            }
            operations.push(("<<|", i128::from(count)));
            operations.extend([(">>", i128::from(count)), ("<<%", i128::from(count))]);
        }
        if start == 0 {
            for divisor in [3, 5, 7, maximum] {
                operations.extend([("/", divisor), ("%", divisor)]);
            }
            if signed {
                operations.extend([("/", -3), ("%", -3)]);
                operations.extend([("/%", -1), ("%%", -1), ("/|", -1), ("%|", -1)]);
            }
            for count in [i128::from(width), i128::from(width + 1), -1] {
                operations.extend([("<<%", count), (">>%", count)]);
            }
        }
        for (operator, operand) in &operations {
            let kind = if operator.contains(['<', '>']) {
                "i32"
            } else {
                &carrier
            };
            writeln!(source, "    emit(value {operator} {operand}{kind});").unwrap();
        }
        source.push_str("}\n");
        for &input in &inputs {
            writeln!(calls, "    block_{start}({input}{carrier});").unwrap();
            for &(operator, operand) in &operations {
                let count = operand.rem_euclid(i128::from(width));
                let result = match operator {
                    "/" | "/%" => input / operand,
                    "/|" => (input / operand).min(maximum),
                    "%" | "%%" | "%|" => input % operand,
                    ">>" | ">>%" => input >> count,
                    "<<|" => (input << count).clamp(minimum, maximum),
                    "<<%" => input << count,
                    _ => unreachable!(),
                };
                expected.extend_from_slice(&result.to_le_bytes()[..bytes]);
            }
        }
    }
    if signed {
        writeln!(
            source,
            "machine negate(value: {carrier}) requires value > {minimum}{carrier} {OUTPUT} {{
    emit(value / -1{carrier});
    emit(value % -1{carrier});
}}"
        )
        .unwrap();
        for input in inputs.iter().copied().filter(|input| *input != minimum) {
            writeln!(calls, "    negate({input}{carrier});").unwrap();
            expected.extend_from_slice(&(-input).to_le_bytes()[..bytes]);
            expected.extend_from_slice(&[0; 8][..bytes]);
        }
    }
    // Dynamic operands also exercise the successful side of each trap guard.
    writeln!(
        source,
        "machine dynamic(value: {carrier}, operand: {carrier}) {OUTPUT} crashes? Trap {{
    emit(value /! operand);
    emit(value %! operand);
    emit(value >>! operand);
    emit(value <<% operand);
}}"
    )
    .unwrap();
    for &input in &inputs {
        for operand in [1, 2, 3, i128::from(width - 1)] {
            writeln!(calls, "    dynamic({input}{carrier}, {operand}{carrier});").unwrap();
            for word in [
                input / operand,
                input % operand,
                input >> operand,
                input << operand,
            ] {
                expected.extend_from_slice(&word.to_le_bytes()[..bytes]);
            }
        }
    }
    writeln!(
        source,
        "machine main() {OUTPUT} crashes? Trap {{\n{calls}}}"
    )
    .unwrap();
    verify(&carrier, &source, &expected, false);
}

#[test]
fn signed_words() {
    for width in [8, 16, 32, 64] {
        values(width, true);
    }
}

#[test]
fn unsigned_words() {
    for width in [8, 16, 32, 64] {
        values(width, false);
    }
}

#[test]
fn trapping_words() {
    for width in [8, 16, 32, 64] {
        for prefix in ["i", "u"] {
            let carrier = format!("{prefix}{width}");
            let mut cases = vec![
                ("/!", 7, 0),
                ("%!", 7, 0),
                ("<<!", 1, width),
                (">>!", 1, width),
                (
                    "<<!",
                    (1i128 << (if prefix == "i" { width - 1 } else { width })) - 1,
                    1,
                ),
            ];
            if prefix == "i" {
                let minimum = -(1i128 << (width - 1));
                cases.extend([
                    ("/!", minimum, -1),
                    ("%!", minimum, -1),
                    ("<<!", 1, -1),
                    (">>!", 1, -1),
                ]);
            }
            for (operator, input, operand) in cases {
                let mut source = prelude(&carrier, width as u32);
                writeln!(source, "machine calculate(value: {carrier}, operand: {carrier}) -> {carrier} crashes? Trap {{ value {operator} operand }}
machine main() {OUTPUT} crashes? Trap {{
    emit(1{carrier});
    emit(calculate({input}{carrier}, {operand}{carrier}));
}}").unwrap();
                let label = format!("{carrier} {input} {operator} {operand}");
                verify(
                    &label,
                    &source,
                    &1u64.to_le_bytes()[..width as usize / 8],
                    true,
                );
            }
        }
    }
}

// A remainder used only by a zero comparison is a separate strength-reduction
// candidate. Exercise odd factors and powers of two on both sides of a multiple.
#[test]
fn unsigned_divisibility() {
    let mut source = prelude("u64", 64);
    let mut calls = String::new();
    let mut expected = Vec::new();
    for divisor in [2, 3, 6, 7, 12, 16, 1u64 << 32, 1u64 << 63, u64::MAX] {
        writeln!(
            source,
            "machine multiple_{divisor}(value: u64) -> u64 {{
    transition value % {divisor}u64 == 0u64 {{
        true -> 1u64,
        false -> 0u64
    }}
}}"
        )
        .unwrap();
        let last = u64::MAX / divisor * divisor;
        for input in [
            0,
            divisor - 1,
            divisor,
            divisor.wrapping_add(1),
            last - 1,
            last,
            u64::MAX,
        ] {
            writeln!(calls, "    emit(multiple_{divisor}({input}u64));").unwrap();
            expected.extend_from_slice(&u64::from(input.is_multiple_of(divisor)).to_le_bytes());
        }
    }
    writeln!(source, "machine main() {OUTPUT} {{\n{calls}}}").unwrap();
    verify("divisibility", &source, &expected, false);
}
