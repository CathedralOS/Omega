/*
Support module for `qualification::bridge`: generates a deterministic, seeded
corpus of 24 wrapping/bitwise `u64` Omega machines and verifies them with
`--compare-tests` both with optimizations enabled (`psi_passes=6`,
`native_selected=1`) and disabled (`--no-opt`).
*/
use super::execution;
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

pub(in crate::qualification) const DEFAULT_SEED: u64 = 0x6f6d_6567_6101;
const CASES: usize = 24;

// Generate a bounded corpus of well-typed programs. Each operation has a
// total u64 interpretation, including shifts by a full word or more.
fn arithmetic_source(seed: u64, cases: usize) -> String {
    use std::fmt::Write;

    type Operation = (&'static str, fn(u64, u64) -> u64);
    const OPERATIONS: [Operation; 8] = [
        ("+%", u64::wrapping_add),
        ("-%", u64::wrapping_sub),
        ("*%", u64::wrapping_mul),
        ("^", |left, right| left ^ right),
        ("&", |left, right| left & right),
        ("|", |left, right| left | right),
        ("<<%", |left, right| left.wrapping_shl(right as u32)),
        (">>%", |left, right| left.wrapping_shr(right as u32)),
    ];
    let mut source =
        include_str!("../../../tests/fixtures/optimization/differential/main.omg").to_owned();
    let mut state = seed;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state
    };
    for case in 0..cases {
        let inputs = [
            (0, u64::MAX),
            (1 << 63, 1),
            (next(), next()),
            (next(), next()),
        ];
        let mut results = inputs.map(|(left, _)| left);
        writeln!(
            source,
            "machine compute_{case}(left: u64, right: u64) -> u64 {{"
        )
        .unwrap();
        writeln!(source, "    let step0: u64 = left;").unwrap();
        for step in 0..6 {
            let (operator, evaluate) = OPERATIONS[(next() >> 32) as usize % OPERATIONS.len()];
            let immediate = next();
            let variable = step == 0 || next() >> 63 == 0;
            let operand = if variable {
                "right".to_owned()
            } else {
                format!("{immediate}u64")
            };
            writeln!(
                source,
                "    let step{}: u64 = step{step} {operator} {operand};",
                step + 1
            )
            .unwrap();
            for (value, (_, right)) in results.iter_mut().zip(inputs) {
                *value = evaluate(*value, if variable { right } else { immediate });
            }
        }
        writeln!(source, "    step6\n}}").unwrap();
        writeln!(
            source,
            "machine case_{case}() satisfies Arithmetic::check crashes? Trap {{"
        )
        .unwrap();
        for ((left, right), expected) in inputs.into_iter().zip(results) {
            writeln!(
                source,
                "    expect(compute_{case}({left}u64, {right}u64), {expected}u64);"
            )
            .unwrap();
        }
        writeln!(source, "}}").unwrap();
    }
    source
}

pub(in crate::qualification) fn verify(
    root: &Path,
    directory: &Path,
    cli: &Path,
    host: &str,
    seed: u64,
) -> Result<(), String> {
    let source = arithmetic_source(seed, CASES);
    let names: Vec<_> = (0..CASES).map(|index| format!("case_{index}")).collect();
    let roster: Vec<_> = names
        .iter()
        .map(|name| ("Arithmetic::check", name.as_str()))
        .collect();
    for (label, disabled) in [("arithmetic-enabled", false), ("arithmetic-disabled", true)] {
        let project = directory.join(label);
        fs::create_dir(&project).map_err(|error| error.to_string())?;
        fs::write(project.join("main.omg"), &source).map_err(|error| error.to_string())?;
        fs::write(
            project.join("build.omg"),
            include_str!("../../../tests/fixtures/optimization/differential/build.omg"),
        )
        .map_err(|error| error.to_string())?;
        let report = directory.join(format!("{label}.txt"));
        let mut command = Command::new(cli);
        command
            .current_dir(&project)
            .stdin(Stdio::null())
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args([
                "build",
                "--target",
                host,
                "--compare-tests",
                "--stats",
                "--report-file",
            ])
            .arg(&report);
        if disabled {
            command.arg("--no-opt");
        }
        let status = execution::run_with_timeout(
            command.arg("build.omg"),
            directory,
            label,
            Duration::from_secs(60),
        )?;
        if !status.success() {
            return Err(format!(
                "{label} seed={seed} failed: {status}, see {}",
                directory.display()
            ));
        }
        let text = String::from_utf8(execution::read_bounded(&report)?)
            .map_err(|error| error.to_string())?;
        let mut stats = text
            .lines()
            .filter(|line| line.starts_with("optimizer: psi_passes="));
        let (psi, native) = if disabled { (0, 0) } else { (6, 1) };
        if !stats.next().is_some_and(|line| {
            line.starts_with(&format!("optimizer: psi_passes={psi} "))
                && line.contains(&format!(" native_selected={native} "))
        }) || stats.next().is_some()
        {
            return Err(format!("{label} unexpected optimization policy"));
        }
        let tests = super::compare_roster(&roster, &text, host)
            .map_err(|error| format!("{label}: {error}"))?;
        execution::write_json(
            &directory.join(format!("{label}-passed.json")),
            &serde_json::json!({"host":host,"seed":seed,"tests":tests,"disabled":disabled}),
        )?;
    }
    Ok(())
}

#[test]
fn seeded_source_is_reproducible_and_bounded() {
    let source = arithmetic_source(DEFAULT_SEED, CASES);
    assert_eq!(source, arithmetic_source(DEFAULT_SEED, CASES));
    assert_ne!(source, arithmetic_source(0, CASES));
    assert_eq!(source.matches("machine case_").count(), CASES);
    assert_eq!(source.matches("expect(compute_").count(), 4 * CASES);
}
