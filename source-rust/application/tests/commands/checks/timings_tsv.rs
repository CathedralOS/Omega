// Verifies `--timings` stage telemetry, unit continuity across Psi and native stages,
// spill trial reporting, and standalone side-table execution.

use super::{build_manifest, project, support};
use std::path::Path;

const FIXTURE: &str = "tests/fixtures/calls/run/indexed_case_discriminator/build.omg";
const RESOLVE_STAGES: &[&str] = &[
    "Psi 02: SyntaxTrees -> ResolvedSideTable",
    "Psi 02: SyntaxTrees -> SymbolResolvedTrees",
];
const TYPE_STAGES: &[&str] = &[
    "Psi 03: ResolvedSideTable -> TypedSideTable",
    "Psi 03: SymbolResolvedTrees -> TypedTrees",
];
const PREPARE_STAGES: &[&str] = &[
    "Psi 04: TypedSideTable -> PreparedSideTable",
    "Psi 04: TypedTrees -> PreparedTypedTrees",
    "typed-source-preparation: TypedSideTable -> PreparedSideTable",
    "typed-source-preparation: TypedTrees -> PreparedTypedTrees",
];
const LOWER_STAGES: &[&str] = &[
    "Psi 05: PreparedSideTable -> LoweredProgram",
    "Psi 05: PreparedTypedTrees -> LoweredProgram",
];

#[derive(Debug)]
struct TimingRow {
    scope: String,
    stage: String,
    elapsed_us: u128,
    measurements: u64,
    input_units: Option<u64>,
    input_kind: Option<String>,
    output_units: Option<u64>,
    output_kind: Option<String>,
}

fn parse_unit_pair(text: &str, line: &str) -> (u64, String) {
    let (count_text, unit_kind) = text
        .trim()
        .split_once(' ')
        .unwrap_or_else(|| panic!("invalid unit pair `{text}` in `{line}`"));
    let parsed_count = count_text
        .parse::<u64>()
        .unwrap_or_else(|error| panic!("invalid unit count `{count_text}` in `{line}`: {error}"));
    (parsed_count, unit_kind.trim().to_owned())
}

fn parse_timing_rows(stderr: &str) -> Vec<TimingRow> {
    assert!(
        stderr
            .lines()
            .any(|line| line.starts_with("Work counters:")),
        "missing `Work counters:` summary row in stderr:\n{stderr}"
    );
    let mut rows = Vec::new();
    for line in stderr.lines() {
        let Some((millis_text, rest)) = line.split_once(" ms  ") else {
            continue;
        };
        let Ok(elapsed_millis) = millis_text.trim().parse::<f64>() else {
            continue;
        };
        let Some((scope, after_scope)) = rest.split_once(" / ") else {
            continue;
        };
        let Some((stage, bracket_tail)) = after_scope.split_once("  [n=") else {
            continue;
        };
        let Some((measurements_text, after_bracket)) = bracket_tail.split_once(']') else {
            continue;
        };
        let measurements = measurements_text
            .parse::<u64>()
            .unwrap_or_else(|error| panic!("invalid measurements in `{line}`: {error}"));
        assert!(measurements >= 1, "zero measurements in `{line}`");
        let units_part = after_bracket
            .trim()
            .strip_prefix('(')
            .and_then(|suffix| suffix.strip_suffix(')'))
            .map(|units_and_rate| {
                units_and_rate
                    .split_once(", ")
                    .map_or(units_and_rate, |(units, _rate)| units)
            });
        let (input_units, input_kind, output_units, output_kind) = match units_part {
            Some(units) if units.contains(" -> ") => {
                let (input_text, output_text) = units.split_once(" -> ").unwrap();
                let (input_count, input_name) = parse_unit_pair(input_text, line);
                let (output_count, output_name) = parse_unit_pair(output_text, line);
                (
                    Some(input_count),
                    Some(input_name),
                    Some(output_count),
                    Some(output_name),
                )
            }
            Some(units) if units.starts_with("-> ") || units.starts_with("out ") => {
                let output_text = units
                    .strip_prefix("-> ")
                    .or_else(|| units.strip_prefix("out "))
                    .unwrap();
                let (output_count, output_name) = parse_unit_pair(output_text, line);
                (None, None, Some(output_count), Some(output_name))
            }
            Some(units) if units.starts_with("in ") => {
                let (input_count, input_name) =
                    parse_unit_pair(units.strip_prefix("in ").unwrap(), line);
                (Some(input_count), Some(input_name), None, None)
            }
            _ => (None, None, None, None),
        };
        rows.push(TimingRow {
            scope: scope.trim().to_owned(),
            stage: stage.trim().to_owned(),
            elapsed_us: (elapsed_millis * 1000.0).round() as u128,
            measurements,
            input_units,
            input_kind,
            output_units,
            output_kind,
        });
    }
    assert!(!rows.is_empty(), "expected timing phase rows in:\n{stderr}");
    rows
}

fn find_row<'a>(rows: &'a [TimingRow], scope_prefix: &str, stage: &str) -> &'a TimingRow {
    find_row_any(rows, scope_prefix, &[stage])
}

fn find_row_any<'a>(rows: &'a [TimingRow], scope_prefix: &str, stages: &[&str]) -> &'a TimingRow {
    rows.iter()
        .find(|row| {
            row.scope.starts_with(scope_prefix) && stages.iter().any(|stage| row.stage == *stage)
        })
        .unwrap_or_else(|| {
            panic!("missing row for scope `{scope_prefix}` and stages `{stages:?}` in:\n{rows:#?}")
        })
}

fn assert_nonzero_counts(row: &TimingRow, expected_input_kind: &str, expected_output_kind: &str) {
    assert_eq!(
        row.input_kind.as_deref(),
        Some(expected_input_kind),
        "{row:?}"
    );
    assert_eq!(
        row.output_kind.as_deref(),
        Some(expected_output_kind),
        "{row:?}"
    );
    assert!(
        row.input_units.unwrap_or(0) > 0,
        "zero input_units: {row:?}"
    );
    assert!(
        row.output_units.unwrap_or(0) > 0,
        "zero output_units: {row:?}"
    );
    assert!(row.measurements >= 1, "zero measurements: {row:?}");
    let _ = row.elapsed_us;
}

fn assert_lex_parse_continuity(rows: &[TimingRow]) {
    let lex = find_row(rows, "Build", "Psi 00: SourceFiles -> TokenStreams");
    let parse = find_row(rows, "Build", "Psi 01: TokenStreams -> SyntaxTrees");
    assert_nonzero_counts(lex, "bytes", "tokens");
    assert_nonzero_counts(parse, "tokens", "syntax_nodes");
    assert_eq!(
        lex.output_units, parse.input_units,
        "Psi 00 output tokens must equal Psi 01 input tokens"
    );
}

fn assert_side_table_stages<'a>(rows: &'a [TimingRow], scope_prefix: &str) -> &'a TimingRow {
    let resolve = find_row_any(rows, scope_prefix, RESOLVE_STAGES);
    let typing = find_row_any(rows, scope_prefix, TYPE_STAGES);
    let prepare = find_row_any(rows, scope_prefix, PREPARE_STAGES);
    let lower = find_row_any(rows, scope_prefix, LOWER_STAGES);
    assert_nonzero_counts(resolve, "syntax_nodes", "symbols");
    assert_nonzero_counts(typing, "symbols", "typed_nodes");
    assert_nonzero_counts(prepare, "typed_nodes", "prepared_bodies");
    assert_nonzero_counts(lower, "prepared_bodies", "lowered_instructions");
    lower
}

fn run_with_cache(
    working_directory: &Path,
    cache_directory: &Path,
    arguments: &[&str],
) -> std::process::Output {
    std::fs::create_dir_all(cache_directory).expect("create cache dir");
    project::omega_with_env(
        working_directory,
        arguments,
        &[("OMEGA_CACHE_DIR", cache_directory.to_str().unwrap())],
    )
}

#[test]
fn check_timings_tsv_emits_split_lex_parse_and_matching_stage_counts() {
    let scratch_directory = project::stage("omega-timings-check", &[]);
    let fixture_path = support::repository_root().join(FIXTURE);
    let output = run_with_cache(
        scratch_directory.path(),
        &scratch_directory.path().join("cache"),
        &[
            "--check",
            "--timings",
            "--target",
            "linux_x86_64",
            fixture_path.to_str().unwrap(),
        ],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "omega --check failed:\n{stderr}");

    let rows = parse_timing_rows(&stderr);
    assert_nonzero_counts(
        find_row(
            &rows,
            "Build",
            "Source acquisition: SourcePaths -> SourceFiles",
        ),
        "files",
        "bytes",
    );
    assert_lex_parse_continuity(&rows);

    let build_lower = assert_side_table_stages(&rows, "Build");
    let build_check = find_row(&rows, "Build", "Psi 06: LoweredProgram -> CheckedProgram");
    let _build_interpret = find_row(
        &rows,
        "Build",
        "Build/interpret: ProducedTerminalProgram -> ReturnedBuild",
    );
    assert_nonzero_counts(build_check, "lowered_instructions", "checked_instructions");
    assert_eq!(
        build_lower.output_units, build_check.input_units,
        "Build Stage 05 output lowered_instructions must equal Build Stage 06 input lowered_instructions"
    );

    let product_lower = assert_side_table_stages(&rows, "Product (source)");
    let product_check = find_row(
        &rows,
        "Product (source)",
        "Psi 06: LoweredProgram -> CheckedProgram",
    );
    let product_publish = find_row(
        &rows,
        "Product (source)",
        "Psi 07: CheckedPublicationModule -> TerminalProgramProduct",
    );
    assert_nonzero_counts(
        product_check,
        "lowered_instructions",
        "checked_instructions",
    );
    assert_nonzero_counts(product_publish, "lowered_instructions", "psi_bytes");
    assert_eq!(
        product_lower.output_units, product_check.input_units,
        "Stage 05 output lowered_instructions must equal Stage 06 input lowered_instructions"
    );
}

#[test]
fn spill_trials_have_separate_timings_and_one_published_image() {
    let manifest = build_manifest::hosted_application_manifest(
        "spill_trial_probe",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &[
            "AdvancedSpillRecovery",
            "RematerializationAlternatives",
            "SimultaneousObstructionCoverage",
        ],
        &["SelectedAcyclicCallInlining"],
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let program = r#"machine mix(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64, a6: u64, a7: u64,
    a8: u64, a9: u64, a10: u64, a11: u64,
    a12: u64, a13: u64, a14: u64, a15: u64,
    acc: u64,
    n: u64
) -> u64 terminates by n {
    let b0: u64 = (a0 ^ a1) ^ (a2 >> 1u64);
    let b1: u64 = (a1 ^ a2) ^ (a3 >> 1u64);
    let b2: u64 = (a2 ^ a3) ^ (a4 >> 1u64);
    let b3: u64 = (a3 ^ a4) ^ (a5 >> 1u64);
    let b4: u64 = (a4 ^ a5) ^ (a6 >> 1u64);
    let b5: u64 = (a5 ^ a6) ^ (a7 >> 1u64);
    let b6: u64 = (a6 ^ a7) ^ (a8 >> 1u64);
    let b7: u64 = (a7 ^ a8) ^ (a9 >> 1u64);
    let b8: u64 = (a8 ^ a9) ^ (a10 >> 1u64);
    let b9: u64 = (a9 ^ a10) ^ (a11 >> 1u64);
    let b10: u64 = (a10 ^ a11) ^ (a12 >> 1u64);
    let b11: u64 = (a11 ^ a12) ^ (a13 >> 1u64);
    let b12: u64 = (a12 ^ a13) ^ (a14 >> 1u64);
    let b13: u64 = (a13 ^ a14) ^ (a15 >> 1u64);
    let b14: u64 = (a14 ^ a15) ^ (a0 >> 1u64);
    let b15: u64 = (a15 ^ a0) ^ (a1 >> 1u64);
    let next_acc: u64 = acc ^ a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ a5 ^ a6 ^ a7 ^ a8 ^ a9 ^ a10 ^ a11 ^ a12 ^ a13 ^ a14 ^ a15 ^ b0 ^ b1 ^ b2 ^ b3 ^ b4 ^ b5 ^ b6 ^ b7 ^ b8 ^ b9 ^ b10 ^ b11 ^ b12 ^ b13 ^ b14 ^ b15;
    transition n == 0u64 {
        true -> next_acc,
        false -> mix(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, next_acc, n - 1u64)
    }
}
machine main() crashes? Trap {
    let r: u64 = mix(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 4);
    transition r == 0u64 {
        true -> { crash Trap; },
        false -> {}
    }
}
"#;
    let scratch_directory = project::stage(
        "omega-timings-spill-trials",
        &[
            ("project/build.omg", &manifest),
            ("project/main.omg", program),
        ],
    );
    let output = project::omega_command(scratch_directory.path())
        .args([
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "build",
            "project/build.omg",
        ])
        .env_remove("OMEGA_ALLOCATION_DIR")
        .env("OMEGA_CACHE_DIR", scratch_directory.path().join("cache"))
        .output()
        .expect("run spill trial build");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");

    let rows = parse_timing_rows(&stderr);
    let scope = "Product (linux_x86_64)";
    let ordinary = find_row(
        &rows,
        scope,
        "Native spill ordinary: BoundProgram -> TrialImage",
    );
    assert_nonzero_counts(ordinary, "attempts", "images");
    assert_eq!(ordinary.measurements, 1);

    let kept_candidate = stderr.contains("prefer_ordinary=false");
    let preferred_ordinary = stderr.contains("prefer_ordinary=true");
    assert!(kept_candidate ^ preferred_ordinary, "{stderr}");
    if kept_candidate {
        assert!(
            !rows
                .iter()
                .any(|row| row.stage.starts_with("Native spill candidate")),
            "{stderr}"
        );
    } else {
        let candidate = find_row(
            &rows,
            scope,
            "Native spill candidate: BoundProgram -> TrialImage",
        );
        assert_nonzero_counts(candidate, "attempts", "images");
        assert_eq!(candidate.measurements, 1);
        assert!(stderr.contains("recovery selected=ordinary"), "{stderr}");
    }
    assert!(!stderr.contains("Cost {"), "{stderr}");
    assert!(!stderr.contains("score=Some("), "{stderr}");
    assert!(stderr.contains("recovery selected="), "{stderr}");
    assert_eq!(
        find_row(&rows, scope, "Native 09: Objects -> ExecutableImage").measurements,
        1
    );
}

#[test]
fn build_timings_tsv_and_human_timings_report_source_and_native_stage_counts() {
    let scratch_directory = project::stage("omega-timings-build", &[]);
    let fixture_path = support::repository_root().join(FIXTURE);
    let human_output = run_with_cache(
        scratch_directory.path(),
        &scratch_directory.path().join("cache"),
        &[
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "build-human",
            fixture_path.to_str().unwrap(),
        ],
    );
    let human_stderr = String::from_utf8_lossy(&human_output.stderr);
    assert!(
        human_output.status.success(),
        "omega build --timings failed:\n{human_stderr}"
    );
    let rows = parse_timing_rows(&human_stderr);
    assert!(
        !rows
            .iter()
            .any(|row| row.stage.starts_with("Native spill "))
    );
    assert_lex_parse_continuity(&rows);

    let lower = find_row_any(&rows, "Product (source)", LOWER_STAGES);
    let check = find_row(
        &rows,
        "Product (source)",
        "Psi 06: LoweredProgram -> CheckedProgram",
    );
    assert_nonzero_counts(lower, "prepared_bodies", "lowered_instructions");
    assert_nonzero_counts(check, "lowered_instructions", "checked_instructions");
    assert_eq!(lower.output_units, check.input_units);

    let native_scope = "Product (linux_x86_64)";
    let native_stages = [
        (
            "Native 02 lowering: BoundProgram -> AbstractOperations",
            "psi_ops",
            "abstract_ops",
        ),
        (
            "Native 03: AbstractOperations -> TargetOperations",
            "abstract_ops",
            "target_ops",
        ),
        (
            "Native 04: TargetOperations -> SelectedInstructions",
            "target_ops",
            "machine_instructions",
        ),
        (
            "Native 06: OptimizedInstructions -> FramedBody",
            "machine_instructions",
            "machine_instructions",
        ),
        (
            "Native 07: FramedBody -> EmittedFunction",
            "machine_instructions",
            "emitted_bytes",
        ),
        (
            "Native 08: StreamedBody -> BodyObjects",
            "machine_instructions",
            "emitted_bytes",
        ),
        (
            "Native 09: Objects -> ExecutableImage",
            "objects",
            "emitted_bytes",
        ),
    ];
    let native_rows: Vec<_> = native_stages
        .iter()
        .map(|&(stage, input_kind, output_kind)| {
            let row = find_row(&rows, native_scope, stage);
            assert_nonzero_counts(row, input_kind, output_kind);
            row
        })
        .collect();
    assert_eq!(native_rows[1].output_units, native_rows[2].input_units);
    assert_eq!(native_rows[3].output_units, native_rows[4].input_units);
    assert_eq!(native_rows[4].input_units, native_rows[5].input_units);
    // The published text includes alignment padding between emitted functions.
    assert!(native_rows[5].output_units >= native_rows[4].output_units);

    for expected in [
        "Psi 00: SourceFiles -> TokenStreams",
        "Psi 01: TokenStreams -> SyntaxTrees",
        "Psi 05:",
        "-> LoweredProgram",
        "Psi 06: LoweredProgram -> CheckedProgram",
        "Native 03: AbstractOperations -> TargetOperations",
        "Native 09: Objects -> ExecutableImage",
        "lowered_instructions",
        "Work counters:",
        "total elapsed",
        "timeline / publish_product",
        "Product/assemble:",
        "Product/declaration scope:",
        "Product/member scope:",
        "Product (source) / Psi 04: TypedTrees -> PreparedTypedTrees",
        "Product/settle constants:",
        "Product/settle layouts:",
        "Product/lower declarations:",
        "Product/collect unsafe services:",
        "timeline / compile_native",
    ] {
        assert!(
            human_stderr.contains(expected),
            "missing `{expected}` in human --timings stderr:\n{human_stderr}"
        );
    }
    assert!(
        !human_stderr.contains("# omega-timings-tsv/1"),
        "human --timings should not emit TSV header:\n{human_stderr}"
    );
}

#[test]
fn product_refusal_timings_preserve_the_diagnostic_and_cover_publication() {
    let scratch_directory = project::stage("omega-timings-refusal", &[]);
    let fixture_path = project::fixture_directory("analyze/source/invalid/type_mismatch/main.omg");
    let fixture_text = fixture_path.to_str().unwrap();
    let plain = project::omega(
        scratch_directory.path(),
        &["build", "--build-dir", "build", fixture_text],
    );
    let measured = project::omega(
        scratch_directory.path(),
        &["build", "--build-dir", "build", "--timings", fixture_text],
    );
    assert!(!plain.status.success());
    assert_eq!(measured.status, plain.status);
    assert_eq!(measured.stdout, plain.stdout);
    let trace = String::from_utf8(measured.stderr).unwrap();
    let diagnostic = String::from_utf8(plain.stderr).unwrap();
    assert!(
        !diagnostic.is_empty() && trace.contains(&diagnostic),
        "{trace}"
    );
    for stage in [
        "Product/type diagnostics:",
        "Product/release rejected syntax:",
        "timeline / publish_product",
        "timeline / attribute_product_errors",
    ] {
        assert!(trace.contains(stage), "{trace}");
    }
    assert!(!trace.contains("timeline / compile_native"), "{trace}");
}

#[test]
fn standalone_check_and_run_execute_via_side_tables_and_refuse_invalid_contract() {
    let scratch_directory = project::stage(
        "omega-timings-side-table",
        &[
            (
                "ok.omg",
                "machine double(value: u64) -> u64\n\
                 requires value <= 100\n\
                 ensures result == value + value\n\
                 {\n\
                     value + value\n\
                 }\n\
                 machine main() {\n\
                     let _answer: u64 = double(21);\n\
                 }\n",
            ),
            (
                "bad.omg",
                "machine broken(value: u64) -> u64\n\
                 requires value <= 100\n\
                 ensures result == value + 1\n\
                 {\n\
                     value\n\
                 }\n\
                 machine main() {\n\
                     let _answer: u64 = broken(21);\n\
                 }\n",
            ),
        ],
    );
    let root = scratch_directory.path();
    let cache = root.join("cache");

    let check_output = run_with_cache(root, &cache, &["--check", "--timings", "ok.omg"]);
    let check_stderr = String::from_utf8_lossy(&check_output.stderr);
    assert!(
        check_output.status.success(),
        "omega --check failed on valid standalone program:\n{check_stderr}"
    );
    let rows = parse_timing_rows(&check_stderr);
    assert_side_table_stages(&rows, "Product (source)");

    let run_output = run_with_cache(root, &cache, &["run", "ok.omg"]);
    project::assert_output_succeeds(&run_output, "omega run on valid standalone program");

    // Negative twin: unproved postcondition must be refused fail-closed by omega --check.
    let bad_output = run_with_cache(root, &cache, &["--check", "bad.omg"]);
    assert!(
        !bad_output.status.success(),
        "omega --check must refuse unproved postcondition on standalone side-table path"
    );
}
