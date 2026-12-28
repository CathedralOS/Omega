// Verifies `--timings` stage telemetry, unit continuity across Psi and native stages, spill trial reporting, and standalone side-table execution.

use super::support;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

const FIXTURE: &str = "tests/fixtures/calls/run/indexed_case_discriminator/build.omg";

#[derive(Debug)]
struct TimingRow {
    scope: String,
    stage: String,
    elapsed_us: u128,
    measurements: u64,        // Always >= 1; enforced when parsing timing rows.
    input_units: Option<u64>, // Paired with `input_kind`: both `Some` or both `None`.
    input_kind: Option<String>,
    output_units: Option<u64>, // Paired with `output_kind`: both `Some` or both `None`.
    output_kind: Option<String>,
}

fn scratch_directory(label: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock")
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "omega-timings-{label}-{}-{nonce}",
        std::process::id()
    ));
    std::fs::create_dir_all(&directory).expect("create scratch dir");
    directory
}

fn parse_unit_pair(text: &str, line: &str) -> (u64, String) {
    let (count, kind) = text
        .trim()
        .split_once(' ')
        .unwrap_or_else(|| panic!("invalid unit pair `{text}` in `{line}`"));
    let parsed = count
        .parse::<u64>()
        .unwrap_or_else(|error| panic!("invalid unit count `{count}` in `{line}`: {error}"));
    (parsed, kind.trim().to_owned())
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
        let Some((ms_part, rest)) = line.split_once(" ms  ") else {
            continue;
        };
        let Ok(elapsed_ms) = ms_part.trim().parse::<f64>() else {
            continue;
        };
        let Some((scope, after_scope)) = rest.split_once(" / ") else {
            continue;
        };
        let Some((stage, bracket_tail)) = after_scope.split_once("  [n=") else {
            continue;
        };
        let Some((measurement_count_text, after_bracket)) = bracket_tail.split_once(']') else {
            continue;
        };
        let measurements = measurement_count_text
            .parse::<u64>()
            .unwrap_or_else(|error| panic!("invalid measurements in `{line}`: {error}"));
        assert!(measurements >= 1, "zero measurements in `{line}`");
        let units_part = after_bracket
            .trim()
            .strip_prefix('(')
            .and_then(|units_suffix| units_suffix.strip_suffix(')'))
            .map(|units_and_rate| {
                units_and_rate
                    .split_once(", ")
                    .map_or(units_and_rate, |(units, _rate)| units)
            });
        let (input_units, input_kind, output_units, output_kind) = match units_part {
            None => (None, None, None, None),
            Some(units) => {
                if let Some((input_text, output_text)) = units.split_once(" -> ") {
                    let (input_count, input_kind) = parse_unit_pair(input_text, line);
                    let (output_count, output_kind) = parse_unit_pair(output_text, line);
                    (
                        Some(input_count),
                        Some(input_kind),
                        Some(output_count),
                        Some(output_kind),
                    )
                } else if let Some(output_text) = units.strip_prefix("-> ") {
                    let (output_count, output_kind) = parse_unit_pair(output_text, line);
                    (None, None, Some(output_count), Some(output_kind))
                } else if let Some(input_text) = units.strip_prefix("in ") {
                    let (input_count, input_kind) = parse_unit_pair(input_text, line);
                    (Some(input_count), Some(input_kind), None, None)
                } else if let Some(output_text) = units.strip_prefix("out ") {
                    let (output_count, output_kind) = parse_unit_pair(output_text, line);
                    (None, None, Some(output_count), Some(output_kind))
                } else {
                    (None, None, None, None)
                }
            }
        };
        rows.push(TimingRow {
            scope: scope.trim().to_owned(),
            stage: stage.trim().to_owned(),
            elapsed_us: (elapsed_ms * 1000.0).round() as u128,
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
        "unexpected input_kind for {row:?}"
    );
    assert_eq!(
        row.output_kind.as_deref(),
        Some(expected_output_kind),
        "unexpected output_kind for {row:?}"
    );
    assert!(
        row.input_units.unwrap_or(0) > 0,
        "expected non-zero input_units for {row:?}"
    );
    assert!(
        row.output_units.unwrap_or(0) > 0,
        "expected non-zero output_units for {row:?}"
    );
    assert!(
        row.measurements >= 1,
        "expected at least one measurement for {row:?}"
    );
    let _ = row.elapsed_us;
}

#[test]
fn check_timings_tsv_emits_split_lex_parse_and_matching_stage_counts() {
    let scratch = scratch_directory("check");
    let cache = scratch.join("cache");
    std::fs::create_dir_all(&cache).expect("create cache dir");
    let fixture = support::repository_root().join(FIXTURE);

    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--timings", "--target", "linux_x86_64"])
        .arg(&fixture)
        .env("OMEGA_CACHE_DIR", &cache)
        .stdin(Stdio::null())
        .output()
        .expect("run omega --check --timings");
    let _ = std::fs::remove_dir_all(&scratch);

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "omega --check failed:\n{stderr}");

    let rows = parse_timing_rows(&stderr);
    let load = find_row(
        &rows,
        "Build",
        "Source acquisition: SourcePaths -> SourceFiles",
    );
    assert_nonzero_counts(load, "files", "bytes");

    let lex = find_row(&rows, "Build", "Psi 00: SourceFiles -> TokenStreams");
    let parse = find_row(&rows, "Build", "Psi 01: TokenStreams -> SyntaxTrees");
    assert_nonzero_counts(lex, "bytes", "tokens");
    assert_nonzero_counts(parse, "tokens", "syntax_nodes");
    assert_eq!(
        lex.output_units, parse.input_units,
        "Psi 00 output tokens must equal Psi 01 input tokens"
    );

    let build_resolve = find_row_any(
        &rows,
        "Build",
        &[
            "Psi 02: SyntaxTrees -> ResolvedSideTable",
            "Psi 02: SyntaxTrees -> SymbolResolvedTrees",
        ],
    );
    let build_type = find_row_any(
        &rows,
        "Build",
        &[
            "Psi 03: ResolvedSideTable -> TypedSideTable",
            "Psi 03: SymbolResolvedTrees -> TypedTrees",
        ],
    );
    let build_prepare = find_row_any(
        &rows,
        "Build",
        &[
            "Psi 04: TypedSideTable -> PreparedSideTable",
            "Psi 04: TypedTrees -> PreparedTypedTrees",
            "typed-source-preparation: TypedSideTable -> PreparedSideTable",
            "typed-source-preparation: TypedTrees -> PreparedTypedTrees",
        ],
    );
    let build_lower = find_row_any(
        &rows,
        "Build",
        &[
            "Psi 05: PreparedSideTable -> LoweredProgram",
            "Psi 05: PreparedTypedTrees -> LoweredProgram",
        ],
    );
    let build_check = find_row(&rows, "Build", "Psi 06: LoweredProgram -> CheckedProgram");
    let _build_interpret = find_row(
        &rows,
        "Build",
        "Build/interpret: ProducedTerminalProgram -> ReturnedBuild",
    );
    assert_nonzero_counts(build_resolve, "syntax_nodes", "symbols");
    assert_nonzero_counts(build_type, "symbols", "typed_nodes");
    assert_nonzero_counts(build_prepare, "typed_nodes", "prepared_bodies");
    assert_nonzero_counts(build_lower, "prepared_bodies", "lowered_instructions");
    assert_nonzero_counts(build_check, "lowered_instructions", "checked_instructions");
    assert_eq!(
        build_lower.output_units, build_check.input_units,
        "Build Stage 05 output lowered_instructions must equal Build Stage 06 input lowered_instructions"
    );

    let resolve = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 02: SyntaxTrees -> ResolvedSideTable",
            "Psi 02: SyntaxTrees -> SymbolResolvedTrees",
        ],
    );
    let typing = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 03: ResolvedSideTable -> TypedSideTable",
            "Psi 03: SymbolResolvedTrees -> TypedTrees",
        ],
    );
    let prepare = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 04: TypedSideTable -> PreparedSideTable",
            "Psi 04: TypedTrees -> PreparedTypedTrees",
            "typed-source-preparation: TypedSideTable -> PreparedSideTable",
            "typed-source-preparation: TypedTrees -> PreparedTypedTrees",
        ],
    );
    let lower = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 05: PreparedSideTable -> LoweredProgram",
            "Psi 05: PreparedTypedTrees -> LoweredProgram",
        ],
    );
    let check = find_row(
        &rows,
        "Product (source)",
        "Psi 06: LoweredProgram -> CheckedProgram",
    );
    let publish = find_row(
        &rows,
        "Product (source)",
        "Psi 07: CheckedPublicationModule -> TerminalProgramProduct",
    );

    assert_nonzero_counts(resolve, "syntax_nodes", "symbols");
    assert_nonzero_counts(typing, "symbols", "typed_nodes");
    assert_nonzero_counts(prepare, "typed_nodes", "prepared_bodies");
    assert_nonzero_counts(lower, "prepared_bodies", "lowered_instructions");
    assert_nonzero_counts(check, "lowered_instructions", "checked_instructions");
    assert_nonzero_counts(publish, "lowered_instructions", "psi_bytes");
    assert_eq!(
        lower.output_units, check.input_units,
        "Stage 05 output lowered_instructions must equal Stage 06 input lowered_instructions"
    );
}

#[test]
fn spill_trials_have_separate_timings_and_one_published_image() {
    let scratch = scratch_directory("spill-trials");
    let project = scratch.join("project");
    std::fs::create_dir_all(&project).expect("create spill project dir");
    std::fs::write(
        project.join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "spill_trial_probe" };
    Optimizations::enable(@mutable builder.optimizations, Optimization::AdvancedSpillRecovery);
    Optimizations::enable(@mutable builder.optimizations, Optimization::RematerializationAlternatives);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SimultaneousObstructionCoverage);
    // Keep mix and main separate so allocation compares recovery plans.
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::emit_report(@mutable builder.optimizations);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .expect("write build.omg");
    std::fs::write(
        project.join("main.omg"),
        r#"machine mix(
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
"#,
    )
    .expect("write main.omg");
    let fixture = project.join("build.omg");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(scratch.join("build"))
        .arg(fixture)
        .env_remove("OMEGA_ALLOCATION_DIR")
        .env("OMEGA_CACHE_DIR", scratch.join("cache"))
        .stdin(Stdio::null())
        .output()
        .expect("run spill trial build");
    let _ = std::fs::remove_dir_all(&scratch);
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
    let scratch = scratch_directory("build");
    let cache = scratch.join("cache");
    let build_tsv = scratch.join("build-tsv");
    let build_human = scratch.join("build-human");
    std::fs::create_dir_all(&cache).expect("create cache dir");
    std::fs::create_dir_all(&build_tsv).expect("create build_tsv dir");
    std::fs::create_dir_all(&build_human).expect("create build_human dir");
    let fixture = support::repository_root().join(FIXTURE);

    let human_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(&build_human)
        .arg(&fixture)
        .env("OMEGA_CACHE_DIR", &cache)
        .stdin(Stdio::null())
        .output()
        .expect("run omega build --timings");

    let _ = std::fs::remove_dir_all(&scratch);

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

    let lex = find_row(&rows, "Build", "Psi 00: SourceFiles -> TokenStreams");
    let parse = find_row(&rows, "Build", "Psi 01: TokenStreams -> SyntaxTrees");
    assert_nonzero_counts(lex, "bytes", "tokens");
    assert_nonzero_counts(parse, "tokens", "syntax_nodes");
    assert_eq!(lex.output_units, parse.input_units);

    let lower = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 05: PreparedSideTable -> LoweredProgram",
            "Psi 05: PreparedTypedTrees -> LoweredProgram",
        ],
    );
    let check = find_row(
        &rows,
        "Product (source)",
        "Psi 06: LoweredProgram -> CheckedProgram",
    );
    assert_nonzero_counts(lower, "prepared_bodies", "lowered_instructions");
    assert_nonzero_counts(check, "lowered_instructions", "checked_instructions");
    assert_eq!(lower.output_units, check.input_units);

    let abstract_lowering = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 02 lowering: BoundProgram -> AbstractOperations",
    );
    let target_lowering = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 03: AbstractOperations -> TargetOperations",
    );
    let instruction_selection = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 04: TargetOperations -> SelectedInstructions",
    );
    let frame_layout = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 06: OptimizedInstructions -> FramedBody",
    );
    let instruction_encoding = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 07: BoundBody -> EncodedBody",
    );
    let object_emission = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 08: EncodedBody -> BodyObjects",
    );
    let image_linking = find_row(
        &rows,
        "Product (linux_x86_64)",
        "Native 09: Objects -> ExecutableImage",
    );

    assert_nonzero_counts(abstract_lowering, "psi_ops", "abstract_ops");
    assert_nonzero_counts(target_lowering, "abstract_ops", "target_ops");
    assert_nonzero_counts(instruction_selection, "target_ops", "machine_instructions");
    assert_nonzero_counts(frame_layout, "machine_instructions", "machine_instructions");
    assert_nonzero_counts(
        instruction_encoding,
        "machine_instructions",
        "machine_instructions",
    );
    assert_nonzero_counts(object_emission, "machine_instructions", "emitted_bytes");
    assert_nonzero_counts(image_linking, "objects", "emitted_bytes");
    assert_eq!(
        target_lowering.output_units,
        instruction_selection.input_units
    );
    assert_eq!(
        instruction_encoding.output_units,
        object_emission.input_units
    );

    let human_stderr = String::from_utf8_lossy(&human_output.stderr);
    assert!(
        human_output.status.success(),
        "omega build --timings failed:\n{human_stderr}"
    );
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
    let scratch = scratch_directory("refusal");
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/analyze/source/invalid/type_mismatch/main.omg");
    let build_directory = scratch.join("build");
    let run = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .arg("build")
            .arg("--build-dir")
            .arg(&build_directory)
            .args(extra)
            .arg(&fixture)
            .stdin(Stdio::null())
            .output()
            .expect("run type mismatch build")
    };
    let plain = run(&[]);
    let measured = run(&["--timings"]);
    let _ = std::fs::remove_dir_all(&scratch);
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
    let scratch = scratch_directory("side-table-check-run");
    let cache = scratch.join("cache");
    std::fs::create_dir_all(&cache).expect("create cache dir");
    let positive_path = scratch.join("ok.omg");
    std::fs::write(
        &positive_path,
        "machine double(value: u64) -> u64\n\
         requires value <= 100\n\
         ensures result == value + value\n\
         {\n\
             value + value\n\
         }\n\
         machine main() {\n\
             let _answer: u64 = double(21);\n\
         }\n",
    )
    .expect("write positive standalone program");

    let check_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["--check", "--timings"])
        .arg(&positive_path)
        .env("OMEGA_CACHE_DIR", &cache)
        .stdin(Stdio::null())
        .output()
        .expect("run omega --check --timings");
    let check_stderr = String::from_utf8_lossy(&check_output.stderr);
    assert!(
        check_output.status.success(),
        "omega --check failed on valid standalone program:\n{check_stderr}"
    );
    let rows = parse_timing_rows(&check_stderr);
    let resolve = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 02: SyntaxTrees -> ResolvedSideTable",
            "Psi 02: SyntaxTrees -> SymbolResolvedTrees",
        ],
    );
    let typing = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 03: ResolvedSideTable -> TypedSideTable",
            "Psi 03: SymbolResolvedTrees -> TypedTrees",
        ],
    );
    let prepare = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 04: TypedSideTable -> PreparedSideTable",
            "Psi 04: TypedTrees -> PreparedTypedTrees",
            "typed-source-preparation: TypedSideTable -> PreparedSideTable",
            "typed-source-preparation: TypedTrees -> PreparedTypedTrees",
        ],
    );
    let lower = find_row_any(
        &rows,
        "Product (source)",
        &[
            "Psi 05: PreparedSideTable -> LoweredProgram",
            "Psi 05: PreparedTypedTrees -> LoweredProgram",
        ],
    );
    assert_nonzero_counts(resolve, "syntax_nodes", "symbols");
    assert_nonzero_counts(typing, "symbols", "typed_nodes");
    assert_nonzero_counts(prepare, "typed_nodes", "prepared_bodies");
    assert_nonzero_counts(lower, "prepared_bodies", "lowered_instructions");

    let run_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .arg("run")
        .arg(&positive_path)
        .env("OMEGA_CACHE_DIR", &cache)
        .stdin(Stdio::null())
        .output()
        .expect("run omega run on standalone program");
    assert!(
        run_output.status.success(),
        "omega run failed on valid standalone program:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run_output.stdout),
        String::from_utf8_lossy(&run_output.stderr),
    );

    // Negative twin: unproved postcondition must be refused fail-closed by omega --check.
    let negative_path = scratch.join("bad.omg");
    std::fs::write(
        &negative_path,
        "machine broken(value: u64) -> u64\n\
         requires value <= 100\n\
         ensures result == value + 1\n\
         {\n\
             value\n\
         }\n\
         machine main() {\n\
             let _answer: u64 = broken(21);\n\
         }\n",
    )
    .expect("write negative standalone program");
    let bad_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .arg("--check")
        .arg(&negative_path)
        .env("OMEGA_CACHE_DIR", &cache)
        .stdin(Stdio::null())
        .output()
        .expect("run omega --check on invalid standalone program");
    let _ = std::fs::remove_dir_all(&scratch);
    assert!(
        !bad_output.status.success(),
        "omega --check must refuse unproved postcondition on standalone side-table path"
    );
}
