//! Maximum-pain `.psi` wire round-trip and build determinism torture suite.
//!
//! Verifies across 44+ diverse complex programs (structs, sums, generics,
//! slices, floats, providers, multi-package builds, native bindings, and all 6
//! hosted targets):
//! 1. Byte-for-byte determinism: compiling the same program twice in fresh
//!    distinct temporary directories produces identical `.psi` bytes and
//!    identical native executable bytes.
//! 2. Full `.psi` round-trip equivalence: `omega --emit-psi out.psi` ->
//!    `omega psi inspect --artifact out.psi` -> `omega run out.psi` ->
//!    `omega --trusted-artifact <manifest> out.psi` succeeds and matches
//!    direct `omega run` and `omega build` 100% bit-for-bit.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod packed_interop;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn blake3_hex(bytes: &[u8]) -> String {
    wire::crypto::blake3::hash(bytes).to_hex().to_string()
}

fn first_diff_offset(left: &[u8], right: &[u8]) -> Option<usize> {
    left.iter()
        .zip(right.iter())
        .position(|(left_byte, right_byte)| left_byte != right_byte)
        .or_else(|| (left.len() != right.len()).then_some(left.len().min(right.len())))
}

fn copy_source_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).expect("create destination directory");
    for entry in fs::read_dir(source).expect("read source directory") {
        let entry = entry.expect("read directory entry");
        let name = entry.file_name();
        let name_text = name.to_string_lossy();
        if name_text.starts_with('.') || name_text == "target" || name_text == "build" {
            continue;
        }
        let from_path = entry.path();
        let to_path = destination.join(&name);
        if from_path.is_dir() {
            copy_source_tree(&from_path, &to_path);
        } else if from_path.is_file() {
            fs::copy(&from_path, &to_path).expect("copy source file");
        }
    }
}

fn require_success(output: &Output, context: &str) -> Result<(), String> {
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{context} failed:\n{}",
            project::combined_output(output)
        ))
    }
}

fn parse_manifest(output: &Output, label: &str) -> String {
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap_or_else(|| {
            panic!(
                "{label}: missing `Psi manifest ` line:\n{}",
                project::combined_output(output)
            )
        })
        .to_owned()
}

fn parse_published_executable(report: &str, prefix: &str, label: &str) -> PathBuf {
    report
        .lines()
        .find_map(|line| line.strip_prefix(prefix))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("{label}: missing `{prefix}` line in report:\n{report}"))
}

fn assert_bytes_identical(left: &[u8], right: &[u8], label: &str) -> Result<(), String> {
    let left_hash = blake3_hex(left);
    let right_hash = blake3_hex(right);
    if left_hash != right_hash || left != right {
        return Err(format!(
            "{label}: non-determinism ({left_hash} vs {right_hash}, len A={}, len B={}, first diff={:?})",
            left.len(),
            right.len(),
            first_diff_offset(left, right)
        ));
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct GuestOutcome {
    exit_code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn run_omega_observed(
    working_directory: &Path,
    arguments: &[&str],
    environment_variables: &[(&str, &str)],
    label: &str,
) -> Result<GuestOutcome, String> {
    let mut full_arguments = vec!["run"];
    full_arguments.extend_from_slice(arguments);
    let output = project::omega_with_env(working_directory, &full_arguments, environment_variables);
    let exit_code = output.status.code().ok_or_else(|| {
        format!(
            "{label}: `omega {}` terminated by signal",
            full_arguments.join(" ")
        )
    })?;
    if matches!(exit_code, 200 | 202 | 203) {
        return Err(format!(
            "{label}: `omega {}` failed (exit {exit_code}):\n{}",
            full_arguments.join(" "),
            project::combined_output(&output)
        ));
    }
    Ok(GuestOutcome {
        exit_code,
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

fn run_binary_observed(
    executable_path: &Path,
    working_directory: &Path,
) -> Result<GuestOutcome, String> {
    let output = Command::new(executable_path)
        .current_dir(working_directory)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("failed to execute {}: {error}", executable_path.display()))?;
    let exit_code = output
        .status
        .code()
        .ok_or_else(|| format!("{} terminated by signal", executable_path.display()))?;
    Ok(GuestOutcome {
        exit_code,
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

fn check_outcomes_match(
    label: &str,
    expected_name: &str,
    expected: &GuestOutcome,
    actual_name: &str,
    actual: &GuestOutcome,
) -> Result<(), String> {
    if expected != actual {
        return Err(format!(
            "{label}: outcome mismatch ({expected_name} exit={} vs {actual_name} exit={})\n\
             {expected_name} stdout: {:?}\n{actual_name} stdout: {:?}\n\
             {expected_name} stderr: {:?}\n{actual_name} stderr: {:?}",
            expected.exit_code,
            actual.exit_code,
            String::from_utf8_lossy(&expected.stdout),
            String::from_utf8_lossy(&actual.stdout),
            String::from_utf8_lossy(&expected.stderr),
            String::from_utf8_lossy(&actual.stderr),
        ));
    }
    Ok(())
}

enum ProgramSource<'a> {
    Sample(&'a str),
    Inline(&'a [(&'a str, &'a str)]),
}

struct TortureCase<'a> {
    name: &'a str,
    source: ProgramSource<'a>,
    test_contained_untrusted_run: bool,
}

fn generate_host_lock(
    source_root: &Path,
    lock_destination: &Path,
    host_target: &str,
    label: &str,
) -> Result<(String, String), String> {
    let review = project::omega(
        source_root,
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            host_target,
            "--dangerously-accept-all",
        ],
    );
    require_success(&review, &format!("{label}: `omega packages update`"))?;
    let lock_source = source_root.join("omega.lock");
    let lock_bytes =
        fs::read(&lock_source).map_err(|error| format!("{label}: read omega.lock: {error}"))?;
    fs::write(lock_destination, &lock_bytes)
        .map_err(|error| format!("{label}: write approved lock: {error}"))?;
    let _ = fs::remove_file(&lock_source);
    Ok((
        lock_destination.to_string_lossy().into_owned(),
        blake3_hex(&lock_bytes),
    ))
}

fn emit_psi_once(
    source_root: &Path,
    artifact_path: &Path,
    targets: &[&str],
    label: &str,
) -> Result<(String, Vec<u8>), String> {
    let mut arguments = vec!["--emit-psi", artifact_path.to_str().unwrap()];
    for target_name in targets {
        arguments.extend(["--target", *target_name]);
    }
    arguments.push("build.omg");
    let output = project::omega(source_root, &arguments);
    require_success(&output, label)?;
    let manifest = parse_manifest(&output, label);
    let bytes = fs::read(artifact_path).expect("read emitted .psi");
    Ok((manifest, bytes))
}

fn build_direct_once(
    source_root: &Path,
    output_directory: &Path,
    report_path: &Path,
    host_target: &str,
    label: &str,
) -> Result<(PathBuf, Vec<u8>), String> {
    let output = project::omega(
        source_root,
        &[
            "build",
            "--target",
            host_target,
            "--build-dir",
            output_directory.to_str().unwrap(),
            "--report-file",
            report_path.to_str().unwrap(),
            "build.omg",
        ],
    );
    require_success(&output, label)?;
    let report = fs::read_to_string(report_path).expect("read direct build report");
    let executable_path = parse_published_executable(&report, "published native output to ", label);
    let bytes = fs::read(&executable_path).expect("read direct executable");
    Ok((executable_path, bytes))
}

fn verify_case_roundtrip_and_determinism(
    case: &TortureCase<'_>,
    host_target: &str,
) -> Result<(), String> {
    let label = case.name;
    let source_directory =
        TemporaryDirectory::create(&format!("psi-det-src-{label}"), false).unwrap();
    let temp_alpha = TemporaryDirectory::create(&format!("psi-det-alpha-{label}"), false).unwrap();
    let temp_beta = TemporaryDirectory::create(&format!("psi-det-beta-{label}"), false).unwrap();
    let consumer = TemporaryDirectory::create(&format!("psi-det-consumer-{label}"), false).unwrap();

    let source_root = source_directory.path().join("project");
    match case.source {
        ProgramSource::Sample(relative_path) => {
            copy_source_tree(
                &project::repository_root().join(relative_path),
                &source_root,
            );
        }
        ProgramSource::Inline(files) => project::write(&source_root, files),
    }

    // 1. Emit .psi twice into differently-named temp directories and verify byte determinism.
    let (manifest_alpha, psi_bytes_alpha) = emit_psi_once(
        &source_root,
        &temp_alpha.path().join("out_a.psi"),
        &[host_target],
        &format!("{label} emit-psi A"),
    )?;
    let (manifest_beta, psi_bytes_beta) = emit_psi_once(
        &source_root,
        &temp_beta.path().join("out_b_longer_name.psi"),
        &[host_target],
        &format!("{label} emit-psi B"),
    )?;
    if manifest_alpha != manifest_beta {
        return Err(format!(
            "{label}: Psi manifest non-determinism ({manifest_alpha} vs {manifest_beta})"
        ));
    }
    assert_bytes_identical(&psi_bytes_alpha, &psi_bytes_beta, &format!("{label} .psi"))?;

    // 2. Inspect saved `.psi` in a source-free consumer directory.
    let consumer_psi = consumer.path().join("product.psi");
    fs::write(&consumer_psi, &psi_bytes_alpha).expect("write consumer product.psi");
    let inspected = project::omega(
        consumer.path(),
        &["psi", "inspect", "--artifact", "product.psi"],
    );
    require_success(&inspected, &format!("{label}: omega psi inspect"))?;
    let inspect_stdout = String::from_utf8_lossy(&inspected.stdout);
    if !inspect_stdout.contains("psi program_fingerprint=") {
        return Err(format!(
            "{label}: inspect missing fingerprint:\n{inspect_stdout}"
        ));
    }

    let lock_pair = if !case.test_contained_untrusted_run {
        Some(generate_host_lock(
            &source_root,
            &consumer.path().join("approved_host.lock"),
            host_target,
            label,
        )?)
    } else {
        None
    };
    let host_environment: Vec<(&str, &str)> = match &lock_pair {
        Some((path, digest)) => vec![
            ("OMEGA_HOST_PACKAGE_LOCK", path.as_str()),
            ("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", digest.as_str()),
        ],
        None => Vec::new(),
    };

    // 3. Direct `omega run build.omg` vs saved `.psi` `omega run`.
    let direct_run = run_omega_observed(
        &source_root,
        &["--target", host_target, "build.omg"],
        &[],
        &format!("{label} direct omega run"),
    )?;
    let trusted_psi_run = run_omega_observed(
        consumer.path(),
        &[
            "--trusted-artifact",
            &manifest_alpha,
            "--target",
            host_target,
            "product.psi",
        ],
        &host_environment,
        &format!("{label} trusted psi run"),
    )?;
    check_outcomes_match(
        label,
        "direct omega run",
        &direct_run,
        "omega run --trusted-artifact product.psi",
        &trusted_psi_run,
    )?;
    if case.test_contained_untrusted_run {
        let contained_run = run_omega_observed(
            consumer.path(),
            &["--target", host_target, "product.psi"],
            &[],
            &format!("{label} contained psi run"),
        )?;
        check_outcomes_match(
            label,
            "direct omega run",
            &direct_run,
            "omega run product.psi (contained)",
            &contained_run,
        )?;
    }

    // 4. Direct `omega build` twice into fresh dirs -> bit-identical native executables.
    let (executable_alpha, executable_bytes_alpha) = build_direct_once(
        &source_root,
        &temp_alpha.path().join("out_direct_a"),
        &temp_alpha.path().join("report_a.txt"),
        host_target,
        &format!("{label} direct build A"),
    )?;
    let (_, executable_bytes_beta) = build_direct_once(
        &source_root,
        &temp_beta.path().join("out_direct_b"),
        &temp_beta.path().join("report_b.txt"),
        host_target,
        &format!("{label} direct build B"),
    )?;
    assert_bytes_identical(
        &executable_bytes_alpha,
        &executable_bytes_beta,
        &format!("{label} direct native executable"),
    )?;

    // 5. Build native executable from saved `.psi` via `--trusted-artifact` -> bit-identical.
    let build_directory_psi = consumer.path().join("out_from_psi");
    let build_from_psi = project::omega_with_env(
        consumer.path(),
        &[
            "--trusted-artifact",
            &manifest_alpha,
            "--target",
            host_target,
            "--build-dir",
            build_directory_psi.to_str().unwrap(),
            "product.psi",
        ],
        &host_environment,
    );
    require_success(&build_from_psi, &format!("{label} trusted-artifact build"))?;
    let executable_psi = parse_published_executable(
        &String::from_utf8_lossy(&build_from_psi.stdout),
        "executable ",
        &format!("{label} trusted-artifact build"),
    );
    let executable_bytes_psi = fs::read(&executable_psi).expect("read executable built from .psi");
    assert_bytes_identical(
        &executable_bytes_alpha,
        &executable_bytes_psi,
        &format!("{label} native executable from .psi vs direct"),
    )?;

    // 6. Execute both native binaries and assert exact agreement with `omega run`.
    let run_directory_direct = temp_alpha.path().join("run_direct");
    let run_directory_psi = consumer.path().join("run_psi");
    fs::create_dir_all(&run_directory_direct).unwrap();
    fs::create_dir_all(&run_directory_psi).unwrap();
    let native_direct_outcome = run_binary_observed(&executable_alpha, &run_directory_direct)?;
    let native_psi_outcome = run_binary_observed(&executable_psi, &run_directory_psi)?;
    check_outcomes_match(
        label,
        "direct omega run",
        &direct_run,
        "native executable (direct build)",
        &native_direct_outcome,
    )?;
    check_outcomes_match(
        label,
        "native executable (direct build)",
        &native_direct_outcome,
        "native executable (from .psi)",
        &native_psi_outcome,
    )
}

const SAMPLE_PROGRAMS: &[(&str, &str)] = &[
    (
        "dijkstra_binary_heap",
        "samples/programs/algorithms/dijkstra_binary_heap",
    ),
    ("horner_eval", "samples/programs/algorithms/horner_eval"),
    (
        "insertion_sort",
        "samples/programs/algorithms/insertion_sort",
    ),
    ("longest_run", "samples/programs/algorithms/longest_run"),
    ("maze_flood", "samples/programs/algorithms/maze_flood"),
    (
        "record_range_search",
        "samples/programs/algorithms/record_range_search",
    ),
    (
        "topological_order",
        "samples/programs/algorithms/topological_order",
    ),
    ("bit_shift", "samples/programs/arithmetic/bit_shift"),
    (
        "collatz_sequence",
        "samples/programs/arithmetic/collatz_sequence",
    ),
    ("digital_root", "samples/programs/arithmetic/digital_root"),
    ("dot_product", "samples/programs/arithmetic/dot_product"),
    ("dual_float", "samples/programs/arithmetic/dual_float"),
    ("euclid_gcd", "samples/programs/arithmetic/euclid_gcd"),
    (
        "fibonacci_golden",
        "samples/programs/arithmetic/fibonacci_golden",
    ),
    (
        "fixed_limb_bignum",
        "samples/programs/arithmetic/fixed_limb_bignum",
    ),
    ("prime_sieve", "samples/programs/arithmetic/prime_sieve"),
    ("stats_compute", "samples/programs/arithmetic/stats_compute"),
    ("xorshift_prng", "samples/programs/arithmetic/xorshift_prng"),
    (
        "generic_counters",
        "samples/programs/basics/generic_counters",
    ),
    ("bitset_sieve", "samples/programs/collections/bitset_sieve"),
    (
        "disjoint_union_find",
        "samples/programs/collections/disjoint_union_find",
    ),
    (
        "generic_ring_buffer",
        "samples/programs/collections/generic_ring_buffer",
    ),
    ("heat_grid", "samples/programs/collections/heat_grid"),
    (
        "matrix_multiply",
        "samples/programs/collections/matrix_multiply",
    ),
    (
        "open_address_map",
        "samples/programs/collections/open_address_map",
    ),
    (
        "run_length_encode",
        "samples/programs/collections/run_length_encode",
    ),
    (
        "segmented_packet_checksum",
        "samples/programs/collections/segmented_packet_checksum",
    ),
    ("subslice_sum", "samples/programs/collections/subslice_sum"),
    (
        "calculator_rpn",
        "samples/programs/interpreters/calculator_rpn",
    ),
    (
        "expression_parser",
        "samples/programs/interpreters/expression_parser",
    ),
    ("stack_vm", "samples/programs/interpreters/stack_vm"),
    (
        "token_interpreter",
        "samples/programs/interpreters/token_interpreter",
    ),
    (
        "quantum_wavepacket_evolution",
        "samples/programs/scientific/quantum_wavepacket_evolution",
    ),
    (
        "variant_record_normalization",
        "samples/programs/scientific/variant_record_normalization",
    ),
    ("enigma", "samples/programs/simulation/enigma"),
    ("game_of_life", "samples/programs/simulation/game_of_life"),
    ("account_ledger", "samples/programs/systems/account_ledger"),
    ("atomics_cross", "samples/programs/systems/atomics_cross"),
    ("bank_ledger", "samples/programs/systems/bank_ledger"),
    (
        "round_robin_jobs",
        "samples/programs/systems/round_robin_jobs",
    ),
    (
        "fletcher_checksum",
        "samples/programs/text/fletcher_checksum",
    ),
    ("huffman_codec", "samples/programs/text/huffman_codec"),
    ("shapes_area", "samples/programs/verification/shapes_area"),
    (
        "verified_sorted_insert",
        "samples/programs/verification/verified_sorted_insert",
    ),
];

const SYNTHETIC_NESTED_SUMS_GENERICS: &str = r#"data Pair<A [copy], B [copy]> [copy] { first: A; second: B; }
data Expr [copy] {
    case Lit(value: i64);
    case Add(left: i64, right: i64);
    case Mul(left: i64, right: i64);
}
machine eval(expr: Expr) -> i64 {
    let outcome: i64 = match expr {
        Expr::Lit { value } -> value,
        Expr::Add { left, right } -> {
            match left >= -1000 && left <= 1000 && right >= -1000 && right <= 1000 {
                true -> left + right,
                false -> 0,
            }
        },
        Expr::Mul { left, right } -> {
            match left >= -1000 && left <= 1000 && right >= -1000 && right <= 1000 {
                true -> left * right,
                false -> 0,
            }
        },
    };
    outcome
}
machine swap_pair<A [copy], B [copy]>(pair: Pair<A, B>) -> Pair<B, A> {
    Pair::<B, A> { first: pair.second, second: pair.first }
}
machine main() crashes? Trap {
    let e1: Expr = Expr::Add { left: 17, right: 25 };
    let e2: Expr = Expr::Mul { left: 6, right: 7 };
    let p: Pair<i64, i64> = Pair::<i64, i64> { first: eval(e1), second: eval(e2) };
    let q: Pair<i64, i64> = swap_pair::<i64, i64>(p);
    transition q.first == 42 && q.second == 42 { true -> ok(), false -> bad(), }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_FLOAT_AND_SLICE_CODEC: &str = r#"data Sample [copy] { weight: f64; scale: f32; tag: u8; }
machine accumulate(items: @[Sample]) -> f64 {
    transition { _ -> step(items, 0.0, 0) }
    machine step(items: @[Sample], total: f64, index: u64) -> f64
        requires index <= items.length terminates by items.length - index {
        transition index < items.length { true -> add_one(items, total, index), false -> total, }
    }
    machine add_one(items: @[Sample], total: f64, index: u64) -> f64
        requires index < items.length terminates by items.length - index {
        let item: Sample = items[index];
        transition { _ -> step(items, total + item.weight, index + 1) }
    }
}
machine main() crashes? Trap {
    let items: [Sample; 4] = [
        Sample { weight: 1.5, scale: 2.0f32, tag: 1u8 },
        Sample { weight: 2.25, scale: 3.0f32, tag: 2u8 },
        Sample { weight: 3.75, scale: 4.0f32, tag: 3u8 },
        Sample { weight: 4.5, scale: 5.0f32, tag: 4u8 }
    ];
    let sum: f64 = accumulate(@items[..]);
    transition sum == 12.0 { true -> ok(), false -> bad(), }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_MULTI_PACKAGE_MAIN: &str = r#"use {kit}/main.omg as kit;
use {mathlib}/main.omg as mathlib;
use helper.omg as helper;

machine main() crashes? Trap {
    let box_val: |kit|::Boxed<i64> = |kit|::wrap::<i64>(10);
    let inner: i64 = box_val.inner;
    transition inner >= -1000 && inner <= 1000 { true -> step_affine(inner), false -> bad(), }
    machine step_affine(inner: i64) crashes? Trap requires inner >= -1000 && inner <= 1000 {
        let boosted: i64 = |mathlib|::affine(inner, 3, 12);
        transition boosted >= -1000000 && boosted <= 1000000 { true -> step_even(boosted), false -> bad(), }
    }
    machine step_even(boosted: i64) crashes? Trap requires boosted >= -1000000 && boosted <= 1000000 {
        let final_val: i64 = |helper|::verify_even(boosted);
        transition final_val == 42 { true -> ok(), false -> bad(), }
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_MULTI_PACKAGE_HELPER: &str = r#"public machine verify_even(value: i64) -> i64
    requires value >= -1000000 && value <= 1000000 {
    transition (value % 2) == 0 { true -> value, false -> value + 1, }
}
"#;

const SYNTHETIC_KIT_MAIN: &str = r#"public data Boxed<T [copy]> [copy] { inner: T; }
public machine wrap<T [copy]>(value: T) -> Boxed<T> { Boxed::<T> { inner: value } }
"#;

const SYNTHETIC_MATHLIB_MAIN: &str = r#"public machine affine(x: i64, slope: i64, bias: i64) -> i64
    requires x >= -1000 && x <= 1000
    requires slope >= -1000 && slope <= 1000
    requires bias >= -1000 && bias <= 1000 {
    x * slope + bias
}
"#;

fn multi_host_application_manifest() -> String {
    build_manifest::hosted_application_manifest(
        "psi_torture_app",
        "|app|::main",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        "",
    )
}

fn run_sample_batch(batch_name: &str, samples: &[(&str, &str)]) {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let mut failures = Vec::new();
    let mut passed = 0usize;
    for &(name, relative_path) in samples {
        let case = TortureCase {
            name,
            source: ProgramSource::Sample(relative_path),
            test_contained_untrusted_run: false,
        };
        match verify_case_roundtrip_and_determinism(&case, host_target) {
            Ok(()) => passed += 1,
            Err(error) => failures.push(error),
        }
    }
    eprintln!(
        "{batch_name}: {passed}/{} passed, {} failed",
        samples.len(),
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "{batch_name}: {} sample program(s) failed:\n\n{}",
        failures.len(),
        failures.join("\n\n---\n\n")
    );
}

#[test]
fn sample_batch_01_algorithms() {
    assert!(SAMPLE_PROGRAMS.len() >= 40);
    run_sample_batch("batch_01_algorithms", &SAMPLE_PROGRAMS[0..7]);
}

#[test]
fn sample_batch_02_arithmetic_part1() {
    run_sample_batch("batch_02_arithmetic_part1", &SAMPLE_PROGRAMS[7..13]);
}

#[test]
fn sample_batch_03_arithmetic_part2() {
    run_sample_batch("batch_03_arithmetic_part2", &SAMPLE_PROGRAMS[13..18]);
}

#[test]
fn sample_batch_04_collections_part1() {
    run_sample_batch("batch_04_collections_part1", &SAMPLE_PROGRAMS[18..24]);
}

#[test]
fn sample_batch_05_collections_part2() {
    run_sample_batch("batch_05_collections_part2", &SAMPLE_PROGRAMS[24..28]);
}

#[test]
fn sample_batch_06_interpreters_and_scientific() {
    run_sample_batch(
        "batch_06_interpreters_and_scientific",
        &SAMPLE_PROGRAMS[28..34],
    );
}

#[test]
fn sample_batch_07_simulation_systems_and_verification() {
    run_sample_batch(
        "batch_07_simulation_systems_and_verification",
        &SAMPLE_PROGRAMS[34..],
    );
}

#[test]
fn synthetic_generics_floats_and_multipackage_psi_roundtrip_and_determinism() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let single_manifest = multi_host_application_manifest();
    let multi_package_manifest = format!(
        "use {{omega}}/build/dependency.omg;\n{}",
        build_manifest::hosted_application_manifest(
            "multi_pkg_torture",
            "|app|::main",
            build_manifest::ALL_HOSTED_TARGETS,
            &[],
            &[],
            &[],
            "    mutable kit_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: \"kit\" });\n\
             \x20   |dependency|::with_alias(@mutable kit_dep, \"kit\");\n\
             \x20   _ = Build::dependency(builder, kit_dep);\n\
             \x20   mutable math_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: \"mathlib\" });\n\
             \x20   |dependency|::with_alias(@mutable math_dep, \"mathlib\");\n\
             \x20   _ = Build::dependency(builder, math_dep);",
        )
    );
    let kit_manifest = build_manifest::package_manifest("kit_pkg", "", "");
    let mathlib_manifest = build_manifest::package_manifest("mathlib_pkg", "", "");
    let cases = [
        TortureCase {
            name: "synthetic_nested_sums_generics",
            source: ProgramSource::Inline(&[
                ("build.omg", &single_manifest),
                ("main.omg", SYNTHETIC_NESTED_SUMS_GENERICS),
            ]),
            test_contained_untrusted_run: true,
        },
        TortureCase {
            name: "synthetic_float_and_slice_codec",
            source: ProgramSource::Inline(&[
                ("build.omg", &single_manifest),
                ("main.omg", SYNTHETIC_FLOAT_AND_SLICE_CODEC),
            ]),
            test_contained_untrusted_run: true,
        },
        TortureCase {
            name: "synthetic_multi_package_build",
            source: ProgramSource::Inline(&[
                ("build.omg", &multi_package_manifest),
                ("main.omg", SYNTHETIC_MULTI_PACKAGE_MAIN),
                ("helper.omg", SYNTHETIC_MULTI_PACKAGE_HELPER),
                ("kit/build.omg", &kit_manifest),
                ("kit/main.omg", SYNTHETIC_KIT_MAIN),
                ("mathlib/build.omg", &mathlib_manifest),
                ("mathlib/main.omg", SYNTHETIC_MATHLIB_MAIN),
            ]),
            test_contained_untrusted_run: true,
        },
    ];
    let failures: Vec<_> = cases
        .iter()
        .filter_map(|case| verify_case_roundtrip_and_determinism(case, host_target).err())
        .collect();
    assert!(
        failures.is_empty(),
        "{} synthetic case(s) failed:\n\n{}",
        failures.len(),
        failures.join("\n\n---\n\n")
    );
}

#[test]
fn all_six_hosted_targets_psi_and_native_determinism() {
    let manifest_source = multi_host_application_manifest();
    let source_directory = project::stage(
        "psi-det-6host-src",
        &[
            ("build.omg", &manifest_source),
            ("main.omg", SYNTHETIC_NESTED_SUMS_GENERICS),
        ],
    );
    let temp_alpha = TemporaryDirectory::create("psi-det-6host-alpha", false).unwrap();
    let temp_beta = TemporaryDirectory::create("psi-det-6host-beta", false).unwrap();
    let consumer = TemporaryDirectory::create("psi-det-6host-consumer", false).unwrap();

    let (manifest_alpha, bytes_alpha) = emit_psi_once(
        source_directory.path(),
        &temp_alpha.path().join("all6_a.psi"),
        build_manifest::ALL_HOSTED_TARGETS,
        "6-target emit A",
    )
    .unwrap();
    let (manifest_beta, bytes_beta) = emit_psi_once(
        source_directory.path(),
        &temp_beta.path().join("all6_b_longer.psi"),
        build_manifest::ALL_HOSTED_TARGETS,
        "6-target emit B",
    )
    .unwrap();
    assert_eq!(
        manifest_alpha, manifest_beta,
        "6-target manifest non-determinism"
    );
    assert_bytes_identical(&bytes_alpha, &bytes_beta, "6-target .psi").unwrap();

    fs::write(consumer.path().join("all6.psi"), &bytes_alpha).unwrap();
    let build_all_six = |output_subdir: &str| -> Vec<PathBuf> {
        let output_directory = consumer.path().join(output_subdir);
        let mut arguments = vec![
            "--trusted-artifact",
            manifest_alpha.as_str(),
            "--build-dir",
            output_directory.to_str().unwrap(),
        ];
        for target_name in build_manifest::ALL_HOSTED_TARGETS {
            arguments.extend(["--target", *target_name]);
        }
        arguments.push("all6.psi");
        let output = project::omega(consumer.path(), &arguments);
        assert!(
            output.status.success(),
            "6-target build ({output_subdir}) failed:\n{}",
            project::combined_output(&output)
        );
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|line| line.strip_prefix("executable "))
            .map(PathBuf::from)
            .collect()
    };

    let first_executables = build_all_six("out_1");
    let second_executables = build_all_six("out_2");
    assert_eq!(
        first_executables.len(),
        build_manifest::ALL_HOSTED_TARGETS.len()
    );
    assert_eq!(
        second_executables.len(),
        build_manifest::ALL_HOSTED_TARGETS.len()
    );
    for (first_path, second_path) in first_executables.iter().zip(second_executables.iter()) {
        assert_bytes_identical(
            &fs::read(first_path).unwrap(),
            &fs::read(second_path).unwrap(),
            &format!(
                "6-target native executable {} vs {}",
                first_path.display(),
                second_path.display()
            ),
        )
        .unwrap();
    }
}
