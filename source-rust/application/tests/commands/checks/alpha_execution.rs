// Checks four-way execution agreement across Psi, host native binaries, the Omega Alpha reference interpreter, and streamed Alpha bootstrap seeds for scalar, float, structural, and atomic programs.
use super::{project, support};
use project_build::observations::{ProcessExitObservation as Exit, trap_presentation};
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use target::TargetProfile;

fn build_pair(root: &Path, host: TargetProfile) -> Output {
    project::omega(
        root,
        &[
            "build",
            "--target",
            host.target_name(),
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "main.omg",
        ],
    )
}

// A broken jump, return address or register restore can spin forever. The
// fixtures do no I/O, so require empty streams and the exact termination.
fn check_execution(case: &str, root: &Path, command: &mut Command, expected: Exit) {
    let mut child = command
        .current_dir(root)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{case}: {command:?}: {error}"));
    let deadline = Instant::now() + Duration::from_secs(30);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            let _ = child.kill();
            child.wait().unwrap();
            panic!("{case}: {command:?} did not terminate");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        Exit::observe(&output.status),
        expected,
        "{case}: {command:?}: {output:?}"
    );
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "{case}: {command:?}: {output:?}"
    );
}

fn check_native(case: &str, root: &Path, host: TargetProfile, trap: bool) {
    let executable = root
        .join("out")
        .join(host.target_name())
        .join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
    let expected = if trap {
        trap_presentation(host).unwrap()
    } else {
        Exit::Exited(0)
    };
    check_execution(
        case,
        root,
        Command::new(executable).stdin(Stdio::null()),
        expected,
    );
}

struct ReferenceBuildLock {
    lock_path: PathBuf,
}

impl Drop for ReferenceBuildLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.lock_path);
    }
}

fn acquire_reference_build_lock(lock_path: &Path) -> ReferenceBuildLock {
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(lock_path)
        {
            Ok(_) => {
                return ReferenceBuildLock {
                    lock_path: lock_path.to_path_buf(),
                };
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
                assert!(
                    Instant::now() < deadline,
                    "timed out waiting for alpha_ref build lock at {}",
                    lock_path.display()
                );
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(error) => {
                panic!(
                    "create alpha_ref build lock {}: {error}",
                    lock_path.display()
                );
            }
        }
    }
}

fn alpha_reference_binary(repo: &Path) -> &'static PathBuf {
    static REFERENCE_BINARY: OnceLock<PathBuf> = OnceLock::new();
    REFERENCE_BINARY.get_or_init(|| {
        let target_dir = repo.join("target");
        fs::create_dir_all(&target_dir)
            .unwrap_or_else(|error| panic!("create {}: {error}", target_dir.display()));
        let _lock = acquire_reference_build_lock(&target_dir.join("alpha_ref_test_bin.lock"));
        let build_dir = target_dir.join("alpha_ref_test_bin");
        let manifest = repo.join("tests/bootstrap/interpreted/alpha/reference/build.omg");
        let build = Command::new(env!("CARGO_BIN_EXE_omega"))
            .arg("build")
            .arg("--build-dir")
            .arg(&build_dir)
            .arg(&manifest)
            .current_dir(repo)
            .stdin(Stdio::null())
            .output()
            .expect("build alpha_ref executable");
        assert!(
            build.status.success(),
            "building alpha_ref failed: {build:?}"
        );
        let executable = build_dir.join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
        assert!(
            executable.is_file(),
            "missing built alpha_ref executable at {}",
            executable.display()
        );
        executable
    })
}

fn alpha_seed() -> Option<PathBuf> {
    let repo = support::repository_root();
    let selection = Command::new("sh")
        .current_dir(repo)
        .args([
            "-ec",
            r#"
. ./tools/bootstrap/alpha/seed_env.sh
[ "$ALPHA_SEED_EXECUTABLE" = 1 ] || exit 77
require_alpha_seed_identity "bootstrap/alpha/$ALPHA_SEED"
printf '%s' "$ALPHA_SEED"
"#,
        ])
        .stdin(Stdio::null())
        .output()
        .expect("select the audited Alpha seed");
    if selection.status.code() == Some(77) {
        return None;
    }
    assert!(selection.status.success(), "{selection:?}");
    Some(
        repo.join("bootstrap/alpha")
            .join(String::from_utf8(selection.stdout).unwrap()),
    )
}

fn alpha_command(seed: &Path, tape: &Path, input: &[u8]) -> Command {
    let program = fs::read(tape).unwrap();
    let path = tape.with_extension("stdin");
    fs::write(
        &path,
        [&(program.len() as u64).to_le_bytes()[..], &program, input].concat(),
    )
    .unwrap();
    let mut command = Command::new(seed);
    command
        .current_dir(tape.parent().unwrap())
        .stdin(fs::File::open(path).unwrap());
    command
}

fn check_tape(case: &str, root: &Path, trap: bool) {
    let repo = support::repository_root();
    let tape = root.join("out/alpha_bootstrap/omega-program.tape");
    let reference = alpha_reference_binary(repo);
    check_execution(
        case,
        root,
        Command::new(reference).arg(&tape).stdin(Stdio::null()),
        Exit::Exited(if trap { 132 } else { 0 }),
    );

    let Some(seed) = alpha_seed() else { return };
    // Alpha seeds use SIGILL on Unix, including arm64 macOS, and
    // STATUS_ILLEGAL_INSTRUCTION on Windows.
    let expected = match (trap, cfg!(windows)) {
        (false, _) => Exit::Exited(0),
        (true, true) => Exit::Exited(0xc000001du32 as i32),
        (true, false) => Exit::Signaled(4),
    };
    check_execution(case, root, &mut alpha_command(&seed, &tape, b""), expected);
}

#[test]
fn alpha_matches_psi_and_native_for_scalar_programs() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    for (case, program, trap) in [
        ("alpha-control-flow", CONTROL_FLOW, false),
        ("alpha-spill-across-calls", PRESSURE, false),
        ("alpha-structural-locals", STRUCTURAL_LOCALS, false),
        ("alpha-borrowed-parameters", BORROWED_PARAMETERS, false),
        (
            "alpha-owned-params-and-results",
            OWNED_PARAMS_AND_RESULTS,
            false,
        ),
        (
            "alpha-borrowed-scalar-refs",
            BORROWED_SCALAR_REFERENCES,
            false,
        ),
        ("alpha-byte-and-view-fields", BYTE_AND_VIEW_FIELDS, false),
        ("alpha-wide-arguments", WIDE_ARGUMENTS, false),
        ("alpha-indirect-calls", INDIRECT_CALLS, false),
        ("alpha-atomics-and-location", ATOMICS_AND_LOCATION, false),
        ("alpha-intentional-trap", INTENTIONAL_TRAP, true),
    ] {
        let directory = project::stage(case, &[("main.omg", program)]);
        let root = directory.path();
        let psi = project::omega(
            root,
            &[
                "run",
                "--target",
                "alpha_bootstrap",
                "--psi-work-budget",
                "100000",
                "main.omg",
            ],
        );
        assert_eq!(
            psi.status.code(),
            Some(if trap { 203 } else { 0 }),
            "{case}: {psi:?}"
        );
        assert!(psi.stdout.is_empty(), "{case}: {psi:?}");
        assert_eq!(
            String::from_utf8_lossy(&psi.stderr).trim_end(),
            if trap { "Psi crash: Trap" } else { "" },
            "{case}: {psi:?}"
        );

        let build = build_pair(root, host);
        assert!(build.status.success(), "{case}: {build:?}");
        check_native(case, root, host, trap);
        check_tape(case, root, trap);
    }
}

#[test]
fn alpha_matches_psi_and_native_for_ieee_float() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let case = "alpha-ieee-float";
    let directory = project::stage(case, &[("main.omg", IEEE_FLOAT_ARITHMETIC)]);
    let root = directory.path();
    let psi = project::omega(
        root,
        &[
            "run",
            "--target",
            "alpha_bootstrap",
            "--psi-work-budget",
            "100000",
            "main.omg",
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{case}: {psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "{case}: {psi:?}"
    );

    let build = build_pair(root, host);
    assert!(build.status.success(), "{case}: {build:?}");
    check_native(case, root, host, false);
    check_tape(case, root, false);
}

#[test]
fn alpha_matches_psi_and_native_for_projected_cases_and_initializers() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let case = "alpha-projected-cases-inits";
    let directory = project::stage(case, &[("main.omg", PROJECTED_CASES_AND_INITS)]);
    let root = directory.path();
    let psi = project::omega(
        root,
        &[
            "run",
            "--target",
            "alpha_bootstrap",
            "--psi-work-budget",
            "100000",
            "main.omg",
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{case}: {psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "{case}: {psi:?}"
    );

    let build = build_pair(root, host);
    assert!(build.status.success(), "{case}: {build:?}");
    check_native(case, root, host, false);
    check_tape(case, root, false);
}

#[test]
fn alpha_matches_psi_and_native_for_accessor_scalar_access() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    // Scalar accessor transfers (u64, signed i16, u8, computed receiver) across all 4 engines.
    let scalar_case = "alpha-accessor-scalar";
    let scalar_dir = project::stage(scalar_case, &[("main.omg", ACCESSOR_SCALAR_TRANSFERS)]);
    let scalar_root = scalar_dir.path();
    let psi = project::omega(
        scalar_root,
        &[
            "run",
            "--target",
            "alpha_bootstrap",
            "--psi-work-budget",
            "100000",
            "main.omg",
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{scalar_case}: {psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "{scalar_case}: {psi:?}"
    );
    let build = build_pair(scalar_root, host);
    assert!(build.status.success(), "{scalar_case}: {build:?}");
    check_native(scalar_case, scalar_root, host, false);
    check_tape(scalar_case, scalar_root, false);
}

#[test]
fn alpha_matches_psi_for_ieee_float_fma() {
    let case = "alpha-ieee-float-fma";
    let directory = project::stage(case, &[("main.omg", IEEE_FLOAT_FMA)]);
    let root = directory.path();
    let psi = project::omega(
        root,
        &[
            "run",
            "--target",
            "alpha_bootstrap",
            "--psi-work-budget",
            "100000",
            "main.omg",
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{case}: {psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "{case}: {psi:?}"
    );

    let build = project::omega(
        root,
        &[
            "build",
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out/alpha_bootstrap",
            "main.omg",
        ],
    );
    assert!(build.status.success(), "{case}: {build:?}");
    check_tape(case, root, false);
}

#[test]
fn alpha_matches_psi_and_native_for_wide_128_and_saturating_arithmetic() {
    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let case = "alpha-wide-128-and-saturating";
    let directory = project::stage(case, &[("main.omg", WIDE_128_AND_SATURATING_ARITHMETIC)]);
    let root = directory.path();
    let psi = project::omega(
        root,
        &[
            "run",
            "--target",
            "alpha_bootstrap",
            "--psi-work-budget",
            "100000",
            "main.omg",
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{case}: {psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "{case}: {psi:?}"
    );

    let build = build_pair(root, host);
    assert!(build.status.success(), "{case}: {build:?}");
    check_native(case, root, host, false);
    check_tape(case, root, false);
}

const CONTROL_FLOW: &str = r#"
machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine difference(a: u64, b: u64) -> u64 { a -% b }

machine reversed(a: u64, b: u64) -> u64 {
    difference(b, a)
}

machine combined(left: u64, right: u64) -> u64 {
    let delta: u64 = reversed(left, right);
    delta +% difference(right, left)
}

machine triangular(n: u64, sum: u64) -> u64
    terminates by n
{
    transition n == 0 {
        true -> sum,
        false -> triangular(n - 1, sum +% n)
    }
}

machine alternating() -> u64 {
    walk(7, 3, 5, 0)

    machine walk(n: u64, a: u64, b: u64, total: u64) -> u64
        terminates by n
    {
        let digit: u64 = match n > 3 {
            true -> a,
            false -> b
        };
        transition n == 0 {
            true -> total,
            false -> walk(n - 1, b, a, total *% 3u64 +% digit)
        }
    }
}

machine widen(value: i8) -> i64 { value as i64 }
machine below(value: i8, limit: i16) -> bool8 { value < limit }
machine negate(value: bool8) -> bool8 { !value }

machine main() crashes? Trap {
    mutable signed: i8 = 127i8;
    signed = signed +% 1i8;
    expect(below(signed, 0i16));
    expect(widen(signed) == -128i64);
    expect(-7i64 / 2i64 == -3i64);
    expect(-7i64 % 2i64 == -1i64);
    expect(negate(false));
    expect(!below(55i8, 55i16));
    expect(55i8 <= 55i8);
    expect(0u8 -% 1u8 == 255u8);
    expect(8u8 *% 32u8 == 0u8);
    expect(!(18446744073709551615u64 < 1u64));
    expect(combined(9, 11) == 4);
    expect(triangular(9, 0) == 45);
    expect(alternating() == 3839);
}
"#;

// Evaluating the innermost eight arguments keeps two groups of seven
// outer operands live. Their weighted positions also detect permutations.
const PRESSURE: &str = r#"
machine combine(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> u64 {
    a +% 2u64 *% b +% 3u64 *% c +% 4u64 *% d +% 5u64 *% e +% 6u64 *% f +% 7u64 *% g +% 8u64 *% h
}

machine pressure(n: u64) -> u64 {
    combine(n +% 1, n +% 2, n +% 3, n +% 4, n +% 5, n +% 6, n +% 7,
        combine(n +% 8, n +% 9, n +% 10, n +% 11, n +% 12, n +% 13, n +% 14,
            combine(n +% 15, n +% 16, n +% 17, n +% 18, n +% 19, n +% 20, n +% 21, n +% 22)))
}

machine main() crashes? Trap {
    transition pressure(3) == 55808 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;

const INTENTIONAL_TRAP: &str = r#"
machine below(value: i8, limit: i16) -> bool8 {
    value < limit
}

machine main() crashes? Trap {
    mutable value: i8 = 127i8;
    value = value +% 1i8;
    transition below(value, 0i16) {
        false -> {},
        true -> { crash Trap; }
    }
}
"#;

const IEEE_FLOAT_ARITHMETIC: &str = r#"
use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/float/float_operations.omg as fop;

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine double_f64(x: f64) -> f64 {
    x + x
}

machine sum_ten_floats(
    a0: f32,
    a1: f64,
    a2: u64,
    a3: u64,
    a4: u64,
    a5: u64,
    a6: u64,
    a7: u64,
    a8: f64,
    a9: f32
) -> f64 {
    let base: f64 = |fop|::F64::from_f32(a0) + a1 + a8 + |fop|::F64::from_f32(a9);
    let ints: u64 = a2 +% a3 +% a4 +% a5 +% a6 +% a7;
    base + |fop|::F64::from_u64(ints)
}

machine main() crashes? Trap {
    // Float parameters, returns, and stack-spilled float arguments beyond 8 registers.
    expect(double_f64(1.5f64) == 3.0f64);
    expect(sum_ten_floats(0.5f32, 1.25f64, 1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 2.0f64, 0.25f32) == 25.0f64);

    // Nearest arithmetic, sqrt, min/max, negate on f32 and f64.
    let a32: f32 = 3.5f32;
    let b32: f32 = 1.25f32;
    expect((a32 + b32) == 4.75f32);
    expect((a32 - b32) == 2.25f32);
    expect((a32 * b32) == 4.375f32);
    expect((7.0f32 / 2.0f32) == 3.5f32);
    expect(|fop|::F32::square_root(9.0f32) == 3.0f32);
    expect(|fop|::FloatSoftware::multiply_then_add_f32(2.0f32, 3.5f32, 0.5f32) == 7.5f32);
    expect(|fop|::F32::minimum(a32, b32) == b32);
    expect(|fop|::F32::maximum(a32, b32) == a32);
    expect(|fop|::F32::negate(b32) == -1.25f32);

    let a64: f64 = 10.5f64;
    let b64: f64 = 2.25f64;
    expect((a64 + b64) == 12.75f64);
    expect((a64 - b64) == 8.25f64);
    expect((a64 * b64) == 23.625f64);
    expect((9.0f64 / 4.0f64) == 2.25f64);
    expect(|fop|::F64::square_root(2.25f64) == 1.5f64);
    expect(|fop|::FloatSoftware::multiply_then_add_f64(3.0f64, 2.5f64, -1.5f64) == 6.0f64);

    // Directed rounding on inexact 1 / 3 and sqrt(2) (both f32 and f64).
    let d32_neg: f32 = |fop|::F32::divide_toward_negative(1.0f32, 3.0f32);
    let d32_pos: f32 = |fop|::F32::divide_toward_positive(1.0f32, 3.0f32);
    expect(|flt|::to_bits(d32_neg) == 0x3eaaaaabu32 -% 1u32);
    expect(|flt|::to_bits(d32_pos) == 0x3eaaaaabu32);
    let s64_zero: f64 = |fop|::F64::square_root_toward_zero(2.0f64);
    let s64_pos: f64 = |fop|::F64::square_root_toward_positive(2.0f64);
    expect(|flt|::to_bits(s64_pos) == |flt|::to_bits(s64_zero) +% 1u64);

    // Bitcast views, signed zero, infinity, NaN, classification, and conversions.
    let neg_zero: f64 = |flt|::from_bits(0x8000000000000000u64);
    expect(neg_zero == 0.0f64);
    expect(|flt|::to_bits(|fop|::F64::square_root(neg_zero)) == 0x8000000000000000u64);
    let nan32: f32 = |flt|::from_bits(0x7fc00000u32);
    expect(|fop|::F32::is_nan(nan32));
    expect(!(nan32 == nan32));
    expect(|fop|::F32::is_subnormal(|flt|::from_bits(0x00000001u32)));
    expect(|fop|::F64::is_infinite(1.0f64 / 0.0f64));
    expect(|fop|::F32::from_f64(1.5f64) == 1.5f32);
    let trunc_i8: i8 = |fop|::I8::from_f64(-42.9f64);
    let trunc_i32: i32 = |fop|::I32::from_f32(123.75f32);
    let trunc_u64: u64 = |fop|::U64::from_f64(42.5f64);
    expect(trunc_i8 == -42i8 && trunc_i32 == 123i32 && trunc_u64 == 42u64);
}
"#;

const IEEE_FLOAT_FMA: &str = r#"
use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/float/float_operations.omg as fop;

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine main() crashes? Trap {
    // Single-rounding FMA preserves the 2^-103 tail of
    // (1 + 2^-52) * (1 + 2^-51) - 1 = 1.5 * 2^-51 + 2^-103,
    // which double-rounded multiply-then-add discards to 1.5 * 2^-51.
    let a64: f64 = |flt|::from_bits(0x3ff0000000000001u64);
    let b64: f64 = |flt|::from_bits(0x3ff0000000000002u64);
    let fma64: f64 = |fop|::F64::fused_multiply_add(a64, b64, -1.0f64);
    let mta64: f64 = (a64 * b64) + (-1.0f64);
    expect(|flt|::to_bits(fma64) == 0x3cc8000000000001u64);
    expect(|flt|::to_bits(mta64) == 0x3cc8000000000000u64);

    // Same single-rounding FMA proof for binary32:
    // (1 + 2^-23) * (1 + 2^-22) - 1 = 1.5 * 2^-22 + 2^-45.
    let a32: f32 = |flt|::from_bits(0x3f800001u32);
    let b32: f32 = |flt|::from_bits(0x3f800002u32);
    let fma32: f32 = |fop|::F32::fused_multiply_add(a32, b32, -1.0f32);
    let mta32: f32 = (a32 * b32) + (-1.0f32);
    expect(|flt|::to_bits(fma32) == 0x34c00001u32);
    expect(|flt|::to_bits(mta32) == 0x34c00000u32);

    // Directed FMA distinguishes exact intermediate cancellation and rounding direction.
    let dfma64_neg: f64 = |fop|::F64::fused_multiply_add_toward_negative(1.0f64, 1.0f64, -1.0f64);
    expect(|flt|::to_bits(dfma64_neg) == 0x8000000000000000u64);
    let dfma32_pos: f32 = |fop|::F32::fused_multiply_add_toward_positive(
        1.0f32,
        |flt|::from_bits(0x00000001u32),
        1.0f32
    );
    expect(|flt|::to_bits(dfma32_pos) == 0x3f800001u32);
    let dfma32_zero: f32 = |fop|::F32::fused_multiply_add_toward_zero(
        1.0f32,
        |flt|::from_bits(0x00000001u32),
        1.0f32
    );
    expect(|flt|::to_bits(dfma32_zero) == 0x3f800000u32);
}
"#;

const WIDE_128_AND_SATURATING_ARITHMETIC: &str = r#"
machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine add_wide_u(a: u128, b: u128) -> u128 { a +% b }
machine sat_mul_wide(a: u128, b: u128) -> u128 { a *| b }
machine mul_wide_i(a: i128, b: i128) -> i128 { a *% b }

machine main() crashes? Trap {
    // 128-bit unsigned and signed wrapping arithmetic, div/rem, shifts, bitwise ops, comparisons.
    let a: u128 = 0x10000000000000001u128;
    let b: u128 = 0x20000000000000002u128;
    expect(sat_mul_wide(10u128, 2u128) == 20u128);
    expect(sat_mul_wide(a, b) == 0xffffffffffffffffffffffffffffffffu128);
    expect(add_wide_u(a, b) == 0x30000000000000003u128);
    expect((b -% a) == a);
    expect((a << 4u32) == 0x100000000000000010u128);
    expect((b >> 1u32) == a);
    expect((a | b) == 0x30000000000000003u128);
    expect((a ^ b) == 0x30000000000000003u128);
    expect((0x30000000000000003u128 & a) == a);
    expect((1000000000000000000000u128 / 10000000000u128) == 100000000000u128);
    expect((1000000000000000000007u128 % 10000000000u128) == 7u128);

    let sa: i128 = -100000000000000000000i128;
    let sb: i128 = 3i128;
    expect(mul_wide_i(sa, sb) == -300000000000000000000i128);
    expect((sa / sb) == -33333333333333333333i128);
    expect((sa % sb) == -1i128);
    expect(sa < 0i128 && (-sa) > 0i128);

    // Saturating arithmetic across signed and unsigned scalar widths up to 64 bits.
    mutable s8: i8 = 126i8;
    s8 = s8 +| 10i8;
    expect(s8 == 127i8);
    expect((-120i8 -| 20i8) == -128i8);
    expect((250u8 +| 20u8) == 255u8);
    expect((5u8 -| 20u8) == 0u8);
    expect((100i8 *| 5i8) == 127i8);
    expect((100u64 *| 2u64) == 200u64);
    expect((18446744073709551615u64 +| 1u64) == 18446744073709551615u64);
}
"#;

const PROJECTED_CASES_AND_INITS: &str = r#"
data Pair [copy] {
    left: u64;
    right: u64;
}

data Status [copy] {
    case Empty;
    case Value(amount: u64);
}

data Entry [copy] {
    id: u64;
    status: Status;
    pair: Pair;
}

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine eval_entry(entry: @Entry) -> u64 {
    match entry.status {
        Status::Empty -> entry.id,
        Status::Value { amount } -> entry.id +% amount
    }
}

machine eval_entry_has_value(entry: @Entry) -> bool8 {
    entry.status in Status::Value
}

machine eval_slice(items: @[Status], idx: u64) -> u64
    requires idx < items.length
{
    match items[idx] {
        Status::Empty -> 0u64,
        Status::Value { amount } -> amount
    }
}

machine eval_slice_has_value(items: @[Status], idx: u64) -> bool8
    requires idx < items.length
{
    items[idx] in Status::Value
}

machine main() crashes? Trap {
    let e0: Entry = Entry {
        id: 10u64,
        status: Status::Empty,
        pair: Pair { left: 1u64, right: 2u64 }
    };
    let e1: Entry = Entry {
        id: 20u64,
        status: Status::Value { amount: 55u64 },
        pair: e0.pair
    };
    expect(eval_entry(@e0) == 10u64);
    expect(eval_entry(@e1) == 75u64);
    expect(!eval_entry_has_value(@e0));
    expect(eval_entry_has_value(@e1));
    expect(e1.pair.left == 1u64 && e1.pair.right == 2u64);

    // Projected match and membership directly on record field and array element + slice view.
    let direct: u64 = match e1.status {
        Status::Empty -> 0u64,
        Status::Value { amount } -> amount
    };
    expect(direct == 55u64);
    expect(!(e0.status in Status::Value));
    expect(e1.status in Status::Value);

    let arr: [Status; 3] = [e0.status, e1.status, Status::Value { amount: 99u64 }];
    expect(eval_slice(@arr[..], 0u64) == 0u64);
    expect(eval_slice(@arr[..], 1u64) == 55u64);
    expect(eval_slice(@arr[..], 2u64) == 99u64);
    expect(!eval_slice_has_value(@arr[..], 0u64));
    expect(eval_slice_has_value(@arr[..], 1u64));
    expect(eval_slice_has_value(@arr[..], 2u64));

    let pairs: [Pair; 2] = [e0.pair, e1.pair];
    expect(pairs[0].left +% pairs[1].right == 3u64);
}
"#;

const ACCESSOR_SCALAR_TRANSFERS: &str = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Metrics {
    big: u64;
    delta: i16;
    tag: u8;
}

public domain Metrics::Placed access MetricsAccess;
public data MetricsStorage = |layout|::LayoutStorage<Metrics, MetricsLayout>;

public MetricsLayout satisfies |layout|::Layout<Metrics> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 10 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 3, size_fixed: 16, size_is_dynamic: false, align: 8 }
    }
}

public MetricsAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(
            @mutable plan,
            |reflect|::field(Metrics::big),
            |layout|::FieldAccess::Stable { read: true, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported }
        );
        |access|::observe(
            @mutable plan,
            |reflect|::field(Metrics::delta),
            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: true, exposure: |layout|::Exposure::Exported }
        );
        |access|::observe(
            @mutable plan,
            |reflect|::field(Metrics::tag),
            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: true, exposure: |layout|::Exposure::Exported }
        );
        plan
    }
}

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine choose<'storage>(
    first: @'storage mutable MetricsStorage in Metrics::Placed,
    second: @'storage mutable MetricsStorage in Metrics::Placed,
    pick_first: bool8
) -> @'storage mutable MetricsStorage in Metrics::Placed {
    transition pick_first {
        true -> first,
        false -> second
    }
}

machine main() crashes? Trap {
    mutable m0: Metrics = Metrics { big: 1000u64, delta: -12i16, tag: 7u8 };
    mutable m1: Metrics = Metrics { big: 5000u64, delta: 42i16, tag: 3u8 };
    let v0: @mutable MetricsStorage in Metrics::Placed =
        |access|::view_mut::<Metrics, MetricsStorage in Metrics::Placed>(@mutable m0);
    let v1: @mutable MetricsStorage in Metrics::Placed =
        |access|::view_mut::<Metrics, MetricsStorage in Metrics::Placed>(@mutable m1);

    |layout|::write::<|layout|::Accessor<u64>, u64>(@mutable v0.big, 3000u64);
    |layout|::write::<|layout|::Accessor<i16>, i16>(@mutable v0.delta, -321i16);
    |layout|::write::<|layout|::Accessor<u8>, u8>(@mutable v0.tag, 99u8);

    let chosen: @mutable MetricsStorage in Metrics::Placed = choose(v0, v1, false);
    |layout|::write::<|layout|::Accessor<u64>, u64>(@mutable chosen.big, 7777u64);
    |layout|::write::<|layout|::Accessor<i16>, i16>(@mutable chosen.delta, -99i16);

    expect(m0.big == 3000u64 && m0.delta == -321i16 && m0.tag == 99u8);
    expect(m1.big == 7777u64 && m1.delta == -99i16 && m1.tag == 3u8);
}
"#;

const WIDE_ARGUMENTS: &str = r#"
data Small [copy] {
    a: u32;
    b: u16;
}

data Wide {
    x: u64;
    y: u64;
    z: u64;
}

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine sum_nine(
    a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64
) -> u64 {
    a +% b +% c +% d +% e +% f +% g +% h +% i
}

machine combine_twelve(
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    e: u64,
    f: u64,
    g: u64,
    h: u64,
    ninth: u64,
    small: Small,
    wide: Wide,
    acc: @mutable u64
) -> u64 {
    let prefix: u64 = sum_nine(a, b, c, d, e, f, g, h, ninth);
    let total: u64 = prefix +% (small.a as u64) +% (small.b as u64) +% wide.x +% wide.y +% wide.z;
    $acc = $acc +% total;
    total
}

machine main() crashes? Trap {
    let guard: u64 = 777;
    expect(sum_nine(1, 2, 3, 4, 5, 6, 7, 8, 9) == 45);
    mutable acc: u64 = 10;
    let s: Small = Small { a: 100u32, b: 20u16 };
    let w: Wide = Wide { x: 1000, y: 2000, z: 3000 };
    let res: u64 = combine_twelve(1, 2, 3, 4, 5, 6, 7, 8, 9, s, w, @mutable acc);
    // 45 + 100 + 20 + 1000 + 2000 + 3000 = 6165
    expect(res == 6165);
    expect(acc == 6175);
    expect(guard == 777);
}
"#;

const STRUCTURAL_LOCALS: &str = r#"
data Point [copy] {
    x: u32;
    y: u16;
    tag: u8;
}

data Segment {
    start: Point;
    finish: Point;
}

data Shape {
    case Circle(radius: u32);
    case Rect(w: u16, h: u16);
}

machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine shape_area(is_circle: bool8, a: u16, b: u16) -> u32 {
    transition is_circle {
        true -> {
            let s: Shape = Shape::Circle { radius: a as u32 };
            let is_rect: bool8 = s in Shape::Rect;
            let bonus: u32 = match is_rect {
                true -> 1u32,
                false -> 0u32,
            };
            let base: u32 = match s {
                Shape::Circle { radius } -> radius *% radius,
                Shape::Rect { w, h } -> (w as u32) *% (h as u32),
            };
            base +% bonus
        },
        false -> {
            let s: Shape = Shape::Rect { w: a, h: b };
            let is_rect: bool8 = s in Shape::Rect;
            let bonus: u32 = match is_rect {
                true -> 1u32,
                false -> 0u32,
            };
            let base: u32 = match s {
                Shape::Circle { radius } -> radius *% radius,
                Shape::Rect { w, h } -> (w as u32) *% (h as u32),
            };
            base +% bonus
        }
    }
}

machine bit_mix(x: u32, y: u32) -> u32 {
    let masked: u32 = (x & 0x0FF0u32) | (y ^ 0x000Fu32);
    (masked <<% 4u32) ^ (masked >>% 4u32)
}

machine main() crashes? Trap {
    // Local record establish, field read, field update, copy, and local reference.
    mutable p: Point = Point { x: 100u32, y: 25u16, tag: 7u8 };
    expect(p.x == 100u32);
    expect(p.y == 25u16);
    expect(p.tag == 7u8);
    p.y = 42u16;
    expect(p.y == 42u16);
    let r: @Point = @p;
    expect(r.x == 100u32 && r.y == 42u16);

    // Nested records and structural arrays with projected field access.
    mutable seg: Segment = Segment {
        start: p,
        finish: Point { x: 300u32, y: 55u16, tag: 9u8 },
    };
    seg.finish.y = 77u16;
    expect(seg.start.y == 42u16);
    expect(seg.finish.y == 77u16);
    mutable pts: [Point; 2] = [seg.start, seg.finish];
    let idx: u64 = 1;
    expect(pts[0].x == 100u32);
    expect(pts[idx].y == 77u16);

    // Local sums: both arms via runtime dispatch plus case membership.
    expect(shape_area(true, 5u16, 0u16) == 25u32);
    expect(shape_area(false, 6u16, 7u16) == 43u32);

    // Local scalar array update and shared element view subslice.
    mutable arr: [u16; 4] = [10u16, 20u16, 30u16, 40u16];
    arr[2] = 99u16;
    let sview: @[u16] = @arr[1..4];
    expect(sview.length == 3);
    expect(sview[1] == 99u16);
    expect(arr[2] == 99u16);

    // Local byte literal, byte view subslice over byte array, and byte equality.
    let hello: @[u8] = "hello";
    expect(hello.length == 5);
    expect(hello[1] == 101u8);
    expect(hello == "hello");
    expect(!(hello == "world"));
    mutable buf: [u8; 5] = [104u8, 101u8, 108u8, 108u8, 111u8];
    let sub: @[u8] = @buf[1..4];
    expect(sub.length == 3);
    expect(sub[0] == 101u8);
    expect(sub == "ell");
    expect(!(sub == "elo"));

    // Bitwise and wrapping shifts: (0x0230 | 0x00AA) == 0x02BA.
    expect(bit_mix(0x1234u32, 0x00A5u32) == (0x2BA0u32 ^ 0x002Bu32));
}
"#;

const BORROWED_PARAMETERS: &str = r#"
data Point [copy] {
    x: u32;
    y: u16;
    tag: u8;
}

data Segment {
    start: Point;
    finish: Point;
}

data Shape {
    case Circle(radius: u32);
    case Rect(w: u16, h: u16);
}

machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine score_point(p: @Point, scale: u32) -> u32 {
    (p.x +% (p.y as u32) +% (p.tag as u32)) *% scale
}

machine bump_point(p: @mutable Point, dx: u32, dy: u16) {
    p.x = p.x +% dx;
    p.y = p.y +% dy;
}

// Exercises tail-position call carrying a borrowed pointer to a local.
machine forward_local_point(x: u32, y: u16) -> u32 {
    let local: Point = Point { x: x, y: y, tag: 2u8 };
    score_point(@local, 3u32)
}

machine score_segment_finish(seg: @Segment, scale: u32) -> u32 {
    score_point(@seg.finish, scale)
}

machine sum_u16_view(v: @[u16], idx: u64, acc: u32) -> u32
    requires idx <= v.length
    terminates by v.length - idx
{
    transition idx == v.length {
        true -> acc,
        false -> sum_u16_view(v, idx + 1, acc +% (v[idx] as u32))
    }
}

machine add_u16_view(v: @mutable [u16], idx: u64, delta: u16)
    requires idx <= v.length
    terminates by v.length - idx
{
    transition idx == v.length {
        true -> {},
        false -> {
            v[idx] = v[idx] +% delta;
            add_u16_view(v, idx + 1, delta)
        }
    }
}

machine sum_points(pts: @[Point], idx: u64, acc: u32) -> u32
    requires idx <= pts.length
    terminates by pts.length - idx
{
    transition idx == pts.length {
        true -> acc,
        false -> sum_points(pts, idx + 1, acc +% pts[idx].x +% (pts[idx].y as u32))
    }
}

machine bump_points(pts: @mutable [Point], idx: u64, dy: u16)
    requires idx <= pts.length
    terminates by pts.length - idx
{
    transition idx == pts.length {
        true -> {},
        false -> {
            pts[idx].y = pts[idx].y +% dy;
            bump_points(pts, idx + 1, dy)
        }
    }
}

machine count_byte(s: @[u8], target: u8, idx: u64, acc: u32) -> u32
    requires idx <= s.length
    terminates by s.length - idx
{
    transition idx == s.length {
        true -> acc,
        false -> {
            let hit: u32 = match s[idx] == target {
                true -> 1u32,
                false -> 0u32
            };
            count_byte(s, target, idx + 1, acc +% hit)
        }
    }
}

machine shape_score(s: @Shape) -> u32 {
    let bonus: u32 = match s in Shape::Rect {
        true -> 10u32,
        false -> 1u32
    };
    let area: u32 = match s {
        Shape::Circle { radius } -> radius *% radius,
        Shape::Rect { w, h } -> (w as u32) *% (h as u32)
    };
    area +% bonus
}

machine choose_point_score(flag: bool8, a: @Point, b: @Point) -> u32 {
    let chosen: @Point = match flag {
        true -> a,
        false -> b
    };
    score_point(chosen, 1u32)
}

machine choose_shape_score(is_circle: bool8, a: u16, b: u16) -> u32 {
    let s: Shape = match is_circle {
        true -> Shape::Circle { radius: a as u32 },
        false -> Shape::Rect { w: a, h: b }
    };
    shape_score(@s)
}

machine main() crashes? Trap {
    // Borrowed record read, mutable record update, local reference forward, and tail-position local borrow.
    mutable p: Point = Point { x: 10u32, y: 20u16, tag: 5u8 };
    expect(score_point(@p, 2u32) == 70u32);
    bump_point(@mutable p, 4u32, 6u16);
    expect(p.x == 14u32 && p.y == 26u16);
    let r: @Point = @p;
    expect(score_point(r, 1u32) == 45u32);
    expect(forward_local_point(7u32, 3u16) == 36u32);

    // Projected nested field borrow forwarding and conditional borrowed/owned structural joins.
    let seg: Segment = Segment {
        start: p,
        finish: Point { x: 100u32, y: 20u16, tag: 3u8 }
    };
    expect(score_segment_finish(@seg, 2u32) == 246u32);
    expect(choose_point_score(true, @seg.start, @seg.finish) == 45u32);
    expect(choose_point_score(false, @seg.start, @seg.finish) == 123u32);
    let owned_pick: Point = match seg.start.x < seg.finish.x {
        true -> seg.finish,
        false -> seg.start
    };
    expect(owned_pick.x == 100u32 && owned_pick.y == 20u16);

    // Scalar element views: shared subslices and mutable subslice view updates.
    mutable arr: [u16; 4] = [10u16, 20u16, 30u16, 40u16];
    expect(sum_u16_view(@arr[..], 0, 0u32) == 100u32);
    expect(sum_u16_view(@arr[1..3], 0, 0u32) == 50u32);
    add_u16_view(@mutable arr[1..4], 0, 5u16);
    expect(arr[0] == 10u16 && arr[1] == 25u16 && arr[2] == 35u16 && arr[3] == 45u16);

    // Structural element views (@[Point] and @mutable [Point]) with projected field reads/writes.
    mutable pts: [Point; 2] = [
        Point { x: 10u32, y: 2u16, tag: 0u8 },
        Point { x: 30u32, y: 4u16, tag: 0u8 }
    ];
    expect(sum_points(@pts[..], 0, 0u32) == 46u32);
    bump_points(@mutable pts[..], 0, 10u16);
    expect(pts[0].y == 12u16 && pts[1].y == 14u16);
    expect(sum_points(@pts[..], 0, 0u32) == 66u32);

    // Borrowed byte views from string literals and byte-array subslices.
    expect(count_byte("bananas", 97u8, 0, 0u32) == 3u32);
    let buf: [u8; 7] = [98u8, 97u8, 110u8, 97u8, 110u8, 97u8, 115u8];
    let sub: @[u8] = @buf[1..6];
    expect(count_byte(sub, 97u8, 0, 0u32) == 3u32);

    // Owned conditional sum joins and borrowed sum parameter with case membership and match dispatch.
    expect(choose_shape_score(true, 4u16, 0u16) == 17u32);
    expect(choose_shape_score(false, 3u16, 5u16) == 25u32);
}
"#;

const OWNED_PARAMS_AND_RESULTS: &str = r#"
data Small {
    a: u32;
    b: u8;
}

data Point {
    x: u32;
    y: u16;
    tag: u8;
}

data Segment {
    start: Point;
    finish: Point;
}

data Triple {
    p0: Point;
    p1: Point;
    p2: Point;
}

data Shape {
    case Circle(radius: u32);
    case Rect(w: u16, h: u16);
}

machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine make_small(a: u32, b: u8) -> Small {
    Small { a: a, b: b }
}

machine score_small(s: Small, factor: u32) -> u32 {
    (s.a +% (s.b as u32)) *% factor
}

machine make_point(x: u32, y: u16, tag: u8) -> Point {
    Point { x: x, y: y, tag: tag }
}

machine shift_point(p: Point, dx: u32, dy: u16) -> Point {
    Point { x: p.x +% dx, y: p.y +% dy, tag: p.tag }
}

machine make_segment(x0: u32, y0: u16, x1: u32, y1: u16) -> Segment {
    Segment {
        start: make_point(x0, y0, 1u8),
        finish: make_point(x1, y1, 2u8)
    }
}

machine shift_segment(seg: Segment, dx: u32, dy: u16) -> Segment {
    Segment {
        start: shift_point(seg.start, dx, dy),
        finish: shift_point(seg.finish, dx, dy)
    }
}

machine score_segment(seg: Segment, scale: u32) -> u32 {
    let a: u32 = seg.start.x +% (seg.start.y as u32) +% (seg.start.tag as u32);
    let b: u32 = seg.finish.x +% (seg.finish.y as u32) +% (seg.finish.tag as u32);
    (a +% b) *% scale
}

machine make_triple(base: u32) -> Triple {
    Triple {
        p0: make_point(base, 1u16, 1u8),
        p1: make_point(base +% 10u32, 2u16, 2u8),
        p2: make_point(base +% 20u32, 3u16, 3u8)
    }
}

// Mutates a local copy derived from an owned >8B parameter so callers observe value semantics.
machine bump_owned_triple(t: Triple, dx: u32) -> Triple {
    mutable copy: Triple = t;
    copy.p1.x = copy.p1.x +% dx;
    copy
}

machine sum_triple(t: Triple) -> u32 {
    t.p0.x +% t.p1.x +% t.p2.x +% (t.p0.y as u32) +% (t.p1.y as u32) +% (t.p2.y as u32)
}

machine make_shape(is_circle: bool8, a: u16, b: u16) -> Shape {
    match is_circle {
        true -> Shape::Circle { radius: a as u32 },
        false -> Shape::Rect { w: a, h: b }
    }
}

machine score_shape(s: Shape) -> u32 {
    match s {
        Shape::Circle { radius } -> radius *% radius,
        Shape::Rect { w, h } -> (w as u32) *% (h as u32)
    }
}

machine pick_point_ref<'a>(first: bool8, a: @'a Point, b: @'a Point) -> @'a Point {
    match first {
        true -> a,
        false -> b
    }
}

machine tail_u16(view: @[u16], start: u64) -> @[u16]
    requires start <= view.length
{
    @view[start..]
}

machine head_bytes(view: @[u8], end: u64) -> @[u8]
    requires end <= view.length
{
    @view[..end]
}

machine main() crashes? Trap {
    // Direct-word <= 8B owned arguments and results (including 5-byte packed record).
    let sm: Small = make_small(100u32, 23u8);
    expect(sm.a == 100u32 && sm.b == 23u8);
    expect(score_small(sm, 2u32) == 246u32);
    let p: Point = shift_point(make_point(10u32, 20u16, 3u8), 5u32, 7u16);
    expect(p.x == 15u32 && p.y == 27u16 && p.tag == 3u8);

    // Indirect > 8B owned arguments and R0 sret results with chained calls and returned @Point ref.
    let seg0: Segment = make_segment(1u32, 2u16, 10u32, 20u16);
    expect(seg0.start.x == 1u32 && seg0.finish.y == 20u16);
    let seg1: Segment = shift_segment(seg0, 3u32, 4u16);
    let chosen: @Point = pick_point_ref(false, @seg1.start, @seg1.finish);
    expect(chosen.x == 13u32 && chosen.y == 24u16 && chosen.tag == 2u8);
    expect(score_segment(seg1, 2u32) == 100u32);

    // 24-byte owned parameter copy and sret return without disturbing adjacent caller locals.
    let guard_seg: Segment = make_segment(7u32, 8u16, 9u32, 10u16);
    let tr0: Triple = make_triple(5u32);
    let tr1: Triple = bump_owned_triple(tr0, 100u32);
    expect(tr1.p0.x == 5u32 && tr1.p1.x == 115u32 && tr1.p2.x == 25u32);
    expect(sum_triple(tr1) == 151u32);
    expect(score_segment(guard_seg, 1u32) == 37u32);

    // Sum results and owned sum parameters.
    expect(score_shape(make_shape(true, 6u16, 0u16)) == 36u32);
    expect(score_shape(make_shape(false, 7u16, 9u16)) == 63u32);

    // Returned borrowed slice descriptors (@[u16], @[u8]).
    let arr: [u16; 4] = [10u16, 20u16, 30u16, 40u16];
    let tail: @[u16] = tail_u16(@arr[..], 2);
    expect(tail.length == 2 && tail[0] == 30u16 && tail[1] == 40u16);
    let prefix: @[u8] = head_bytes("abcdef", 3);
    expect(prefix.length == 3 && prefix[0] == 97u8 && prefix[2] == 99u8);
}
"#;

const BORROWED_SCALAR_REFERENCES: &str = r#"
data Counters {
    big: u64;
    mid: u32;
    small: i16;
    tiny: i8;
    flag: bool8;
}

machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine read_u32(v: @u32) -> u32 {
    $v
}

machine add_u32(v: @mutable u32, delta: u32) {
    $v = $v +% delta;
}

machine add_u32_twice(v: @mutable u32, delta: u32) {
    add_u32(v, delta);
    add_u32(v, delta);
}

machine flip_bool(b: @mutable bool8) {
    $b = !$b;
}

machine bump_i8(v: @mutable i8, delta: i8) {
    $v = $v +% delta;
}

machine bump_i16(v: @mutable i16, delta: i16) {
    $v = $v +% delta;
}

machine pick_u32_ref<'a>(first: bool8, a: @'a u32, b: @'a u32) -> @'a u32 {
    match first {
        true -> a,
        false -> b
    }
}

machine pick_mut_u32_and_bump(first: bool8, a: @mutable u32, b: @mutable u32, delta: u32) {
    let target: @mutable u32 = match first {
        true -> a,
        false -> b
    };
    add_u32(target, delta);
}

machine main() crashes? Trap {
    // Borrowed scalar locals across signed/unsigned/bool8 widths (including negative i8/i16 sign-extension).
    mutable x: u32 = 10u32;
    expect(read_u32(@x) == 10u32);
    add_u32(@mutable x, 7u32);
    expect(x == 17u32);
    add_u32_twice(@mutable x, 5u32);
    expect(x == 27u32);

    mutable s8: i8 = 120i8;
    bump_i8(@mutable s8, -125i8);
    expect(s8 == -5i8);
    bump_i8(@mutable s8, -10i8);
    expect(s8 == -15i8);

    mutable s16: i16 = 300i16;
    bump_i16(@mutable s16, -500i16);
    expect(s16 == -200i16);

    mutable flag: bool8 = false;
    flip_bool(@mutable flag);
    expect(flag);
    flip_bool(@mutable flag);
    expect(!flag);

    // Borrowed scalar references to packed record fields.
    mutable c: Counters = Counters {
        big: 1000u64,
        mid: 40u32,
        small: -12i16,
        tiny: -3i8,
        flag: true
    };
    add_u32(@mutable c.mid, 2u32);
    bump_i16(@mutable c.small, -8i16);
    bump_i8(@mutable c.tiny, -4i8);
    flip_bool(@mutable c.flag);
    expect(c.big == 1000u64 && c.mid == 42u32 && c.small == -20i16 && c.tiny == -7i8 && !c.flag);

    // Borrowed scalar references to fixed-array elements (static and runtime indices).
    mutable arr: [u32; 3] = [100u32, 200u32, 300u32];
    let idx: u64 = 1;
    add_u32(@mutable arr[idx], 55u32);
    expect(arr[0] == 100u32 && arr[1] == 255u32 && arr[2] == 300u32);

    // Conditional borrowed scalar joins and returned @'a u32 references.
    let chosen: @u32 = pick_u32_ref(false, @x, @c.mid);
    expect($chosen == 42u32);
    let chosen2: @u32 = pick_u32_ref(true, @x, @c.mid);
    expect($chosen2 == 27u32);
    pick_mut_u32_and_bump(false, @mutable x, @mutable c.mid, 100u32);
    expect(x == 27u32 && c.mid == 142u32);
    pick_mut_u32_and_bump(true, @mutable x, @mutable c.mid, 3u32);
    expect(x == 30u32 && c.mid == 142u32);
}
"#;

const BYTE_AND_VIEW_FIELDS: &str = r#"
data Lexer<'src> {
    source: @'src [u8];
    pos: u64;
}

data Item {
    id: u32;
    weight: u16;
}

data Table<'buf> {
    items: @'buf mutable [Item];
    bytes: @'buf mutable [u8];
    scratch: [u16; 4];
}

machine expect(cond: bool8) crashes? Trap {
    transition cond {
        true -> {},
        false -> { crash Trap; }
    }
}

machine count_alpha_in_lexer<'src>(lex: @mutable Lexer<'src>, acc: u32) -> u32
    requires lex.pos <= lex.source.length
    terminates by lex.source.length - lex.pos
{
    transition lex.pos == lex.source.length {
        true -> acc,
        false -> {
            let ch: u8 = lex.source[lex.pos];
            let hit: u32 = match ch == 97u8 {
                true -> 1u32,
                false -> 0u32
            };
            lex.pos = lex.pos + 1;
            count_alpha_in_lexer(lex, acc +% hit)
        }
    }
}

machine advance_lexer_slice<'src>(lex: @mutable Lexer<'src>, skip: u64)
    requires skip <= lex.source.length
{
    let rest: @'src [u8] = @lex.source[skip..];
    lex.source = rest;
    lex.pos = 0;
}

machine sum_u16_slice(v: @[u16], idx: u64, acc: u32) -> u32
    requires idx <= v.length
    terminates by v.length - idx
{
    transition idx == v.length {
        true -> acc,
        false -> sum_u16_slice(v, idx + 1, acc +% (v[idx] as u32))
    }
}

machine sum_item_weights(items: @[Item], idx: u64, acc: u32) -> u32
    requires idx <= items.length
    terminates by items.length - idx
{
    transition idx == items.length {
        true -> acc,
        false -> sum_item_weights(items, idx + 1, acc +% (items[idx].weight as u32))
    }
}

machine bump_table<'buf>(table: @mutable Table<'buf>, idx: u64, delta: u16, mark: u8)
    requires idx < table.items.length && idx < table.bytes.length
{
    table.items[idx].weight = table.items[idx].weight +% delta;
    table.bytes[idx] = mark;
}

machine test_lexer() crashes? Trap {
    mutable lex: Lexer = Lexer {
        source: "abracadabra",
        pos: 0
    };
    expect(lex.source.length == 11);
    expect(count_alpha_in_lexer(@mutable lex, 0u32) == 5u32);
    advance_lexer_slice(@mutable lex, 4);
    transition lex.source.length == 7 && lex.pos == 0 {
        true -> {
            expect(lex.source[0] == 99u8);
            expect(count_alpha_in_lexer(@mutable lex, 0u32) == 3u32);
        },
        false -> { crash Trap; }
    }
}

machine test_table() crashes? Trap {
    mutable raw_items: [Item; 3] = [
        Item { id: 1u32, weight: 10u16 },
        Item { id: 2u32, weight: 20u16 },
        Item { id: 3u32, weight: 30u16 }
    ];
    mutable raw_bytes: [u8; 3] = [65u8, 66u8, 67u8];
    mutable table: Table = Table {
        items: @mutable raw_items[..],
        bytes: @mutable raw_bytes[..],
        scratch: [5u16, 15u16, 25u16, 35u16]
    };
    expect(table.items.length == 3 && table.bytes.length == 3);
    bump_table(@mutable table, 1, 7u16, 90u8);
    expect(table.items[1].weight == 27u16 && table.bytes[1] == 90u8);
    let tail_items: @[Item] = @table.items[1..];
    expect(sum_item_weights(tail_items, 0, 0u32) == 57u32);
    let scratch_view: @[u16] = @table.scratch[..];
    expect(sum_u16_slice(scratch_view, 0, 0u32) == 80u32);
}

machine main() crashes? Trap {
    test_lexer();
    test_table();
}
"#;

const INDIRECT_CALLS: &str = r#"
data BinOp = machine(left: u64, right: u64) -> u64 reaches none;
data UnaryOp = machine(value: u64) -> u64 reaches none;
data WideOp = machine(
    a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64
) -> u64 reaches none;

data Counter {
    total: u64;
    steps: u64;
}

data WideResult {
    lo: u64;
    mid: u64;
    hi: u64;
}

data MutStep = machine(counter: @mutable Counter, delta: u64) -> WideResult reaches none;

data DispatchBox {
    op: BinOp;
    bias: u64;
}

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine add_pair(left: u64, right: u64) -> u64 { left +% right }
machine mul_pair(left: u64, right: u64) -> u64 { left *% right }
machine sub_pair(left: u64, right: u64) -> u64 { left -% right }

machine inc_one(value: u64) -> u64 { value +% 1 }
machine double_val(value: u64) -> u64 { value *% 2 }
machine add_ten(value: u64) -> u64 { value +% 10 }

machine sum_nine(
    a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64
) -> u64 {
    a +% b +% c +% d +% e +% f +% g +% h +% i
}

machine apply_bin(op: BinOp, a: u64, b: u64) -> u64 {
    invoke op(a, b)
}

machine apply_wide(op: WideOp, base: u64) -> u64 {
    invoke op(base, base +% 1, base +% 2, base +% 3, base +% 4, base +% 5, base +% 6, base +% 7, base +% 8)
}

machine bump_and_pack(counter: @mutable Counter, delta: u64) -> WideResult {
    counter.total = counter.total +% delta;
    counter.steps = counter.steps +% 1;
    WideResult {
        lo: counter.total,
        mid: counter.steps,
        hi: counter.total *% 10 +% counter.steps
    }
}

machine select_unary(idx: u64) -> UnaryOp {
    match idx {
        0 -> inc_one,
        1 -> double_val,
        _ -> add_ten
    }
}

machine main() crashes? Trap {
    let f1: BinOp = add_pair;
    let f2: BinOp = mul_pair;
    expect(apply_bin(f1, 20, 22) == 42);
    expect(apply_bin(f2, 6, 7) == 42);

    let chosen: BinOp = match apply_bin(f1, 1, 2) == 3 {
        true -> sub_pair,
        false -> add_pair
    };
    let box_val: DispatchBox = DispatchBox { op: chosen, bias: 5 };
    let box_fn: BinOp = box_val.op;
    expect(invoke box_fn(50, 8) +% box_val.bias == 47);

    let u0: UnaryOp = select_unary(0);
    let u1: UnaryOp = select_unary(1);
    let u2: UnaryOp = select_unary(2);
    expect(invoke u0(9) == 10);
    expect(invoke u1(9) == 18);
    expect(invoke u2(9) == 19);

    let wide_fn: WideOp = sum_nine;
    expect(apply_wide(wide_fn, 1) == 45);

    mutable counter: Counter = Counter { total: 100, steps: 2 };
    let step: MutStep = bump_and_pack;
    let packed: WideResult = invoke step(@mutable counter, 25);
    expect(counter.total == 125 && counter.steps == 3);
    expect(packed.lo == 125 && packed.mid == 3 && packed.hi == 1253);
}
"#;

const ATOMICS_AND_LOCATION: &str = r#"
use {omega}/language/core/memory/layout.omg;

data Cells {
    b: AtomicBool;
    u8c: AtomicU8;
    u16c: AtomicU16;
    u32c: AtomicU32;
    u64c: AtomicU64;
    i8c: AtomicI8;
    i16c: AtomicI16;
    i32c: AtomicI32;
    i64c: AtomicI64;
}

machine expect(value: bool8) crashes? Trap {
    transition value {
        true -> {},
        false -> { crash Trap; }
    }
}

machine word_alignment(value: @u64) -> u64
    ensures result == align_of(value)
{
    align_of(value)
}

machine bump_borrowed(cells: @Cells) -> u64 {
    let before: u64 = cells.u64c.fetch_add(11u64, ReceivePublish);
    before
}

machine main() crashes? Trap {
    mutable c: Cells;

    // Storage location alignment query on borrowed scalar and record.
    let word: u64 = 42u64;
    expect(word_alignment(@word) >= 8u64);
    expect(align_of(@c) >= 8u64);

    // AtomicBool: store, swap, compare_exchange, compare_exchange_once (hit + miss), try_exchange_once.
    c.b.store(false, Publish);
    expect(!c.b.swap(true, ReceivePublish));
    expect(c.b.load(Receive) == true);

    let b_cas_hit: bool8 = match c.b.compare_exchange(true, false, GlobalOrder, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false
    };
    expect(b_cas_hit);
    expect(!c.b.load(Receive));

    let b_cas_miss: bool8 = match c.b.compare_exchange(true, true, GlobalOrder, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> !observed
    };
    expect(b_cas_miss);

    let b_once_hit: bool8 = match c.b.compare_exchange_once(false, true, ReceivePublish, Receive) {
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } -> false,
        |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } -> false
    };
    expect(b_once_hit);
    expect(c.b.load(Receive) == true);

    let b_once_miss: bool8 = match c.b.compare_exchange_once(false, false, ReceivePublish, Receive) {
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } -> observed == true,
        |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } -> false
    };
    expect(b_once_miss);

    // Unsigned 8/16/32/64 atomics + try_exchange_once (non-observing hit + miss).
    c.u8c.store(5u8, NoOrdering);
    let u8_p1: u8 = c.u8c.fetch_add(3u8, ReceivePublish);
    let u8_p2: u8 = c.u8c.fetch_and(0x0au8, ReceivePublish);
    let u8_now: u8 = c.u8c.load(Receive);
    expect(u8_p1 == 5u8 && u8_p2 == 8u8 && u8_now == 8u8);

    c.u16c.store(100u16, NoOrdering);
    let u16_p1: u16 = c.u16c.fetch_or(7u16, ReceivePublish);
    let u16_now: u16 = c.u16c.load(Receive);
    expect(u16_p1 == 100u16 && u16_now == 103u16);

    c.u32c.store(40u32, Publish);
    let u32_p1: u32 = c.u32c.fetch_sub(10u32, ReceivePublish);
    let u32_now: u32 = c.u32c.load(Receive);
    expect(u32_p1 == 40u32 && u32_now == 30u32);

    c.u64c.store(0xffu64, Publish);
    let u64_p1: u64 = c.u64c.fetch_xor(0x0fu64, GlobalOrder);
    let u64_mid: u64 = c.u64c.load(GlobalOrder);
    let u64_borrowed: u64 = bump_borrowed(@c);
    let u64_after: u64 = c.u64c.load(Receive);
    expect(u64_p1 == 0xffu64 && u64_mid == 0xf0u64 && u64_borrowed == 0xf0u64 && u64_after == 0xfbu64);

    let try_res_1: |layout|::AtomicTryExchangeOnceOutcome<u64> =
        c.u64c.try_exchange_once(0xfbu64, 777u64, GlobalOrder, Receive);
    let try_hit: u64 = match try_res_1 {
        |layout|::AtomicTryExchangeOnceOutcome::Exchanged { displaced } -> displaced,
        |layout|::AtomicTryExchangeOnceOutcome::Mismatched { proposed } -> 0u64,
        |layout|::AtomicTryExchangeOnceOutcome::Uncommitted { proposed } -> 0u64
    };
    let u64_after_try_1: u64 = c.u64c.load(Receive);
    expect(try_hit == 0xfbu64 && u64_after_try_1 == 777u64);

    let try_res_2: |layout|::AtomicTryExchangeOnceOutcome<u64> =
        c.u64c.try_exchange_once(1u64, 888u64, GlobalOrder, Receive);
    let try_miss: u64 = match try_res_2 {
        |layout|::AtomicTryExchangeOnceOutcome::Exchanged { displaced } -> 0u64,
        |layout|::AtomicTryExchangeOnceOutcome::Mismatched { proposed } -> proposed,
        |layout|::AtomicTryExchangeOnceOutcome::Uncommitted { proposed } -> 0u64
    };
    let u64_after_try_2: u64 = c.u64c.load(Receive);
    expect(try_miss == 888u64 && u64_after_try_2 == 777u64);

    // Signed 8/16/32/64 atomics (including negative wrap and sign extension).
    c.i8c.store(10i8, Publish);
    let i8_p1: i8 = c.i8c.fetch_sub(15i8, ReceivePublish);
    let i8_now: i8 = c.i8c.load(Receive);
    expect(i8_p1 == 10i8 && i8_now == -5i8);

    c.i16c.store(-20i16, Publish);
    let i16_p1: i16 = c.i16c.fetch_add(25i16, ReceivePublish);
    let i16_now: i16 = c.i16c.load(Receive);
    expect(i16_p1 == -20i16 && i16_now == 5i16);

    c.i32c.store(-100i32, Publish);
    let i32_p1: i32 = c.i32c.swap(250i32, ReceivePublish);
    let i32_now: i32 = c.i32c.load(Receive);
    expect(i32_p1 == -100i32 && i32_now == 250i32);

    c.i64c.store(-1000i64, Publish);
    let i64_p1: i64 = c.i64c.fetch_add(1500i64, GlobalOrder);
    let i64_now: i64 = c.i64c.load(GlobalOrder);
    expect(i64_p1 == -1000i64 && i64_now == 500i64);
}
"#;

#[test]
fn alpha_console_io_and_process_exit_execute_on_alpha() {
    let build_source = r#"
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "alpha_console_io_echo" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @reach[..]);
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::entry_start);
}
"#;
    let main_source = r#"
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;
use {system}/filesystem/filesystem.omg as fs;

machine entry_start()
    reaches |process_authority|::StandardInput + |process_authority|::StandardOutput + |process_exit|::ProcessExit
    blocks?
    crashes? Trap
    crashes? Abort
{
    mutable buffer: [u8; 16];
    let read_res: |fs|::IoResult = blocks? |console|::Console::read_stdin_bytes(@mutable buffer[..]);
    match read_res {
        |fs|::IoResult::Ok { count } -> {
            match count <= 16u64 {
                true -> {
                    _ = |console|::Console::write_stdout_bytes(@buffer[..count]);
                },
                false -> {}
            };
        },
        |fs|::IoResult::Error { kind as _ } -> {}
    };
    |process_exit|::ProcessExit::exit_process(42i32);
}
"#;
    let directory = project::stage(
        "alpha-console-io-echo",
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let root = directory.path();
    let build = project::omega(
        root,
        &[
            "build",
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        build.status.success(),
        "alpha console build failed: {build:?}"
    );
    let tape = root.join("out/omega-program.tape");
    assert!(
        tape.exists(),
        "expected emitted Alpha tape at {}",
        tape.display()
    );

    if let Some(seed) = alpha_seed() {
        let run = |input: &[u8]| {
            let output = alpha_command(&seed, &tape, input)
                .output()
                .expect("run Alpha seed");
            assert!(output.stderr.is_empty(), "unexpected stderr: {output:?}");
            (Exit::observe(&output.status), output.stdout)
        };
        let (exit_echo, out_echo) = run(b"OCREQ!");
        assert_eq!(exit_echo, Exit::Exited(42));
        assert_eq!(out_echo, b"OCREQ!");
        let (exit_eof, out_eof) = run(b"");
        assert_eq!(exit_eof, Exit::Exited(42));
        assert_eq!(out_eof, b"");
    }

    // Negative twin: calling AlphaConsoleReadBytePrimitive on a non-Alpha host target fails closed.
    if let Some(host) = TargetProfile::host_if_supported() {
        let neg_source = r#"
use {omega}/language/core/alpha_primitives.omg as alpha_prim;
use {omega}/language/core/authority/process_authority.omg;

machine main()
    reaches |process_authority|::StandardInput
    blocks?
{
    _ = blocks? |alpha_prim|::AlphaConsoleReadBytePrimitive();
}
"#;
        let neg_dir = project::stage("alpha-prim-non-alpha-refuse", &[("main.omg", neg_source)]);
        let neg_build = project::omega(
            neg_dir.path(),
            &[
                "build",
                "--target",
                host.target_name(),
                "--build-dir",
                "out",
                "main.omg",
            ],
        );
        assert!(
            !neg_build.status.success(),
            "AlphaConsoleReadBytePrimitive must be refused on non-Alpha target {}",
            host.target_name()
        );
    }
}

#[test]
fn alpha_abort_crash_and_call_continuation_execute_on_alpha() {
    let build_source = r#"
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "alpha_abort_crash" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @reach[..]);
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::entry_start);
}
"#;
    let main_source = r#"
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;
use {system}/filesystem/filesystem.omg as fs;

machine check_byte(byte: u8)
    crashes? Abort
{
    transition byte == 65u8 {
        true -> {},
        false -> {
            crash Abort;
        }
    }
}

machine entry_start()
    reaches |process_authority|::StandardInput + |process_authority|::StandardOutput + |process_exit|::ProcessExit
    blocks?
    crashes? Trap
    crashes? Abort
{
    mutable buffer: [u8; 4];
    let read_res: |fs|::IoResult = blocks? |console|::Console::read_stdin_bytes(@mutable buffer[..]);
    match read_res {
        |fs|::IoResult::Ok { count } -> {
            match count > 0u64 {
                true -> {
                    check_byte(buffer[0u64]);
                    |process_exit|::ProcessExit::exit_process(42i32);
                },
                false -> {
                    crash Abort;
                }
            }
        },
        |fs|::IoResult::Error { kind as _ } -> {
            crash Abort;
        }
    }
}
"#;
    let directory = project::stage(
        "alpha-abort-crash",
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let root = directory.path();
    let build = project::omega(
        root,
        &[
            "build",
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        build.status.success(),
        "alpha abort build failed: {build:?}"
    );
    let tape = root.join("out/omega-program.tape");
    assert!(
        tape.exists(),
        "expected emitted Alpha tape at {}",
        tape.display()
    );

    if let Some(seed) = alpha_seed() {
        check_execution(
            "return",
            root,
            &mut alpha_command(&seed, &tape, b"A"),
            Exit::Exited(42),
        );
        let expected_trap = if cfg!(windows) {
            Exit::Exited(0xc000001du32 as i32)
        } else {
            Exit::Signaled(4)
        };
        check_execution(
            "abort",
            root,
            &mut alpha_command(&seed, &tape, b"B"),
            expected_trap,
        );
    }
}

#[test]
fn alpha_virtual_memory_and_dynamic_buffer_execute_on_alpha() {
    let build_source = r#"
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "alpha_vm_heap" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|process_exit|::ProcessExit>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @reach[..]);
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::entry_start);
}
"#;
    let main_source = r#"
use {omega}/language/core/process/process_exit.omg;
use {system}/virtual_memory/dynamic_buffer.omg as db;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine verify_zeroed(
    slice: @[u64]
) -> bool8
    reaches none {
    step(slice, 0u64)

    machine step(
        slice: @[u64],
        idx: u64
    ) -> bool8
        reaches none
        requires idx <= slice.length
        terminates by slice.length - idx {
        transition idx < slice.length {
            false -> true,
            true -> {
                transition slice[idx] == 0u64 {
                    false -> false,
                    true -> step(slice, idx + 1u64)
                }
            }
        }
    }
}

machine fill_pattern(
    slice: @mutable [u64],
    base: u64
)
    reaches none
    requires base <= 1000000u64 {
    transition slice.length <= 1000000u64 {
        false -> {},
        true -> step(slice, base, 0u64)
    }

    machine step(
        slice: @mutable [u64],
        base: u64,
        idx: u64
    )
        reaches none
        requires idx <= slice.length, slice.length <= 1000000u64, base <= 1000000u64
        terminates by slice.length - idx {
        transition idx < slice.length {
            false -> {},
            true -> {
                slice[idx] = base + idx * 3u64;
                step(slice, base, idx + 1u64)
            }
        }
    }
}

machine check_pattern(
    slice: @[u64],
    base: u64
) -> bool8
    reaches none
    requires base <= 1000000u64 {
    transition slice.length <= 1000000u64 {
        false -> false,
        true -> step(slice, base, 0u64)
    }

    machine step(
        slice: @[u64],
        base: u64,
        idx: u64
    ) -> bool8
        reaches none
        requires idx <= slice.length, slice.length <= 1000000u64, base <= 1000000u64
        terminates by slice.length - idx {
        transition idx < slice.length {
            false -> true,
            true -> {
                transition slice[idx] == base + idx * 3u64 {
                    false -> false,
                    true -> step(slice, base, idx + 1u64)
                }
            }
        }
    }
}

machine push_range(
    buf: @mutable |db|::DynamicBuffer<u64>,
    pushed: u64
) -> bool8
    reaches |vm|::OsPageMemory
    requires pushed <= 188u64
    terminates by 188u64 - pushed {
    transition pushed < 188u64 {
        false -> true,
        true -> {
            let expected_val: u64 = 1000u64 + (512u64 + pushed) * 3u64;
            transition |db|::push_in_place::<u64>(buf, expected_val) {
                false -> false,
                true -> push_range(buf, pushed + 1u64)
            }
        }
    }
}

machine entry_start()
    reaches |vm|::OsPageMemory + |process_exit|::ProcessExit
    crashes? Trap
    crashes? Abort {
    match |db|::allocate_zeroed::<u64>(512u64) {
        |db|::CreateOutcome::Failed -> {
            |process_exit|::ProcessExit::exit_process(1i32);
        },
        |db|::CreateOutcome::Ok { buffer as first_owned } -> {
            mutable first: |db|::DynamicBuffer<u64> = move first_owned;
            let first_zero: bool8 = verify_zeroed(|db|::as_slice::<u64>(@first));
            fill_pattern(|db|::as_mut_slice::<u64>(@mutable first), 1000u64);
            match |db|::allocate_zeroed::<u64>(600u64) {
                |db|::CreateOutcome::Failed -> {
                    |db|::release::<u64>(move first);
                    |process_exit|::ProcessExit::exit_process(2i32);
                },
                |db|::CreateOutcome::Ok { buffer as second_owned } -> {
                    mutable second: |db|::DynamicBuffer<u64> = move second_owned;
                    let second_zero: bool8 = verify_zeroed(|db|::as_slice::<u64>(@second));
                    fill_pattern(|db|::as_mut_slice::<u64>(@mutable second), 90000u64);
                    // Grow `first` across a page boundary to verify reallocation + copy + old-mapping discard.
                    let grow_ok: bool8 = push_range(@mutable first, 0u64);
                    let first_ok: bool8 = |db|::len::<u64>(@first) == 700u64 && check_pattern(|db|::as_slice::<u64>(@first), 1000u64);
                    let second_ok: bool8 = |db|::len::<u64>(@second) == 600u64 && check_pattern(|db|::as_slice::<u64>(@second), 90000u64);
                    |db|::release::<u64>(move second);
                    |db|::release::<u64>(move first);
                    match first_zero && second_zero && grow_ok && first_ok && second_ok {
                        true -> {
                            |process_exit|::ProcessExit::exit_process(42i32);
                        },
                        false -> {
                            |process_exit|::ProcessExit::exit_process(3i32);
                        }
                    }
                }
            }
        }
    }
}
"#;
    let directory = project::stage(
        "alpha-vm-heap",
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let root = directory.path();
    let build = project::omega(
        root,
        &[
            "build",
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    assert!(
        build.status.success(),
        "alpha virtual memory build failed: {build:?}"
    );
    let tape = root.join("out/omega-program.tape");
    assert!(
        tape.exists(),
        "expected emitted Alpha tape at {}",
        tape.display()
    );

    let repo = support::repository_root();
    let reference = alpha_reference_binary(repo);
    check_execution(
        "alpha-vm-heap-ref",
        root,
        Command::new(reference).arg(&tape).stdin(Stdio::null()),
        Exit::Exited(42),
    );

    if let Some(seed) = alpha_seed() {
        check_execution(
            "alpha-vm-heap-seed",
            root,
            &mut alpha_command(&seed, &tape, b""),
            Exit::Exited(42),
        );
    }

    // Negative twin: calling AlphaHeapAllocatePrimitive on a non-Alpha host target fails closed.
    if let Some(host) = TargetProfile::host_if_supported() {
        let neg_source = r#"
use {omega}/language/core/alpha_primitives.omg as alpha_prim;

machine main() {
    _ = |alpha_prim|::AlphaHeapAllocatePrimitive(4096u64);
}
"#;
        let neg_dir = project::stage("alpha-heap-non-alpha-refuse", &[("main.omg", neg_source)]);
        let neg_build = project::omega(
            neg_dir.path(),
            &[
                "build",
                "--target",
                host.target_name(),
                "--build-dir",
                "out",
                "main.omg",
            ],
        );
        assert!(
            !neg_build.status.success(),
            "AlphaHeapAllocatePrimitive must be refused on non-Alpha target {}",
            host.target_name()
        );
    }
}
