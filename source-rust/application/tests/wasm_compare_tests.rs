// Differential WebAssembly (`wasmtime`) vs. Psi integration tests covering all
// five Wasm target profiles (`wasm32_wasi`, `wasm32_freestanding`,
// `wasm32_wasi_p2`, `wasm64_wasi`, and `wasm64_freestanding`).

#[path = "support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

fn fallback_wasmtime_paths() -> Vec<PathBuf> {
    let mut paths = Vec::new();
    #[cfg(windows)]
    {
        if let Some(profile) = std::env::var_os("USERPROFILE").filter(|value| !value.is_empty()) {
            paths.push(
                PathBuf::from(profile)
                    .join(".wasmtime")
                    .join("bin")
                    .join("wasmtime.exe"),
            );
        }
        paths.push(PathBuf::from(r"C:\Program Files\Wasmtime\bin\wasmtime.exe"));
    }
    #[cfg(not(windows))]
    {
        if let Some(home) = std::env::var_os("HOME").filter(|value| !value.is_empty()) {
            paths.push(
                PathBuf::from(home)
                    .join(".wasmtime")
                    .join("bin")
                    .join("wasmtime"),
            );
        }
        paths.push(PathBuf::from("/opt/homebrew/bin/wasmtime"));
        paths.push(PathBuf::from("/usr/local/bin/wasmtime"));
    }
    paths
}

fn discover_wasmtime() -> Option<PathBuf> {
    if let Some(raw) = std::env::var_os("OMEGA_WASMTIME_BIN")
        && !raw.is_empty()
    {
        let candidate = PathBuf::from(raw);
        if candidate.is_file() {
            return Some(candidate);
        }
        return None;
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for directory in std::env::split_paths(&paths) {
            #[cfg(windows)]
            let names = ["wasmtime.exe", "wasmtime"];
            #[cfg(not(windows))]
            let names = ["wasmtime"];
            for name in names {
                let candidate = directory.join(name);
                if candidate.is_file() {
                    return Some(candidate);
                }
            }
        }
    }
    fallback_wasmtime_paths()
        .into_iter()
        .find(|candidate| candidate.is_file())
}

fn require_wasmtime() -> PathBuf {
    discover_wasmtime().unwrap_or_else(|| {
        let fallback_summary = fallback_wasmtime_paths()
            .into_iter()
            .map(|path| path.display().to_string())
            .collect::<Vec<_>>()
            .join(", ");
        panic!(
            "wasmtime is required for wasm_compare_tests (OMEGA_WASMTIME_BIN, PATH, or {fallback_summary})"
        )
    })
}

fn omega_compare_tests(
    case: &str,
    build: &str,
    main_source: &str,
    target: &str,
    extra_files: &[(&str, &[u8])],
) -> (TemporaryDirectory, Output) {
    let directory = TemporaryDirectory::create(case, false).unwrap();
    let root = directory.path();
    std::fs::write(root.join("build.omg"), build).unwrap();
    std::fs::write(root.join("main.omg"), main_source).unwrap();
    for (name, bytes) in extra_files {
        std::fs::write(root.join(name), bytes).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--compare-tests", "--target", target, "build.omg"])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    (directory, output)
}

fn assert_compare_passed(case: &str, target: &str, output: &Output, expected_tests: &[&str]) {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{case} ({target}) failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let combined = format!("{stdout}\n{stderr}");
    for test in expected_tests {
        assert!(
            combined.contains(test),
            "{case} ({target}) missing test `{test}` in output:\n{combined}"
        );
    }
    assert!(
        combined.contains("passed on Psi interpreter, native"),
        "{case} ({target}) did not run both Psi and native wasmtime:\n{combined}"
    );
    assert!(
        combined.contains("native/Psi comparison agrees"),
        "{case} ({target}) missing native/Psi comparison agreement:\n{combined}"
    );
}

fn assert_omega_run_agrees_with_wasmtime(
    case: &str,
    build: &str,
    main_source: &str,
    target: &str,
    expected_stdout: &str,
) {
    let wasmtime = require_wasmtime();
    let directory = TemporaryDirectory::create(case, false).unwrap();
    let root = directory.path();
    std::fs::write(root.join("build.omg"), build).unwrap();
    std::fs::write(root.join("main.omg"), main_source).unwrap();
    let output_directory = directory.path().join("product");

    let built = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", target, "--build-dir"])
        .arg(&output_directory)
        .arg("build.omg")
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{case} ({target}) build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let report =
        std::fs::read_to_string(output_directory.join("build-report.txt")).unwrap_or_default();
    let _ = report;
    let wasm_path = std::fs::read_dir(&output_directory)
        .unwrap()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .find(|path| {
            path.extension()
                .is_some_and(|extension| extension == "wasm")
        })
        .unwrap_or_else(|| {
            panic!(
                "{case} ({target}) produced no .wasm in {}",
                output_directory.display()
            )
        });

    let psi = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["run", "--target", target, "build.omg"])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        psi.status.success(),
        "{case} ({target}) Psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    let psi_stdout = psi.stdout;
    let psi_stderr = psi.stderr;

    let mut wasmtime_command = Command::new(&wasmtime);
    wasmtime_command
        .env_clear()
        .current_dir(root)
        .args(["run", "-C", "cache=n", "-W", "simd=y"]);
    if target.starts_with("wasm64") {
        wasmtime_command.args(["-W", "memory64=y"]);
    }
    if target == "wasm32_wasi_p2" {
        wasmtime_command.args(["-W", "component-model=y", "-S", "cli=y"]);
    }
    if target.contains("wasi") {
        wasmtime_command.args(["--argv0=omega-program", "--dir=."]);
    }
    wasmtime_command.arg(&wasm_path);
    let wasmtime_output = wasmtime_command.stdin(Stdio::null()).output().unwrap();
    assert!(
        wasmtime_output.status.success(),
        "{case} ({target}) wasmtime failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&wasmtime_output.stdout),
        String::from_utf8_lossy(&wasmtime_output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&psi_stdout),
        expected_stdout,
        "{case} ({target}) Psi stdout mismatch"
    );
    assert_eq!(
        wasmtime_output.stdout, psi_stdout,
        "{case} ({target}) Wasm/Psi stdout mismatch"
    );
    assert_eq!(
        wasmtime_output.stderr, psi_stderr,
        "{case} ({target}) Wasm/Psi stderr mismatch"
    );
}

#[test]
fn missing_wasmtime_reports_unavailable_cleanly() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "missing_wasmtime" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::ok>();
}
"#;
    let main_source = r#"trait Checks { machine ok(); }
machine entry() {}
machine pass_ok() satisfies Checks::ok {}
"#;
    let directory = TemporaryDirectory::create("wasm-missing-runner", false).unwrap();
    std::fs::write(directory.path().join("build.omg"), build).unwrap();
    std::fs::write(directory.path().join("main.omg"), main_source).unwrap();
    let missing = directory.path().join("no-such-wasmtime.exe");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--compare-tests",
            "--target",
            "wasm32_wasi",
            "build.omg",
        ])
        .env("OMEGA_WASMTIME_BIN", &missing)
        .current_dir(directory.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("unavailable") || stderr.contains("OMEGA_WASMTIME_BIN"),
        "expected clean EngineError::Unavailable output, got:\n{stderr}"
    );
}

#[test]
fn wasm32_wasi_compute_floats_aggregates_dispatch_and_affine_agree() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_core_suite" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::suite>();
}
"#;
    let main_source = r#"use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

trait Checks {
    machine suite() crashes? Trap terminates?;
}

data Pair {
    x: i32;
    y: i32;
}

data Choice {
    case Left(v: i32);
    case Right(a: i32, b: i32);
}

data ScoreCall<S> = machine(state: @S, x: i32) -> i32 reaches none;

data DoubleState {
    factor: i32;
}

data PlusState {
    bias: i32;
}

machine score_double(s: @DoubleState, x: i32) -> i32 { x *% s.factor }
machine score_plus(s: @PlusState, x: i32) -> i32 { x +% s.bias }

data Scorer<'a, some S> {
    state: @'a S;
    call: ScoreCall<S>;
}

machine call_scorer(s: @Scorer) -> i32 {
    invoke s.call(s.state, 7i32)
}

data LinearToken [linear] {
    value: i32;
}

machine fail() crashes Trap { crash Trap; }
machine expect(cond: bool8) crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

data IntUnary = machine(v: i32) -> i32 reaches none;

machine apply_fn(f: IntUnary, arg: i32) -> i32 {
    invoke f(arg)
}

machine add_one(v: i32) -> i32 { v +% 1i32 }

machine consume_token(tok: LinearToken, delta: i32) -> i32 {
    let { value } = move tok;
    value +% delta
}

machine sum_to(n: u32, acc: u32) -> u32 terminates by n {
    transition n > 0u32 {
        true -> sum_to(n -% 1u32, acc +% n),
        false -> (acc)
    }
}

machine check_compute() crashes? Trap terminates? {
    expect(sum_to(10u32, 0u32) == 55u32);
    expect(((0x1234u32 >> 4u32) & 0xffu32) == 0x23u32);
}

data FloatPair {
    a: f32;
    b: f64;
}

machine check_floats() crashes? Trap {
    let fp: FloatPair = FloatPair { a: 1.5f32, b: -0.0 };
    let a_val: f32 = fp.a;
    let b_val: f64 = fp.b;
    let a_bits_ref: @u32 = @a_val as @u32;
    let b_bits_ref: @u64 = @b_val as @u64;
    expect($a_bits_ref == 0x3fc0_0000u32);
    expect($b_bits_ref == 0x8000_0000_0000_0000u64);

    // Scalar f32 arithmetic, sqrt, neg, comparisons, and conversions
    let f32_add: f32 = 1.5f32 + 2.25f32;
    let f32_sub: f32 = 10.0f32 - 3.5f32;
    let f32_mul: f32 = 2.5f32 * 4.0f32;
    let f32_div: f32 = 9.0f32 / 2.0f32;
    let f32_sq: f32 = |float_operations|::F32::square_root(9.0f32);
    let f32_neg: f32 = |float_operations|::F32::negate(f32_sq);
    let f32_from_int: f32 = |float_operations|::F32::from_i32(7i32);
    let f32_demoted: f32 = |float_operations|::F32::from_f64(2.5);
    let i32_sat: i32 in |numeric_policy|::Saturating = |float_operations|::I32::from_f32(7.75f32);
    expect(f32_add == 3.75f32 && f32_sub == 6.5f32 && f32_mul == 10.0f32 && f32_div == 4.5f32);
    expect(f32_sq == 3.0f32 && f32_neg == -3.0f32 && f32_neg < f32_sq);
    expect(f32_from_int == 7.0f32 && f32_demoted == 2.5f32 && (i32_sat as - |numeric_policy|::Saturating) == 7i32);
    expect(|float_operations|::F32::is_finite(a_val) && !|float_operations|::F32::is_nan(a_val));

    // Scalar f64 arithmetic, sqrt, min/max, conversions, and classify
    let f64_add: f64 = 1.25 + 2.75;
    let f64_sub: f64 = 9.5 - 3.25;
    let f64_mul: f64 = 2.5 * 6.0;
    let f64_div: f64 = 15.0 / 4.0;
    let f64_sq: f64 = |float_operations|::F64::square_root(16.0);
    let f64_promoted: f64 = |float_operations|::F64::from_f32(a_val);
    let f64_min: f64 = |float_operations|::F64::minimum(3.5, -2.0);
    let f64_max: f64 = |float_operations|::F64::maximum(3.5, -2.0);
    let f64_neg: f64 = |float_operations|::F64::negate(f64_sq);
    let f64_from_i: f64 = |float_operations|::F64::from_i32(-5i32);
    let i32_exact: i32 = |float_operations|::I32::from_f64(7.75);
    expect(f64_add == 4.0 && f64_sub == 6.25 && f64_mul == 15.0 && f64_div == 3.75);
    expect(f64_sq == 4.0 && f64_neg == -4.0 && f64_from_i == -5.0 && i32_exact == 7i32);
    expect(f64_promoted == 1.5 && f64_min == -2.0 && f64_max == 3.5 && f64_min < f64_max);
    expect(|float_operations|::F64::is_normal(f64_neg) && !|float_operations|::F64::is_infinite(f64_neg));
}

machine sum_choice(c: Choice) -> i32 {
    transition c {
        Choice::Left { v } -> v,
        Choice::Right { a, b } -> a +% b
    }
}

machine check_aggregates() crashes? Trap {
    mutable p: Pair = Pair { x: 10i32, y: 20i32 };
    p.x = p.x +% 5i32;
    expect(sum_choice(Choice::Left { v: 10i32 }) == 10i32);
    expect(sum_choice(Choice::Right { a: p.x, b: p.y }) == 35i32);

    mutable arr: [i32; 4] = [1i32, 2i32, 3i32, 4i32];
    let slice: @mutable [i32] = @mutable arr[1..4];
    slice[1] = 30i32;
    expect(arr[0] +% arr[1] +% arr[2] +% arr[3] == 37i32);
}

machine check_dispatch_and_affine() crashes? Trap {
    let d: DoubleState = DoubleState { factor: 2i32 };
    let p: PlusState = PlusState { bias: 5i32 };
    let first: Scorer = Scorer { state: @d, call: score_double };
    let second: Scorer = Scorer { state: @p, call: score_plus };
    expect(call_scorer(@first) +% call_scorer(@second) == 26i32);
    expect(apply_fn(add_one, 41i32) == 42i32);
    let tok: LinearToken = LinearToken { value: 33i32 };
    expect(consume_token(move tok, 9i32) == 42i32);
}

machine run_compute() satisfies Checks::suite crashes? Trap terminates? { check_compute(); }
machine run_floats() satisfies Checks::suite crashes? Trap terminates? { check_floats(); }
machine run_aggregates() satisfies Checks::suite crashes? Trap terminates? { check_aggregates(); }
machine run_dispatch_affine() satisfies Checks::suite crashes? Trap terminates? { check_dispatch_and_affine(); }

public machine entry() crashes? Trap terminates? {
    check_compute();
    check_floats();
    check_aggregates();
    check_dispatch_and_affine();
}
"#;
    let (_directory, output) =
        omega_compare_tests("wasm32-core-suite", build, main_source, "wasm32_wasi", &[]);
    assert_compare_passed(
        "wasm32_core_suite",
        "wasm32_wasi",
        &output,
        &[
            "run_compute",
            "run_floats",
            "run_aggregates",
            "run_dispatch_affine",
        ],
    );
}

#[test]
fn wasm32_wasi_trapping_faults_and_stderr_agree_on_psi_and_wasmtime() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_trap_twin" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process_authority|::StandardError>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::trap_group>();
}
"#;
    let safe_main = r#"use {omega}/language/core/authority/process_authority.omg;
use {system}/console/stderr.omg as errcon;

trait Checks {
    machine trap_group() reaches |process_authority|::StandardError crashes? Trap;
}

machine div_checked(a: i32, b: i32) -> i32 crashes? Trap { (a /! b) }

machine safe_case() satisfies Checks::trap_group reaches |process_authority|::StandardError crashes? Trap {
    |errcon|::ErrorConsole::write("ok-div");
    let q: i32 = div_checked(20i32, 4i32);
    transition q == 5i32 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}

public machine entry() reaches |process_authority|::StandardError crashes? Trap {
    safe_case();
}
"#;
    let (_directory_ok, success_output) =
        omega_compare_tests("wasm32-trap-pos", build, safe_main, "wasm32_wasi", &[]);
    assert_compare_passed(
        "wasm32_trap_pos",
        "wasm32_wasi",
        &success_output,
        &["safe_case"],
    );

    let trap_main = r#"use {omega}/language/core/authority/process_authority.omg;
use {system}/console/stderr.omg as errcon;

trait Checks {
    machine trap_group() reaches |process_authority|::StandardError crashes? Trap;
}

machine div_checked(a: i32, b: i32) -> i32 crashes? Trap { (a /! b) }

machine div_zero_case() satisfies Checks::trap_group reaches |process_authority|::StandardError crashes? Trap {
    |errcon|::ErrorConsole::write("before-trap!");
    let _: i32 = div_checked(20i32, 0i32);
}

public machine entry() reaches |process_authority|::StandardError crashes? Trap {
    div_zero_case();
}
"#;
    let (_directory_trap, trap_output) =
        omega_compare_tests("wasm32-trap-neg", build, trap_main, "wasm32_wasi", &[]);
    assert!(
        !trap_output.status.success(),
        "trapping registered test must reject build"
    );
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&trap_output.stdout),
        String::from_utf8_lossy(&trap_output.stderr)
    );
    assert!(
        combined.contains("crashed with Trap"),
        "expected Psi Trap crash:\n{combined}"
    );
    assert!(
        combined.contains("wasm trap"),
        "expected wasmtime Trap observation:\n{combined}"
    );
    assert!(
        combined.contains("native/Psi comparison agrees"),
        "expected Trap comparison agreement despite test failure:\n{combined}"
    );
}

#[test]
fn wasi_preview1_reads_indexed_arguments() {
    let wasmtime = require_wasmtime();
    let scratch = project::stage(
        "wasi-indexed-arguments",
        &[
            (
                "build.omg",
                include_str!("fixtures/arguments/run/wasi_indexed/build.omg"),
            ),
            (
                "main.omg",
                include_str!("fixtures/arguments/run/wasi_indexed/main.omg"),
            ),
        ],
    );
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        let build = project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                target,
                "build.omg",
            ],
        );
        assert!(
            build.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&build.stderr)
        );

        let image = scratch.path().join(target).join("wasi_argv.wasm");
        for (first, expected_success) in [("Ab", true), ("Ax", false)] {
            let run = Command::new(&wasmtime)
                .arg("run")
                .arg(&image)
                .args([first, "", "hello"])
                .stdin(Stdio::null())
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert_eq!(run.status.success(), expected_success, "{target}: {stderr}");
            if !expected_success {
                assert!(stderr.contains("unreachable"), "{target}: {stderr}");
            }
        }
    }
}

#[test]
fn preview1_directory_enumeration_agrees_with_psi() {
    let _wasmtime = require_wasmtime();
    let build = include_str!("fixtures/filesystem/run/wasi_directory/build.omg");
    let main_source = include_str!("fixtures/filesystem/run/wasi_directory/main.omg");
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        let (_directory, output) =
            omega_compare_tests("wasi-directory", build, main_source, target, &[]);
        assert_compare_passed("wasi-directory", target, &output, &["enumerate_directory"]);
    }
}

#[test]
fn wasm32_wasi_console_args_and_private_filesystem_agree() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use fs_tests.omg;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_wasi_services" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 8] = [
        Build::service::<|proc_auth|::StandardInput>(builder),
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_auth|::StandardError>(builder),
        Build::service::<|proc_auth|::ProcessArguments>(builder),
        Build::service::<|fs_auth|::FilesystemContentRead>(builder),
        Build::service::<|fs_auth|::FilesystemContentWrite>(builder),
        Build::service::<|fs_auth|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs_auth|::FilesystemNamespaceMutation>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);

    let io_group: TestGroup = builder.tests.group::<|app|::Checks::io_and_fs>();
    io_group.inputs.private_filesystem = true;
    TestGroup::stdin(io_group, "abc");
    TestGroup::seed_file(io_group, "seed.txt", "hello ");
    TestGroup::expect(io_group, TestOutput::Stdout, "abc|omega-program");
    TestGroup::expect(io_group, TestOutput::Stderr, "err-ok");
    TestGroup::expect_file(io_group, "out.txt", "hello world");
}
"#;
    let main_source = r#"use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

public trait Checks {
    machine io_and_fs()
        reaches |proc_auth|::StandardInput + |proc_auth|::StandardOutput + |proc_auth|::StandardError + |proc_auth|::ProcessArguments + |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
        blocks? crashes? Trap terminates?;
}

public machine entry() {}
"#;
    let fs_tests = r#"use main.omg as app;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/arguments/arguments.omg as args;
use {system}/console/console.omg as con;
use {system}/filesystem/filesystem.omg as fs;
use {system}/filesystem/filesystem_host.omg as paths;
use {system}/console/stderr.omg as errcon;

machine fail() crashes Trap { crash Trap; }
machine expect(cond: bool8) crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

machine run_io_and_fs()
satisfies |app|::Checks::io_and_fs
reaches |proc_auth|::StandardInput + |proc_auth|::StandardOutput + |proc_auth|::StandardError + |proc_auth|::ProcessArguments + |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
blocks? crashes? Trap terminates?
{
    mutable in_buf: [u8; 3];
    let b0: |con|::ByteRead = blocks? |con|::Console::read_byte();
    let b1: |con|::ByteRead = blocks? |con|::Console::read_byte();
    let b2: |con|::ByteRead = blocks? |con|::Console::read_byte();
    in_buf[0] = match b0 { |con|::ByteRead::Byte { value } -> value as u8, _ -> 0u8 };
    in_buf[1] = match b1 { |con|::ByteRead::Byte { value } -> value as u8, _ -> 0u8 };
    in_buf[2] = match b2 { |con|::ByteRead::Byte { value } -> value as u8, _ -> 0u8 };
    |con|::Console::write(@in_buf[..]);
    |con|::Console::write("|");

    mutable arg_buf: [u8; 4096];
    let arg_len: u64 = |args|::CommandLine::read_command_line_slice(@mutable arg_buf[..]);
    expect(arg_len > 0u64 && arg_len <= 4096u64);
    |con|::Console::write(@arg_buf[0..arg_len]);
    |errcon|::ErrorConsole::write("err-ok");

    match blocks? |fs|::Filesystem::open("seed.txt" as + |paths|::Path) {
        |fs|::OpenResult::Ok { file } -> blocks? read_and_copy(file),
        |fs|::OpenResult::Error { .. } -> fail()
    };

    machine read_and_copy(in_file: |fs|::File)
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
    blocks? crashes? Trap terminates?
    {
        mutable file_buf: [u8; 6];
        match blocks? |fs|::Filesystem::read(in_file, @mutable file_buf[..], 6u64) {
            |fs|::IoResult::Ok { count } -> blocks? write_out(in_file, @file_buf[..], count),
            |fs|::IoResult::Error { .. } -> fail()
        };
    }

    machine write_out(in_file: |fs|::File, data: @[u8], read_n: u64)
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
    blocks? crashes? Trap terminates?
    {
        expect(read_n == 6u64);
        let _c1: |fs|::UnitResult = blocks? |fs|::Filesystem::close(in_file);
        match blocks? |fs|::Filesystem::create("out.txt" as + |paths|::Path) {
            |fs|::OpenResult::Ok { file } -> blocks? finish_write(file, data),
            |fs|::OpenResult::Error { .. } -> fail()
        };
    }

    machine finish_write(out_file: |fs|::File, data: @[u8])
    reaches |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation
    blocks? crashes? Trap terminates?
    {
        let w1: |fs|::IoResult = blocks? |fs|::Filesystem::write(out_file, data);
        expect(match w1 { |fs|::IoResult::Ok { count } -> count == 6u64, _ -> false });
        let w2: |fs|::IoResult = blocks? |fs|::Filesystem::write(out_file, "world");
        expect(match w2 { |fs|::IoResult::Ok { count } -> count == 5u64, _ -> false });
        let _c2: |fs|::UnitResult = blocks? |fs|::Filesystem::close(out_file);
    }
}
"#;
    let (_directory, output) = omega_compare_tests(
        "wasm32-wasi-services",
        build,
        main_source,
        "wasm32_wasi",
        &[("fs_tests.omg", fs_tests.as_bytes())],
    );
    assert_compare_passed(
        "wasm32_wasi_services",
        "wasm32_wasi",
        &output,
        &["run_io_and_fs"],
    );
}

#[test]
fn wasi_clock_waits_and_time_host_reads_agree_with_psi() {
    let clock_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/time/clock.omg as sys_clock;
use {system}/time/time_host.omg as time_host;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_wasi_clock" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 3] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|sys_clock|::Clock>(builder),
        Build::service::<|time_host|::TimeHost>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm32_wasi_p2::ProgramEntry, |app|::entry);
}
"#;
    let clock_main = r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/time/clock.omg as clock;
use {system}/time/time_host.omg as time_host;
use {system}/console/console.omg as con;

public machine entry()
reaches |proc_auth|::StandardOutput, |clock|::Clock, |time_host|::TimeHost
blocks? terminates?
{
    let before: u64 = |time_host|::TimeHost::monotonic_ticks();
    blocks? |clock|::Clock::sleep(1u32);
    blocks? |time_host|::TimeHost::sleep(1u32);
    let after: u64 = |time_host|::TimeHost::monotonic_ticks();
    match after >= before {
        true -> |con|::Console::write("clock-ok"),
        false -> |con|::Console::write("clock-went-backwards")
    };
}
"#;
    for target in ["wasm32_wasi", "wasm64_wasi", "wasm32_wasi_p2"] {
        assert_omega_run_agrees_with_wasmtime(
            "wasi-clock",
            clock_build,
            clock_main,
            target,
            "clock-ok",
        );
    }
}

#[test]
fn wasm32_wasi_virtual_memory_and_bump_allocator_agree() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_vm_bump" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let sys_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @sys_reach[..]);
    let alloc: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "allocation" });
    let alloc_reach: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, alloc, @alloc_reach[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
}
"#;
    let main_source = r#"use {allocation}/bump/bump.omg as bump;
use {allocation}/extent.omg as ext;
use {allocation}/main.omg as bump_mem;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/console/console.omg as con;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine fail() crashes Trap { crash Trap; }

machine release_extent(
    storage: |bump_mem|::VacantStorage,
    ticket: |vm|::OsPageTicket
) reaches |vm|::OsPageMemory {
    let { base, length, region as r } = move storage;
    |vm|::VirtualMemoryHost::deallocate(|backing|::AcquiredRegion {
        base: base,
        length: length,
        region: move r,
        ticket: move ticket
    });
}

machine finish_bump(
    b: |bump|::Bump,
    part: |bump_mem|::VacantStorage,
    ticket: |vm|::OsPageTicket
)
requires part.base == b.base, embed(part.length) + embed(b.remaining) == embed(b.capacity), part.length == 128u64
reaches |vm|::OsPageMemory, |proc_auth|::StandardOutput crashes? Trap
{
    let released: |bump|::Released = |bump|::release(move b, move part);
    let reset_b: |bump|::Bump = |bump|::reset(move released.strategy, move released.retired_storage);
    release_extent(move reset_b.tail, move ticket);
    |con|::Console::write("vm-bump-ok");
}

machine exercise_bump(
    raw: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, |vm|::OsPageTicket>
)
reaches |vm|::OsPageMemory, |proc_auth|::StandardOutput crashes? Trap
{
    match raw.length >= 4096u64 {
        false -> {
            |vm|::deallocate_zeroed(move raw);
            fail();
        },
        true -> {
            let { base, length, region as r, ticket } = move raw;
            let unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, base, length>(move r);
            let vacant: |bump_mem|::VacantStorage = |ext|::Extent {
                base: base,
                length: length,
                region: move unknown
            };
            mutable b: |bump|::Bump = |bump|::open(move vacant);
            let avail: u64 = b.remaining;
            let part: |bump_mem|::VacantStorage = |bump|::allocate(@mutable b, 128u64, avail);
            finish_bump(move b, move part, move ticket);
        }
    };
}

public machine entry() reaches |vm|::OsPageMemory, |proc_auth|::StandardOutput crashes? Trap {
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> exercise_bump(move mapping),
        |vm|::VirtualMemoryResult::Failed { .. } -> fail()
    };
}
"#;
    assert_omega_run_agrees_with_wasmtime(
        "wasm32-vm-bump",
        build,
        main_source,
        "wasm32_wasi",
        "vm-bump-ok",
    );
}

// Build only. A regression must never execute a matching indefinite wait.
fn assert_wasm_protocol_refused(build: &str, main_source: &str, reason: &str) {
    let directory = TemporaryDirectory::create("wasm32-protocol-refusal", false).unwrap();
    let root = directory.path();
    std::fs::write(root.join("build.omg"), build).unwrap();
    std::fs::write(root.join("main.omg"), main_source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", "wasm32_wasi", "build.omg"])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && report.contains(reason),
        "{report}"
    );
}

#[test]
fn wasm32_wasi_auto_vectorized_integer_loops_agree() {
    let _wasmtime = require_wasmtime();
    let scratch = project::stage(
        "wasm32-auto-vectorize",
        &[
            (
                "build.omg",
                include_str!("fixtures/simd/positive/auto_vectorize_wasm/build.omg"),
            ),
            (
                "main.omg",
                include_str!("fixtures/simd/positive/auto_vectorize_wasm/main.omg"),
            ),
        ],
    );
    for (directory, profile) in [("vector", "default"), ("scalar", "scalar")] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--compare-tests",
                "--target",
                "wasm32_wasi",
                "--build-dir",
                directory,
                "--profile",
                profile,
                "build.omg",
            ],
        );
        let vectorized = directory == "vector";
        assert_compare_passed(
            directory,
            "wasm32_wasi",
            &output,
            &[
                "check_multiply_add",
                "check_halfwords",
                "check_truncation",
                "check_narrow_store",
                "check_offset_conversions",
            ],
        );
        // Compare the published entry modules as well. Scalar execution alone
        // would pass every arithmetic check if the optimizer never fired.
        let image = std::fs::read(
            scratch
                .path()
                .join(directory)
                .join("auto_vectorize_wasm.wasm"),
        )
        .unwrap();
        for (instruction, encoding) in [
            ("i32x4.splat followed by local.set", &[0xfd, 0x11, 0x21][..]),
            ("i16x8.splat followed by local.set", &[0xfd, 0x10, 0x21]),
            ("fourth v128.load", &[0xfd, 0x00, 0, 48]),
            ("fourth v128.store", &[0xfd, 0x0b, 0, 48]),
            ("i32x4.mul", &[0xfd, 0xb5, 0x01]),
            ("i32x4.add", &[0xfd, 0xae, 0x01]),
            ("i16x8.add", &[0xfd, 0x8e, 0x01]),
            ("i32x4.shl", &[0xfd, 0xab, 0x01]),
            ("i32x4.shr_s", &[0xfd, 0xac, 0x01]),
            ("v128.store64_lane", &[0xfd, 0x5b, 0, 0, 0]),
        ] {
            assert_eq!(
                image.windows(encoding.len()).any(|bytes| bytes == encoding),
                vectorized,
                "{directory} module: {instruction}"
            );
        }
        // Both wrapping loops store a second vector at byte offset eight.
        // The saturating twin must keep its distinct conversion.
        let second_store = [0xfd, 0x5b, 0, 8, 0];
        assert_eq!(
            image
                .windows(second_store.len())
                .filter(|bytes| *bytes == second_store)
                .count(),
            if vectorized { 2 } else { 0 },
            "{directory} module: displaced narrow stores"
        );
    }
}

#[test]
fn wasm32_wasi_auto_vectorized_wave2_simd128_agree() {
    let _wasmtime = require_wasmtime();
    let scratch = project::stage(
        "wasm32-auto-vectorize-wave2",
        &[
            (
                "build.omg",
                include_str!("fixtures/simd/positive/auto_vectorize_wasm_wave2/build.omg"),
            ),
            (
                "main.omg",
                include_str!("fixtures/simd/positive/auto_vectorize_wasm_wave2/main.omg"),
            ),
        ],
    );
    for (directory, profile) in [("vector", "default"), ("scalar", "scalar")] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--compare-tests",
                "--target",
                "wasm32_wasi",
                "--build-dir",
                directory,
                "--profile",
                profile,
                "build.omg",
            ],
        );
        let vectorized = directory == "vector";
        assert_compare_passed(
            directory,
            "wasm32_wasi",
            &output,
            &[
                "check_f32_elementwise",
                "check_integer_reductions",
                "check_abs_diff_and_sad",
                "check_widening_loads_and_mac",
            ],
        );
        let image = std::fs::read(
            scratch
                .path()
                .join(directory)
                .join("auto_vectorize_wasm_wave2.wasm"),
        )
        .unwrap();
        for (instruction, encoding) in [
            // 1. Bit-exact IEEE-754 f32 elementwise
            ("f32x4.splat followed by local.set", &[0xfd, 0x13, 0x21][..]),
            ("f32x4.add", &[0xfd, 0xe4, 0x01]),
            ("f32x4.sub", &[0xfd, 0xe5, 0x01]),
            ("f32x4.mul", &[0xfd, 0xe6, 0x01]),
            // 2. Integer horizontal reductions & dot products
            ("i32x4.extract_lane 0", &[0xfd, 0x1b, 0x00]),
            ("i32x4.extract_lane 1", &[0xfd, 0x1b, 0x01]),
            ("i32x4.mul", &[0xfd, 0xb5, 0x01]),
            ("i32x4.add", &[0xfd, 0xae, 0x01]),
            // 3. u8/i32 absolute difference & SAD
            ("i8x16.max_u", &[0xfd, 0x79]),
            ("i8x16.min_u", &[0xfd, 0x77]),
            ("i8x16.sub", &[0xfd, 0x71]),
            ("i16x8.extadd_pairwise_i8x16_u", &[0xfd, 0x7d]),
            ("i32x4.extadd_pairwise_i16x8_u", &[0xfd, 0x7f]),
            ("i32x4.extadd_pairwise_i16x8_s", &[0xfd, 0x7e]),
            ("i32x4.abs", &[0xfd, 0xa0, 0x01]),
            ("i32x4.max_s", &[0xfd, 0xb8, 0x01]),
            ("i32x4.min_s", &[0xfd, 0xb6, 0x01]),
            // 4. Widening i16/u8 -> i32 & u8 -> u16 loads & MAC
            ("i32x4.extend_low_i16x8_s", &[0xfd, 0xa7, 0x01]),
            ("i32x4.extend_high_i16x8_s", &[0xfd, 0xa8, 0x01]),
            (
                "v128.load16x4_s align=1 offset=0",
                &[0xfd, 0x03, 0x00, 0x00],
            ),
            ("v128.load8x8_u align=1 offset=0", &[0xfd, 0x02, 0x00, 0x00]),
            ("i32x4.extend_low_i16x8_u", &[0xfd, 0xa9, 0x01]),
            ("i32x4.extend_high_i16x8_u", &[0xfd, 0xaa, 0x01]),
            ("i16x8.extend_low_i8x16_u", &[0xfd, 0x89, 0x01]),
            ("i16x8.extend_high_i8x16_u", &[0xfd, 0x8a, 0x01]),
        ] {
            assert_eq!(
                image.windows(encoding.len()).any(|bytes| bytes == encoding),
                vectorized,
                "{directory} module: {instruction}"
            );
        }
    }
}

#[test]
fn wasm32_wasi_simd_and_atomics_agree() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_simd_atomics" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [
        Build::service::<|core_wait|::WaitWake>(builder)
    ];
    _ = |dependency|::add(builder, system, @reach[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::suite>();
}
"#;
    let main_source = r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {hardware}/simd/i16x8.omg;
use {hardware}/simd/simd.omg;

trait Checks {
    machine suite() reaches |core_wait|::WaitWake blocks? crashes? Trap terminates?;
}

machine fail() reaches none crashes? Trap { crash Trap; }
machine expect(cond: bool8) reaches none crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

machine run_simd_and_atomics()
satisfies Checks::suite
reaches |core_wait|::WaitWake blocks? crashes? Trap terminates?
{
    let left: [i16; 8] = [32767i16, -32768i16, 1i16, 2i16, -3i16, 4i16, 5i16, -6i16];
    let right: [i16; 8] = [1i16, -1i16, 10i16, -10i16, 3i16, 0i16, -4i16, 2i16];
    let a: |simd|::Lanes<i16, 8> = |i16x8|::load(@left);
    let b: |simd|::Lanes<i16, 8> = |i16x8|::load(@right);
    let sum: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@a, @b);
    mutable out: [i16; 8];
    |i16x8|::store(@mutable out, @sum);
    expect(out[0] == -32768i16 && out[1] == 32767i16 && out[2] == 11i16 && out[7] == -4i16);

    mutable cell: AtomicU32;
    cell.store(10u32, Publish);
    let prev: u32 = cell.fetch_add(32u32, ReceivePublish);
    expect(prev == 10u32 && cell.load(Receive) == 42u32);

    let wait_word: u64 = 9u64;
    let outcome: |core_wait|::WaitOutcome = blocks? |core_wait|::WaitWake::wait(@wait_word, 7u64);
    expect(match outcome { |core_wait|::WaitOutcome::Mismatched -> true, |core_wait|::WaitOutcome::Woken -> false });
    let woken: |core_wait|::WakeCount = |core_wait|::WaitWake::wake_one(@wait_word);
    expect(match woken { |core_wait|::WakeCount::Known { count } -> count == 0u64, |core_wait|::WakeCount::Unreported -> false });
}

public machine entry() reaches |core_wait|::WaitWake blocks? crashes? Trap terminates? {
    blocks? run_simd_and_atomics();
}
"#;
    let (_directory, output) = omega_compare_tests(
        "wasm32-simd-atomics",
        build,
        main_source,
        "wasm32_wasi",
        &[],
    );
    assert_compare_passed(
        "wasm32_simd_atomics",
        "wasm32_wasi",
        &output,
        &["run_simd_and_atomics"],
    );
    let matching = main_source.replace("wait_word: u64 = 9u64", "wait_word: u64 = 7u64");
    assert_wasm_protocol_refused(build, &matching, "unreviewed builtin WasmAtomicWait64");
    let mixed = main_source.replace("let woken:", "let another: u64 = 7u64;\n    _ = blocks? |core_wait|::WaitWake::wait(@another, 7u64);\n    let woken:");
    assert_ne!(mixed, main_source);
    assert_wasm_protocol_refused(build, &mixed, "unreviewed builtin WasmAtomicWait64");
}

#[test]
fn wasm32_wasi_fixed_activation_park_step_split_lease_agrees() {
    let _wasmtime = require_wasmtime();
    // Verify source-level `FixedActivation` (`prepare`, `step_fixed`, `park_mutable`, `open_lease`,
    // `resume_lease`, `step_split`, `park_shared`, `lease_get`, `lease_get_mutable`, `park`, `resume`,
    // and `Activation::try_claim`) agrees end-to-end between Psi and native Wasmtime.
    let activation_build_source = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_fixed_activation" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry_act_main);
    _ = builder.tests.group::<|app|::Checks::suite>();
}
"#;
    let activation_main_source = r#"use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/generator.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/task.omg;

trait Checks {
    machine suite() blocks? crashes? Trap crashes? Abort terminates?;
}

data Packet { a: u32; b: u32; }
data MutReq<'slot> =
    |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
data Work<'slot> { req: MutReq<'slot>; }

data SplitWork<'slot> {
    shared_req: |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Packet>, |generator|::Decision>;
    mut_req: |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::MutableLease, Packet>, |generator|::Decision>;
    plain_req: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>;
}

machine fail() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(cond: bool8) reaches none crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

machine worker<'slot>(w: Work<'slot>) -> u32 reaches none suspends? crashes? Trap {
    mutable pkt: Packet = Packet { a: 17u32, b: 25u32 };
    let dec: |generator|::Decision =
        suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move w.req, @mutable pkt);
    transition dec { |generator|::Decision::Stop -> pkt.a +% pkt.b, |generator|::Decision::Continue -> 0u32 }
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, Work<'slot>, u32, worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, Work<'slot>, u32, worker, |task|::ActivationStorage::Fixed>;
data MutLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, Work<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>;

machine non_suspending_frame(x: u32, scratch: [u8; 256]) -> u32 reaches none {
    x +% (scratch[0] as u32) -% (scratch[0] as u32)
}

machine split_worker<'slot>(w: SplitWork<'slot>) -> u32 reaches none suspends? crashes? Trap {
    mutable scratch: [u8; 256];
    scratch[0] = 1u8;
    let base_bonus: u32 = non_suspending_frame(0u32, scratch);
    mutable pkt: Packet = Packet { a: 17u32, b: 25u32 };
    let d1: |generator|::Decision =
        suspends? |activation|::park_shared::<Packet, |generator|::Decision>(move w.shared_req, @pkt);
    let d2: |generator|::Decision =
        suspends? |activation|::park_mutable::<Packet, |generator|::Decision>(move w.mut_req, @mutable pkt);
    let bonus: u32 = suspends? |activation|::park::<u32>(move w.plain_req);
    let keep: u32 = match d1 {
        |generator|::Decision::Continue -> 1u32,
        |generator|::Decision::Stop -> 0u32
    };
    transition d2 {
        |generator|::Decision::Stop -> (pkt.a +% pkt.b +% bonus +% base_bonus) *% keep,
        |generator|::Decision::Continue -> 0u32
    }
}

data SplitReady<'back, 'slot> =
    |activation|::ReadyActivation<'back, SplitWork<'slot>, u32, split_worker, |task|::ActivationStorage::Split>;
data SplitParked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, SplitWork<'slot>, u32, split_worker, |task|::ActivationStorage::Split>;
data SplitSharedLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, SplitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>;
data SplitMutLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, SplitWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>;

machine drive<'back, 'slot>(
    slot: @'slot mutable |reply|::ReplySlot,
    stack: @'back mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let pair: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(slot);
    let ready: Ready<'back, 'slot> =
        match |activation|::prepare::<Work<'slot>, u32, worker, |task|::ActivationStorage::Fixed>(Work { req: move pair.request }, stack) {
            |activation|::ActivationPreparation::Ready { owner } -> move owner,
            |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail()
        };
    let parked: Parked<'back, 'slot> =
        match blocks? |activation|::step_fixed::<Work<'slot>, u32, worker>(move ready) {
            |activation|::ActivationStep::Parked { owner } -> move owner,
            |activation|::ActivationStep::Returned { value, retained } -> fail()
        };
    mutable lease: MutLease<'back, 'slot> =
        match |activation|::open_lease::<Work<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>(move parked, move pair.permit) {
            |activation|::LeaseAttempt::Leased { lease } -> move lease,
            |activation|::LeaseAttempt::Mismatch { owner, permit } -> fail()
        };
    let resumed: Ready<'back, 'slot> =
        |activation|::resume_lease::<Work<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, worker, |task|::ActivationStorage::Fixed>(move lease, |generator|::Decision::Stop);
    let outcome: u32 = match blocks? |activation|::step_fixed::<Work<'slot>, u32, worker>(move resumed) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> fail()
    };
    outcome
}

machine drive_split<'back, 'exec, 'slot>(
    shared_slot: @'slot mutable |reply|::ReplySlot,
    mut_slot: @'slot mutable |reply|::ReplySlot,
    plain_slot: @'slot mutable |reply|::ReplySlot,
    backing: @'back mutable [u8],
    tiny_exec: @'exec mutable [u8],
    exec: @'exec mutable [u8]
) -> u32 blocks? crashes? Trap crashes? Abort terminates? {
    let sp: |reply|::LeasePair<'slot, |reply|::SharedLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Packet, |generator|::Decision>(shared_slot);
    let mp: |reply|::LeasePair<'slot, |reply|::MutableLease, Packet, |generator|::Decision> =
        |reply|::new_lease_pair::<|reply|::MutableLease, Packet, |generator|::Decision>(mut_slot);
    let pp: |reply|::ReplyPair<'slot, u32> = |reply|::new_reply_pair::<u32>(plain_slot);

    let r0: SplitReady<'back, 'slot> =
        match |activation|::prepare::<SplitWork<'slot>, u32, split_worker, |task|::ActivationStorage::Split>(
            SplitWork { shared_req: move sp.request, mut_req: move mp.request, plain_req: move pp.request },
            backing
        ) {
            |activation|::ActivationPreparation::Ready { owner } -> move owner,
            |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail()
        };
    let r1: SplitReady<'back, 'slot> =
        match blocks? |activation|::step_split::<SplitWork<'slot>, u32, split_worker>(move r0, tiny_exec) {
            |activation|::SplitActivationStep::Rejected { owner } -> move owner,
            |activation|::SplitActivationStep::Parked { owner } -> fail(),
            |activation|::SplitActivationStep::Returned { value, retained } -> fail()
        };
    let p1: SplitParked<'back, 'slot> =
        match blocks? |activation|::step_split::<SplitWork<'slot>, u32, split_worker>(move r1, exec) {
            |activation|::SplitActivationStep::Parked { owner } -> move owner,
            |activation|::SplitActivationStep::Returned { value, retained } -> fail(),
            |activation|::SplitActivationStep::Rejected { owner } -> fail()
        };
    let sl: SplitSharedLease<'back, 'slot> =
        match |activation|::open_lease::<SplitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(move p1, move sp.permit) {
            |activation|::LeaseAttempt::Leased { lease } -> move lease,
            |activation|::LeaseAttempt::Mismatch { owner, permit } -> fail()
        };
    let view: @Packet =
        |activation|::lease_get::<SplitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(@sl);
    expect(view.a == 17u32);
    expect(view.b == 25u32);
    let r2: SplitReady<'back, 'slot> =
        |activation|::resume_lease::<SplitWork<'slot>, u32, |reply|::SharedLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(move sl, |generator|::Decision::Continue);

    let p2: SplitParked<'back, 'slot> =
        match blocks? |activation|::step_split::<SplitWork<'slot>, u32, split_worker>(move r2, exec) {
            |activation|::SplitActivationStep::Parked { owner } -> move owner,
            |activation|::SplitActivationStep::Returned { value, retained } -> fail(),
            |activation|::SplitActivationStep::Rejected { owner } -> fail()
        };
    mutable ml: SplitMutLease<'back, 'slot> =
        match |activation|::open_lease::<SplitWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(move p2, move mp.permit) {
            |activation|::LeaseAttempt::Leased { lease } -> move lease,
            |activation|::LeaseAttempt::Mismatch { owner, permit } -> fail()
        };
    let view_mut: @mutable Packet =
        |activation|::lease_get_mutable::<SplitWork<'slot>, u32, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(@mutable ml);
    view_mut.a = 30u32;
    view_mut.b = 43u32;
    let r3: SplitReady<'back, 'slot> =
        |activation|::resume_lease::<SplitWork<'slot>, u32, |reply|::MutableLease, Packet, |generator|::Decision, split_worker, |task|::ActivationStorage::Split>(move ml, |generator|::Decision::Stop);

    let p3: SplitParked<'back, 'slot> =
        match blocks? |activation|::step_split::<SplitWork<'slot>, u32, split_worker>(move r3, exec) {
            |activation|::SplitActivationStep::Parked { owner } -> move owner,
            |activation|::SplitActivationStep::Returned { value, retained } -> fail(),
            |activation|::SplitActivationStep::Rejected { owner } -> fail()
        };
    let r4: SplitReady<'back, 'slot> =
        match |activation|::resume::<SplitWork<'slot>, u32, u32, split_worker, |task|::ActivationStorage::Split>(move p3, move pp.permit, 5u32) {
            |activation|::ResumeAttempt::Ready { owner } -> move owner,
            |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> fail()
        };
    let outcome: u32 = match blocks? |activation|::step_split::<SplitWork<'slot>, u32, split_worker>(move r4, exec) {
        |activation|::SplitActivationStep::Returned { value, retained } -> value,
        |activation|::SplitActivationStep::Parked { owner } -> fail(),
        |activation|::SplitActivationStep::Rejected { owner } -> fail()
    };
    outcome
}

machine write_claim_byte(slice: @mutable [u8]) reaches none crashes? Trap {
    transition slice.length > 0u64 {
        true -> ok_write(slice),
        false -> fail()
    }
    machine ok_write(s: @mutable [u8]) requires s.length > 0u64 reaches none crashes? Trap {
        s[0] = 99u8;
        expect(s[0] == 99u8);
    }
}

machine run_act_main_fixed()
satisfies Checks::suite
blocks? crashes? Trap crashes? Abort terminates? {
    mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable stack: [u8; 65536];
    let total: u32 = blocks? drive(@mutable slot, @mutable stack[..]);
    expect(total == 42u32);
}

machine run_act_split_and_leases()
satisfies Checks::suite
blocks? crashes? Trap crashes? Abort terminates? {
    mutable s_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable m_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable p_slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable split_ret: [u8; 65536];
    mutable tiny_exec: [u8; 16];
    mutable exec: [u8; 8192];
    let split_total: u32 = blocks? drive_split(
        @mutable s_slot, @mutable m_slot, @mutable p_slot,
        @mutable split_ret[..], @mutable tiny_exec[..], @mutable exec[..]
    );
    expect(split_total == 78u32);
}

machine run_act_try_claim()
satisfies Checks::suite
blocks? crashes? Trap crashes? Abort terminates? {
    let rejected: |activation|::ActivationClaimAttempt =
        |activation|::Activation::try_claim::<64u64>(128u64);
    expect(match rejected {
        |activation|::ActivationClaimAttempt::Rejected -> true,
        |activation|::ActivationClaimAttempt::Established { claim } -> {
            |activation|::ActivationClaim::release(move claim);
            false
        }
    });
    match |activation|::Activation::try_claim::<256u64>(64u64) {
        |activation|::ActivationClaimAttempt::Established { claim } -> {
            mutable mut_claim: |activation|::ActivationClaim = move claim;
            let bytes: @mutable [u8] = |activation|::ActivationClaim::bytes(@mutable mut_claim);
            expect(bytes.length == 64u64);
            write_claim_byte(bytes);
            |activation|::ActivationClaim::release(move mut_claim);
        },
        |activation|::ActivationClaimAttempt::Rejected -> fail()
    };
}

public machine entry_act_main() blocks? crashes? Trap crashes? Abort terminates? {
    blocks? run_act_main_fixed();
    blocks? run_act_split_and_leases();
    blocks? run_act_try_claim();
}
"#;
    let (_activation_directory, activation_output) = omega_compare_tests(
        "wasm32-fixed-activation",
        activation_build_source,
        activation_main_source,
        "wasm32_wasi",
        &[],
    );
    assert_compare_passed(
        "wasm32_fixed_activation",
        "wasm32_wasi",
        &activation_output,
        &[
            "run_act_main_fixed",
            "run_act_split_and_leases",
            "run_act_try_claim",
        ],
    );
    let nested = activation_main_source.replace(
        "machine worker<'slot>(w: Work<'slot>) -> u32 reaches none suspends? crashes? Trap {",
        "machine worker<'slot>(w: Work<'slot>) -> u32 reaches none suspends? crashes? Trap {
            suspends? nested_worker(move w)
        }
        machine nested_worker<'slot>(w: Work<'slot>) -> u32 reaches none suspends? crashes? Trap {",
    );
    let (_nested_directory, nested_output) = omega_compare_tests(
        "wasm32-fixed-activation-nested",
        activation_build_source,
        &nested,
        "wasm32_wasi",
        &[],
    );
    assert_compare_passed(
        "wasm32_fixed_activation_nested",
        "wasm32_wasi",
        &nested_output,
        &[
            "run_act_main_fixed",
            "run_act_split_and_leases",
            "run_act_try_claim",
        ],
    );
    // @Volatile: wire tag 122 rejects suspension outside the closed caller-owned worker graph on Wasm.
    let unowned_suspend = activation_main_source.replace(
        "public machine entry_act_main() blocks? crashes? Trap crashes? Abort terminates? {",
        "machine outer_suspending() -> u32 reaches none suspends? crashes? Trap { 1u32 }
public machine entry_act_main() blocks? suspends? crashes? Trap crashes? Abort terminates? {
    let _s: u32 = suspends? outer_suspending();",
    );
    assert_wasm_protocol_refused(activation_build_source, &unowned_suspend, "tag 122");
    assert_omega_run_agrees_with_wasmtime(
        "wasm32-fixed-activation-run",
        activation_build_source,
        activation_main_source,
        "wasm32_wasi",
        "",
    );
}

#[test]
fn wasm32_wasi_negative_twins_refuse_asm_and_host_os_bindings() {
    let assembly_build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "asm_refusal" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
}
"#;
    let assembly_main = r#"public asm machine entry() { mfence; ret; }
"#;
    let directory_assembly = TemporaryDirectory::create("wasm-neg-asm", false).unwrap();
    std::fs::write(directory_assembly.path().join("build.omg"), assembly_build).unwrap();
    std::fs::write(directory_assembly.path().join("main.omg"), assembly_main).unwrap();
    let assembly_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", "wasm32_wasi", "build.omg"])
        .current_dir(directory_assembly.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let assembly_stderr = String::from_utf8_lossy(&assembly_output.stderr);
    assert!(
        !assembly_output.status.success(),
        "asm block must fail on wasm32_wasi: {assembly_stderr}"
    );
    assert!(
        assembly_stderr.contains("contains checked assembly")
            && assembly_stderr.contains("wasm32_wasi"),
        "expected Stage 01 checked-assembly refusal naming wasm32_wasi, got: {assembly_stderr}"
    );

    let host_bind_build = r#"use {omega}/language/core/process/external_binding.omg as native;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "pe_on_wasm_refusal" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    Build::bind_native::<|app|::HostApi::pid>(
        builder,
        wasm32_wasi,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::PeByName {
                library: "kernel32.dll",
                export: "GetCurrentProcessId"
            }
        }
    );
}
"#;
    let host_bind_main = r#"boundary trait HostApi {
    machine pid() -> u32 reaches none;
}
public machine entry() { let _ = HostApi::pid(); }
"#;
    let directory_bind = TemporaryDirectory::create("wasm-neg-pe", false).unwrap();
    std::fs::write(directory_bind.path().join("build.omg"), host_bind_build).unwrap();
    std::fs::write(directory_bind.path().join("main.omg"), host_bind_main).unwrap();
    let bind_output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", "wasm32_wasi", "build.omg"])
        .current_dir(directory_bind.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        !bind_output.status.success(),
        "PE DllImport must be refused on wasm32_wasi"
    );
}

#[test]
fn wasm32_freestanding_compare_tests_and_shared_library_export() {
    let wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "freestanding32" };
    Build::bind(builder, wasm32_freestanding::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::compute>();
}
"#;
    let main_source = r#"use {omega}/language/core/numeric/numeric_policy.omg;
trait Checks { machine compute() crashes? Trap; }
machine expect(ok: bool8) crashes? Trap {
    transition ok { true -> done(), false -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}
machine arith_test() satisfies Checks::compute crashes? Trap {
    expect((6i32 *% 7i32) == 42i32);
}
machine left(x: i8, n: i64) -> i8 { x <<% n }
machine right(x: u16, n: i8) -> u16 { x >>% n }
machine chain(x: i8, n: i64) -> i8 { ((x +% 1) >>% n) *% 3 }
machine invert(x: u8) -> u8 { ~x }
machine odd(x: i24, n: i64) -> i24 { x <<% n }
machine wrapping_test() satisfies Checks::compute crashes? Trap {
    expect(left(127, 9) == -2);
    expect(left(3, 8) == 3);
    expect(right(65535, 17) == 32767);
    expect(chain(127, 9) == 64);
    expect(chain(-128, -1) == -3);
    expect(invert(0) == 255);
    expect(odd(3, -1) == -8388608);
    expect(odd(1, 4294967297) == 131072);
}
machine ordered(a: i8, b: u64) -> bool8 { a < b && a <= b && !(b <= a) && !(b < a) && !(b == a) }
machine same(a: i64, b: u64) -> bool8 { a == b }
machine comparison_test() satisfies Checks::compute crashes? Trap {
    expect(ordered(-1, 0));
    expect(ordered(127, 18446744073709551615));
    expect(!same(-1, 18446744073709551615));
    expect(same(42, 42));
}
machine increase(a: i8, b: i8) -> i8 { a +| b }
machine decrease(a: u64, b: u64) -> u64 { a -| b }
machine product(a: i64, b: i64) -> i64 { a *| b }
machine negative(a: i64) -> i64 { a /| -1 }
machine wrapped(a: i64) -> i64 { a /% -1 }
machine policy_test() satisfies Checks::compute crashes? Trap {
    expect(increase(127, 1) == 127);
    expect(increase(-110, -20) == -128);
    expect(decrease(0, 1) == 0);
    expect(product(-9223372036854775808, -1) == 9223372036854775807);
    expect(product(-9223372036854775808, 2) == -9223372036854775808);
    expect(product(0, -9223372036854775808) == 0);
    expect(negative(-9223372036854775808) == 9223372036854775807);
    expect(wrapped(-9223372036854775808) == -9223372036854775808);
}
public machine entry() crashes? Trap { arith_test(); }
"#;
    let (_directory, command_output) = omega_compare_tests(
        "wasm32-free",
        build,
        main_source,
        "wasm32_freestanding",
        &[],
    );
    assert_compare_passed(
        "wasm32_freestanding",
        "wasm32_freestanding",
        &command_output,
        &[
            "arith_test",
            "wrapping_test",
            "comparison_test",
            "policy_test",
        ],
    );

    // SharedLibrary export check via wasmtime --invoke
    let library_build = r#"use {omega}/language/core/process/external_binding.omg as native;
use main.omg as lib;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "math32" };
    Build::export_native::<|lib|::add_pair>(
        builder,
        wasm32_freestanding,
        |native|::ForeignExport::WasmExport { name: "add_pair" }
    );
}
"#;
    let library_main = r#"use {omega}/language/core/numeric/numeric_policy.omg;
public machine add_pair(a: i32, b: i32) -> i32 { a +% b }
"#;
    let library_directory = TemporaryDirectory::create("wasm32-free-lib", false).unwrap();
    let output_directory = library_directory.path().join("out");
    std::fs::write(library_directory.path().join("build.omg"), library_build).unwrap();
    std::fs::write(library_directory.path().join("main.omg"), library_main).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", "wasm32_freestanding", "--build-dir"])
        .arg(&output_directory)
        .arg("build.omg")
        .current_dir(library_directory.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "wasm32_freestanding SharedLibrary build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let wasm_path = output_directory.join("math32.wasm");
    assert!(wasm_path.is_file(), "expected {}", wasm_path.display());
    let invoke = Command::new(&wasmtime)
        .args(["run", "--invoke", "add_pair"])
        .arg(&wasm_path)
        .args(["19", "23"])
        .output()
        .unwrap();
    assert!(
        invoke.status.success(),
        "wasmtime --invoke failed:\n{}",
        String::from_utf8_lossy(&invoke.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&invoke.stdout).trim(), "42");
}

#[test]
fn wasm32_wasi_p2_compare_tests_and_shared_library_component_wit() {
    let wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use p2_tests.omg;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm32_p2_app" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 6] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_auth|::StandardError>(builder),
        Build::service::<|fs_auth|::FilesystemContentRead>(builder),
        Build::service::<|fs_auth|::FilesystemContentWrite>(builder),
        Build::service::<|fs_auth|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs_auth|::FilesystemNamespaceMutation>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm32_wasi_p2::ProgramEntry, |app|::entry);

    let g: TestGroup = builder.tests.group::<|app|::Checks::p2_fs>();
    g.inputs.private_filesystem = true;
    TestGroup::seed_file(g, "in.txt", "p2");
    TestGroup::expect(g, TestOutput::Stdout, "p2-out");
    TestGroup::expect(g, TestOutput::Stderr, "p2-err");
    TestGroup::expect_file(g, "out.txt", "p2!");
}
"#;
    let main_source = r#"use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

public trait Checks {
    machine p2_fs()
        reaches |proc_auth|::StandardOutput + |proc_auth|::StandardError + |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
        blocks? crashes? Trap;
}

public machine entry() {}
"#;
    let p2_tests = r#"use main.omg as app;
use {omega}/language/core/authority/filesystem_authority.omg as fs_auth;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/console/console.omg as con;
use {system}/filesystem/filesystem.omg as fs;
use {system}/filesystem/filesystem_host.omg as paths;
use {system}/console/stderr.omg as errcon;

machine fail() crashes Trap { crash Trap; }
machine expect(cond: bool8) crashes? Trap {
    transition cond { true -> ok(), false -> fail() }
    machine ok() {}
}

machine run_p2()
satisfies |app|::Checks::p2_fs
reaches |proc_auth|::StandardOutput + |proc_auth|::StandardError + |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
blocks? crashes? Trap
{
    |con|::Console::write("p2-out");
    |errcon|::ErrorConsole::write("p2-err");
    match blocks? |fs|::Filesystem::open("in.txt" as + |paths|::Path) {
        |fs|::OpenResult::Ok { file } -> blocks? read_p2(file),
        _ -> fail()
    };

    machine read_p2(f: |fs|::File)
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
    blocks? crashes? Trap
    {
        mutable buf: [u8; 2];
        match blocks? |fs|::Filesystem::read(f, @mutable buf[..], 2u64) {
            |fs|::IoResult::Ok { count } -> blocks? write_p2(f, @buf[..], count),
            _ -> fail()
        };
    }

    machine write_p2(f: |fs|::File, data: @[u8], n: u64)
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
    blocks? crashes? Trap
    {
        expect(n == 2u64);
        let _c1: |fs|::UnitResult = blocks? |fs|::Filesystem::close(f);
        match blocks? |fs|::Filesystem::create("out.txt" as + |paths|::Path) {
            |fs|::OpenResult::Ok { file } -> blocks? finish_p2(file, data),
            _ -> fail()
        };
    }

    machine finish_p2(w: |fs|::File, data: @[u8])
    reaches |fs_auth|::FilesystemContentRead + |fs_auth|::FilesystemContentWrite + |fs_auth|::FilesystemMetadataMutation + |fs_auth|::FilesystemNamespaceMutation
    blocks? crashes? Trap
    {
        let _w1: |fs|::IoResult = blocks? |fs|::Filesystem::write(w, data);
        let _c2: |fs|::UnitResult = blocks? |fs|::Filesystem::close(w);
        match blocks? |fs|::Filesystem::append("out.txt" as + |paths|::Path) {
            |fs|::OpenResult::Ok { file } -> blocks? append_bang(file),
            _ -> fail()
        };
    }

    machine append_bang(a: |fs|::File)
    reaches |fs_auth|::FilesystemContentWrite
    blocks? crashes? Trap
    {
        let _w2: |fs|::IoResult = blocks? |fs|::Filesystem::write(a, "!");
        let _c3: |fs|::UnitResult = blocks? |fs|::Filesystem::close(a);
    }
}
"#;
    let (_directory, command_output) = omega_compare_tests(
        "wasm32-p2-app",
        build,
        main_source,
        "wasm32_wasi_p2",
        &[("p2_tests.omg", p2_tests.as_bytes())],
    );
    assert_compare_passed(
        "wasm32_p2_app",
        "wasm32_wasi_p2",
        &command_output,
        &["run_p2"],
    );

    // SharedLibrary component + .wit check via `wasmtime compile -W component-model=y`
    let library_build = r#"use {omega}/language/core/process/external_binding.omg as native;
use main.omg as lib;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "greeter" };
    Build::export_native::<|lib|::double_val>(
        builder,
        wasm32_wasi_p2,
        |native|::ForeignExport::WasmExport { name: "double-val" }
    );
}
"#;
    let library_main = r#"use {omega}/language/core/numeric/numeric_policy.omg;
public machine double_val(v: i32) -> i32 { v *% 2i32 }
"#;
    let library_directory = TemporaryDirectory::create("wasm32-p2-lib", false).unwrap();
    let output_directory = library_directory.path().join("out");
    std::fs::write(library_directory.path().join("build.omg"), library_build).unwrap();
    std::fs::write(library_directory.path().join("main.omg"), library_main).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(["build", "--target", "wasm32_wasi_p2", "--build-dir"])
        .arg(&output_directory)
        .arg("build.omg")
        .current_dir(library_directory.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "wasm32_wasi_p2 SharedLibrary build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let wasm_path = output_directory.join("greeter.wasm");
    let wit_path = output_directory.join("greeter.wit");
    let cwasm_path = output_directory.join("greeter.cwasm");
    assert!(wasm_path.is_file(), "expected {}", wasm_path.display());
    assert!(wit_path.is_file(), "expected {}", wit_path.display());
    let wit = std::fs::read_to_string(&wit_path).unwrap();
    assert!(wit.contains("double-val"), "unexpected WIT:\n{wit}");
    let compile = Command::new(&wasmtime)
        .args(["compile", "-W", "component-model=y", "-o"])
        .arg(&cwasm_path)
        .arg(&wasm_path)
        .output()
        .unwrap();
    assert!(
        compile.status.success(),
        "wasmtime compile component failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
}

#[test]
fn wasm64_wasi_and_wasm64_freestanding_compare_tests_agree() {
    let _wasmtime = require_wasmtime();
    let build64_wasi_compare = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm64_wasi_cmp" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_auth|::StandardOutput>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
    let g: TestGroup = builder.tests.group::<|app|::Checks::check64>();
    TestGroup::expect(g, TestOutput::Stdout, "w64-cmp");
}
"#;
    let main64_wasi_compare = r#"use {omega}/language/core/numeric/numeric_policy.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/console/console.omg as con;

trait Checks {
    machine check64() reaches |proc_auth|::StandardOutput crashes? Trap;
}

machine expect(ok: bool8) crashes? Trap {
    transition ok { true -> done(), false -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}

machine run_check64()
satisfies Checks::check64
reaches |proc_auth|::StandardOutput crashes? Trap
{
    let x: u64 = 0x1_0000_0000u64 +% 99u64;
    expect(x == 0x1_0000_0063u64);
    |con|::Console::write("w64-cmp");
}

public machine entry() reaches |proc_auth|::StandardOutput crashes? Trap {
    run_check64();
}
"#;
    let (_wasi64_comparison_directory, wasi64_comparison_output) = omega_compare_tests(
        "wasm64-wasi-cmp",
        build64_wasi_compare,
        main64_wasi_compare,
        "wasm64_wasi",
        &[],
    );
    assert_compare_passed(
        "wasm64_wasi_cmp",
        "wasm64_wasi",
        &wasi64_comparison_output,
        &["run_check64"],
    );

    let build64_vm = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm64_wasi_app" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
}
"#;
    let main64_vm = r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/console/console.omg as con;
use {system}/virtual_memory/virtual_memory.omg as vm;

public machine entry() reaches |proc_auth|::StandardOutput, |vm|::OsPageMemory crashes? Trap crashes? Abort {
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
            |con|::Console::write("w64");
        },
        |vm|::VirtualMemoryResult::Failed { .. } -> { crash Trap; }
    };
}
"#;
    assert_omega_run_agrees_with_wasmtime(
        "wasm64-wasi-vm",
        build64_vm,
        main64_vm,
        "wasm64_wasi",
        "w64",
    );

    let build64_free = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "freestanding64" };
    Build::bind(builder, wasm64_freestanding::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::compute64>();
}
"#;
    let main64_free = r#"use {omega}/language/core/numeric/numeric_policy.omg;
trait Checks { machine compute64() crashes? Trap; }
machine expect(ok: bool8) crashes? Trap {
    transition ok { true -> done(), false -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}
machine run_64() satisfies Checks::compute64 crashes? Trap {
    let x: u64 = 0x1_0000_0000u64 +% 42u64;
    expect(x > 0x1_0000_0000u64);
}
public machine entry() crashes? Trap { run_64(); }
"#;
    let (_freestanding64_directory, freestanding64_output) = omega_compare_tests(
        "wasm64-free",
        build64_free,
        main64_free,
        "wasm64_freestanding",
        &[],
    );
    assert_compare_passed(
        "wasm64_freestanding",
        "wasm64_freestanding",
        &freestanding64_output,
        &["run_64"],
    );
}

#[test]
fn wasm64_wasi_pointer_narrowing_fails_closed_above_4gib() {
    let _wasmtime = require_wasmtime();
    let wasm64_build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wasm64_ptr_narrow" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_auth|::StandardOutput>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::ptr_bounds>();
}
"#;
    let wasm64_main_source = r#"use {system}/console/platforms/wasm/wasm64_wasi/console_impl.omg as w64;
use {system}/filesystem/platforms/wasm/wasm64_wasi/filesystem_impl.omg as w64fs;

trait Checks { machine ptr_bounds() crashes? Trap; }

machine expect(ok: bool8) crashes? Trap {
    transition ok { true -> done(), false -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}

machine run_ptr_bounds() satisfies Checks::ptr_bounds crashes? Trap {
    mutable stack_buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let stack_ptr: |w64|::Wasi32Pointer = |w64|::wasi64_check_ptr_u32(address_of(@stack_buf));
    let stack_ok: bool8 = match stack_ptr {
        |w64|::Wasi32Pointer::Valid { value } -> value >= 1024u32,
        |w64|::Wasi32Pointer::OutOfRange -> false
    };
    expect(stack_ok);

    let max_u32: |w64|::Wasi32Pointer = |w64|::wasi64_check_ptr_u32(4294967295u64 as address);
    let max_ok: bool8 = match max_u32 {
        |w64|::Wasi32Pointer::Valid { value } -> value == 4294967295u32,
        |w64|::Wasi32Pointer::OutOfRange -> false
    };
    expect(max_ok);

    let above_4gib: |w64|::Wasi32Pointer = |w64|::wasi64_check_ptr_u32(4294967296u64 as address);
    let above_rejected: bool8 = match above_4gib {
        |w64|::Wasi32Pointer::Valid { .. } -> false,
        |w64|::Wasi32Pointer::OutOfRange -> true
    };
    expect(above_rejected);

    let null_ptr: |w64|::Wasi32Pointer = |w64|::wasi64_check_ptr_u32(0u64 as address);
    let null_rejected: bool8 = match null_ptr {
        |w64|::Wasi32Pointer::Valid { .. } -> false,
        |w64|::Wasi32Pointer::OutOfRange -> true
    };
    expect(null_rejected);

    let fs_above: |w64fs|::Wasi64FsPtr32 = |w64fs|::wasi64_fs_check_ptr_u32(8589934592u64 as address);
    let fs_rejected: bool8 = match fs_above {
        |w64fs|::Wasi64FsPtr32::Valid { .. } -> false,
        |w64fs|::Wasi64FsPtr32::OutOfRange -> true
    };
    expect(fs_rejected);
}

public machine entry() crashes? Trap { run_ptr_bounds(); }
"#;
    let (_pointer_bounds_directory, pointer_bounds_output) = omega_compare_tests(
        "wasm64-ptr-narrow",
        wasm64_build_source,
        wasm64_main_source,
        "wasm64_wasi",
        &[],
    );
    assert_compare_passed(
        "wasm64_wasi_ptr_narrow",
        "wasm64_wasi",
        &pointer_bounds_output,
        &["run_ptr_bounds"],
    );
}

#[test]
fn wasi_preview2_reads_whole_arguments_and_bounded_command_lines() {
    let wasmtime = require_wasmtime();
    let scratch = project::stage(
        "wasi-p2-command-line",
        &[
            (
                "build.omg",
                include_str!("fixtures/arguments/run/wasi_p2_command_line/build.omg"),
            ),
            (
                "main.omg",
                include_str!("fixtures/arguments/run/wasi_p2_command_line/main.omg"),
            ),
        ],
    );
    let build = project::omega(
        scratch.path(),
        &[
            "build",
            "--target",
            "wasm32_wasi_p2",
            "--build-dir",
            "wasm",
            "build.omg",
        ],
    );
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let image = scratch
        .path()
        .join("wasm")
        .join("wasi_p2_command_line.wasm");
    for (suffix, should_succeed) in [('X', true), ('Y', false)] {
        let long = format!("{}{suffix}", "a".repeat(4999));
        let run = Command::new(&wasmtime)
            .args(["run", "--argv0", "p"])
            .arg(&image)
            .args(["", &long, "z"])
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(run.status.success(), should_succeed, "{stderr}");
        if !should_succeed {
            assert!(stderr.contains("unreachable"), "{stderr}");
        }
    }
}

#[test]
fn wasi_unaligned_byte_words_agree_with_psi() {
    let _wasmtime = require_wasmtime();
    // Reuse the native fixture. Its sentinel bytes also check that the
    // unaligned stores stay within the twelve-byte subslice.
    let main = include_str!(
        "../../subsystems/compiler/build/tests/fixtures/registered_entries/run/byte_words/main.omg"
    );
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "byte_words" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::main);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::Checks::run>();
}
"#;
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        let (_directory, output) = omega_compare_tests("byte-words", build, main, target, &[]);
        assert_compare_passed("byte-words", target, &output, &["check_byte_words"]);
    }
}

#[test]
fn wasi_page_buffer_custody_agrees_with_psi() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as io;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "page_custody" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 2] = [
        Build::service::<|io|::StandardOutput>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @services[..]);
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::main);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::main);
}
"#;
    let main = r#"use {omega}/language/core/authority/process_authority.omg as io;
use {system}/console/console.omg as console;
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine main() reaches |vm|::OsPageMemory + |io|::StandardOutput {
    match |pages|::allocate_bytes(8192u64) {
        |pages|::ZeroedAllocation::<u8>::Failed -> {},
        |pages|::ZeroedAllocation::<u8>::Ready { storage } -> {
            mutable buffer: |pages|::PageBuffer<u8> = move storage;
            let bytes: @mutable [u8] = |pages|::as_mut_slice(@mutable buffer);
            match bytes.length >= 8192u64 {
                false -> {},
                true -> {
                    bytes[4096] = 83u8;
                    bytes[8191] = 19u8;
                }
            };
            let view: @[u8] = |pages|::as_slice(@buffer);
            let ok: bool8 = view.length >= 8192u64 && view[4095] == 0u8 && view[4096] == 83u8 && view[8191] == 19u8;
            |pages|::release_plain::<u8>(move buffer);
            match ok { true -> |console|::Console::write("page-ok"), false -> {} };
        }
    };
}
"#;
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        assert_omega_run_agrees_with_wasmtime("page-custody", build, main, target, "page-ok");
    }
}

#[test]
fn wasi_byte_predicates_match_psi_on_exact_windows() {
    let _wasmtime = require_wasmtime();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "byte_windows" };
    Build::bind(builder, wasm32_wasi::ProgramEntry, |app|::entry);
    Build::bind(builder, wasm64_wasi::ProgramEntry, |app|::entry);
    _ = builder.tests.group::<|app|::Checks::run>();
}
"#;
    let main = r#"use {omega}/language/core/collections/byte_observation.omg as bytes;
trait Checks { machine run() crashes? Trap; }
machine entry() {}

machine check(passed: bool8) crashes? Trap {
    match passed { true -> {}, false -> { crash Trap; } };
}

machine observe(view: @[u8], non_empty: bool8, no_nul: bool8, ascii: bool8, utf8: bool8) crashes? Trap {
    check(|bytes|::non_empty(view) == non_empty);
    check(|bytes|::no_nul(view) == no_nul);
    check(|bytes|::ascii_only(view) == ascii);
    check(|bytes|::valid_utf8(view) == utf8);
}

machine windows() satisfies Checks::run crashes? Trap {
    let data: [u8; 8] = [255, 0, 65, 127, 0, 194, 128, 255];
    observe(@data[2..2], false, true, true, true);
    observe(@data[2..4], true, true, true, true);
    observe(@data[1..4], true, false, true, true);
    observe(@data[2..5], true, false, true, true);
    observe(@data[5..7], true, true, false, true);
    observe(@data[5..6], true, true, false, false);
    observe(@data[6..7], true, true, false, false);
    observe(@data[..], true, false, false, false);
}

machine unicode_limits() satisfies Checks::run crashes? Trap {
    let valid: [u8; 15] = [224, 160, 128, 237, 159, 191, 240, 144, 128, 128, 244, 143, 191, 191, 65];
    observe(@valid[..], true, true, false, true);
    observe(@valid[0..2], true, true, false, false);
    observe(@valid[6..9], true, true, false, false);
    let invalid: [u8; 22] = [192, 128, 224, 159, 191, 237, 160, 128, 240, 143, 191, 191, 244, 144, 128, 128, 245, 128, 128, 128, 194, 65];
    observe(@invalid[0..2], true, true, false, false);
    observe(@invalid[2..5], true, true, false, false);
    observe(@invalid[5..8], true, true, false, false);
    observe(@invalid[8..12], true, true, false, false);
    observe(@invalid[12..16], true, true, false, false);
    observe(@invalid[16..20], true, true, false, false);
    observe(@invalid[20..22], true, true, false, false);
}

data Packet<'a> {
    prefix: @'a [u8];
    payload: @'a [u8];
}

machine inspect(packet: @Packet) crashes? Trap {
    check(!|bytes|::no_nul(packet.prefix));
    check(|bytes|::no_nul(packet.payload));
    check(!|bytes|::ascii_only(packet.payload));
}

machine fields() satisfies Checks::run crashes? Trap {
    let sample: [u8; 3] = [0, 194, 128];
    let packet: Packet = Packet { prefix: @sample[0..1], payload: @sample[1..3] };
    inspect(@packet);
}
"#;
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        let (_directory, output) = omega_compare_tests("byte-windows", build, main, target, &[]);
        assert_compare_passed(
            "byte-windows",
            target,
            &output,
            &["windows", "unicode_limits", "fields"],
        );
    }
}

#[test]
fn wasm32_freestanding_provider_export_roots_naming_and_collisions() {
    let wasmtime = require_wasmtime();
    let scratch = TemporaryDirectory::create("wasm-provider-export", false).unwrap();
    let root = scratch.path();

    let output_interface_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "output_api" };
}
"#;
    let output_interface_main = r#"public boundary trait Output {
    machine value() -> u8 reaches none;
}
"#;
    let other_interface_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "other_api" };
}
"#;
    let other_interface_main = r#"public boundary trait Output {
    machine value() -> u8 reaches none;
}
"#;
    let reaction_interface_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "reaction_api" };
}
"#;
    let reaction_interface_main = r#"public data Observation {
    kind: u32;
    amount: u32;
}

public data Command {
    code: u32;
    total: u32;
}

public boundary trait Reaction {
    machine react(observation: Observation) -> Command reaches none;
}
"#;

    std::fs::create_dir_all(root.join("interface")).unwrap();
    std::fs::create_dir_all(root.join("other_interface")).unwrap();
    std::fs::create_dir_all(root.join("reaction_interface")).unwrap();
    std::fs::write(root.join("interface/build.omg"), output_interface_build).unwrap();
    std::fs::write(root.join("interface/main.omg"), output_interface_main).unwrap();
    std::fs::write(
        root.join("other_interface/build.omg"),
        other_interface_build,
    )
    .unwrap();
    std::fs::write(root.join("other_interface/main.omg"), other_interface_main).unwrap();
    std::fs::write(
        root.join("reaction_interface/build.omg"),
        reaction_interface_build,
    )
    .unwrap();
    std::fs::write(
        root.join("reaction_interface/main.omg"),
        reaction_interface_main,
    )
    .unwrap();

    let run_build = |output_dir: &std::path::Path| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["build", "--target", "wasm32_freestanding", "--build-dir"])
            .arg(output_dir)
            .arg("build.omg")
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };

    let invoke_export = |wasm_path: &std::path::Path, export_name: &str| {
        let output = Command::new(&wasmtime)
            .args(["run", "--invoke", export_name])
            .arg(wasm_path)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "wasmtime --invoke `{export_name}` failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8_lossy(&output.stdout).trim().to_owned()
    };

    // 1. Provider-only SharedLibrary exports `output_api::Output::value` returning 1.
    let provider_only_build = r#"use {omega}/build/dependency.omg;
use {output_api}/main.omg as api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "provider_only" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "interface" }));
    Build::export_provider::<|api|::Output, |supplier|::Writer>(builder);
}
"#;
    let provider_only_main = r#"use {output_api}/main.omg as api;

Writer satisfies |api|::Output {
    machine value() -> u8 reaches none {
        1u8
    }
}
"#;
    std::fs::write(root.join("build.omg"), provider_only_build).unwrap();
    std::fs::write(root.join("main.omg"), provider_only_main).unwrap();
    let out_provider_only = root.join("out_provider_only");
    let built = run_build(&out_provider_only);
    assert!(
        built.status.success(),
        "provider-only wasm32_freestanding build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let provider_only_wasm = out_provider_only.join("provider_only.wasm");
    assert!(provider_only_wasm.is_file());
    assert_eq!(
        invoke_export(&provider_only_wasm, "output_api::Output::value"),
        "1"
    );

    // 2. Renaming private implementation `Writer` -> `FastWriter` keeps the exact same coordinate.
    std::fs::write(
        root.join("build.omg"),
        provider_only_build.replace("Writer", "FastWriter"),
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        provider_only_main.replace("Writer", "FastWriter"),
    )
    .unwrap();
    let out_renamed = root.join("out_renamed");
    let built = run_build(&out_renamed);
    assert!(
        built.status.success(),
        "renamed provider wasm32_freestanding build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    assert_eq!(
        invoke_export(
            &out_renamed.join("provider_only.wasm"),
            "output_api::Output::value"
        ),
        "1"
    );

    // 3. Mixed `Build::export_provider` (two same-named traits across packages + structured reaction)
    //    alongside `Build::export_native` (`WasmExport { name: "ping" }`).
    let mixed_build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;
use {output_api}/main.omg as api;
use {other_api}/main.omg as other_api;
use {reaction_api}/main.omg as reaction_api;
use main.omg as supplier;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "mixed_plugin" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "interface" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "other_interface" }));
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "reaction_interface" }));
    Build::export_provider::<|api|::Output, |supplier|::Writer>(builder);
    Build::export_provider::<|other_api|::Output, |supplier|::OtherWriter>(builder);
    Build::export_provider::<|reaction_api|::Reaction, |supplier|::Reactor>(builder);
    Build::export_native::<|supplier|::ping>(
        builder,
        wasm32_freestanding,
        |native|::ForeignExport::WasmExport { name: "ping" }
    );
}
"#;
    let mixed_main = r#"use {omega}/language/core/numeric/numeric_policy.omg;
use {output_api}/main.omg as api;
use {other_api}/main.omg as other_api;
use {reaction_api}/main.omg as reaction_api;

Writer satisfies |api|::Output {
    machine value() -> u8 reaches none {
        1u8
    }
}

OtherWriter satisfies |other_api|::Output {
    machine value() -> u8 reaches none {
        2u8
    }
}

Reactor satisfies |reaction_api|::Reaction {
    machine react(observation: |reaction_api|::Observation) -> |reaction_api|::Command reaches none {
        |reaction_api|::Command {
            code: observation.kind,
            total: observation.amount +% 10u32,
        }
    }
}

public machine ping() -> u32 {
    17u32
}
"#;
    std::fs::write(root.join("build.omg"), mixed_build).unwrap();
    std::fs::write(root.join("main.omg"), mixed_main).unwrap();
    let out_mixed = root.join("out_mixed");
    let built = run_build(&out_mixed);
    assert!(
        built.status.success(),
        "mixed provider + WasmExport build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mixed_wasm = out_mixed.join("mixed_plugin.wasm");
    assert_eq!(invoke_export(&mixed_wasm, "ping"), "17");
    assert_eq!(invoke_export(&mixed_wasm, "output_api::Output::value"), "1");
    assert_eq!(invoke_export(&mixed_wasm, "other_api::Output::value"), "2");

    // 4. Negative twin: explicit `WasmExport` colliding with a provider export coordinate rejects.
    let colliding_build = mixed_build.replace(
        r#"ForeignExport::WasmExport { name: "ping" }"#,
        r#"ForeignExport::WasmExport { name: "output_api::Output::value" }"#,
    );
    std::fs::write(root.join("build.omg"), colliding_build).unwrap();
    let out_colliding = root.join("out_colliding");
    let built = run_build(&out_colliding);
    let stderr = String::from_utf8_lossy(&built.stderr);
    assert!(
        !built.status.success() && stderr.contains("duplicate WebAssembly export name"),
        "expected duplicate WebAssembly export name refusal, got status {:?}:\n{stderr}",
        built.status
    );
}
