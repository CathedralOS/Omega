// End-to-end tests verifying runtime `ProgramLauncher` grants, child resource
// metrics, Build/runtime isolation, saved `.psi` execution, artifact-store env
// gating, and forwarded guest CLI arguments in `omega run`.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library")
}

fn omega_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn show(output: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn run_omega(cwd: &Path, args: &[&str]) -> Output {
    Command::new(omega_bin())
        .current_dir(cwd)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .args(args)
        .output()
        .unwrap()
}

fn build_probe(root: &Path, name: &str) -> PathBuf {
    let src = root.join(format!("{name}.rs"));
    let exe = if cfg!(windows) {
        root.join(format!("{name}.exe"))
    } else {
        root.join(name)
    };
    fs::write(
        &src,
        r#"use std::{env, fs, io::{self, Write}, process, thread, time::Duration};
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 { process::exit(1); }
    match args[1].as_str() {
        "echo" => {
            if env::vars_os().next().is_some() { process::exit(3); }
            if args.len() != 4 || args[2] != "" || args[3] != "two words" {
                process::exit(9);
            }
            let mut acc: u64 = 0;
            for i in 1..200_000u64 {
                acc = acc.wrapping_add(i.wrapping_mul(31));
            }
            std::hint::black_box(acc);
            io::stdout().write_all(b"hello stdout\n").unwrap();
            io::stderr().write_all(b"hello stderr\n").unwrap();
            process::exit(0);
        }
        "big-out" => {
            io::stdout().write_all(&[b'A'; 200]).unwrap();
            io::stderr().write_all(&[b'B'; 150]).unwrap();
            process::exit(0);
        }
        "exit-code" => {
            let code = args.get(2).and_then(|s| s.parse::<i32>().ok()).unwrap_or(2);
            io::stdout().write_all(b"nz").unwrap();
            process::exit(code);
        }
        "copy-file" => {
            if fs::read("input.txt").ok().as_deref() != Some(b"hello") { process::exit(5); }
            if fs::write("input.txt", b"mutated").is_ok() { process::exit(6); }
            if fs::write("receipt.txt", b"packed").is_err() { process::exit(7); }
            io::stdout().write_all(b"copied").unwrap();
            process::exit(0);
        }
        "sleep" => {
            thread::sleep(Duration::from_millis(800));
            process::exit(0);
        }
        _ => process::exit(11),
    }
}
"#,
    )
    .unwrap();
    let status = Command::new("rustc")
        .arg("--edition=2021")
        .arg("-O")
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .status()
        .expect("rustc must compile test probe executable");
    assert!(status.success(), "rustc failed building probe");
    exe
}

const MAIN_SOURCE: &str = r#"use {omega}/language/core/process/program_launch.omg as authority;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/console/console.omg as console;
use {system}/program_launch/program_launch.omg as plaunch;

machine eq_bytes(a: @[u8], b: @[u8]) -> bool8 terminates? {
    transition a.length == b.length {
        true -> walk(a, b, 0),
        false -> false
    }
    machine walk(a: @[u8], b: @[u8], i: u64) -> bool8
    requires a.length == b.length terminates? {
        transition i < a.length {
            true -> step(a, b, i),
            false -> true
        }
    }
    machine step(a: @[u8], b: @[u8], i: u64) -> bool8
    requires a.length == b.length && i < a.length terminates? {
        transition a[i] == b[i] {
            true -> walk(a, b, i + 1),
            false -> false
        }
    }
}

machine all_byte(buf: @[u8], expected: u8) -> bool8 terminates? {
    walk(buf, expected, 0)
    machine walk(buf: @[u8], expected: u8, i: u64) -> bool8 terminates? {
        transition i < buf.length {
            true -> step(buf, expected, i),
            false -> true
        }
    }
    machine step(buf: @[u8], expected: u8, i: u64) -> bool8
    requires i < buf.length terminates? {
        transition buf[i] == expected {
            true -> walk(buf, expected, i + 1),
            false -> false
        }
    }
}

machine check_exited(res: |plaunch|::RunResult, expected: u32) -> bool8 terminates? {
    match res {
        |plaunch|::RunResult::Exited { status } -> status == expected,
        _ -> false
    }
}

machine check_timed_out(res: |plaunch|::RunResult) -> bool8 terminates? {
    match res {
        |plaunch|::RunResult::TimedOut -> true,
        _ -> false
    }
}

machine write_ok(ok: bool8)
reaches |proc_auth|::StandardOutput {
    let pass: [u8; 4] = "PASS";
    let fail: [u8; 4] = "FAIL";
    match ok {
        true -> { _ = |console|::Console::write(@pass[..]); },
        false -> { _ = |console|::Console::write(@fail[..]); }
    };
}

machine main()
reaches |authority|::ProgramLaunch, |proc_auth|::StandardOutput
blocks?
terminates? {
    mutable out_buf: [u8; 64];
    mutable err_buf: [u8; 64];

    // 1. Captured echo: exact stdout, stderr, exit 0, elapsed_ns > 0, peak_rss_bytes > 0.
    let echo_args: [@[u8]; 3] = ["echo", "", "two words"];
    let cap: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe",
        @echo_args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    let exp_out: [u8; 13] = "hello stdout\n";
    let exp_err: [u8; 13] = "hello stderr\n";
    let ok1: bool8 = check_exited(cap.outcome, 0)
        && cap.stdout_len == 13
        && cap.stderr_len == 13
        && !cap.stdout_truncated
        && !cap.stderr_truncated
        && eq_bytes(@out_buf[0..13], @exp_out[..])
        && eq_bytes(@err_buf[0..13], @exp_err[..])
        && cap.elapsed_ns > 0
        && cap.peak_rss_bytes > 0;

    // 2. Truncated output into small buffers.
    mutable small_out: [u8; 32];
    mutable small_err: [u8; 16];
    let big_args: [@[u8]; 1] = ["big-out"];
    let cap_big: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe",
        @big_args[..],
        0,
        @mutable small_out[..],
        @mutable small_err[..]
    );
    let ok2: bool8 = check_exited(cap_big.outcome, 0)
        && cap_big.stdout_len == 32
        && cap_big.stderr_len == 16
        && cap_big.stdout_truncated
        && cap_big.stderr_truncated
        && all_byte(@small_out[..], 65)
        && all_byte(@small_err[..], 66);

    // 3. Non-zero exit code returns Exited(42) without crashing caller.
    let nz_args: [@[u8]; 2] = ["exit-code", "42"];
    let cap_nz: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe",
        @nz_args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    let ok3: bool8 = check_exited(cap_nz.outcome, 42) && cap_nz.stdout_len == 2;

    // 4. Staged read-only input + writable output commit.
    let cp_args: [@[u8]; 1] = ["copy-file"];
    let cap_cp: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe",
        @cp_args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    let ok4: bool8 = check_exited(cap_cp.outcome, 0) && cap_cp.stdout_len == 6;

    // 5. Timeout yields TimedOut.
    let sl_args: [@[u8]; 1] = ["sleep"];
    let r_tmo: |plaunch|::RunResult = blocks? |plaunch|::ProgramLauncher::launch_program(
        "/tools/short",
        @sl_args[..],
        0
    );
    let ok5: bool8 = check_timed_out(r_tmo);

    // 6. Plain launch_program yields Exited(0).
    let r_plain: |plaunch|::RunResult = blocks? |plaunch|::ProgramLauncher::launch_program(
        "/tools/probe",
        @echo_args[..],
        0
    );
    let ok6: bool8 = check_exited(r_plain, 0);

    write_ok(ok1 && ok2 && ok3 && ok4 && ok5 && ok6);
}
"#;

const LAUNCH_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/program_launch.omg as authority;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "launch_test" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|authority|::ProgramLaunch>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

#[test]
fn runtime_program_launch_source_and_saved_psi_with_metrics_and_negatives() {
    let dir = TemporaryDirectory::create("run-program-launch", false).unwrap();
    let root = dir.path();
    let probe = build_probe(root, "probe");
    let probe_str = probe.to_str().unwrap();

    fs::write(root.join("main.omg"), MAIN_SOURCE).unwrap();
    fs::write(root.join("build.omg"), LAUNCH_BUILD).unwrap();
    fs::write(root.join("input.txt"), b"hello").unwrap();

    // Positive: source `omega run` exercises launch_captured metrics, truncation,
    // non-zero exit, read/write staging, timeout, and launch_program.
    let ok = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/probe",
            probe_str,
            "--run-program-read",
            "input.txt",
            "--run-program-write",
            "receipt.txt",
            "--run-program-timeout",
            "5000",
            "--run-program",
            "/tools/short",
            probe_str,
            "--run-program-timeout",
            "150",
            "build.omg",
        ],
    );
    assert!(ok.status.success(), "{}", show(&ok));
    assert_eq!(ok.stdout, b"PASS", "{}", show(&ok));
    assert_eq!(
        fs::read(root.join("receipt.txt")).unwrap(),
        b"packed",
        "granted writable output must commit back to Product directory"
    );

    // Negative twin 1: omitting `--run-allow ProgramLaunch` rejects before guest effects.
    let no_allow = run_omega(root, &["run", "build.omg"]);
    assert!(!no_allow.status.success(), "{}", show(&no_allow));
    assert!(no_allow.stdout.is_empty(), "{}", show(&no_allow));
    let stderr = String::from_utf8_lossy(&no_allow.stderr);
    assert!(
        stderr.contains("ProgramLaunch") || stderr.contains("--run-allow"),
        "{}",
        show(&no_allow)
    );

    // Negative twin 2: calling an ungranted logical path refuses at runtime before starting.
    let missing_grant = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/other",
            probe_str,
            "build.omg",
        ],
    );
    assert!(!missing_grant.status.success(), "{}", show(&missing_grant));
    let stderr = String::from_utf8_lossy(&missing_grant.stderr);
    assert!(
        stderr.contains("/tools/probe"),
        "missing logical path should be named: {}",
        show(&missing_grant)
    );

    // Negative twin 3: native `omega build` refuses ProgramLauncher without a native provider.
    let native_refused = run_omega(root, &["build", "build.omg"]);
    assert!(
        !native_refused.status.success(),
        "{}",
        show(&native_refused)
    );

    // Positive: saved `.psi` (contained route without `--trusted-artifact`) works with `--run-allow ProgramLaunch`.
    let psi_dir = root.join("psi_pkg");
    fs::create_dir(&psi_dir).unwrap();
    let simple_src = r#"use {omega}/language/core/process/program_launch.omg as authority;
use {system}/program_launch/program_launch.omg as plaunch;

machine main()
reaches |authority|::ProgramLaunch
blocks?
crashes? Trap
terminates? {
    mutable out_buf: [u8; 64];
    mutable err_buf: [u8; 64];
    let args: [@[u8]; 3] = ["echo", "", "two words"];
    let cap: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe",
        @args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    let ok_exit: bool8 = match cap.outcome {
        |plaunch|::RunResult::Exited { status } -> status == 0,
        _ -> false
    };
    let ok: bool8 = ok_exit
        && cap.stdout_len == 13
        && cap.stderr_len == 13
        && !cap.stdout_truncated
        && !cap.stderr_truncated
        && out_buf[0] == 104
        && out_buf[9] == 111
        && err_buf[0] == 104
        && err_buf[9] == 101
        && cap.elapsed_ns > 0
        && cap.peak_rss_bytes > 0;
    transition ok {
        true -> passed(),
        false -> failed()
    }
    machine passed() terminates? {}
    machine failed() crashes? Trap terminates? { crash Trap; }
}
"#;
    fs::write(psi_dir.join("main.omg"), simple_src).unwrap();
    fs::write(psi_dir.join("build.omg"), LAUNCH_BUILD).unwrap();
    let emit = run_omega(&psi_dir, &["--emit-psi", "simple.psi", "build.omg"]);
    assert!(emit.status.success(), "{}", show(&emit));

    let run_psi = run_omega(
        &psi_dir,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/probe",
            probe_str,
            "simple.psi",
        ],
    );
    assert!(run_psi.status.success(), "{}", show(&run_psi));
    assert!(run_psi.stderr.is_empty(), "{}", show(&run_psi));

    // Negative twin 4: saved `.psi` without `--run-allow ProgramLaunch` refuses before entry.
    let psi_no_allow = run_omega(&psi_dir, &["run", "simple.psi"]);
    assert!(!psi_no_allow.status.success(), "{}", show(&psi_no_allow));
    let psi_no_allow_err = String::from_utf8_lossy(&psi_no_allow.stderr);
    assert!(
        psi_no_allow_err.contains("ProgramLaunch") || psi_no_allow_err.contains("UNAVAILABLE"),
        "{}",
        show(&psi_no_allow)
    );
}

#[test]
fn build_cannot_use_runtime_program_launch_grants() {
    let dir = TemporaryDirectory::create("run-build-isolation", false).unwrap();
    let root = dir.path();
    let probe = build_probe(root, "probe");
    let probe_str = probe.to_str().unwrap();

    fs::write(root.join("main.omg"), "machine main() {}\n").unwrap();
    fs::write(
        root.join("build.omg"),
        r#"use {omega}/build/program.omg as program;
use {omega}/language/core/process/program_launch.omg as authority;
use main.omg as app;

machine build(builder: @mutable BuildPlan)
reaches |authority|::ProgramLaunch
blocks? {
    let args: [@[u8]; 1] = ["echo"];
    _ = blocks? |program|::launch_program("/tools/probe", @args[..]);
    builder.product = BuildProduct::Application { name: "iso" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let output = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/probe",
            probe_str,
            "build.omg",
        ],
    );
    assert!(
        !output.status.success(),
        "build.omg must NOT receive --run-allow ProgramLaunch grants: {}",
        show(&output)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("ProgramLaunch"),
        "expected ProgramLaunch Build refusal: {}",
        show(&output)
    );
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
#[test]
fn runtime_launcher_round_trips_exact_arguments_to_a_native_omega_reader() {
    let directory = TemporaryDirectory::create("launch-indexed-arguments", false).unwrap();
    let root = directory.path();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arguments/run");
    let child = root.join("child");
    fs::create_dir(&child).unwrap();
    // Both native providers must satisfy the same reader and byte comparisons.
    fs::copy(
        fixtures.join("windows_indexed/main.omg"),
        child.join("main.omg"),
    )
    .unwrap();
    let build = if cfg!(windows) {
        "windows_indexed/build.omg"
    } else {
        "posix_bytes_and_chunks/build.omg"
    };
    fs::copy(fixtures.join(build), child.join("build.omg")).unwrap();
    let images = root.join("images");
    let compiled = run_omega(
        &child,
        &[
            "build",
            "--build-dir",
            images.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(compiled.status.success(), "{}", show(&compiled));

    let image = images.join(if cfg!(windows) {
        "omega-program.exe"
    } else {
        "omega-program"
    });
    fs::copy(
        fixtures.join("launcher_round_trip/main.omg"),
        root.join("main.omg"),
    )
    .unwrap();
    fs::write(root.join("build.omg"), LAUNCH_BUILD).unwrap();
    let output = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/reader",
            image.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(output.status.success(), "{}", show(&output));
}

#[test]
fn omega_run_passes_guest_arguments_after_double_dash() {
    let dir = TemporaryDirectory::create("run-guest-args", false).unwrap();
    let root = dir.path();
    fs::write(
        root.join("args.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/arguments/arguments.omg as args_svc;
use {system}/console/console.omg as console;

machine main()
reaches |proc_auth|::ProcessArguments, |proc_auth|::StandardOutput {
    mutable raw: [u8; 4096];
    let len: u64 = |args_svc|::CommandLine::read_command_line_slice(@mutable raw[..]);
    _ = |console|::Console::write(@raw[0..len]);
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("build.omg"),
        r#"use args.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "args_test" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::ProcessArguments>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    // Windows target quotes arguments containing spaces.
    let win = run_omega(
        root,
        &[
            "run",
            "--target",
            "windows_x86_64",
            "build.omg",
            "--",
            "run",
            "--only",
            "two words",
        ],
    );
    assert!(win.status.success(), "{}", show(&win));
    assert_eq!(
        String::from_utf8_lossy(&win.stdout),
        r#"omega-program.exe run --only "two words""#,
        "{}",
        show(&win)
    );

    // Linux and macOS targets join argv tokens via `/proc/self/cmdline` and `KERN_PROCARGS2`.
    for target in ["linux_x86_64", "macos_arm64"] {
        let out = run_omega(
            root,
            &[
                "run",
                "--target",
                target,
                "build.omg",
                "--",
                "run",
                "--only",
                "floor",
            ],
        );
        assert!(out.status.success(), "target={target}: {}", show(&out));
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "omega-program run --only floor",
            "target={target}: {}",
            show(&out)
        );
    }
}

#[test]
fn runtime_program_launch_passes_artifact_store_base_only_when_granted() {
    let dir = TemporaryDirectory::create("run-program-artifact-store", false).unwrap();
    let root = dir.path();
    let store_dir = root.join("artifact-store");
    fs::create_dir_all(&store_dir).unwrap();
    let src = root.join("env_probe.rs");
    let exe = if cfg!(windows) {
        root.join("env_probe.exe")
    } else {
        root.join("env_probe")
    };
    fs::write(
        &src,
        r#"use std::{env, io::{self, Write}, process};
fn main() {
    match env::var_os("OMEGA_ARTIFACT_STORE_BASE") {
        Some(value) => {
            // Confirm no other env var leaks alongside OMEGA_ARTIFACT_STORE_BASE.
            if env::vars_os().count() != 1 {
                process::exit(4);
            }
            io::stdout().write_all(value.to_string_lossy().as_bytes()).unwrap();
        }
        None => {
            if env::vars_os().next().is_some() {
                process::exit(3);
            }
            io::stdout().write_all(b"EMPTY").unwrap();
        }
    }
}
"#,
    )
    .unwrap();
    let status = Command::new("rustc")
        .args(["-O", "-o"])
        .arg(&exe)
        .arg(&src)
        .status()
        .expect("rustc must compile env probe executable");
    assert!(status.success(), "rustc failed building env probe");

    fs::write(
        root.join("env_check.omg"),
        r#"use {omega}/language/core/process/program_launch.omg as authority;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {system}/console/console.omg as console;
use {system}/program_launch/program_launch.omg as plaunch;

machine main()
reaches |authority|::ProgramLaunch, |proc_auth|::StandardOutput
blocks?
terminates? {
    mutable out_buf: [u8; 512];
    mutable err_buf: [u8; 128];
    let args: [@[u8]; 0] = [];
    let cap: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/env_probe",
        @args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    match cap.outcome {
        |plaunch|::RunResult::Exited { status } -> {
            transition status == 0 && cap.stdout_len <= 512 {
                true -> {
                    _ = |console|::Console::write(@out_buf[0..cap.stdout_len]);
                },
                false -> {}
            }
        },
        _ -> {}
    };
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("build.omg"),
        r#"use env_check.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/program_launch.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "artifact_store_test" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|program_launch|::ProgramLaunch>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let exe_str = exe.to_str().unwrap();
    let store_str = store_dir.to_str().unwrap();
    let missing_str = root.join("missing-store").to_str().unwrap().to_owned();

    // Without --run-program-artifact-store, child env must remain completely empty.
    let ungranted = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/env_probe",
            exe_str,
            "build.omg",
        ],
    );
    assert!(ungranted.status.success(), "{}", show(&ungranted));
    assert_eq!(String::from_utf8_lossy(&ungranted.stdout), "EMPTY");

    // With --run-program-artifact-store, child receives ONLY canonical OMEGA_ARTIFACT_STORE_BASE.
    let granted = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/env_probe",
            exe_str,
            "--run-program-artifact-store",
            store_str,
            "build.omg",
        ],
    );
    assert!(granted.status.success(), "{}", show(&granted));
    assert_eq!(
        String::from_utf8_lossy(&granted.stdout),
        store_dir.canonicalize().unwrap().to_string_lossy()
    );

    // Non-existent artifact store directory must be rejected at launch binding.
    let missing = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/env_probe",
            exe_str,
            "--run-program-artifact-store",
            &missing_str,
            "build.omg",
        ],
    );
    assert!(
        !missing.status.success(),
        "expected missing store rejection"
    );
}

#[test]
fn runtime_program_launch_allows_mapped_directory_executables_without_whitelist() {
    let dir = TemporaryDirectory::create("runtime-launch-mapped", false).unwrap();
    let root = dir.path();
    let bin_dir = root.join("bin");
    fs::create_dir(&bin_dir).unwrap();
    let probe = build_probe(&bin_dir, "probe");
    let probe_name = probe.file_name().unwrap().to_str().unwrap();

    let main_src = format!(
        r#"use {{omega}}/language/core/process/program_launch.omg as authority;
use {{omega}}/language/core/authority/process_authority.omg as proc_auth;
use {{system}}/console/console.omg as console;
use {{system}}/program_launch/program_launch.omg as plaunch;

machine main()
reaches |authority|::ProgramLaunch, |proc_auth|::StandardOutput
blocks?
terminates? {{
    mutable out_buf: [u8; 64];
    mutable err_buf: [u8; 64];
    let args: [@[u8]; 3] = ["echo", "", "two words"];
    let cap: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/bin/{probe_name}",
        @args[..],
        0,
        @mutable out_buf[..],
        @mutable err_buf[..]
    );
    let ok: bool8 = match cap.outcome {{
        |plaunch|::RunResult::Exited {{ status }} -> status == 0 && cap.stdout_len == 13,
        _ -> false
    }};
    let pass: [u8; 4] = "PASS";
    let fail: [u8; 4] = "FAIL";
    match ok {{
        true -> {{ _ = |console|::Console::write(@pass[..]); }},
        false -> {{ _ = |console|::Console::write(@fail[..]); }}
    }};
}}
"#
    );
    fs::write(root.join("main.omg"), main_src).unwrap();
    fs::write(
        root.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process_authority;
use {omega}/language/core/process/program_launch.omg as authority;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "mapped_launch_test" };
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|authority|::ProgramLaunch>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    // Positive: `--run-allow ProgramLaunch` alone (no `--run-program` flags) launches an
    // executable inside the default mapped directory (`/` -> `root`).
    let ok = run_omega(root, &["run", "--run-allow", "ProgramLaunch", "build.omg"]);
    assert!(ok.status.success(), "{}", show(&ok));
    assert_eq!(String::from_utf8_lossy(&ok.stdout), "PASS", "{}", show(&ok));

    // Negative twin: restricting mapped directories to an empty dir refuses `/bin/<probe>`.
    let empty_dir = root.join("empty");
    fs::create_dir(&empty_dir).unwrap();
    let mount_arg = format!("{}::/", empty_dir.display());
    let denied = run_omega(
        root,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readonly",
            &mount_arg,
            "build.omg",
        ],
    );
    assert!(
        !denied.status.success(),
        "executable outside mapped directories must refuse: {}",
        show(&denied)
    );
}
