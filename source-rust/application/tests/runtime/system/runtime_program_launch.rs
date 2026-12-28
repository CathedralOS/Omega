// End-to-end tests verifying runtime `ProgramLauncher` grants, child resource
// metrics, Build/runtime isolation, saved `.psi` execution, artifact-store env
// gating, and forwarded guest CLI arguments in `omega run`.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\n{}",
        output.status.code(),
        project::combined_output(output)
    )
}

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    project::omega_command(working_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .env_remove("OMEGA_ARTIFACT_STORE_BASE")
        .args(arguments)
        .output()
        .unwrap()
}

fn compile_rust_probe(output_directory: &Path, probe_name: &str, source: &str) -> PathBuf {
    let source_path = output_directory.join(format!("{probe_name}.rs"));
    let executable_path =
        output_directory.join(format!("{probe_name}{}", std::env::consts::EXE_SUFFIX));
    fs::write(&source_path, source).unwrap();
    let status = Command::new("rustc")
        .args(["--edition=2021", "-O"])
        .arg(&source_path)
        .arg("-o")
        .arg(&executable_path)
        .status()
        .expect("rustc must compile test probe executable");
    assert!(status.success(), "rustc failed building {probe_name}");
    executable_path
}

fn build_standard_probe(output_directory: &Path, probe_name: &str) -> PathBuf {
    compile_rust_probe(
        output_directory,
        probe_name,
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
}

fn system_services_manifest(
    product_name: &str,
    entry_file: &str,
    extra_uses: &str,
    services: &[&str],
) -> String {
    let mut service_list = String::new();
    for (index, service_path) in services.iter().enumerate() {
        if index > 0 {
            service_list.push_str(",\n");
        }
        service_list.push_str(&format!(
            "        Build::service::<{service_path}>(builder)"
        ));
    }
    let service_count = services.len();
    let setup = format!(
        "    let allowed: [BoundaryServiceReference; {service_count}] = [\n{service_list}\n    ];\n\
         \x20   let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});\n\
         \x20   _ = |dependency|::add(builder, system, @allowed[..]);"
    );
    let mut manifest = build_manifest::hosted_application_manifest(
        product_name,
        "|app|::main",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        &setup,
    )
    .replace("use main.omg as app;", &format!("use {entry_file} as app;"));
    manifest = format!("use {{omega}}/build/dependency.omg;\n{extra_uses}{manifest}");
    manifest
}

fn launch_build_manifest(product_name: &str) -> String {
    system_services_manifest(
        product_name,
        "main.omg",
        "use {omega}/language/core/authority/process_authority.omg;\n\
         use {omega}/language/core/process/program_launch.omg as authority;\n",
        &[
            "|process_authority|::StandardOutput",
            "|authority|::ProgramLaunch",
        ],
    )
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
    transition res {
        |plaunch|::RunResult::Exited { status } -> status == expected,
        _ -> false
    }
}

machine check_timed_out(res: |plaunch|::RunResult) -> bool8 terminates? {
    transition res {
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

    let echo_args: [@[u8]; 3] = ["echo", "", "two words"];
    let cap: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe", @echo_args[..], 0, @mutable out_buf[..], @mutable err_buf[..]
    );
    let exp_out: [u8; 13] = "hello stdout\n";
    let exp_err: [u8; 13] = "hello stderr\n";
    let ok1: bool8 = check_exited(cap.outcome, 0)
        && cap.stdout_len == 13 && cap.stderr_len == 13
        && !cap.stdout_truncated && !cap.stderr_truncated
        && eq_bytes(@out_buf[0..13], @exp_out[..]) && eq_bytes(@err_buf[0..13], @exp_err[..])
        && cap.elapsed_ns > 0 && cap.peak_rss_bytes > 0;

    mutable small_out: [u8; 32];
    mutable small_err: [u8; 16];
    let big_args: [@[u8]; 1] = ["big-out"];
    let cap_big: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe", @big_args[..], 0, @mutable small_out[..], @mutable small_err[..]
    );
    let ok2: bool8 = check_exited(cap_big.outcome, 0)
        && cap_big.stdout_len == 32 && cap_big.stderr_len == 16
        && cap_big.stdout_truncated && cap_big.stderr_truncated
        && all_byte(@small_out[..], 65) && all_byte(@small_err[..], 66);

    let nz_args: [@[u8]; 2] = ["exit-code", "42"];
    let cap_nz: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe", @nz_args[..], 0, @mutable out_buf[..], @mutable err_buf[..]
    );
    let ok3: bool8 = check_exited(cap_nz.outcome, 42) && cap_nz.stdout_len == 2;

    let cp_args: [@[u8]; 1] = ["copy-file"];
    let cap_cp: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured(
        "/tools/probe", @cp_args[..], 0, @mutable out_buf[..], @mutable err_buf[..]
    );
    let ok4: bool8 = check_exited(cap_cp.outcome, 0) && cap_cp.stdout_len == 6;

    let sl_args: [@[u8]; 1] = ["sleep"];
    let ok5: bool8 = check_timed_out(
        blocks? |plaunch|::ProgramLauncher::launch_program("/tools/probe", @sl_args[..], 150)
    );
    let ok6: bool8 = check_exited(
        blocks? |plaunch|::ProgramLauncher::launch_program("/tools/probe", @echo_args[..], 0),
        0
    );

    write_ok(ok1 && ok2 && ok3 && ok4 && ok5 && ok6);
}
"#;

#[test]
fn runtime_program_launch_source_and_saved_psi_with_metrics_and_negatives() {
    let launch_manifest = launch_build_manifest("launch_test");
    let scratch_directory = project::stage(
        "run-program-launch",
        &[
            ("main.omg", MAIN_SOURCE),
            ("build.omg", &launch_manifest),
            ("input.txt", "hello"),
        ],
    );
    let root_directory = scratch_directory.path();
    let tools_directory = root_directory.join("tools");
    fs::create_dir(&tools_directory).unwrap();
    let _probe = build_standard_probe(&tools_directory, "probe");

    let succeeded = run_omega(
        root_directory,
        &["run", "--run-allow", "ProgramLaunch", "build.omg"],
    );
    assert!(succeeded.status.success(), "{}", format_output(&succeeded));
    assert_eq!(succeeded.stdout, b"PASS", "{}", format_output(&succeeded));
    assert_eq!(
        fs::read(root_directory.join("receipt.txt")).unwrap(),
        b"packed"
    );

    // Negative twin 1: omitting `--run-allow ProgramLaunch` rejects before guest effects.
    let no_allow = run_omega(root_directory, &["run", "build.omg"]);
    assert!(
        !no_allow.status.success() && no_allow.stdout.is_empty(),
        "{}",
        format_output(&no_allow)
    );
    let no_allow_stderr = String::from_utf8_lossy(&no_allow.stderr);
    assert!(
        no_allow_stderr.contains("ProgramLaunch") || no_allow_stderr.contains("--run-allow"),
        "{}",
        format_output(&no_allow)
    );

    // Negative twin 2: calling an executable outside mapped directories refuses at runtime.
    let empty_directory = root_directory.join("empty");
    fs::create_dir(&empty_directory).unwrap();
    let empty_mount = format!("{}::/", empty_directory.display());
    let missing_grant = run_omega(
        root_directory,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readonly",
            &empty_mount,
            "build.omg",
        ],
    );
    project::assert_output_refused(&missing_grant, &["/tools/probe"], "unmapped probe");

    // Negative twin 3: native `omega build` refuses ProgramLauncher without a native provider.
    let native_refused = run_omega(root_directory, &["build", "build.omg"]);
    assert!(
        !native_refused.status.success(),
        "{}",
        format_output(&native_refused)
    );

    // Positive: saved `.psi` (contained route) works with `--run-allow ProgramLaunch`.
    let psi_directory = root_directory.join("psi_pkg");
    let simple_source = r#"use {omega}/language/core/process/program_launch.omg as authority;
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
        "/tools/probe", @args[..], 0, @mutable out_buf[..], @mutable err_buf[..]
    );
    let ok_exit: bool8 = match cap.outcome {
        |plaunch|::RunResult::Exited { status } -> status == 0,
        _ -> false
    };
    let ok: bool8 = ok_exit
        && cap.stdout_len == 13 && cap.stderr_len == 13
        && !cap.stdout_truncated && !cap.stderr_truncated
        && out_buf[0] == 104 && out_buf[9] == 111
        && err_buf[0] == 104 && err_buf[9] == 101
        && cap.elapsed_ns > 0 && cap.peak_rss_bytes > 0;
    transition ok { true -> passed(), false -> failed() }
    machine passed() terminates? {}
    machine failed() crashes? Trap terminates? { crash Trap; }
}
"#;
    project::write(
        &psi_directory,
        &[("main.omg", simple_source), ("build.omg", &launch_manifest)],
    );
    let emitted = run_omega(&psi_directory, &["--emit-psi", "simple.psi", "build.omg"]);
    assert!(emitted.status.success(), "{}", format_output(&emitted));

    let tools_mount = format!("{}::/tools", tools_directory.display());
    let ran_psi = run_omega(
        &psi_directory,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readonly",
            &tools_mount,
            "simple.psi",
        ],
    );
    assert!(
        ran_psi.status.success() && ran_psi.stderr.is_empty(),
        "{}",
        format_output(&ran_psi)
    );

    // Negative twin 4: saved `.psi` without `--run-allow ProgramLaunch` refuses before entry.
    let psi_no_allow = run_omega(&psi_directory, &["run", "simple.psi"]);
    assert!(
        !psi_no_allow.status.success(),
        "{}",
        format_output(&psi_no_allow)
    );
    let psi_stderr = String::from_utf8_lossy(&psi_no_allow.stderr);
    assert!(
        psi_stderr.contains("ProgramLaunch") || psi_stderr.contains("UNAVAILABLE"),
        "{}",
        format_output(&psi_no_allow)
    );
}

#[test]
fn build_cannot_use_runtime_program_launch_grants() {
    let build_source = format!(
        "use {{omega}}/build/program.omg as program;\n\
         use {{omega}}/language/core/process/program_launch.omg as authority;\n\
         use main.omg as app;\n\n\
         machine build(builder: @mutable BuildPlan)\n\
         reaches |authority|::ProgramLaunch\n\
         blocks? {{\n\
         \x20   let args: [@[u8]; 1] = [\"echo\"];\n\
         \x20   _ = blocks? |program|::launch_program(\"/tools/probe\", @args[..]);\n\
         \x20   builder.product = BuildProduct::Application {{ name: \"iso\" }};\n\
         {}\n}}",
        build_manifest::ALL_HOSTED_TARGETS
            .iter()
            .map(|target_name| format!(
                "    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);"
            ))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let scratch_directory = project::stage(
        "run-build-isolation",
        &[
            ("main.omg", "machine main() {}\n"),
            ("build.omg", &build_source),
        ],
    );
    let tools_directory = scratch_directory.path().join("tools");
    fs::create_dir(&tools_directory).unwrap();
    let _probe = build_standard_probe(&tools_directory, "probe");

    let output = run_omega(
        scratch_directory.path(),
        &["run", "--run-allow", "ProgramLaunch", "build.omg"],
    );
    project::assert_output_refused(&output, &["ProgramLaunch"], "build isolation");
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
#[test]
fn runtime_launcher_round_trips_exact_arguments_to_a_native_omega_reader() {
    let scratch_directory = TemporaryDirectory::create("launch-indexed-arguments", false).unwrap();
    let root_directory = scratch_directory.path();
    let fixtures_directory = project::fixture_directory("arguments/run");
    let child_directory = root_directory.join("child");
    fs::create_dir(&child_directory).unwrap();
    fs::copy(
        fixtures_directory.join("windows_indexed/main.omg"),
        child_directory.join("main.omg"),
    )
    .unwrap();
    let child_manifest = if cfg!(windows) {
        "windows_indexed/build.omg"
    } else {
        "posix_bytes_and_chunks/build.omg"
    };
    fs::copy(
        fixtures_directory.join(child_manifest),
        child_directory.join("build.omg"),
    )
    .unwrap();
    let images_directory = root_directory.join("images");
    let compiled = run_omega(
        &child_directory,
        &[
            "build",
            "--build-dir",
            images_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(compiled.status.success(), "{}", format_output(&compiled));

    let tools_directory = root_directory.join("tools");
    fs::create_dir(&tools_directory).unwrap();
    fs::copy(
        images_directory.join(format!("indexed_arguments{}", std::env::consts::EXE_SUFFIX)),
        tools_directory.join(format!("reader{}", std::env::consts::EXE_SUFFIX)),
    )
    .unwrap();
    fs::copy(
        fixtures_directory.join("launcher_round_trip/main.omg"),
        root_directory.join("main.omg"),
    )
    .unwrap();
    fs::write(
        root_directory.join("build.omg"),
        launch_build_manifest("launch_test"),
    )
    .unwrap();
    let output = run_omega(
        root_directory,
        &["run", "--run-allow", "ProgramLaunch", "build.omg"],
    );
    assert!(output.status.success(), "{}", format_output(&output));
}

#[test]
fn omega_run_passes_guest_arguments_after_double_dash() {
    let build_manifest_source = system_services_manifest(
        "args_test",
        "args.omg",
        "use {omega}/language/core/authority/process_authority.omg;\n",
        &[
            "|process_authority|::ProcessArguments",
            "|process_authority|::StandardOutput",
        ],
    );
    let scratch_directory = project::stage(
        "run-guest-args",
        &[
            (
                "args.omg",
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
            ),
            ("build.omg", &build_manifest_source),
        ],
    );

    let windows_output = run_omega(
        scratch_directory.path(),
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
    assert!(
        windows_output.status.success(),
        "{}",
        format_output(&windows_output)
    );
    assert_eq!(
        String::from_utf8_lossy(&windows_output.stdout),
        r#"omega-program.exe run --only "two words""#
    );

    for target_name in ["linux_x86_64", "macos_arm64"] {
        let output = run_omega(
            scratch_directory.path(),
            &[
                "run",
                "--target",
                target_name,
                "build.omg",
                "--",
                "run",
                "--only",
                "floor",
            ],
        );
        assert!(
            output.status.success(),
            "target={target_name}: {}",
            format_output(&output)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            "omega-program run --only floor"
        );
    }
}

#[test]
fn runtime_program_launch_passes_artifact_store_base_only_when_granted() {
    let build_manifest_source = system_services_manifest(
        "artifact_store_test",
        "env_check.omg",
        "use {omega}/language/core/process/program_launch.omg;\n",
        &["|program_launch|::ProgramLaunch"],
    );
    let scratch_directory = project::stage(
        "run-program-artifact-store",
        &[
            (
                "env_check.omg",
                r#"use {omega}/language/core/process/program_launch.omg as authority;
use {system}/program_launch/program_launch.omg as plaunch;

machine main()
reaches |authority|::ProgramLaunch
blocks?
crashes? Trap
terminates? {
    let args: [@[u8]; 0] = [];
    let outcome: |plaunch|::RunResult = blocks? |plaunch|::ProgramLauncher::launch_program(
        "/tools/env_probe", @args[..], 0
    );
    let ok: bool8 = match outcome {
        |plaunch|::RunResult::Exited { status } -> status == 0,
        _ -> false
    };
    transition ok { true -> passed(), false -> failed() }
    machine passed() terminates? {}
    machine failed() crashes? Trap terminates? { crash Trap; }
}
"#,
            ),
            ("build.omg", &build_manifest_source),
        ],
    );
    let root_directory = scratch_directory.path();
    let store_directory = root_directory.join("artifact-store");
    let tools_directory = root_directory.join("tools");
    fs::create_dir_all(&store_directory).unwrap();
    fs::create_dir_all(&tools_directory).unwrap();
    compile_rust_probe(
        &tools_directory,
        "env_probe",
        r#"use std::{env, fs, process};
fn main() {
    match env::var_os("OMEGA_ARTIFACT_STORE_BASE") {
        Some(value) => {
            if env::vars_os().count() != 1 { process::exit(4); }
            fs::write("observed.txt", value.to_string_lossy().as_bytes()).unwrap();
        }
        None => {
            if env::vars_os().next().is_some() { process::exit(3); }
            fs::write("observed.txt", b"EMPTY").unwrap();
        }
    }
}
"#,
    );

    let missing_directory = root_directory.join("missing-store");
    let observed_path = root_directory.join("observed.txt");
    let emitted = run_omega(
        root_directory,
        &["--emit-psi", "env_check.psi", "build.omg"],
    );
    assert!(emitted.status.success(), "{}", format_output(&emitted));

    let ungranted = run_omega(
        root_directory,
        &["run", "--run-allow", "ProgramLaunch", "env_check.psi"],
    );
    assert!(ungranted.status.success(), "{}", format_output(&ungranted));
    assert_eq!(fs::read_to_string(&observed_path).unwrap(), "EMPTY");

    let library_root = project::library_root_directory();
    for (store_path, expected_observed) in [
        (
            &store_directory,
            store_directory
                .canonicalize()
                .unwrap()
                .to_string_lossy()
                .into_owned(),
        ),
        (&missing_directory, "EMPTY".to_owned()),
    ] {
        let output = project::omega_with_env(
            root_directory,
            &["run", "--run-allow", "ProgramLaunch", "env_check.psi"],
            &[
                ("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap()),
                ("OMEGA_ARTIFACT_STORE_BASE", store_path.to_str().unwrap()),
            ],
        );
        assert!(output.status.success(), "{}", format_output(&output));
        assert_eq!(
            fs::read_to_string(&observed_path).unwrap(),
            expected_observed
        );
    }
}

#[test]
fn runtime_program_launch_allows_mapped_directory_executables_without_whitelist() {
    let scratch_directory = TemporaryDirectory::create("runtime-launch-mapped", false).unwrap();
    let root_directory = scratch_directory.path();
    let bin_directory = root_directory.join("bin");
    fs::create_dir(&bin_directory).unwrap();
    let probe_path = build_standard_probe(&bin_directory, "probe");
    let probe_name = probe_path.file_name().unwrap().to_str().unwrap();

    let main_source = format!(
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
        "/bin/{probe_name}", @args[..], 0, @mutable out_buf[..], @mutable err_buf[..]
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
    project::write(
        root_directory,
        &[
            ("main.omg", &main_source),
            ("build.omg", &launch_build_manifest("mapped_launch_test")),
        ],
    );

    let succeeded = run_omega(
        root_directory,
        &["run", "--run-allow", "ProgramLaunch", "build.omg"],
    );
    assert!(succeeded.status.success(), "{}", format_output(&succeeded));
    assert_eq!(String::from_utf8_lossy(&succeeded.stdout), "PASS");

    let empty_directory = root_directory.join("empty");
    fs::create_dir(&empty_directory).unwrap();
    let mount_argument = format!("{}::/", empty_directory.display());
    let denied = run_omega(
        root_directory,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readonly",
            &mount_argument,
            "build.omg",
        ],
    );
    assert!(!denied.status.success(), "{}", format_output(&denied));
}

#[test]
fn runtime_program_launch_captured_with_env_applies_overrides_clears_ambient_and_sets_cwd() {
    let scratch_directory = TemporaryDirectory::create("runtime-launch-env-cwd", false).unwrap();
    let root_directory = scratch_directory.path();
    let bin_directory = root_directory.join("bin");
    let sub_directory = root_directory.join("sub");
    fs::create_dir(&bin_directory).unwrap();
    fs::create_dir(&sub_directory).unwrap();
    fs::write(sub_directory.join("sub_marker.txt"), b"inside-sub").unwrap();

    let probe_path = compile_rust_probe(
        &bin_directory,
        "env_cwd_probe",
        r#"use std::{env, fs, io::{self, Write}, process};
fn main() {
    let mode = env::args().nth(1).unwrap_or_default();
    let no_replace = env::var("GIT_NO_REPLACE_OBJECTS").unwrap_or_default();
    let nosystem = env::var("GIT_CONFIG_NOSYSTEM").unwrap_or_default();
    let global = env::var("GIT_CONFIG_GLOBAL").unwrap_or_default();
    let system = env::var("GIT_CONFIG_SYSTEM").unwrap_or_default();
    let ambient = env::var("AUD3_10_AMBIENT_SECRET").ok();
    let marker = fs::read_to_string("sub_marker.txt").unwrap_or_default();
    if mode == "cleared" {
        if no_replace == "1" && nosystem == "1" && global == "/dev/null"
            && system == "/dev/null" && ambient.is_none() && marker == "inside-sub"
        {
            io::stdout().write_all(b"OK_CLEARED").unwrap();
            process::exit(0);
        }
        process::exit(2);
    } else if mode == "inherited" {
        if no_replace == "1" && ambient.as_deref() == Some("keep-me") && marker == "inside-sub" {
            io::stdout().write_all(b"OK_INHERITED").unwrap();
            process::exit(0);
        }
        process::exit(3);
    }
    process::exit(4);
}
"#,
    );
    let probe_name = probe_path.file_name().unwrap().to_str().unwrap();

    let launch_manifest = launch_build_manifest("launch_test");
    let main_source = format!(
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
    let git_env: [@[u8]; 4] = [
        "GIT_NO_REPLACE_OBJECTS=1",
        "GIT_CONFIG_NOSYSTEM=1",
        "GIT_CONFIG_GLOBAL=/dev/null",
        "GIT_CONFIG_SYSTEM=/dev/null"
    ];
    let cleared_args: [@[u8]; 1] = ["cleared"];
    let cap_cleared: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured_with_env(
        "/bin/{probe_name}", @cleared_args[..], @git_env[..], "/sub", true, 0,
        @mutable out_buf[..], @mutable err_buf[..]
    );
    let ok_cleared: bool8 = match cap_cleared.outcome {{
        |plaunch|::RunResult::Exited {{ status }} -> status == 0 && cap_cleared.stdout_len == 10,
        _ -> false
    }};
    let inherited_args: [@[u8]; 1] = ["inherited"];
    let cap_inherited: |plaunch|::CapturedRunResult = blocks? |plaunch|::ProgramLauncher::launch_captured_with_env(
        "/bin/{probe_name}", @inherited_args[..], @git_env[..], "/sub", false, 0,
        @mutable out_buf[..], @mutable err_buf[..]
    );
    let ok_inherited: bool8 = match cap_inherited.outcome {{
        |plaunch|::RunResult::Exited {{ status }} -> status == 0 && cap_inherited.stdout_len == 12,
        _ -> false
    }};
    let pass: [u8; 4] = "PASS";
    let fail: [u8; 4] = "FAIL";
    match ok_cleared && ok_inherited {{
        true -> {{ _ = |console|::Console::write(@pass[..]); }},
        false -> {{ _ = |console|::Console::write(@fail[..]); }}
    }};
}}
"#
    );
    project::write(
        root_directory,
        &[("main.omg", &main_source), ("build.omg", &launch_manifest)],
    );

    let succeeded = project::omega_command(root_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .env_remove("OMEGA_ARTIFACT_STORE_BASE")
        .env("AUD3_10_AMBIENT_SECRET", "keep-me")
        .args(["run", "--run-allow", "ProgramLaunch", "build.omg"])
        .output()
        .unwrap();
    assert!(succeeded.status.success(), "{}", format_output(&succeeded));
    assert_eq!(String::from_utf8_lossy(&succeeded.stdout), "PASS");

    // Negative twin: escaping working_directory must be refused fail-closed.
    let escape_source = format!(
        r#"use {{omega}}/language/core/process/program_launch.omg as authority;
use {{system}}/program_launch/program_launch.omg as plaunch;

machine main()
reaches |authority|::ProgramLaunch
blocks?
terminates? {{
    mutable out_buf: [u8; 32];
    mutable err_buf: [u8; 32];
    let args: [@[u8]; 1] = ["cleared"];
    let envs: [@[u8]; 1] = ["GIT_NO_REPLACE_OBJECTS=1"];
    _ = blocks? |plaunch|::ProgramLauncher::launch_captured_with_env(
        "/bin/{probe_name}", @args[..], @envs[..], "/../outside", true, 0,
        @mutable out_buf[..], @mutable err_buf[..]
    );
}}
"#
    );
    let negative_directory = root_directory.join("neg");
    project::write(
        &negative_directory,
        &[
            ("main.omg", &escape_source),
            ("build.omg", &launch_manifest),
        ],
    );
    let mount_root = format!("{}::/", root_directory.display());
    let escaped = run_omega(
        &negative_directory,
        &[
            "run",
            "--run-allow",
            "ProgramLaunch",
            "--run-directories-readwrite",
            &mount_root,
            "build.omg",
        ],
    );
    assert!(!escaped.status.success(), "{}", format_output(&escaped));
}
