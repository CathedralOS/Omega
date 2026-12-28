// Windows native tests exercising `ConsoleProcessService` process spawning,
// piped stdout reads, inherited `TEMP` preservation, and explicit env overrides.
#![cfg(target_os = "windows")]

#[path = "../../support/project.rs"]
mod project;

use std::process::Command;

const CP_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "windows_cp_test" };
    let allowed: [BoundaryServiceReference; 3] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|launch_auth|::ProgramLaunch>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

const CP_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;
use {system}/console/console.omg as console;
use {system}/console_process/console_process.omg as cp;

machine read_all_pipe(pipe: @|cp|::PipeReader, dst: @mutable [u8]) -> u64
blocks?
reaches none
terminates? {
    blocks? walk(pipe, dst, 0)
    machine walk(pipe: @|cp|::PipeReader, dst: @mutable [u8], pos: u64) -> u64
    requires pos <= dst.length
    blocks?
    reaches none
    terminates? {
        transition pos < dst.length {
            true -> blocks? step(pipe, dst, pos),
            false -> pos
        }
    }
    machine step(pipe: @|cp|::PipeReader, dst: @mutable [u8], pos: u64) -> u64
    requires pos < dst.length
    blocks?
    reaches none
    terminates? {
        let cap: u64 = dst.length;
        let rr: |cp|::PipeTransferOutcome = blocks? |cp|::ConsoleProcessService::read_pipe(
            pipe,
            @mutable dst[pos..cap],
            cap - pos
        );
        transition rr {
            |cp|::PipeTransferOutcome::Ok { count } -> blocks? adv(pipe, dst, pos, count),
            |cp|::PipeTransferOutcome::Error { .. } -> pos
        }
    }
    machine adv(pipe: @|cp|::PipeReader, dst: @mutable [u8], pos: u64, count: u64) -> u64
    requires pos < dst.length
    blocks?
    reaches none
    terminates? {
        transition count > 0 && count <= dst.length - pos {
            true -> blocks? walk(pipe, dst, pos + count),
            false -> pos
        }
    }
}

machine run_cmd_echo(cmd_expr: @[u8], env_list: @[@[u8]]) -> bool8
blocks?
reaches |proc_auth|::StandardOutput + |launch_auth|::ProgramLaunch
terminates? {
    let args: [@[u8]; 2] = ["/c", cmd_expr];
    let cfg: |cp|::StdioConfig = |cp|::StdioConfig {
        stdin: |cp|::StreamMode::Pipe,
        stdout: |cp|::StreamMode::Pipe,
        stderr: |cp|::StreamMode::Null,
    };
    let s: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("cmd.exe", @args[..], "", env_list, cfg);
    transition s {
        |cp|::SpawnOutcome::Ok { child } -> blocks? capture(child),
        |cp|::SpawnOutcome::Error { .. } -> false
    }

    machine capture(child: |cp|::SpawnedChild) -> bool8
    blocks?
    reaches |proc_auth|::StandardOutput + |launch_auth|::ProgramLaunch
    terminates? {
        let configured: |cp|::ProcessUnitOutcome = |cp|::ConsoleProcessService::set_writer_nonblocking(@child.stdin);
        let sent: bool8 = match configured {
            |cp|::ProcessUnitOutcome::Ok -> match blocks? |cp|::ConsoleProcessService::write_pipe_nonblocking(@child.stdin, "ok\r\n") {
                |cp|::PipeTransferOutcome::Ok { count } -> count == 4,
                _ -> false
            },
            _ -> false
        };
        _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
        blocks? |cp|::PipeProbe::wait_activity(@child.process, @child.stdout, @child.stderr, 100);
        mutable buf: [u8; 512];
        let n: u64 = blocks? read_all_pipe(@child.stdout, @mutable buf[..]);
        _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
        _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
        let w: |cp|::WaitOutcome = blocks? |cp|::ConsoleProcessService::wait(child.process);
        let ok_exit: bool8 = match w {
            |cp|::WaitOutcome::Ok { status } -> match status {
                |cp|::ExitStatus::Exited { code } -> code == 0,
                _ -> false
            },
            _ -> false
        };
        let outcome: bool8 = match sent && ok_exit && n <= 512 {
            true -> {
                |console|::Console::write(@buf[0..n]);
                true
            },
            false -> false
        };
        outcome
    }
}

public machine main()
blocks?
reaches |proc_auth|::StandardOutput + |proc_exit|::ProcessExit + |launch_auth|::ProgramLaunch
terminates? {
    let env_custom: [@[u8]; 1] = ["CATHEDRAL_TEST_VAR=omega-42"];
    let ok1: bool8 = blocks? run_cmd_echo("set /p input= && echo %CATHEDRAL_TEST_VAR%^|%TEMP%", @env_custom[..]);
    let env_override: [@[u8]; 1] = ["TEMP=omega-custom-temp"];
    let ok2: bool8 = blocks? run_cmd_echo("set /p input= && echo %TEMP%", @env_override[..]);
    match ok1 && ok2 {
        true -> {
            |proc_exit|::ProcessExit::exit_process(0);
        },
        false -> {
            |proc_exit|::ProcessExit::exit_process(1);
        }
    };
}
"#;

#[test]
fn windows_native_console_process_preserves_runtime_env_and_honors_override() {
    let directory = project::stage(
        "windows-native-console-process",
        &[("build.omg", CP_BUILD), ("main.omg", CP_MAIN)],
    );
    let directory = directory.path();
    let built = project::omega(directory, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(directory.join("out/windows_cp_test.exe"))
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr)
    );
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = stdout.lines().map(str::trim).collect();
    let host_temporary_path = std::env::var("TEMP").expect("host TEMP must be set on Windows");
    assert_eq!(lines.len(), 2, "expected two output lines, got: {lines:?}");
    assert_eq!(
        lines[0],
        format!("omega-42|{host_temporary_path}"),
        "custom env must deliver caller variable while preserving inherited TEMP"
    );
    assert_eq!(
        lines[1], "omega-custom-temp",
        "explicit TEMP override must win over inherited TEMP"
    );

    let cross_target = if cfg!(target_arch = "x86_64") {
        "windows_arm64"
    } else {
        "windows_x86_64"
    };
    let cross = project::omega(
        directory,
        &[
            "build",
            "--target",
            cross_target,
            "--build-dir",
            "out-cross",
            "build.omg",
        ],
    );
    assert!(
        cross.status.success(),
        "{cross_target} build failed: {}",
        String::from_utf8_lossy(&cross.stderr)
    );
}
