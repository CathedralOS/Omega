// Linux native tests exercising `ConsoleProcessService` pipes, cwd/env,
// `try_wait`/`terminate`, cross-target builds, and `ProgramLaunch` ceilings.
#![cfg(target_os = "linux")]

#[path = "../../support/project.rs"]
mod project;

use std::process::Command;

const CP_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_cp_test" };
    let allowed: [BoundaryServiceReference; 3] = [
        Build::service::<|proc_auth|::StandardOutput>(builder),
        Build::service::<|proc_exit|::ProcessExit>(builder),
        Build::service::<|launch_auth|::ProgramLaunch>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

const CP_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;
use {system}/console/console.omg as console;
use {system}/console_process/console_process.omg as cp;

machine bytes_eq(a: @[u8], b: @[u8]) -> bool8
reaches none {
    transition a.length == b.length {
        true -> walk(a, b, a.length),
        false -> false
    }
    machine walk(a: @[u8], b: @[u8], rem: u64) -> bool8
    requires a.length == b.length && rem <= a.length
    terminates by rem {
        transition rem > 0 {
            true -> walk_advance(a, b, rem),
            false -> true
        }

        machine walk_advance(a: @[u8], b: @[u8], rem: u64) -> bool8
    requires a.length == b.length && rem <= a.length
    terminates by rem
            requires rem > 0 { transition a[rem - 1] == b[rem - 1] {
                true -> walk(a, b, rem - 1),
                false -> false
            } }
    }
}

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

// 1. Piped stdin + stdout interactive echo through /bin/cat.
machine test_cat_pipe() -> bool8
blocks?
reaches |launch_auth|::ProgramLaunch
terminates? {
    let args: [@[u8]; 0] = [];
    let env: [@[u8]; 0] = [];
    let cfg: |cp|::StdioConfig = |cp|::StdioConfig {
        stdin: |cp|::StreamMode::Pipe,
        stdout: |cp|::StreamMode::Pipe,
        stderr: |cp|::StreamMode::Null,
    };
    let s: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/cat", @args[..], "", @env[..], cfg);
    transition s {
        |cp|::SpawnOutcome::Ok { child } -> blocks? run_cat(child),
        |cp|::SpawnOutcome::Error { .. } -> false
    }

    machine run_cat(child: |cp|::SpawnedChild) -> bool8
    blocks?
    reaches none
    terminates? {
        // A live pipe with no data must return immediately. The small echo
        // fits in the pipe so we can check its final bytes after the child exits.
        let initial: |cp|::PipeTransferOutcome = blocks? |cp|::PipeProbe::available(@child.stdout);
        let idle: bool8 = match initial { |cp|::PipeTransferOutcome::Ok { count } -> count == 0, _ -> false };
        let wr: |cp|::PipeTransferOutcome = blocks? |cp|::ConsoleProcessService::write_pipe(@child.stdin, "hello-pipe\n");
        let ok_w: bool8 = match wr { |cp|::PipeTransferOutcome::Ok { count } -> count == 11, _ -> false };
        _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
        let w: |cp|::WaitOutcome = blocks? |cp|::ConsoleProcessService::wait(child.process);
        let queued: |cp|::PipeTransferOutcome = blocks? |cp|::PipeProbe::available(@child.stdout);
        let ready: bool8 = match queued { |cp|::PipeTransferOutcome::Ok { count } -> count == 11, _ -> false };
        mutable buf: [u8; 64];
        let n: u64 = blocks? read_all_pipe(@child.stdout, @mutable buf[..]);
        let drained: |cp|::PipeTransferOutcome = blocks? |cp|::PipeProbe::available(@child.stdout);
        let empty: bool8 = match drained { |cp|::PipeTransferOutcome::Ok { count } -> count == 0, _ -> false };
        _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
        _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
        let ok_exit: bool8 = match w {
            |cp|::WaitOutcome::Ok { status } -> match status {
                |cp|::ExitStatus::Exited { code } -> code == 0,
                _ -> false
            },
            _ -> false
        };
        let ok_bytes: bool8 = match n <= 64 {
            true -> bytes_eq(@buf[0..n], "hello-pipe\n"),
            false -> false
        };
        idle && ok_w && ok_exit && ready && ok_bytes && empty
    }
}

// 2. Explicit environment + working directory.
machine test_env_and_cwd() -> bool8
blocks?
reaches |launch_auth|::ProgramLaunch
terminates? {
    let args_env: [@[u8]; 1] = ["CATHEDRAL_TEST_VAR"];
    let env_list: [@[u8]; 1] = ["CATHEDRAL_TEST_VAR=omega-42"];
    let cfg: |cp|::StdioConfig = |cp|::StdioConfig {
        stdin: |cp|::StreamMode::Null,
        stdout: |cp|::StreamMode::Pipe,
        stderr: |cp|::StreamMode::Null,
    };
    let s1: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/usr/bin/printenv", @args_env[..], "", @env_list[..], cfg);
    let ok1: bool8 = match s1 {
        |cp|::SpawnOutcome::Ok { child } -> blocks? check_stdout(child, "omega-42\n"),
        |cp|::SpawnOutcome::Error { .. } -> false
    };
    let args_pwd: [@[u8]; 0] = [];
    let empty_env: [@[u8]; 0] = [];
    let s2: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/pwd", @args_pwd[..], "/tmp", @empty_env[..], cfg);
    let ok2: bool8 = match s2 {
        |cp|::SpawnOutcome::Ok { child } -> blocks? check_stdout(child, "/tmp\n"),
        |cp|::SpawnOutcome::Error { .. } -> false
    };
    ok1 && ok2

    machine check_stdout(child: |cp|::SpawnedChild, expect: @[u8]) -> bool8
    blocks?
    reaches none
    terminates? {
        _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
        mutable buf: [u8; 64];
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
        let ok_out: bool8 = match n <= 64 {
            true -> bytes_eq(@buf[0..n], expect),
            false -> false
        };
        ok_exit && ok_out
    }
}

// 3. Live `try_wait` returns Running (linear handle returned), then `terminate` kills process group.
machine test_try_wait_and_terminate() -> bool8
blocks?
reaches |launch_auth|::ProgramLaunch {
    let args: [@[u8]; 1] = ["60"];
    let env: [@[u8]; 0] = [];
    let cfg: |cp|::StdioConfig = |cp|::StdioConfig {
        stdin: |cp|::StreamMode::Null,
        stdout: |cp|::StreamMode::Null,
        stderr: |cp|::StreamMode::Null,
    };
    let s: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/sleep", @args[..], "", @env[..], cfg);
    transition s {
        |cp|::SpawnOutcome::Ok { child } -> blocks? poll_and_kill(child),
        |cp|::SpawnOutcome::Error { .. } -> false
    }

    machine poll_and_kill(spawned: |cp|::SpawnedChild) -> bool8
    blocks?
    reaches none {
        _ = |cp|::ConsoleProcessService::close_writer(spawned.stdin);
        _ = |cp|::ConsoleProcessService::close_reader(spawned.stdout);
        _ = |cp|::ConsoleProcessService::close_reader(spawned.stderr);
        let polled: |cp|::WaitPollOutcome = |cp|::ConsoleProcessService::try_wait(spawned.process);
        transition polled {
            |cp|::WaitPollOutcome::Running { child } -> blocks? do_kill(child),
            |cp|::WaitPollOutcome::Exited { .. } -> false,
            |cp|::WaitPollOutcome::Error { .. } -> false
        }
    }

    machine do_kill(proc_h: |cp|::ChildProcess) -> bool8
    blocks?
    reaches none {
        let res: |cp|::WaitOutcome = blocks? |cp|::ConsoleProcessService::terminate(proc_h);
        let outcome: bool8 = match res {
            |cp|::WaitOutcome::Ok { status } -> match status {
                |cp|::ExitStatus::Signaled { signal } -> signal == 9,
                _ -> false
            },
            _ -> false
        };
        outcome
    }
}

// 4. Negative twins: nonexistent executable -> NotFound; NUL in arg -> InvalidInput.
machine test_negatives() -> bool8
blocks?
reaches |launch_auth|::ProgramLaunch {
    let args: [@[u8]; 0] = [];
    let env: [@[u8]; 0] = [];
    let cfg: |cp|::StdioConfig = |cp|::stdio_inherit();
    let s1: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/no/such/binary/cathedral", @args[..], "", @env[..], cfg);
    let ok1: bool8 = match s1 {
        |cp|::SpawnOutcome::Error { kind } -> kind in |cp|::ProcessErrorKind::NotFound,
        |cp|::SpawnOutcome::Ok { child } -> {
            _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
            _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
            _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
            _ = blocks? |cp|::ConsoleProcessService::terminate(child.process);
            false
        }
    };
    let bad_arg: [u8; 3] = [97, 0, 98];
    let bad_args: [@[u8]; 1] = [@bad_arg[..]];
    let s2: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/cat", @bad_args[..], "", @env[..], cfg);
    let ok2: bool8 = match s2 {
        |cp|::SpawnOutcome::Error { kind } -> kind in |cp|::ProcessErrorKind::InvalidInput,
        |cp|::SpawnOutcome::Ok { child } -> {
            _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
            _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
            _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
            _ = blocks? |cp|::ConsoleProcessService::terminate(child.process);
            false
        }
    };
    ok1 && ok2
}

machine test_empty_launch(executable: @[u8], expect_missing: bool8) -> bool8
blocks?
reaches |launch_auth|::ProgramLaunch {
    let outcome: bool8 = match blocks? |cp|::ConsoleProcessService::spawn_empty(executable, "", |cp|::stdio_inherit()) {
        |cp|::SpawnOutcome::Error { kind } -> expect_missing && kind in |cp|::ProcessErrorKind::NotFound,
        |cp|::SpawnOutcome::Ok { child } -> {
            _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
            _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
            _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
            match blocks? |cp|::ConsoleProcessService::wait(child.process) {
                |cp|::WaitOutcome::Ok { status } -> match status {
                    |cp|::ExitStatus::Exited { code } -> !expect_missing && code == 0,
                    _ -> false
                },
                _ -> false
            }
        }
    };
    outcome
}

public machine main()
blocks?
reaches |proc_auth|::StandardOutput + |proc_exit|::ProcessExit + |launch_auth|::ProgramLaunch
terminates? {
    let ok1: bool8 = blocks? test_cat_pipe();
    let ok2: bool8 = blocks? test_env_and_cwd();
    let ok3: bool8 = blocks? test_try_wait_and_terminate();
    let ok4: bool8 = blocks? test_negatives();
    let launched: bool8 = blocks? test_empty_launch("/bin/true", false);
    let missing: bool8 = blocks? test_empty_launch("/no/such/binary/cathedral", true);
    match ok1 && ok2 && ok3 && ok4 && launched && missing {
        true -> {
            |console|::Console::write_line("linux-console-process ok");
            |proc_exit|::ProcessExit::exit_process(0);
        },
        false -> {
            |console|::Console::write_line("linux-console-process FAIL");
            |proc_exit|::ProcessExit::exit_process(1);
        }
    };
}
"#;

#[test]
fn linux_native_console_process_pipes_env_cwd_terminate_and_negatives() {
    let directory = project::stage(
        "linux-native-console-process",
        &[("build.omg", CP_BUILD), ("main.omg", CP_MAIN)],
    );
    let directory = directory.path();
    let built = project::omega(directory, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(directory.join("out/linux_cp_test"))
        .current_dir(directory)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&ran.stdout).trim(),
        "linux-console-process ok"
    );

    for target in [
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let output_directory = format!("out-{target}");
        let cross = project::omega(
            directory,
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                &output_directory,
                "build.omg",
            ],
        );
        assert!(
            cross.status.success(),
            "{target} build failed: {}",
            String::from_utf8_lossy(&cross.stderr)
        );
    }
}

#[test]
fn linux_native_console_process_requires_program_launch_ceiling() {
    let directory = project::stage(
        "linux-native-console-process-reach",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg as proc_exit;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "linux_cp_reach" };
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|proc_exit|::ProcessExit>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;
use {system}/console_process/console_process.omg as cp;

public machine main()
blocks?
reaches |proc_exit|::ProcessExit + |launch_auth|::ProgramLaunch {
    let args: [@[u8]; 0] = [];
    let env: [@[u8]; 0] = [];
    let s: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn("/bin/true", @args[..], "", @env[..], |cp|::stdio_inherit());
    match s {
        |cp|::SpawnOutcome::Ok { child } -> {
            _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
            _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
            _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
            _ = blocks? |cp|::ConsoleProcessService::wait(child.process);
        },
        |cp|::SpawnOutcome::Error { .. } -> {}
    };
    |proc_exit|::ProcessExit::exit_process(0);
}
"#,
            ),
        ],
    );
    let output = project::omega(
        directory.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let reason = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "console_process spawn should fail when ProgramLaunch is absent from system ceiling"
    );
    assert!(
        reason.contains("dependency `system` exceeds its reach ceiling")
            && reason.contains("ProgramLaunch"),
        "{reason}"
    );
}

#[test]
fn shared_system_ceiling_follows_the_direct_requester() {
    let allowed = CP_BUILD.replace(
        "    let allowed:",
        "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: \"child\" }));\n    let allowed:",
    );
    let denied = allowed.replace(
        "Build::service::<|launch_auth|::ProgramLaunch>(builder)",
        "Build::service::<|proc_auth|::StandardError>(builder)",
    );
    for (build, permits_launch) in [(&allowed, true), (&denied, false)] {
        let directory = project::stage(
            "shared-system-ceiling",
            &[
                ("build.omg", build),
                ("main.omg", CP_MAIN),
                (
                    "child/build.omg",
                    include_str!(
                        "../../fixtures/dependency_reach/native/shared_system/child/build.omg"
                    ),
                ),
            ],
        );
        let output = project::omega(
            directory.path(),
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        let reason = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), permits_launch, "{reason}");
        if !permits_launch {
            assert!(
                reason.contains(
                    "dependency `system` exceeds its reach ceiling with service `ProgramLaunch`"
                ),
                "{reason}"
            );
        }
    }
}

#[test]
fn linux_native_console_process_inherits_large_environment_over_512_entries() {
    const LARGE_ENV_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg as proc_auth;
use {omega}/language/core/process/process_exit.omg as proc_exit;
use {omega}/language/core/process/program_launch.omg as launch_auth;
use {system}/console/console.omg as console;
use {system}/console_process/console_process.omg as cp;

machine bytes_eq(left: @[u8], right: @[u8]) -> bool8
reaches none {
    transition left.length == right.length {
        true -> walk(left, right, left.length),
        false -> false
    }
    machine walk(left: @[u8], right: @[u8], remaining: u64) -> bool8
    requires left.length == right.length && remaining <= left.length
    terminates by remaining {
        let same: bool8 = match remaining > 0 {
            true -> left[remaining - 1] == right[remaining - 1],
            false -> true
        };
        transition remaining > 0 && same {
            true -> walk(left, right, remaining - 1),
            false -> same
        }
    }
}

machine read_all_pipe(pipe: @|cp|::PipeReader, destination: @mutable [u8]) -> u64
blocks?
reaches none
terminates? {
    blocks? walk(pipe, destination, 0)
    machine walk(pipe: @|cp|::PipeReader, destination: @mutable [u8], position: u64) -> u64
    requires position <= destination.length
    blocks?
    reaches none
    terminates? {
        transition position < destination.length {
            true -> blocks? step(pipe, destination, position),
            false -> position
        }
    }
    machine step(pipe: @|cp|::PipeReader, destination: @mutable [u8], position: u64) -> u64
    requires position < destination.length
    blocks?
    reaches none
    terminates? {
        let capacity: u64 = destination.length;
        let outcome: |cp|::PipeTransferOutcome = blocks? |cp|::ConsoleProcessService::read_pipe(
            pipe,
            @mutable destination[position..capacity],
            capacity - position
        );
        transition outcome {
            |cp|::PipeTransferOutcome::Ok { count } -> blocks? advance(pipe, destination, position, count),
            |cp|::PipeTransferOutcome::Error { .. } -> position
        }
    }
    machine advance(pipe: @|cp|::PipeReader, destination: @mutable [u8], position: u64, count: u64) -> u64
    requires position < destination.length
    blocks?
    reaches none
    terminates? {
        transition count > 0 && count <= destination.length - position {
            true -> blocks? walk(pipe, destination, position + count),
            false -> position
        }
    }
}

public machine main()
blocks?
reaches |proc_auth|::StandardOutput + |proc_exit|::ProcessExit + |launch_auth|::ProgramLaunch
terminates? {
    let arguments: [@[u8]; 1] = ["OMEGA_LARGE_ENV_LAST"];
    let empty_environment: [@[u8]; 0] = [];
    let configuration: |cp|::StdioConfig = |cp|::StdioConfig {
        stdin: |cp|::StreamMode::Null,
        stdout: |cp|::StreamMode::Pipe,
        stderr: |cp|::StreamMode::Null,
    };
    let spawned: |cp|::SpawnOutcome = blocks? |cp|::ConsoleProcessService::spawn(
        "/usr/bin/printenv",
        @arguments[..],
        "",
        @empty_environment[..],
        configuration
    );
    let passed: bool8 = match spawned {
        |cp|::SpawnOutcome::Ok { child } -> blocks? check_child(child),
        |cp|::SpawnOutcome::Error { .. } -> false
    };
    match passed {
        true -> {
            |console|::Console::write_line("large-env-ok");
            |proc_exit|::ProcessExit::exit_process(0);
        },
        false -> {
            |console|::Console::write_line("large-env-fail");
            |proc_exit|::ProcessExit::exit_process(1);
        }
    };

    machine check_child(child: |cp|::SpawnedChild) -> bool8
    blocks?
    reaches none
    terminates? {
        _ = |cp|::ConsoleProcessService::close_writer(child.stdin);
        mutable buffer: [u8; 64];
        let byte_count: u64 = blocks? read_all_pipe(@child.stdout, @mutable buffer[..]);
        _ = |cp|::ConsoleProcessService::close_reader(child.stdout);
        _ = |cp|::ConsoleProcessService::close_reader(child.stderr);
        let waited: |cp|::WaitOutcome = blocks? |cp|::ConsoleProcessService::wait(child.process);
        let exited_zero: bool8 = match waited {
            |cp|::WaitOutcome::Ok { status } -> match status {
                |cp|::ExitStatus::Exited { code } -> code == 0,
                _ -> false
            },
            _ -> false
        };
        let matched: bool8 = match byte_count <= 64 {
            true -> bytes_eq(@buffer[0..byte_count], "sentinel-700\n"),
            false -> false
        };
        exited_zero && matched
    }
}
"#;
    let directory = project::stage(
        "linux-native-console-process-large-env",
        &[("build.omg", CP_BUILD), ("main.omg", LARGE_ENV_MAIN)],
    );
    let root = directory.path();
    let built = project::omega(root, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mut command = Command::new(root.join("out/linux_cp_test"));
    command.current_dir(root);
    // Exceed both the former 512-entry pointer limit and 64 KiB stack slab.
    for entry_index in 0..700 {
        command.env(
            format!("OMEGA_LARGE_ENV_PAD_{entry_index:04}"),
            "x".repeat(96),
        );
    }
    command.env("OMEGA_LARGE_ENV_LAST", "sentinel-700");
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "stdout: {}
stderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        "large-env-ok"
    );
}
