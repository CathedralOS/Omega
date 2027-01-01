// End-to-end native and Psi tests for OS thread providers, `WaitWake`,
// `WorkerPool`, `StripPool`, P/E CPU topology, and QoS hints with ordinary path dependencies.

#[path = "../../support/pool_package.rs"]
mod pool_package;

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use std::fmt::Write;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::process::{Command, Stdio};

fn run_isolated_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    project::omega_command(working_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .args(arguments)
        .output()
        .unwrap()
}

fn hosted_system_manifest(
    product_name: &str,
    package: &str,
    entry_alias: &str,
    extra_uses: &str,
    extra_setup: &str,
    services: &[&str],
    provider_selections: &[(&str, &str)],
) -> String {
    let mut manifest = format!(
        "use main.omg as {entry_alias};\nuse {{omega}}/build/dependency.omg;\n{extra_uses}\n\nmachine build(plan: @mutable BuildPlan) {{\n    plan.product = BuildProduct::Application {{ name: \"{product_name}\" }};\n{extra_setup}"
    );
    manifest.push_str(
        "    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n",
    );
    writeln!(
        manifest,
        "    let system_reach: [BoundaryServiceReference; {}] = [",
        services.len()
    )
    .unwrap();
    for (service_index, service) in services.iter().enumerate() {
        let trailing_comma = if service_index + 1 < services.len() {
            ","
        } else {
            ""
        };
        writeln!(
            manifest,
            "        Build::service::<{service}>(plan){trailing_comma}"
        )
        .unwrap();
    }
    manifest.push_str("    ];\n    _ = |dependency|::add(plan, system, @system_reach[..]);\n");
    writeln!(
        manifest,
        "    let pool: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"../{package}\" }});\n    _ = |dependency|::add(plan, pool, @system_reach[..]);"
    )
    .unwrap();
    for (trait_path, provider_path) in provider_selections {
        for target_name in build_manifest::ALL_HOSTED_TARGETS {
            writeln!(
                manifest,
                "    Build::select_provider::<{trait_path}, {provider_path}>(plan, {target_name});"
            )
            .unwrap();
        }
    }
    for target_name in build_manifest::ALL_HOSTED_TARGETS {
        writeln!(
            manifest,
            "    Build::bind(plan, {target_name}::ProgramEntry, |{entry_alias}|::main);"
        )
        .unwrap();
    }
    manifest.push_str("}\n");
    manifest
}

/// Build an application across all 6 hosted targets, verify every published
/// executable exists, and return the host target's published executable path.
fn build_across_all_hosted_targets(
    scratch_directory: &Path,
    application_directory: &Path,
    executable_stem: &str,
    context: &str,
) -> PathBuf {
    let current_host = project::host_target_name();
    let mut host_executable = None;
    for target_name in build_manifest::ALL_HOSTED_TARGETS {
        let output_directory = scratch_directory.join(format!("out_{target_name}"));
        let output = run_isolated_omega(
            application_directory,
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ],
        );
        project::assert_output_succeeds(
            &output,
            &format!("{context} build failed for {target_name}"),
        );
        let executable_name = if target_name.starts_with("windows") {
            format!("{executable_stem}.exe")
        } else {
            executable_stem.to_owned()
        };
        let executable_path = output_directory.join(executable_name);
        assert!(
            executable_path.is_file(),
            "missing published native executable for {target_name}: {}",
            executable_path.display()
        );
        if *target_name == current_host {
            host_executable = Some(executable_path);
        }
    }
    host_executable.expect("current host target is in ALL_HOSTED_TARGETS")
}

#[test]
fn thread_start_accepts_an_application_owned_context_without_a_pool() {
    let scratch = project::stage("omega_thread_context", &[]);
    let application = project::fixture_directory("synchronization/positive/thread_context/app");
    let executable = build_across_all_hosted_targets(
        scratch.path(),
        &application,
        "thread_context",
        "exclusive thread context",
    );
    project::assert_executable_exit(&executable, 0, "thread updates context before join");
}

#[test]
fn worker_pool_builds_across_hosted_targets_and_runs_natively_on_host() {
    let build_source = hosted_system_manifest(
        "worker_pool_test",
        "worker-pool",
        "app",
        "use {omega}/language/core/concurrency/wait_wake.omg as core_wait;",
        "",
        &["|core_wait|::WaitWake"],
        &[],
    );
    let main_source = r#"use {worker_pool}/worker_pool.omg as worker_pool;
use {worker_pool}/worker_pool_state.omg as pool_state;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine fail() reaches none crashes? Trap {
    crash Trap;
}

public machine main()
reaches |core_wait|::WaitWake
blocks?
terminates?
crashes? Trap {
    let cpus: u64 = |worker_pool|::hardware_concurrency();
    let probe: u64 = 7u64;
    let mismatch_ok: bool8 = match blocks? |core_wait|::WaitWake::wait(@probe, 8u64) {
        |core_wait|::WaitOutcome::Mismatched -> true,
        |core_wait|::WaitOutcome::Woken -> false
    };

    mutable state: |pool_state|::WorkerPoolState;
    |worker_pool|::initialize(@mutable state);
    let handles: |pool_state|::WorkerPoolHandles = blocks? |worker_pool|::start(@state, 4u64);
    let started: u64 = handles.worker_count;

    blocks? |worker_pool|::dispatch_fetch_add(@state, started, 2000u64, 3u64);
    blocks? |worker_pool|::dispatch_fetch_add(@state, started, 2000u64, 3u64);
    blocks? |worker_pool|::dispatch_fetch_add(@state, started, 2000u64, 3u64);
    blocks? |worker_pool|::dispatch_fetch_add(@state, started, 2000u64, 3u64);
    blocks? |worker_pool|::dispatch_fetch_add(@state, started, 2000u64, 3u64);

    let sum: u64 = |worker_pool|::shared_sum(@state);
    let completed: u64 = |worker_pool|::total_completed(@state, started);
    blocks? |worker_pool|::shutdown_and_join(@state, move handles);

    transition cpus >= 1u64 && mismatch_ok && started == 4u64 && sum == 30000u64 && completed == 10000u64 {
        true -> ok(),
        false -> fail()
    }

    machine ok() reaches none {}
}
"#;
    let scratch_directory = project::stage(
        "omega_worker_pool_test",
        &[
            ("app/build.omg", &build_source),
            ("app/main.omg", main_source),
        ],
    );
    pool_package::stage(scratch_directory.path(), "worker-pool");
    let host_executable = build_across_all_hosted_targets(
        scratch_directory.path(),
        &scratch_directory.path().join("app"),
        "worker_pool_test",
        "native WorkerPool",
    );
    for iteration in 1..=10 {
        project::assert_executable_exit(
            &host_executable,
            0,
            &format!("native WorkerPool execution (run {iteration})"),
        );
    }
}

#[test]
fn strip_pool_builds_across_hosted_targets_and_runs_natively_on_host() {
    let build_source = hosted_system_manifest(
        "strip_pool_test",
        "strip-pool",
        "app",
        "use {omega}/language/core/concurrency/wait_wake.omg as core_wait;\nuse {strip_pool}/strip_pool_state.omg as strip_state;\nuse {system}/virtual_memory/virtual_memory.omg as vm;",
        "",
        &["|vm|::OsPageMemory", "|core_wait|::WaitWake"],
        &[("|strip_state|::StripWorkerTask", "|app|::TestStripTask")],
    );
    let main_source = r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {strip_pool}/strip_pool.omg as strip_pool;
use {strip_pool}/strip_pool_state.omg as strip_state;
use {system}/virtual_memory/virtual_memory.omg as vmem;

public TestStripTask satisfies |strip_state|::StripWorkerTask {
    machine run(slot: @mutable |strip_state|::StripWorkerSlot)
    reaches none
    terminates? {
        let n: u64 = slot.in_len;
        let k: u8 = (slot.job_kind & 255u64) as u8;
        let wid: u64 = slot.worker_id;
        slot.scr_buf[0u64] = (wid & 255u64) as u8;
        transition n <= 1048576u64 {
            true -> do_xor(slot, n, 0u64, k),
            false -> set_err(slot)
        }

        machine do_xor(slot: @mutable |strip_state|::StripWorkerSlot, n: u64, i: u64, k: u8)
        requires n <= 1048576u64, i <= n
        reaches none
        terminates? {
            transition i < n {
                true -> step(slot, n, i, k),
                false -> finish(slot, n)
            }
        }

        machine step(slot: @mutable |strip_state|::StripWorkerSlot, n: u64, i: u64, k: u8)
        requires n <= 1048576u64, i < n
        reaches none
        terminates? {
            slot.out_buf[i] = slot.in_buf[i] ^ k;
            do_xor(slot, n, i + 1u64, k)
        }

        machine finish(slot: @mutable |strip_state|::StripWorkerSlot, n: u64)
        reaches none {
            slot.result_len = n;
            slot.status = 0u64;
        }

        machine set_err(slot: @mutable |strip_state|::StripWorkerSlot)
        reaches none {
            slot.result_len = 0u64;
            slot.status = 1u64;
        }
    }
}

public machine main()
blocks?
terminates?
reaches |core_wait|::WaitWake, |vmem|::OsPageMemory
crashes? Trap {
    let total_units: u64 = 1024u64;
    let stride: u64 = 64u64;
    let bytes: u64 = 65536u64;

    mutable in_arr: [u8; 65536];
    mutable out_arr: [u8; 65536];
    fill_pattern(@mutable in_arr[..], 0u64);

    mutable pool: |strip_pool|::StripPool = |strip_pool|::create_pool();
    let params: [u64; 16] = [
        stride, stride, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64
    ];

    let r1: |strip_pool|::StripBatchSummary = blocks? |strip_pool|::dispatch_strips(
        @mutable pool, @in_arr[..], @mutable out_arr[..],
        total_units, stride, stride, 1u64, false, 90u64, params
    );
    let ok1: bool8 = verify_xor(@in_arr[..], @out_arr[..], bytes, 0u64, 90u8)
        && r1.total_result_len == bytes && r1.status == 0u64 && r1.strip_count == 1u64;

    let r4: |strip_pool|::StripBatchSummary = blocks? |strip_pool|::dispatch_strips(
        @mutable pool, @in_arr[..], @mutable out_arr[..],
        total_units, stride, stride, 4u64, false, 165u64, params
    );
    let ok4: bool8 = verify_xor(@in_arr[..], @out_arr[..], bytes, 0u64, 165u8)
        && r4.total_result_len == bytes && r4.status == 0u64 && r4.strip_count == 4u64;

    let r8: |strip_pool|::StripBatchSummary = blocks? |strip_pool|::dispatch_strips(
        @mutable pool, @in_arr[..], @mutable out_arr[..],
        total_units, stride, stride, 8u64, true, 60u64, params
    );
    let ok8: bool8 = verify_xor(@in_arr[..], @out_arr[..], bytes, 0u64, 60u8)
        && r8.total_result_len == bytes && r8.status == 0u64 && r8.strip_count == 8u64;

    let bad_in: |strip_pool|::StripBatchSummary = blocks? |strip_pool|::dispatch_strips(
        @mutable pool, @in_arr[0..32], @mutable out_arr[..],
        total_units, stride, stride, 4u64, false, 60u64, params
    );
    let ok_bad_in: bool8 = bad_in.status == |strip_pool|::STRIP_ERR_INPUT_BOUNDS
        && bad_in.total_result_len == 0u64;

    let bad_out: |strip_pool|::StripBatchSummary = blocks? |strip_pool|::dispatch_strips(
        @mutable pool, @in_arr[..], @mutable out_arr[0..32],
        total_units, stride, stride, 4u64, true, 60u64, params
    );
    let ok_bad_out: bool8 = bad_out.status == |strip_pool|::STRIP_ERR_OUTPUT_BOUNDS;

    |strip_pool|::destroy_pool(move pool);

    transition ok1 && ok4 && ok8 && ok_bad_in && ok_bad_out {
        true -> ok(),
        false -> fail()
    }

    machine ok() reaches none {}
    machine fail() reaches none crashes? Trap { crash Trap; }

    machine fill_pattern(buf: @mutable [u8], i: u64)
    requires i <= buf.length
    reaches none
    terminates? {
        transition i < buf.length {
            true -> step(buf, i),
            false -> noop()
        }
        machine step(buf: @mutable [u8], i: u64)
        requires i < buf.length
        reaches none
        terminates? {
            buf[i] = ((i *% 31u64 +% 17u64) & 255u64) as u8;
            fill_pattern(buf, i + 1u64)
        }
        machine noop() reaches none {}
    }

    machine verify_xor(src: @[u8], dst: @[u8], n: u64, i: u64, k: u8) -> bool8
    requires n <= src.length, n <= dst.length, i <= n
    reaches none
    terminates? {
        transition i < n {
            true -> step(src, dst, n, i, k),
            false -> true
        }
        machine step(src: @[u8], dst: @[u8], n: u64, i: u64, k: u8) -> bool8
        requires n <= src.length, n <= dst.length, i < n
        reaches none
        terminates? {
            transition dst[i] == (src[i] ^ k) {
                true -> verify_xor(src, dst, n, i + 1u64, k),
                false -> false
            }
        }
    }
}
"#;
    let scratch_directory = project::stage(
        "omega_strip_pool_test",
        &[
            ("app/build.omg", &build_source),
            ("app/main.omg", main_source),
        ],
    );
    pool_package::stage(scratch_directory.path(), "strip-pool");
    let host_executable = build_across_all_hosted_targets(
        scratch_directory.path(),
        &scratch_directory.path().join("app"),
        "strip_pool_test",
        "native StripPool",
    );
    for iteration in 1..=5 {
        project::assert_executable_exit(
            &host_executable,
            0,
            &format!("native StripPool execution (run {iteration})"),
        );
    }
}

#[test]
fn cpu_topology_pe_cores_and_qos_hint_build_across_hosted_targets_and_run_on_host() {
    let build_source = hosted_system_manifest(
        "pe_topology_qos_test",
        "worker-pool",
        "app",
        "use {omega}/language/core/authority/filesystem_authority.omg as filesystem;\nuse {omega}/language/core/authority/process_authority.omg as process;\nuse {omega}/language/core/concurrency/wait_wake.omg as core_wait;",
        "",
        &[
            "|core_wait|::WaitWake",
            "|filesystem|::FilesystemContentRead",
            "|process|::StandardOutput",
        ],
        &[],
    );
    let main_source = r#"use {system}/console/console.omg as console;
use {system}/cpu_topology/cpu_topology.omg as cpu_topology;
use {system}/thread/thread.omg as thread;
use {worker_pool}/worker_pool.omg as worker_pool;
use {omega}/language/core/authority/filesystem_authority.omg as filesystem;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine fail() reaches none crashes? Trap {
    crash Trap;
}

machine write_u64(n: u64)
reaches |process|::StandardOutput {
    write_digits(n, 1000000000u64, false, 10u64);

    machine write_digits(n: u64, div: u64, started: bool8, rem: u64)
    requires div > 0u64
    reaches |process|::StandardOutput
    terminates by rem {
        let digit: u64 = (n / div) % 10u64;
        let emit: bool8 = started || digit > 0u64 || div == 1u64;
        transition emit {
            true -> emit_and_next(n, div, digit, rem),
            false -> next_digit(n, div, false, rem)
        }
    }

    machine emit_and_next(n: u64, div: u64, digit: u64, rem: u64)
    requires div > 0u64, digit < 10u64
    reaches |process|::StandardOutput
    terminates by rem {
        |console|::Console::write_byte((48u64 + digit) as i32);
        next_digit(n, div, true, rem)
    }

    machine next_digit(n: u64, div: u64, started: bool8, rem: u64)
    requires div > 0u64
    reaches |process|::StandardOutput
    terminates by rem {
        let smaller: u64 = div / 10u64;
        transition smaller > 0u64 && rem > 0u64 {
            true -> write_digits(n, smaller, started, rem - 1u64),
            false -> done()
        }
    }

    machine done() reaches none {}
}

public machine main()
reaches |core_wait|::WaitWake + |filesystem|::FilesystemContentRead + |process|::StandardOutput
crashes? Trap {
    let qos_ok: bool8 = |thread|::set_current_thread_high_priority();
    let topo: |cpu_topology|::CpuTopology = |cpu_topology|::query();
    let perf: u64 = |cpu_topology|::performance_core_count();
    let eff: u64 = |cpu_topology|::efficiency_core_count();
    let perf_conc: u64 = |worker_pool|::performance_concurrency();

    |console|::Console::write("perf=");
    write_u64(topo.performance_cores);
    |console|::Console::write(" eff=");
    write_u64(topo.efficiency_cores);
    |console|::Console::write(" phys=");
    write_u64(topo.physical_cores);
    |console|::Console::write(" log=");
    write_u64(topo.logical_cores);
    |console|::Console::write("\n");

    let valid: bool8 = qos_ok
        && topo.logical_cores >= 1u64
        && topo.physical_cores >= 1u64
        && topo.performance_cores >= 1u64
        && topo.performance_cores <= topo.physical_cores
        && topo.performance_cores +% topo.efficiency_cores <= topo.logical_cores
        && perf == topo.performance_cores
        && eff == topo.efficiency_cores
        && perf_conc >= 1u64
        && perf_conc <= 64u64;

    transition valid {
        true -> ok(),
        false -> fail()
    }

    machine ok() reaches none {}
}
"#;
    let scratch_directory = project::stage(
        "omega_pe_topology_qos_test",
        &[
            ("app/build.omg", &build_source),
            ("app/main.omg", main_source),
        ],
    );
    pool_package::stage(scratch_directory.path(), "worker-pool");
    let application_directory = scratch_directory.path().join("app");
    let host_target = project::host_target_name();
    let host_executable = build_across_all_hosted_targets(
        scratch_directory.path(),
        &application_directory,
        "pe_topology_qos_test",
        "native P/E topology + QoS",
    );

    let native_execution =
        project::assert_executable_exit(&host_executable, 0, "native P/E topology + QoS");
    let native_stdout = String::from_utf8_lossy(&native_execution.stdout);
    eprintln!("[{host_target}] native stdout: {}", native_stdout.trim());
    assert!(
        native_stdout.starts_with("perf="),
        "unexpected native stdout on {host_target}: {native_stdout:?}"
    );

    // Verify Psi execution agrees with native on the current host.
    let mut psi_arguments = vec!["run", "--target", host_target];
    #[cfg(target_os = "linux")]
    if host_target.starts_with("linux") && Path::new("/sys/devices/system/cpu").is_dir() {
        psi_arguments.extend([
            "--run-directories-readonly",
            "/sys/devices/system/cpu::/sys/devices/system/cpu",
        ]);
    }
    psi_arguments.push("build.omg");
    let psi_output = run_isolated_omega(&application_directory, &psi_arguments);
    project::assert_output_succeeds(
        &psi_output,
        &format!("Psi P/E topology + QoS execution failed on {host_target}"),
    );
    assert_eq!(
        String::from_utf8_lossy(&psi_output.stdout),
        native_stdout,
        "native/Psi stdout mismatch on {host_target}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn resident_slice_dispatch_agrees_with_the_psi_matrix_vector_fixture() {
    let scratch_directory = project::stage("omega_scoped_slice_dispatch", &[]);
    let destination_directory = scratch_directory.path().join("out");
    let application_directory =
        project::fixture_directory("synchronization/positive/scoped_slice_dispatch");
    let comparison = run_isolated_omega(
        &application_directory,
        &[
            "build",
            "--compare-tests",
            "--target",
            "linux_x86_64",
            "--build-dir",
            destination_directory.to_str().unwrap(),
            "build.omg",
        ],
    );
    let report =
        project::assert_output_succeeds(&comparison, "scoped_slice_dispatch compare-tests");
    for test_name in ["one_shard", "two_shards", "four_shards"] {
        let label = format!("test `{test_name}` in group");
        assert!(
            report
                .lines()
                .any(|line| line.contains(&label) && line.contains("native/Psi comparison agrees")),
            "{report}"
        );
    }
    let execution = Command::new("timeout")
        .arg("15s")
        .arg(destination_directory.join("scoped_slice_dispatch"))
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        execution.status.success(),
        "resident GEMV dispatch failed: {execution:?}"
    );
}

#[test]
fn byte_slice_shards_builds_across_hosted_targets_and_runs_natively_on_host() {
    let build_source = hosted_system_manifest(
        "byte_slice_shards_test",
        "worker-pool",
        "application",
        "use {omega}/language/core/concurrency/wait_wake.omg as core_wait;\nuse {omega}/language/core/memory/unsafe.omg as native_borrow;\nuse {omega}/language/core/process/process_exit.omg as exit_process;\nuse {worker_pool}/worker_pool.omg;",
        "    Build::enable_unsafe::<|native_borrow|::RawMemoryRead>(plan);\n    Build::enable_unsafe::<|native_borrow|::RawMemoryWrite>(plan);\n",
        &[
            "|core_wait|::WaitWake",
            "|native_borrow|::RawMemoryRead",
            "|native_borrow|::RawMemoryWrite",
            "|exit_process|::ProcessExit",
        ],
        &[(
            "|worker_pool|::ByteSliceShardTask",
            "|application|::RowXorShard",
        )],
    );
    let main_source = r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/memory/unsafe.omg as native_borrow;
use {omega}/language/core/process/process_exit.omg as exit_process;
use {worker_pool}/worker_pool.omg;
use {worker_pool}/worker_pool_state.omg as pool_state;

// The inline arm does not acquire the pool or need its Trap permission.
machine run_inline(
    pool: @|pool_state|::WorkerPoolState,
    left: @[u8],
    right: @[u8],
    output: @mutable [u8]
)
    reaches |core_wait|::WaitWake + |native_borrow|::RawMemoryRead + |native_borrow|::RawMemoryWrite
    blocks?
    terminates? {
    blocks? |worker_pool|::dispatch_byte_slice_shards(pool, 1u64, left, right, output, 64u64, 23u64);
}

public RowXorShard satisfies |worker_pool|::ByteSliceShardTask {
    machine run(
        input0: @[u8],
        input1: @[u8],
        output: @mutable [u8],
        output_offset: u64,
        task_arg: u64
    )
        reaches none
        terminates? {
        loop_bytes(input0, input1, output, output_offset, (task_arg & 255u64) as u8, 0u64);

        machine loop_bytes(
            input0: @[u8], input1: @[u8], output: @mutable [u8],
            base_off: u64, salt: u8, i: u64
        ) reaches none terminates? {
            match i < output.length {
                true -> {
                    let g: u64 = base_off +% i;
                    let a: u8 = match g < input0.length { true -> input0[g], false -> 0u8 };
                    let b: u8 = match g < input1.length { true -> input1[g], false -> 0u8 };
                    output[i] = (a +% b) ^ salt;
                    loop_bytes(input0, input1, output, base_off, salt, i + 1u64)
                },
                false -> {}
            };
        }
    }
}

public machine main()
    reaches |core_wait|::WaitWake + |native_borrow|::RawMemoryRead + |native_borrow|::RawMemoryWrite + |exit_process|::ProcessExit
    blocks?
    terminates?
    crashes? Trap {
    mutable in0: [u8; 4096];
    mutable in1: [u8; 4096];
    mutable out: [u8; 4096];
    init_bufs(@mutable in0, @mutable in1, 0u64);

    mutable pool: |pool_state|::WorkerPoolState;
    |worker_pool|::initialize(@mutable pool);
    blocks? run_inline(@pool, @in0[..], @in1[..], @mutable out[..]);
    let inline_ok: bool8 = verify_out(@in0, @in1, @out, 23u8, 0u64);
    let handles: |pool_state|::WorkerPoolHandles = blocks? |worker_pool|::start_byte_slice_workers(@pool, 3u64);
    let workers: u64 = match handles.worker_count <= 64u64 { true -> handles.worker_count, false -> 64u64 };
    blocks? |worker_pool|::dispatch_byte_slice_shards(@pool, workers, @in0[..], @in1[..], @mutable out[..], 64u64, 0x5Au64);
    blocks? |worker_pool|::shutdown_byte_slice_workers(@pool, move handles);

    let ok: bool8 = inline_ok && verify_out(@in0, @in1, @out, 0x5Au8, 0u64);
    transition ok {
        true -> |exit_process|::ProcessExit::exit_process(0),
        false -> |exit_process|::ProcessExit::exit_process(1)
    }

    machine init_bufs(a: @mutable [u8; 4096], b: @mutable [u8; 4096], i: u64)
    requires i <= 4096u64 terminates? {
        transition i < 4096u64 {
            true -> init_bufs_advance(a, b, i),
            false -> {}
        }

        machine init_bufs_advance(a: @mutable [u8; 4096], b: @mutable [u8; 4096], i: u64)
    requires i <= 4096u64 terminates?
            requires i < 4096u64 {
                a[i] = ((i *% 7u64) & 255u64) as u8;
                b[i] = ((i *% 13u64 +% 5u64) & 255u64) as u8;
                init_bufs(a, b, i + 1u64)
            }
    }

    machine verify_out(a: @[u8; 4096], b: @[u8; 4096], out: @[u8; 4096], salt: u8, i: u64) -> bool8
    requires i <= 4096u64 terminates? {
        transition i < 4096u64 {
            true -> verify_out_advance(a, b, out, salt, i),
            false -> true
        }

        machine verify_out_advance(a: @[u8; 4096], b: @[u8; 4096], out: @[u8; 4096], salt: u8, i: u64) -> bool8
    requires i <= 4096u64 terminates?
            requires i < 4096u64 {
                let expected: u8 = (a[i] +% b[i]) ^ salt;
                transition out[i] == expected {
                    true -> verify_out(a, b, out, salt, i + 1u64),
                    false -> false
                }
            }
    }
}
"#;
    let scratch_directory = project::stage(
        "omega_byte_slice_shards_test",
        &[
            ("app/build.omg", &build_source),
            ("app/main.omg", main_source),
        ],
    );
    pool_package::stage(scratch_directory.path(), "worker-pool");
    let host_executable = build_across_all_hosted_targets(
        scratch_directory.path(),
        &scratch_directory.path().join("app"),
        "byte_slice_shards_test",
        "native ByteSliceShardTask",
    );
    for iteration in 1..=10 {
        project::assert_executable_exit(
            &host_executable,
            0,
            &format!("native ByteSliceShardTask execution (run {iteration})"),
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linear_synchronization_primitives() {
    let fixture_directory =
        project::fixture_directory("synchronization/positive/linear_primitives");
    let source = fs::read_to_string(fixture_directory.join("main.omg")).unwrap();
    let build_manifest = fs::read_to_string(fixture_directory.join("build.omg")).unwrap();
    let compile = |program: &str, compare: bool| {
        let scratch_directory = project::stage(
            "omega_linear_primitives",
            &[("build.omg", &build_manifest), ("main.omg", program)],
        );
        let output = run_isolated_omega(
            scratch_directory.path(),
            &[
                "build",
                if compare {
                    "--compare-tests"
                } else {
                    "--tests"
                },
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let report = project::combined_output(&output);
        assert_eq!(output.status.success(), compare, "{report}");
        if compare {
            project::assert_executable_exit(
                &scratch_directory.path().join("build/linear_primitives"),
                0,
                "hosted wait/wake entry",
            );
        }
        report
    };
    let report = compile(&source, true);
    for test_name in ["round_trip", "communication"] {
        assert!(
            report.lines().any(
                |line| line.contains(&format!("test `{test_name}` in group"))
                    && line.contains("native/Psi comparison agrees")
            ),
            "{report}"
        );
    }

    for consumer in ["release", "release_permit", "fulfill", "close"] {
        let call = source
            .lines()
            .find(|line| line.contains(&format!("|synchronization|::{consumer}::<u64>")))
            .unwrap();
        let report = compile(&source.replacen(call, "", 1), false);
        assert!(
            report.contains("a linear value is still held")
                || report.contains("component disposition needs an established active case"),
            "{consumer}: {report}"
        );
    }

    // Omitting `close_receiver` leaves `ChannelReceiver` unconsumed (mandatory linear token).
    let close_rx_line = source
        .lines()
        .find(|line| {
            line.contains("|synchronization|::close_receiver::<u64>(move stream.receiver)")
        })
        .unwrap();
    let report = compile(
        &source.replacen(
            close_rx_line,
            "    let closed_empty: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::ReceiverCloseOutcome::<u64>::Empty;",
            1,
        ),
        false,
    );
    assert!(
        report.contains("a linear value is still held")
            || report.contains("component disposition needs an established active case"),
        "close_receiver: {report}"
    );

    let release = "|synchronization|::release::<u64>(move guard);";
    let assertion = "require_true(protected == 7u64);";
    let before_release = source.replacen(assertion, "", 1).replacen(
        release,
        &format!("{assertion}\n    {release}"),
        1,
    );
    let report = compile(&before_release, false);
    assert!(
        report.contains("a recoverable crash can strand a live synchronization token"),
        "{report}"
    );

    // Rule 1 applies symmetrically to live `ChannelReceiver` tokens.
    let rx_crash = source.replacen(
        close_rx_line,
        &format!("    require_true(true);\n{close_rx_line}"),
        1,
    );
    let report = compile(&rx_crash, false);
    assert!(
        report.contains("a recoverable crash can strand a live synchronization token"),
        "{report}"
    );

    // Even after erasing Held, the caller cannot discard the private debt
    // or name its case to consume it outside the core package.
    let erase = "let raw: |synchronization|::Guard<'storage, u64> = move guard as -Held<u64>;";
    let discard = format!("{erase} let |synchronization|::Guard {{ .. }} = move raw;");
    let report = compile(&source.replacen(release, &discard, 1), false);
    assert!(report.contains("a linear value is still held"), "{report}");
    let dismantle = format!("{erase} let |synchronization|::Guard {{ seal, .. }} = move raw;
        match move seal {{ |synchronization|::ReleaseSeal::Active {{ debt }} -> {{ let {{ .. }} = move debt; }} }};");
    let report = compile(&source.replacen(release, &dismantle, 1), false);
    assert!(
        report.contains("ReleaseSeal") && report.contains("not public"),
        "{report}"
    );

    // Same seal privacy applies to `ChannelReceiver` / `ReceiverCloseSeal`.
    let erase_rx = "let raw_rx: |synchronization|::ChannelReceiver<u64> = move stream.receiver as -Listening<u64>;";
    let discard_rx = format!(
        "{erase_rx} let |synchronization|::ChannelReceiver {{ .. }} = move raw_rx;\n    let closed_empty: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::ReceiverCloseOutcome::<u64>::Empty;"
    );
    let report = compile(&source.replacen(close_rx_line, &discard_rx, 1), false);
    assert!(report.contains("a linear value is still held"), "{report}");
    let dismantle_rx = format!(
        "{erase_rx} let |synchronization|::ChannelReceiver {{ seal, .. }} = move raw_rx;\n        match move seal {{ |synchronization|::ReceiverCloseSeal::Active {{ debt }} -> {{ let {{ .. }} = move debt; }} }};\n    let closed_empty: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::ReceiverCloseOutcome::<u64>::Empty;"
    );
    let report = compile(&source.replacen(close_rx_line, &dismantle_rx, 1), false);
    assert!(
        report.contains("ReceiverCloseSeal") && report.contains("not public"),
        "{report}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn reference_end_installation_expands_unmatched_sum_disposal_and_rejects_linear_debt() {
    let valid_source = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Counter {
    value: u64;
}

data Handle<'storage> access |layout|::DroppedBy<|reflect|::callable(drop_handle)> {
    counter: @'storage mutable Counter;
}

machine drop_handle<'storage>(handle: Handle<'storage>) reaches none {
    let Handle { counter } = move handle;
    counter.value = counter.value +% 1u64;
}

data MaybeHandle<'storage> {
    case Held(handle: Handle<'storage>);
    case Empty;
}

machine make_maybe<'storage>(
    flag: bool8,
    counter: @'storage mutable Counter
) -> MaybeHandle<'storage> reaches none {
    transition flag {
        true -> MaybeHandle::Held { handle: Handle { counter: counter } },
        false -> MaybeHandle::Empty,
    }
}

machine touch_borrowed(counter: @mutable Counter) reaches none {
    counter.value = counter.value +% 10u64;
}

machine exercise<'storage>(flag: bool8, drops: @'storage mutable Counter) -> u64
    reaches none
    ensures result >= 0u64 {
    mutable local_cell: Counter = Counter { value: 1u64 };
    let local_borrow: @mutable Counter = @mutable local_cell;
    let maybe: MaybeHandle<'storage> = make_maybe(flag, drops);
    touch_borrowed(local_borrow);
    // `local_borrow` requires `ReleaseReference` installation before `local_cell`
    // is read, while `maybe` is an unmatched sum whose active case must be
    // expanded on the return edge so `drop_handle` runs only for `Held`.
    local_cell.value
}

public machine main() crashes? Trap {
    mutable drops: Counter = Counter { value: 0u64 };
    let first: u64 = exercise(true, @mutable drops);
    let second: u64 = exercise(false, @mutable drops);
    transition first == 11u64 && second == 11u64 && drops.value == 1u64 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage("unmatched-sum-ref-ends", &[("main.omg", valid_source)]);
    let build_output = run_isolated_omega(
        scratch.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "main.omg",
        ],
    );
    let (built, build_report) = project::status(&build_output);
    assert!(
        built,
        "valid unmatched sum with reference end failed:
{build_report}"
    );
    project::assert_native_returns(
        &scratch.path().join("out/omega-program"),
        "unmatched sum with reference end",
    );
    let psi_output = run_isolated_omega(
        scratch.path(),
        &["run", "--target", "linux_x86_64", "main.omg"],
    );
    let (psi_ok, psi_report) = project::status(&psi_output);
    assert!(
        psi_ok,
        "Psi run failed:
{psi_report}"
    );

    // Negative twin: a linear payload inside the same unmatched sum must fail
    // closed with a linear-unconsumed violation rather than MissingActiveCase.
    let linear_source = r#"data Counter {
    value: u64;
}

data Debt [linear] {}

data Seal {
    case Active(debt: Debt);
    case Empty;
}

machine make_seal(flag: bool8) -> Seal reaches none {
    transition flag {
        true -> Seal::Active { debt: Debt {} },
        false -> Seal::Empty,
    }
}

machine touch_borrowed(counter: @mutable Counter) reaches none {
    counter.value = counter.value +% 10u64;
}

machine exercise_linear(flag: bool8) -> u64 reaches none {
    mutable local_cell: Counter = Counter { value: 1u64 };
    let local_borrow: @mutable Counter = @mutable local_cell;
    let seal: Seal = make_seal(flag);
    touch_borrowed(local_borrow);
    local_cell.value
}

public machine main() reaches none {
    let _result: u64 = exercise_linear(true);
}
"#;
    project::write(scratch.path(), &[("main.omg", linear_source)]);
    project::assert_check_refused_without_ice(
        scratch.path(),
        &["--check", "main.omg"],
        &["a linear value is still held"],
        "unmatched linear sum with reference end",
    );
}
